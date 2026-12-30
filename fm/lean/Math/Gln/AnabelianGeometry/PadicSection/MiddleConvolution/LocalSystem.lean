import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Twist
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Cohomology
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Transfer
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Finiteness
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Conjugation
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Eigenspaces
import Gln.AnabelianGeometry.PadicSection.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {S : Square X} {z η : ValuationSubring X.Ω}
  {V : ValuationSubring S.Ω} {Z₀ Z : X.Cover} {θ : S.Galois → ZMod p} {g : S.Galois} {y : X.Ω}

theorem fst_mem_constants (h : S.snd g ∈ Z.fixingSubgroup) :
    S.fst g ∈ (Z ⊓ X.geometric).fixingSubgroup :=
  mem_fixingSubgroup_inf_geometric.2 fun a hZ ha => (S.snd_apply_eq g ha).symm.trans (h ⟨a, hZ⟩)

theorem IsGauss.inertial_iff_exists (hV : S.IsGauss η V) {δ : X.Galois} :
    Inertial η δ ↔ ∃ g, Inertial V g ∧ S.fst g = δ := by
  simp only [Curve.inertial_iff hV.isPlace, hV.inertial_iff]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨g, hg, h₁, h₂⟩ := hV.exists_lift (γ := 1) h fun a ha =>
      (mem_fixingSubgroup_geometric.1 h' a ha).symm
    exact ⟨g, ⟨hg, h₂⟩, h₁⟩
  · rintro ⟨g, ⟨hg, h₂⟩, rfl⟩
    exact ⟨hV.fst_smul hg, S.swap.snd_mem_geometric h₂⟩

variable (S V) in
theorem specialisesTo_of_isEtale (hZ : X.IsEtale Z) :
    S.SpecialisesTo V (S.fst.ker ⊓ Z.fixingSubgroup.comap S.snd) (Z ⊔ X.geometric) where
  fibreKernel_le _ h :=
    ⟨fst_of_mem_fibreKernel h, le_iff_fixingSubgroup_le.1 hZ.le (snd_of_mem_fibreKernel h)⟩
  le_ker := inf_le_left
  geometric_le := le_sup_right
  mem_iff _ _ h := by
    rw [mem_fixingSubgroup_sup, and_iff_left (S.snd_mem_geometric h)]
    exact and_iff_right h

namespace IsTwist

theorem of_le (hθ : S.IsTwist z Z₀ θ) (hle : Z₀ ≤ Z) (hZ : X.IsEtale Z) : S.IsTwist z Z θ :=
  { hθ with
    isEtale := hZ
    isCharacterOn := hθ.isCharacterOn.mono (Subgroup.comap_mono (le_iff_fixingSubgroup_le.1 hle)) }

variable (hθ : S.IsTwist z Z θ)
include hθ

def fibreGroup : Subgroup S.Galois := (hθ.isCharacterOn.mono (inf_le_right (a := S.fst.ker))).ker

theorem conj_mem_fibreGroup (hg : g ∈ Z.fixingSubgroup.comap S.snd) (x : S.Galois)
    (hx : x ∈ hθ.fibreGroup) : g * x * g⁻¹ ∈ hθ.fibreGroup :=
  ⟨⟨S.fst.normal_ker.conj_mem x hx.1.1 g, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hx.1.2) (inv_mem hg)⟩,
    (hθ.isCharacterOn.map_conj hg hx.1.2).trans hx.2⟩

theorem specialisesTo (hle : Z₀ ≤ Z) (hy : S.GeneratesFibre Z₀ θ V y) :
    S.SpecialisesTo V hθ.fibreGroup (Z ⊔ X.geometric ⊔ X.F⟮y⟯) where
  fibreKernel_le g h := ⟨(S.specialisesTo_of_isEtale V hθ.isEtale).fibreKernel_le h, hθ.fibreKernel g h⟩
  le_ker _ h := h.1.1
  geometric_le := le_sup_right.trans le_sup_left
  mem_iff d hd h := by
    rw [mem_fixingSubgroup_sup, ← (S.specialisesTo_of_isEtale V hθ.isEtale).mem_iff d hd h,
      mem_fixingSubgroup_adjoin]
    refine and_congr_right fun h' => ?_
    simp [hy d hd h (le_iff_fixingSubgroup_le.1 hle h'.2)]

theorem exists_deck : ∃ τ : Z.fixingSubgroup.comap S.snd, S.fst τ = 1 ∧
    ∀ (g : Z.fixingSubgroup.comap S.snd) (k : ℕ), θ (g * τ ^ k : Z.fixingSubgroup.comap S.snd) = θ g + k := by
  obtain ⟨x, hx, h⟩ := hθ.diagonal
  have hN : x ∈ Z.fixingSubgroup.comap S.snd := by
    rw [Subgroup.mem_comap, snd_of_mem_diagonalInertia hx]
    exact one_mem _
  refine ⟨⟨x ^ (θ x)⁻¹.val, pow_mem hN _⟩, by simp [fst_of_mem_diagonalInertia hx], fun g k => ?_⟩
  refine (hθ.isCharacterOn.map_mul g.2 (pow_mem (pow_mem hN _) k)).trans ?_
  simp [hθ.isCharacterOn.map_pow (pow_mem hN _), hθ.isCharacterOn.map_pow hN, h]

theorem exists_twistedParts {l : ℕ} [Fact l.Prime] (hl : l ≡ 1 [MOD p]) {H H₀ : Type} [AddCommGroup H]
    [Module ℚ_[l] H] [FiniteDimensional ℚ_[l] H] [AddCommGroup H₀] [Module ℚ_[l] H₀]
    [FiniteDimensional ℚ_[l] H₀] (ρ : Z.fixingSubgroup.comap S.snd →* Module.End ℚ_[l] H)
    (hρ : ∀ v (f : Module.Dual ℚ_[l] H), Continuous fun g => f (ρ g v))
    (hker : ∀ g, g.1 ∈ hθ.fibreGroup → ρ g = 1) (hI : ∀ η V g, S.IsGauss η V → Inertial V g.1 → ρ g = 1)
    {r : H₀ →ₗ[ℚ_[l]] H} (hr : Function.Injective r)
    (hfix : ∀ v, v ∈ LinearMap.range r ↔ ∀ g, S.fst g.1 = 1 → ρ g v = v) :
    ∃ (m : ℕ) (R : Fin m → X.TwistedLocalSystem l (Z ⊓ X.geometric) z),
      ∀ g δ (A : Module.End ℚ_[l] H₀), θ g.1 = 0 → S.fst g.1 = δ.1 → (∀ v, r (A v) = ρ g (r v)) →
        (ρ g).charpoly = A.charpoly * ∏ i, ((R i).ρ δ).charpoly := by
  have hN := hθ.isCharacterOn
  have hp : p.Prime := Fact.out
  obtain ⟨τ, hτ, hθτ⟩ := hθ.exists_deck
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padic hl
  have congr (a b : Z.fixingSubgroup.comap S.snd) (h : S.fst a = S.fst b) (h' : θ a = θ b) : ρ a = ρ b := by
    have := hker (a⁻¹ * b) ⟨⟨by simp [h], (a⁻¹ * b).2⟩, by
      simp [hN.map_mul (inv_mem a.2) b.2, hN.map_inv a.2, h']⟩
    rw [← mul_inv_cancel_left a b, map_mul, this, mul_one]
  have power (g : Z.fixingSubgroup.comap S.snd) (k : ℕ) (h : S.fst g = 1) (h' : θ g = k) : ρ g = ρ τ ^ k := by
    simpa using congr g (1 * τ ^ k) (by simp [h, hτ]) (by rw [hθτ]; simp [h', hN.map_one])
  have : CompactSpace hN.ker := isCompact_iff_compactSpace.1
    (hN.isClosed_ker ((InfiniteGalois.fixingSubgroup_isClosed Z).preimage S.continuous_snd)).isCompact
  let ι : hN.ker →* Z.fixingSubgroup.comap S.snd := Subgroup.inclusion fun _ h => h.1
  let q : hN.ker →* (Z ⊓ X.geometric).fixingSubgroup :=
    (S.fst.comp hN.ker.subtype).codRestrict _ fun g => fst_mem_constants g.2.1
  have lift (g : Z.fixingSubgroup.comap S.snd) (δ : (Z ⊓ X.geometric).fixingSubgroup)
      (h : S.fst g = δ) : ∃ a, q a = δ ∧ ι a = g * τ ^ (-θ g).val :=
    ⟨⟨_, (g * τ ^ (-θ g).val).2, by rw [hθτ]; simp⟩, Subtype.ext (by simp [q, hτ, h]), rfl⟩
  have hs : Function.Surjective q := fun δ => by
    obtain ⟨γ, hγ, h⟩ := exists_fixing_eqOn_constants (mem_fixingSubgroup_inf_geometric.1 δ.2)
    obtain ⟨g, h₁, rfl⟩ := S.exists_fst_snd δ γ h
    exact (lift ⟨g, hγ⟩ δ h₁).imp fun _ => And.left
  obtain ⟨m, n, c, R, hR, hc, scalar, charpoly⟩ := exists_eigenrepresentations (q := q) (ρ := ρ.comp ι)
    ((S.continuous_fst.comp continuous_subtype_val).subtype_mk _) hs
    (fun v f => (hρ v f).comp (continuous_subtype_val.subtype_mk _))
    (fun g h => hker _ ⟨⟨congrArg Subtype.val h, g.2.1⟩, g.2.2⟩) hp hζ
    ((power 1 p (map_one _) (by simp [hN.map_one])).symm.trans ρ.map_one)
    (fun g => (ρ.map_mul _ _).symm.trans <| .trans (congr _ _ (by simp [hτ])
      (by simp [hN.map_mul τ.2 (ι g).2, hN.map_mul (ι g).2 τ.2, add_comm])) (ρ.map_mul (ι g) τ)) hr
    fun v => (hfix v).trans ⟨fun h => h τ hτ, fun h g hg => by
      rw [power g (θ g).val hg (by simp), Module.End.pow_apply, Function.iterate_fixed h]⟩
  have mem {η V g} (hV : S.IsGauss η V) (hg : Inertial V g) : S.snd g ∈ Z.fixingSubgroup :=
    (hV.inertial_iff.1 hg).2 ▸ one_mem _
  have monodromy (i) {η V} {g : S.Galois} {δ : (Z ⊓ X.geometric).fixingSubgroup} (hV : S.IsGauss η V)
      (hg : Inertial V g) (h : S.fst g = δ) : R i δ = c i ^ (-θ g).val • 1 := by
    obtain ⟨a, rfl, ha⟩ := lift ⟨g, mem hV hg⟩ δ h
    exact scalar i a _ (by rw [MonoidHom.comp_apply, ha, map_mul, hI η V _ hV hg, one_mul, map_pow])
  obtain ⟨V, x, hV, hx, hθx⟩ := hθ.ramified
  refine ⟨m, fun i => ⟨n i, R i, hR i, fun w δ hw hz hδ => ?_, fun δ hδ => ?_, ?_⟩, fun g δ A h₀ h₁ hA => ?_⟩
  · obtain ⟨V, hV⟩ := S.exists_isGauss hw
    obtain ⟨g, hg, h⟩ := hV.inertial_iff_exists.1 hδ
    simp [monodromy i hV hg h, hθ.unramified w V g hV hz hg]
  · obtain ⟨g, hg, h⟩ := hV.inertial_iff_exists.1 hδ
    exact ⟨_, by rw [pow_right_comm, (hc i).pow_eq_one, one_pow], monodromy i hV hg h⟩
  · exact ⟨⟨_, fst_mem_constants (mem hV hx)⟩, _, hV.inertial_iff_exists.2 ⟨x, hx, rfl⟩,
      (hc i).pow_of_coprime _ (Nat.coprime_of_lt_prime (by simpa using hθx) (-θ x).val_lt hp).symm,
      monodromy i hV hx rfl⟩
  · obtain rfl : q ⟨g, g.2, h₀⟩ = δ := Subtype.ext h₁
    exact charpoly ⟨g, g.2, h₀⟩ A hA

end IsTwist

theorem IsTwist.exists_localSystems [CurveTheory] (hθ : S.IsTwist z Z₀ θ)
    (hy : ∀ η V, S.IsGauss η V → ∃ y, S.GeneratesFibre Z₀ θ V y) (l : ℕ) [Fact l.Prime]
    (hl : l ≡ 1 [MOD p]) (hle : Z₀ ≤ Z) (hZ : X.IsEtale Z) :
    ∃ (m : ℕ) (R : Fin m → X.TwistedLocalSystem l (Z ⊓ X.geometric) z),
      ∀ η V y (δ : (Z ⊓ X.geometric).fixingSubgroup) (γ : X.Galois), S.IsGauss η V →
        S.GeneratesFibre Z₀ θ V y → δ.1 • η = η → IsProElement l δ.1 → γ ∈ Z.fixingSubgroup →
        IsProElement l γ → (∀ a : X.Ω, IsAlgebraic X.k a → γ a = δ.1 a) →
        ∃ P, X.HasCharpoly l (Z ⊔ X.geometric) γ P ∧
          X.HasCharpoly l (Z ⊔ X.geometric ⊔ X.F⟮y⟯) γ (P * ∏ i, ((R i).ρ δ).charpoly) := by
  replace hθ := hθ.of_le hle hZ
  have : FiniteDimensional ℚ_[l] (S.cohomology l hθ.fibreGroup) := by
    obtain ⟨V, -, hV, -⟩ := hθ.ramified
    obtain ⟨y, hy⟩ := hy z V hV
    obtain ⟨e, -⟩ := (hθ.specialisesTo hle hy).exists_linearEquiv l hV
    have := hZ.finite
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := X.F) y)
    have := finiteDimensional_cohomology l (Z ⊔ X.F⟮y⟯)
    rw [sup_right_comm] at this
    exact e.symm.finiteDimensional
  let N := Z.fixingSubgroup.comap S.snd
  obtain ⟨r, hr, hres, hfix⟩ := exists_restriction (H := S.fst.ker ⊓ N) (K := hθ.fibreGroup)
    (I := S.fibreKernel ∪ S.diagonalInertia) l (fun _ h => h.1)
    (fun _ h => hθ.conj_mem_fibreGroup h.2) (IsCharacterOn.relIndex_ker_ne_zero _)
    fun _ h n => h.imp (S.fibreKernel.pow_mem · n) (pow_mem_diagonalInertia · n)
  have := FiniteDimensional.of_injective r hr
  have hI (g x : S.Galois) (h : x ∈ ↑S.fibreKernel ∪ S.diagonalInertia) :
      g * x * g⁻¹ ∈ ↑S.fibreKernel ∪ S.diagonalInertia :=
    h.imp (S.normal_fibreKernel.conj_mem x · g) (conj_mem_diagonalInertia · g)
  obtain ⟨ρ, hρ, hker, hcont⟩ := exists_conjugation l (fun _ => hθ.conj_mem_fibreGroup) hI
  obtain ⟨ρ₀, hρ₀, -⟩ := exists_conjugation (N := N) (Λ := S.fst.ker ⊓ N) l (fun g hg x hx =>
    ⟨S.fst.normal_ker.conj_mem x hx.1 g, N.mul_mem (N.mul_mem hg hx.2) (inv_mem hg)⟩) hI
  obtain ⟨m, R, hR⟩ := hθ.exists_twistedParts hl ρ hcont hker
    (fun η V g hV hg => (hy η V hV).elim fun y h => (hθ.specialisesTo hle h).eq_one hV hg (hρ g)) hr
    fun c => (hfix c).trans ⟨fun h g hg => Subtype.ext (funext fun x => (hρ g c x).trans (h g ⟨hg, g.2⟩ x)),
      fun h g hg x => by rw [← hρ ⟨g, hg.2⟩, h ⟨g, hg.2⟩ hg.1]⟩
  refine ⟨m, R, fun η V y δ γ hV hy hδ hδl hγ hγl hγδ => ?_⟩
  obtain ⟨g, hg, h₁, rfl⟩ := hV.exists_lift hδ hγδ
  refine ⟨_, (S.specialisesTo_of_isEtale V hZ).hasCharpoly hV hg (hρ₀ ⟨g, hγ⟩), ?_⟩
  have h₀ := hθ.isCharacterOn.eq_zero_of_isProElement hl hγ (hV.isProElement hg (h₁ ▸ hδl) hγl)
  rw [← hR ⟨g, hγ⟩ δ (ρ₀ ⟨g, hγ⟩) h₀ h₁ fun c => Subtype.ext (funext fun x => ?_)]
  · exact (hθ.specialisesTo hle hy).hasCharpoly hV hg (hρ ⟨g, hγ⟩)
  by_cases hx : x ∈ hθ.fibreGroup
  · rw [hres _ x hx, hρ₀, hρ, hres]
    simpa using hθ.conj_mem_fibreGroup (N.inv_mem hγ) x hx
  · exact ((r _).2.2.1 x hx).trans ((ρ _ _).2.2.1 x hx).symm

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
