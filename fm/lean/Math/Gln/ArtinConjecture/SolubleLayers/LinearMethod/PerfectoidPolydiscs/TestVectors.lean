import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LiftDeRham
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LiftEtaForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Projection
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
namespace Lift
open Multivectors (EndValuedBanachSpace Level tr)
variable {N : ℕ} (F : Model 𝔈 K) (𝒱 : Weight N) (χ : Kˣ →ₜ* ℂ_[p]ˣ)

def testVectorRep : Representation ℂ_[p] (GG K N) (EndValuedBanachSpace F 𝒱) where
  toFun g := (Multivectors.NewVectorScalars.trL F 𝒱 χ g.1⁻¹ g.2).toLinearMap
  map_one' := LinearMap.ext fun α => Multivectors.NewVectorScalars.tr_one (δ := χ) (α := α)
  map_mul' g h := LinearMap.ext fun α => (Multivectors.tr_tr (δ := χ) (α := α) h.1⁻¹ h.2 g.1⁻¹ g.2).symm
theorem testVectorRep_apply (g : GG K N) (α) : testVectorRep F 𝒱 χ g α = tr χ g.1⁻¹ g.2 α := rfl
theorem testVectorRep_eq_move (g : GG K N) (α) : testVectorRep F 𝒱 χ g α = Multivectors.move χ true g.1 (Multivectors.move χ false g.2⁻¹ α) := by
  simp only [Multivectors.move, Multivectors.tr_tr, inv_inv, one_mul, testVectorRep_apply]

theorem exists_op (w : Kˣ) (x : GG K N →₀ ℂ_[p]) : ∃ P : Kˣ →₀ EndValuedBanachSpace F 𝒱 →L[ℂ_[p]] EndValuedBanachSpace F 𝒱, ∀ (χ : Chars Kˣ ℂ_[p]) α,
    Chars.poly P χ α = (χ w : ℂ_[p]) • Finsupp.linearCombination ℂ_[p] (testVectorRep F 𝒱 χ · α) x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [Chars.poly]⟩
  | add x y a b =>
    obtain ⟨P, a⟩ := a
    obtain ⟨Q, b⟩ := b
    refine ⟨P + Q, fun χ α => ?_⟩
    rw [map_add, smul_add, ← a, ← b, Chars.poly, Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ => smul_add _]; rfl
  | single g c =>
    refine ⟨.single (w * (g.1⁻¹.det * g.2.det)) (c • Multivectors.NewVectorScalars.trL F 𝒱 1 g.1⁻¹ g.2), fun χ α => ?_⟩
    rw [Chars.poly, Finsupp.sum_single_index (by exact smul_zero _), Finsupp.linearCombination_single, testVectorRep_apply]
    change (χ (w * (g.1⁻¹.det * g.2.det)) : ℂ_[p]) • c • tr 1 g.1⁻¹ g.2 α = _
    funext u v
    simp only [tr, Pi.smul_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => congrArg (fun c : ℂ_[p] => c • F.pull g.1⁻¹ g.2 (α u' v')) ?_
    have (g : GL (Fin N) K) (u v) : 𝒱.loc χ g u v = χ g.det * 𝒱.loc 1 g u v := by simp [Weight.loc, Weight.twist]
    simp only [this, map_mul, Units.val_mul]
    ring

theorem exists_level (c : ℕ) : ∃ H : OpenSubgroup (GG K N), (∀ g ∈ H, g ∈ Multivectors.cong K N c ×ˢ Multivectors.cong K N c) ∧
    ∀ χ α, Level χ c α ↔ ∀ g ∈ H, testVectorRep F 𝒱 χ g α = α := by
  obtain ⟨U, e, -⟩ := Multivectors.exists_subgroup_cong (K := K) (N := N) c
  simp only [Level, ← e]
  refine ⟨U.prod U, fun _ h => h, fun χ α => ⟨fun h g m => ?_, fun h s g m => ?_⟩⟩
  · rw [testVectorRep_eq_move, h false _ (U.inv_mem m.2)]; exact h true _ m.1
  · cases s
    · simpa only [testVectorRep_eq_move, Multivectors.NewVectorScalars.move_one, inv_inv] using h (1, g⁻¹) ⟨one_mem U, U.inv_mem m⟩
    · simpa only [testVectorRep_eq_move, Multivectors.NewVectorScalars.move_one, inv_one] using h (g, 1) ⟨m, one_mem U⟩

theorem exists_rels (c : ℕ) : ∃ rels : Set (Kˣ →₀ EndValuedBanachSpace F 𝒱 →L[ℂ_[p]] EndValuedBanachSpace F 𝒱), ∀ (χ : Chars Kˣ ℂ_[p]) α,
    (∀ P ∈ rels, Chars.poly P χ α = 0) ↔ Level χ c α := by
  obtain ⟨H, -, h⟩ := exists_level F 𝒱 c
  choose P hP using fun g => exists_op F 𝒱 1 (.single g 1 - .single 1 1)
  refine ⟨P '' H, fun χ α => ?_⟩
  simp only [Set.forall_mem_image, hP, h, map_sub, Finsupp.linearCombination_single, map_one, Units.val_one, one_smul, sub_eq_zero]; rfl

variable {F 𝒱 χ} {A : Type} [CommRing A] [Algebra ℂ_[p] A] {η : Fin N → Kˣ →* Aˣ} {Z : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] A}

theorem level_of_smooth {α} (h : ∀ᶠ g in 𝓝 1, testVectorRep F 𝒱 χ g α = α) : ∃ c, Level χ c α := by
  rw [Prod.one_eq_mk, nhds_prod_eq] at h
  obtain ⟨c, hc⟩ := ((Multivectors.hasBasis_cong (K := K) (N := N)).prod Multivectors.hasBasis_cong).mem_iff.1 h
  obtain ⟨H, a, b⟩ := exists_level F 𝒱 c
  exact ⟨c, (b _ _).2 fun g m => hc (a g m)⟩

theorem isForm (hZ : Z ∈ etaForms F 𝒱 η χ) {M : Type} [AddCommGroup M] [Module ℂ_[p] M] {ρ : Representation ℂ_[p] (GG K N) M}
    (s : Jacquet.Smooth ρ) (f : M →ₗ[ℂ_[p]] EndValuedBanachSpace F 𝒱) (hf : ∀ g m, f (ρ g m) = testVectorRep F 𝒱 χ g (f m)) : IsForm η ρ (Z ∘ₗ f) := by
  have h (m) := hZ (f m) (level_of_smooth ((s m).mono fun g e => by rw [← hf, e]))
  refine ⟨fun t m => ?_, fun g g' a b m => ?_⟩ <;> simp only [LinearMap.comp_apply, hf, testVectorRep_apply]
  · rw [← h m _ _ _ _ (upper_diag t.1⁻¹) (upper_diag t.2), show Multivectors.borel η true t.1⁻¹ * Multivectors.borel η false t.2 = torusPairCharacter₂ η t⁻¹ from rfl,
      smul_eq_mul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, map_inv]; rfl
  · rw [← h m _ _ _ _ (upper_inv a) b]; simp only [borel_eq, map_one, one_mul, one_smul]

theorem form_hecke (hZ : Z ∈ etaForms F 𝒱 η χ) {ε} (a : Agree η ε) (J : Proj ε) {H : OpenSubgroup (GG K N)} {t : TT K N} {x : GG K N →₀ ℂ_[p]}
    (hx : ∀ {M : Type} [AddCommGroup M] [Module ℂ_[p] M] {ρ : Representation ℂ_[p] (GG K N) M}, Jacquet.Smooth ρ → ∀ v, (∀ g ∈ H, ρ g v = v) →
      J.P ρ (ρ (inc t) v) = Finsupp.linearCombination ℂ_[p] (ρ · v) x) {α} (h : ∀ g ∈ H, testVectorRep F 𝒱 χ g α = α) :
    Z (Finsupp.linearCombination ℂ_[p] (testVectorRep F 𝒱 χ · α) x) = torusPairCharacter₂ η t * Z α := by
  obtain ⟨M, _, _, ρ, f, i, hf, l, v, rfl⟩ : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ_[p] M) (ρ : Representation ℂ_[p] (GG K N) M)
      (f : M →ₗ[ℂ_[p]] EndValuedBanachSpace F 𝒱), Function.Injective f ∧ (∀ g m, f (ρ g m) = testVectorRep F 𝒱 χ g (f m)) ∧ (∀ m, ∃ c, Level χ c (f m)) ∧ ∃ v, f v = α :=
    ⟨Multivectors.NewVectorScalars.testVectors F 𝒱 χ, inferInstance, inferInstance, (testVectorRep F 𝒱 χ).subrepresentation _ fun g α m => by
      rw [Submodule.mem_comap, testVectorRep_eq_move]; exact Multivectors.NewVectorScalars.move_mem (Multivectors.NewVectorScalars.move_mem m false g.2⁻¹) true g.1,
      Submodule.subtype _, Subtype.val_injective, fun _ _ => rfl, fun m => m.2, ⟨α, level_of_smooth (mem_of_superset H.mem_nhds_one h)⟩, rfl⟩
  have s : Jacquet.Smooth ρ := fun m => by
    obtain ⟨c, l⟩ := l m
    obtain ⟨H, -, b⟩ := exists_level F 𝒱 c
    exact mem_of_superset H.mem_nhds_one fun g k => i ((hf g m).trans ((b _ _).1 l g k))
  have z := isForm hZ s f hf
  rw [← (Stable.graph f hf).comb rfl, ← hx s v fun g k => i ((hf g v).trans (h g k))]
  exact (z.proj a J s _).trans (z.diag t v)

theorem translate_testVector {s} (hχ : F.PosOn s 𝒱 χ) {Φ} (hΦ : IsCc Φ) (g h) : tr χ g h (F.tM s 𝒱 χ Φ) = F.tM s 𝒱 χ fun k => Φ (g * k * h) := by
  refine funext₂ fun u v => DFunLike.ext _ _ fun a => .trans ?_ (congrFun₂ (hχ.act_t hΦ g h a) u v)
  let e : M p (F.Idx N) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨(· a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change e _ = _
  simp only [tr, map_sum, map_smul, Matrix.mul_apply, Model.act_t_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
end ArtinSoluble.L.BerkovichSpaces.Lift
