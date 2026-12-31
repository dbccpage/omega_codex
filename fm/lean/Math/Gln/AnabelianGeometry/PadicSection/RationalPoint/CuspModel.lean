import Gln.AnabelianGeometry.PadicSection.RationalPoint.CuspDescent
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Cusp
open SectionsAndComplements.FunctionField₂ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Pointwise

theorem smul_eq_iff {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {σ : Ω ≃ₐ[L] Ω}
    {v w : ValuationSubring Ω} : σ • v = w ↔ ∀ z, z ∈ v ↔ σ z ∈ w := by
  rw [smul_eq_iff_eq_inv_smul, SetLike.ext_iff]
  exact forall_congr' fun _ => iff_congr .rfl ValuationSubring.mem_inv_pointwise_smul_iff

theorem exists_surjection {L M F E : Type} [Field L] [Field M] [CharZero M] [Algebra L M] [Group F]
    [Group E] [TopologicalSpace E] [Pf E] {q : GaM M →* F} {ι : F →* E} (a : E →* RingAut M)
    {Φ : E →* RingAut (Fx q)} (hL : ∀ z : M, (∀ e, a e z = z) ↔ ∃ y, algebraMap L M y = z)
    (hinj : Function.Injective Φ) (hopen : ∀ z, IsOpen {e | Φ e z = z})
    (hq : ∀ (γ : GaM M) (z : Fx q), (Φ (ι (q γ)) z : AlgebraicClosure M) = γ z)
    (ha : ∀ e z, Φ e (algebraMap M (Fx q) z) = algebraMap M (Fx q) (a e z))
    (hall : ∀ T : RingAut (Fx q), (∀ z, (∀ e, a e z = z) →
      T (algebraMap M (Fx q) z) = algebraMap M (Fx q) z) → ∃ e, Φ e = T) :
    Algebra.IsAlgebraic L (AlgebraicClosure M) ∧
      ∃ i : (AlgebraicClosure M ≃ₐ[L] AlgebraicClosure M) →* E, Continuous i ∧
        Function.Surjective i ∧ (∀ γ : GaM M, i (γ.restrictScalars L) = ι (q γ)) ∧
        ∀ s z, s (algebraMap M (AlgebraicClosure M) z) = algebraMap M _ (a (i s) z) := by
  have : Normal L M := ProPGrothendieck.CuspidalExtension.normal_of_isOpen_stabilizer_of_fixed a
    (fun z => by simpa only [ha, (algebraMap M (Fx q)).injective.eq_iff] using hopen (algebraMap M _ z))
    fun z => (hL z).1
  have : Normal L (Fx q) := ProPGrothendieck.CuspidalExtension.normal_of_isOpen_stabilizer_of_fixed Φ hopen fun z hz => by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) z.1).2 fun γ =>
      (hq γ z).symm.trans (congrArg Subtype.val (hz _))
    obtain rfl : algebraMap M (Fx q) y = z := Subtype.ext hy
    obtain ⟨y, rfl⟩ := (hL y).1 fun e => (algebraMap M (Fx q)).injective ((ha e y).symm.trans (hz e))
    exact ⟨y, rfl⟩
  have halg := Algebra.IsAlgebraic.trans L M (AlgebraicClosure M)
  have : IsAlgClosure L (AlgebraicClosure M) := ⟨inferInstance, halg⟩
  obtain ⟨i, hc, hs, hi⟩ := ProPGrothendieck.CuspidalExtension.exists_surjective_galois_restriction (L := L) (N := Fx q) (Ω := AlgebraicClosure M)
    (fun _ => rfl) Φ hinj hopen
    (fun e y => (ha e (algebraMap L M y)).trans (congrArg _ ((hL _).2 ⟨y, rfl⟩ e)))
    fun T hT => hall T fun z hz => by
      obtain ⟨y, rfl⟩ := (hL z).1 hz
      exact hT y
  exact ⟨halg, i, hc, hs, fun γ => (hi _ _).2 (hq γ), fun s z =>
    ((hi s _).1 rfl (algebraMap M _ z)).symm.trans (congrArg Subtype.val (ha _ z))⟩

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [Pf E] (k : Type) [Field k] [Algebra k (PadicAlgCl p)]

structure Model (π : E →* Γ) (x : π.ker) where
  (L Ω : Type)
  [fieldL : Field L] [fieldΩ : Field Ω] [algebraL : Algebra k L] [algebraLΩ : Algebra L Ω]
  [algebraΩ : Algebra k Ω] [tower : IsScalarTower k L Ω] [isAlgClosed : IsAlgClosed Ω]
  [isAlgebraic : Algebra.IsAlgebraic L Ω] [essFiniteType : Algebra.EssFiniteType k L]
  trdeg : Algebra.trdeg k Ω = 1
  ι : PadicAlgCl p →ₐ[k] Ω
  proj : (Ω ≃ₐ[L] Ω) →* E
  continuous : Continuous proj
  surjective : Function.Surjective proj
  apply_ι : ∀ s c, s (ι c) = ι ((π (proj s)).1 c)
  cusp : ValuationSubring Ω
  isPlace : IsPlace k cusp
  unramified : ∀ w s, IsPlace k w → w.comap (algebraMap L Ω) ≠ cusp.comap (algebraMap L Ω) →
    Inertial w s → proj s = 1
  rational : ∀ e, ∃ t ∈ (MulAction.stabilizer (Ω ≃ₐ[L] Ω) cusp).map proj, π t = π e
  inertia : ∀ y : π.ker, y ∈ Cyc x ↔ y.1 ∈ (MulAction.stabilizer (Ω ≃ₐ[L] Ω) cusp).map proj

namespace Model
attribute [instance] fieldL fieldΩ algebraL algebraLΩ algebraΩ tower isAlgClosed isAlgebraic
  essFiniteType
end Model

theorem nonempty_model [CharZero k] [Algebra.IsAlgebraic k (PadicAlgCl p)]
    (hfix : ∀ (γ : Γ) (c : k), γ.1 (algebraMap k _ c) = algebraMap k _ c)
    (hΓ : ∀ σ : PadicAlgCl p ≃ₐ[k] PadicAlgCl p, ∃ γ : Γ, ∀ c, γ.1 c = σ c) {π : E →* Γ}
    (hπc : Continuous π) (hπs : Function.Surjective π) (hpro : AbsoluteGrothendieck.SecondMomentDistributions.ProP p π.ker)
    {x : Fin 1 → π.ker} {g : ℕ} (h : AbsoluteGrothendieck.CrossedProductExtension.IsCurveE p π.ker.subtype π x g) :
    Nonempty (Model k π (x 0)) := by
  obtain ⟨M, _, _, _, _, _, b, S, q, a, ε, Φ, -, -, hS, hqc, hqs, hqk, ha, hinj, hopen, hΦq, hΦa, hall,
    hε, hx⟩ := h
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) M).injective
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπc).isCompact
  let : Algebra k M := ((algebraMap (PadicAlgCl p) M).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (PadicAlgCl p) M := .of_algebraMap_eq' rfl
  let Ω := AlgebraicClosure M
  obtain ⟨L, _, _, _, _, hL⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra L M),
      IsScalarTower k L M ∧ ∀ z : M, (∀ e, a (π e) z = z) ↔ ∃ y, algebraMap L M y = z := by
    let L : IntermediateField k M := (ProPGrothendieck.CuspidalExtension.ringAutFixedField (a.comp π)).toIntermediateField fun c e =>
      ((ha (π e)).1 _).trans (congrArg _ (hfix _ c))
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
      fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩⟩
  obtain ⟨_, i, hic, his, hiq, hia⟩ := exists_surjection (a.comp π) hL hinj hopen hΦq hΦa
    fun T hT => hall T fun z hz => hT z fun e => hz (π e)
  let ι := IsScalarTower.toAlgHom k (PadicAlgCl p) Ω
  have hι (s : Ω ≃ₐ[L] Ω) (c) : s (ι c) = ι ((π (i s)).1 c) :=
    (hia s (algebraMap _ M c)).trans (congrArg (algebraMap M Ω) ((ha _).1 c))
  have hgeom (s : Ω ≃ₐ[L] Ω) (h : π (i s) = 1) : ∃ γ : GaM M, γ.restrictScalars L = s :=
    ⟨{ s.toRingEquiv with commutes' z := (hia s z).trans (by simp [h]) }, rfl⟩
  obtain ⟨_, htr⟩ := essFiniteType_and_trdeg (PadicAlgCl p) M
  have htrdeg : Algebra.trdeg k Ω = 1 := by
    rw [← trdeg_add_eq k M, ← trdeg_add_eq k (PadicAlgCl p), htr, trdeg_eq_zero, trdeg_eq_zero,
      zero_add, add_zero]
  have : Algebra.EssFiniteType k L :=
    essFiniteType_of_lifts (K := PadicAlgCl p) M Ω (htrdeg.trans_lt Cardinal.one_lt_aleph0) fun σ => by
      obtain ⟨γ, hγ⟩ := hΓ σ
      obtain ⟨s, rfl⟩ := hπs.comp his γ
      exact ⟨s, fun c => (hι s c).trans (congrArg ι (hγ c))⟩
  obtain ⟨O, ν, hν, hνx⟩ : ∃ (O : ValuationSubring Ω) (ν : GaM M),
      AbsoluteGrothendieck.CurveSurfaceGroup.NuO p ε (b 0) O ν ∧ q ν = x 0 := by
    obtain ⟨O, ν, h₁, h₂, hconj, h₃⟩ := hx 0
    obtain ⟨d, hd⟩ := isConj_iff.1 hconj
    obtain ⟨δ, rfl⟩ := hqs d
    exact ⟨δ • O, δ * ν * δ⁻¹, AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers.canonicalGenerator_conj_of_mem_iff ⟨⟨h₁, h₂⟩, h₃⟩ (smul_eq_iff.1 rfl), by simpa using hd⟩
  have hO : O.comap (algebraMap M Ω) = (b 0).1 := hν.1.1
  refine ⟨⟨L, Ω, htrdeg, ι, i, hic, his, hι, O,
    (isPlace_comap_iff (F := M) O).1 (hO ▸ ⟨(b 0).2.2, fun c => (b 0).2.1 _⟩),
    fun w s hw hne hs => ?_, his.forall.2 fun s => ?_, fun y => ?_⟩⟩
  · have hmem (c) : ι c ∈ w := hw.mem_of_isAlgebraic ((Algebra.IsAlgebraic.isAlgebraic c).algHom ι)
    obtain ⟨γ, rfl⟩ := hgeom s <| Subtype.ext <| AlgEquiv.ext fun c => by
      have := hs.2 _ (hmem c)
      rw [hι, ← map_sub, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero] at this
      exact sub_eq_zero.1 (this.resolve_right fun h => h (hmem _))
    rw [hiq, (hqk γ).2, map_one]
    refine fun N _ _ _ hN => hN ⟨w.comap (algebraMap M Ω), hmem, ((isPlace_comap_iff w).2 hw).ne⟩ w
      (fun hV => hne ?_) rfl γ fun z => (hs.1 z).symm
    have hb := Fin.exists_fin_one.1 ((hS _).1 hV)
    exact congrArg (ValuationSubring.comap · (algebraMap L M)) (hO.trans (congrArg Subtype.val hb)).symm
  · obtain ⟨δ, hδ⟩ := exists_carries (F := M) (w := O) (w' := O.comap (s : Ω →+* Ω)) <|
      SetLike.ext fun z => by
        change _ ↔ s (algebraMap M Ω z) ∈ O
        rw [hia, ← ValuationSubring.mem_comap, hO]
        exact (ha _).2 0 z
    refine ⟨_, ⟨s * δ.restrictScalars L, smul_eq_iff.2 fun z => (hδ z).symm, rfl⟩, ?_⟩
    rw [map_mul, map_mul, hiq]
    exact mul_eq_left.2 (q δ).2
  · rw [← hνx, AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers.mem_cyc_iff_exists_inertia (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p) hqc hpro hε hν]
    refine ⟨fun ⟨δ, hδ, h⟩ => ⟨δ.restrictScalars L, smul_eq_iff.2 hδ.2, h ▸ hiq δ⟩, fun ⟨s, hs, h⟩ => ?_⟩
    obtain ⟨δ, rfl⟩ := hgeom s (h ▸ y.2)
    exact ⟨δ, ⟨hO, (smul_eq_iff (σ := δ.restrictScalars L)).1 hs⟩, Subtype.ext ((hiq δ).symm.trans h)⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point.Cusp
