import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ResidueFrobenius
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ResidueRiemannHurwitz
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open PadicSections.B MulAction Pointwise DoubleCoset

namespace Residue

section Groups
variable {G X : Type} [Group G] {U D : Subgroup G} [MulAction D X] {V : X}

theorem mem_conjugate_stabilizer {d y : D} :
    y.1 ∈ conjugate d.1 ((stabilizer D V).map D.subtype) ↔ y • d • V = d • V := by
  rw [mem_conjugate, ← inv_smul_eq_iff (g := d), ← mul_smul, ← mul_smul]
  exact Subgroup.mem_map_iff_mem D.subtype_injective (x := d⁻¹ * y * d)

theorem mem_doubleCoset_stabilizer (hU : U ≤ D) {d d' : D} :
    d'.1 ∈ doubleCoset d.1 U ((stabilizer D V).map D.subtype) ↔
      ∃ u : U.subgroupOf D, u.1 • d • V = d' • V := by
  rw [mem_doubleCoset]
  constructor
  · rintro ⟨u, hu, _, ⟨i, hi : i • V = V, rfl⟩, e⟩
    obtain rfl : d' = ⟨u, hU hu⟩ * d * i := Subtype.ext e
    exact ⟨⟨⟨u, hU hu⟩, hu⟩, by rw [mul_smul, hi, mul_smul]⟩
  · rintro ⟨u, e⟩
    exact ⟨u.1.1, u.2, _, ⟨(u.1 * d)⁻¹ * d', by simp [mul_smul, ← e], rfl⟩, by simp [mul_assoc]⟩

variable [TopologicalSpace G] {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {S : Set G} {f : G → A}

variable (D) in
theorem isHom_of_mem_homs (hf : f ∈ homs A U S) : IsHom fun u : U.subgroupOf D => f u.1.1 :=
  ⟨hf.1.comp_continuous (by fun_prop) fun u => u.2, fun a b => hf.2.1 _ a.2 _ b.2⟩

theorem mem_iff_of_mem_homs (hf : f ∈ homs A U S) {z : G} (hz : f z ≠ 0) (y : G) :
    y ∈ U ↔ f y ≠ 0 ∨ f (y * z) ≠ 0 := by
  have mem {w : G} (h : f w ≠ 0) : w ∈ U := not_imp_comm.1 (hf.2.2.1 w) h
  exact ⟨fun hy => not_or_of_imp fun e => by rwa [hf.2.1 y hy z (mem hz), e, zero_add],
    fun h => h.elim mem fun h => (U.mul_mem_cancel_right (mem hz)).1 (mem h)⟩

end Groups

variable {q : ℕ} {κ K F : Type} [Field κ] [Field K] [Field F] [Algebra κ K] [Algebra κ F] [Algebra K F]
  [IsScalarTower κ K F]

theorem exists_line {x : F} (hx : Transcendental κ x) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (_ : Algebra K F), IsScalarTower κ K F ∧
      IsFunField κ K ∧ IsGenus κ K 0 ∧
      ∀ z, z ∈ IntermediateField.adjoin κ {x} ↔ ∃ a : K, algebraMap K F a = z := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let j := (IntermediateField.val _).comp e.toAlgHom
  let := j.toRingHom.toAlgebra
  exact ⟨RatFunc κ, inferInstance, inferInstance, this, .of_algHom j, PadicSections.G.RatFuncLinearPrimes.isFunField,
    PadicSections.G.RatFuncGenusZero.isGenus, fun z => ⟨fun hz => (e.surjective ⟨z, hz⟩).imp fun _ => congrArg Subtype.val,
      fun ⟨a, ha⟩ => ha ▸ (e a).2⟩⟩

section
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ F] [IsGaloisGroup Γ K F]

variable (K) in
def translate (g : Γ) (W : HPlace κ F) : HPlace κ F :=
  ⟨g • W.1, fun c => ⟨_, W.2.1 c, smul_constant K g c⟩, fun e => W.2.2 <| eq_top_iff.2 fun _ _ =>
    (ValuationSubring.smul_mem_pointwise_smul_iff (g := g)).1 (e.ge (ValuationSubring.mem_top _))⟩

theorem IsCover.hurwitz [IsAlgClosed κ] [CharP κ q] [IsGalois K F] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (h : IsCover κ K F Γ)
    (hq : q.Prime) {S : Set (HPlace κ K)} (hS : S.Finite)
    (unramified : ∀ W : HPlace κ F, below K W ∉ S → ∀ g : Γ, g • W.1 = W.1 → g = 1) {U : Subgroup Γ}
    (hU : IsOpen (U : Set Γ)) {γ γ' : ℕ} (hγ : IsGenus κ K γ) (hγ' : IsGenus κ (level K F U) γ') :
    (2 * γ' - 2 + (below K ⁻¹' S : Set (HPlace κ (level K F U))).ncard : ℤ) =
      U.index * (2 * γ - 2 + S.ncard) := by
  have := isScalarTower_level κ K F U
  have := finiteDimensional_level (K := K) h.smooth hU
  lift S to Finset (HPlace κ K) using hS
  rw [← finrank_level (K := K) h.smooth hU, Set.ncard_coe_finset]
  refine riemannHurwitz hq h.isFunField S hγ hγ' fun V s => ?_
  obtain ⟨W, rfl⟩ := exists_above F V
  by_cases hW : below K W ∈ S
  · obtain ⟨n, hn, a, ha⟩ := h.exists_valuation_eq_pow W s.1
    exact ⟨n, hn, absurd hW, a, valuation_below_eq.2 ha⟩
  · obtain ⟨a, ha⟩ := h.exists_valuation_eq W (y := s.1 ^ 1) fun g hg => by
      rw [unramified W hW g hg, one_smul]
    exact ⟨1, by simp, fun _ => rfl, a, valuation_below_eq.2 ha⟩

end

namespace IsCover
variable [IsAlgClosed κ] [CharP κ q] [IsGalois K F] {G B : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {U D : Subgroup G} [CompactSpace D] [MulSemiringAction D F]
  [IsGaloisGroup D K F] (h : IsCover κ K F D) {W : B → HPlace κ F}
include h

theorem ncard_cusps (distinct : Function.Injective fun b => below K (W b)) (hU : IsOpenIn U D) :
    (cusps U D fun b => (stabilizer D (W b).1).map D.subtype).ncard =
      (below K ⁻¹' Set.range fun b => below K (W b) :
        Set (HPlace κ (level K F (U.subgroupOf D)))).ncard := by
  have := isScalarTower_level κ K F (U.subgroupOf D)
  have := compactSpace_of_isOpen hU.isOpen
  have same (b : B) (d : D) : below K (W b) = below K (translate K d (W b)) :=
    h.below_eq_below.2 ⟨d, rfl⟩
  convert CurveGroupOperations.ncard_range_congr
    (f := fun c : B × D => (c.1, doubleCoset c.2.1 U ((stabilizer D (W c.1).1).map D.subtype)))
    (g := fun c => below (level K F (U.subgroupOf D)) (translate K c.2 (W c.1))) ?_ using 2
  · exact Set.Subset.antisymm (fun c ⟨d, hd, e⟩ => ⟨(c.1, ⟨d, hd⟩), Prod.ext rfl e.symm⟩)
      (Set.range_subset_iff.2 fun c => ⟨_, c.2.2, rfl⟩)
  · refine Set.Subset.antisymm (fun V ⟨b, e⟩ => ?_) (Set.range_subset_iff.2 fun c => ⟨_, same c.1 c.2⟩)
    obtain ⟨V, rfl⟩ := exists_above F V
    obtain ⟨d, hd⟩ := (h.below_eq_below (W' := V)).1 e
    exact ⟨(b, d), congrArg (below _) (Subtype.ext hd)⟩
  · rintro ⟨b', d'⟩ ⟨b, d⟩
    refine (CurveGroupOperations.cusp_eq_iff (I := fun b => (stabilizer D (W b).1).map D.subtype)).trans ?_
    rw [mem_doubleCoset_stabilizer hU.le]
    constructor
    · rintro ⟨rfl : b' = b, e⟩
      symm
      exact (h.subgroup hU.isOpen).below_eq_below.2 e
    · intro e
      obtain rfl := distinct ((same b' d').trans ((congrArg (below K) e).trans (same b d).symm))
      exact ⟨rfl, (h.subgroup hU.isOpen).below_eq_below.1 e.symm⟩

variable [Finite B] (hq : q.Prime) (unramified : ∀ V : HPlace κ F,
  below K V ∉ Set.range (fun b => below K (W b)) → ∀ d : D, d • V.1 = V.1 → d = 1)
include hq unramified

theorem isCurveGroup [T2Space G] [TotallyDisconnectedSpace G] (hκ : ∀ c : κ, IsIntegral ℤ c)
    (distinct : Function.Injective fun b => below K (W b)) {γ : ℕ} (hγ : IsGenus κ K γ) :
    IsCurveGroup D (fun b => (stabilizer D (W b).1).map D.subtype) (2 * γ - 2 + Nat.card B) := by
  have inertia (V : HPlace κ F) (y : D) (hy : y • V.1 = V.1) : y = 1 ∨ ∃ (b : B) (d : D),
      d • (W b).1 = V.1 ∧ y.1 ∈ conjugate d.1 ((stabilizer D (W b).1).map D.subtype) :=
    or_iff_not_imp_right.2 fun H => unramified V (fun ⟨b, e⟩ => H ⟨b, (h.below_eq_below.1 e).imp
      fun d hd => ⟨hd, by rwa [mem_conjugate_stabilizer, hd]⟩⟩) y hy
  refine ⟨fun b => Subgroup.map_subtype_le _, fun b => ?_, fun U hU => ?_,
    fun U hU n _ f hf b d hd H y hy => ?_⟩
  · obtain ⟨y, hy⟩ := h.procyclicClosure (W b)
    have hc : Continuous D.subtype := continuous_subtype_val
    refine ⟨D.subtype y, ?_⟩
    rw [hy, ← D.subtype.map_zpowers]
    exact SetLike.coe_injective (hc.isClosedMap.closure_image_eq_of_continuous hc _).symm
  all_goals
    have := isScalarTower_level κ K F (U.subgroupOf D)
    have := compactSpace_of_isOpen hU.isOpen
    have h' := h.subgroup hU.isOpen
  · obtain ⟨γ', hγ'⟩ := exists_isGenus h'.isFunField
    refine ⟨γ', ?_, fun ℓ hℓ => ?_⟩
    · have := h.hurwitz hq (Set.finite_range _) unramified hU.isOpen hγ hγ'
      rw [← h.ncard_cusps distinct hU, Set.ncard_range_of_injective distinct] at this
      rw [Subgroup.relIndex]
      linear_combination this
    set M := homs (ZMod ℓ) U (conjugates D fun b => (stabilizer D (W b).1).map D.subtype)
    obtain ⟨_, card⟩ := h'.card_unramified_le hq hκ hγ' (f := fun (f : M) u => f.1 u.1.1)
      (fun f f' e => Subtype.ext <| funext fun y => by
        by_cases hy : y ∈ U
        exacts [congrFun e ⟨⟨y, hU.le hy⟩, hy⟩, (f.2.2.2.1 y hy).trans (f'.2.2.2.1 y hy).symm])
      (fun f => isHom_of_mem_homs D f.2) fun f V u hu => by
        obtain e | ⟨b, d, -, hd⟩ := inertia V u.1 hu
        exacts [e ▸ CurveGroupOperations.apply_one_of_mem_homs f.2, f.2.2.2.2 _ ⟨b, d, d.2, hd⟩]
    rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod,
      Nat.pow_le_pow_iff_right hℓ.1.one_lt] at card
    rwa [← Module.finrank_eq_rank, Nat.cast_le]
  · by_cases hyU : y ∈ U
    swap
    · exact hf.2.2.1 y hyU
    lift d to D using hd
    lift y to D using hU.le hyU
    refine h'.residue hq (isHom_of_mem_homs D hf) (translate K d (W b)) (fun V ne u hu => ?_)
      (g := ⟨y, hyU⟩) (mem_conjugate_stabilizer.1 hy)
    obtain e | ⟨b', d', e, hd'⟩ := inertia V u.1 hu
    · exact e ▸ CurveGroupOperations.apply_one_of_mem_homs hf
    refine H b' d' d'.2 ?_ _ hd'
    rintro ⟨rfl, mem⟩
    obtain ⟨v, hv⟩ := (mem_doubleCoset_stabilizer hU.le).1 mem
    exact ne v (hv.trans e)

theorem frobenius {e : G} {φ : RingAut F} {Q : ℕ} (hφ : IsFrobenius κ Q φ)
    (conj : ∀ d : D, ∃ d' : D, (d' : G) = e * d * e⁻¹ ∧ ∀ z, φ (d • z) = d' • φ z) (hU : IsOpenIn U D)
    {ℓ : ℕ} [Fact ℓ.Prime] {f : G → ℚ_[ℓ]} (hf : f ∈ homs ℚ_[ℓ] U ∅)
    (fixed : ∀ y, f (e * y * e⁻¹) = f y) (z : G) : f z = 0 := by
  by_contra hz
  have := isScalarTower_level κ K F (U.subgroupOf D)
  have := compactSpace_of_isOpen hU.isOpen
  have := finiteDimensional_level (K := K) h.smooth hU.isOpen
  have hzU : z ∈ U := not_imp_comm.1 (hf.2.2.1 z) hz
  have normal (y : G) : e * y * e⁻¹ ∈ U ↔ y ∈ U := by
    rw [mem_iff_of_mem_homs hf hz y, mem_iff_of_mem_homs hf ((fixed z).trans_ne hz), conj_mul, fixed, fixed]
  let θ (u : U.subgroupOf D) : U.subgroupOf D :=
    ⟨⟨e * u.1.1 * e⁻¹, hU.le ((normal _).2 u.2)⟩, (normal _).2 u.2⟩
  refine hz <| (h.subgroup hU.isOpen).eq_zero_of_frobenius (θ := θ) hq
    (finite_preimage_below _ h.isFunField (Set.finite_range fun b => below K (W b)))
    (fun V hV u hu => Subtype.ext (unramified V hV u.1 hu)) hφ (fun u => ?_) (fun u => ?_)
    (isHom_of_mem_homs D hf) (fun u => fixed _) ⟨⟨z, hU.le hzU⟩, hzU⟩
  · have eq : e * (e⁻¹ * u.1.1 * e) * e⁻¹ = u.1.1 := by group
    have mem := (normal _).1 (by rw [eq]; exact u.2)
    exact ⟨⟨⟨_, hU.le mem⟩, mem⟩, Subtype.ext (Subtype.ext eq)⟩
  · obtain ⟨d, hd, H⟩ := conj u.1
    obtain rfl : d = (θ u).1 := Subtype.ext hd
    exact H

end IsCover
end Residue

open Residue Polynomial in
theorem residueCovers : ResidueCovers := by
  intro q hq G κ F B _ _ _ _ _ _ _ _ _ _ _ _ D _ x W finite closed primeTo smooth faithful hx fixed place
    distinct ramified
  obtain ⟨K, _, _, _, _, hK, genus, line⟩ := exists_line hx
  have hκ (c : κ) : IsIntegral ℤ c := by
    obtain ⟨n, hn, e⟩ := finite c
    refine ⟨X ^ q ^ n - X, monic_X_pow_sub ?_, by simp [e]⟩
    rw [degree_X]
    exact_mod_cast Nat.one_lt_pow hn.ne' hq.1.one_lt
  have : CompactSpace D := isCompact_iff_compactSpace.1 closed.isCompact
  have : IsGaloisGroup D K F := ⟨faithfulSMul_iff.2 faithful,
    ⟨fun d a z => by simp only [Algebra.smul_def, smul_mul', (fixed _).2 ((line _).2 ⟨a, rfl⟩) d]⟩,
    ⟨fun z hz => (line z).1 ((fixed z).1 hz)⟩⟩
  have := isGalois_of_smooth K smooth
  have h : IsCover κ K F D := ⟨hK, smooth, fun U hU => by
    have e : (U.map D.subtype).subgroupOf D = U := U.comap_map_eq_self_of_injective D.subtype_injective
    rw [Ne, CharP.cast_eq_zero_iff κ q, ← e]
    exact primeTo _ ⟨Subgroup.map_subtype_le U, by rwa [e]⟩⟩
  let P (b : B) : HPlace κ F := ⟨W b, (place b).symm⟩
  have unramified (V : HPlace κ F) (hV : below K V ∉ Set.range fun b => below K (P b)) :=
    (ramified V.1 V.2.symm).resolve_left fun ⟨b, e⟩ => hV ⟨b, h.below_eq_below.2 e⟩
  refine ⟨?_, fun e φ Q hQ constants φx conj U hU ℓ _ f hf inv =>
    funext (h.frobenius hq.1 unramified ⟨hQ, constants, fun z => ?_⟩ conj hU hf inv)⟩
  · rw [show (Nat.card B - 2 : ℤ) = 2 * (0 : ℕ) - 2 + Nat.card B by omega]
    exact h.isCurveGroup hq.1 unramified hκ (fun b b' e => (h.below_eq_below.1 e).elim (distinct b b')) genus
  · refine periodic_of_isIntegral (R := K) (fun a => ?_) (Algebra.IsIntegral.isIntegral z)
    refine IntermediateField.adjoin_le_subfield κ {x} (K := periodicSubfield φ)
      (Set.range_subset_iff.2 fun c => ?_) (Set.singleton_subset_iff.2 ⟨1, one_pos, φx⟩)
      ((line _).2 ⟨a, rfl⟩)
    exact periodic_of_isIntegral (R := ℤ) (by simp) (hκ c).algebraMap

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
