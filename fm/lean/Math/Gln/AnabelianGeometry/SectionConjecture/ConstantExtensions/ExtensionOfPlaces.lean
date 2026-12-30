import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.RegularDifferentials
import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.LocalRing

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
open scoped IntermediateField Polynomial TensorProduct
open Module

theorem exists_valuationSubring {R T K : Type} [CommRing R] [Field T] [Field K] (ν : R →+* T) (hν : Function.Injective ν)
    (ψ : R →+* K) : ∃ w : ValuationSubring T, ∀ r, ν r ∈ w ∧ (ψ r = 0 → ν r ∈ w.nonunits) := by
  let e : R ≃+* ν.range := RingEquiv.ofBijective ν.rangeRestrict ⟨fun a b h => hν (congrArg Subtype.val h), ν.rangeRestrict_surjective⟩
  obtain ⟨w, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker (ψ.comp e.symm.toRingHom)) (RingHom.ker_ne_top _)
  exact ⟨w, fun r => ⟨h1 ⟨r, rfl⟩, fun h => h2 ⟨e r, by simpa using h, rfl⟩⟩⟩

theorem valuation_eq_one {K T : Type} [Field K] [Field T] [Algebra K T] {w : ValuationSubring T} (hw : IsPlace K w) {u : T} {e : K}
    (he : e ≠ 0) (h : w.valuation (u - algebraMap K T e) < 1) : w.valuation u = 1 := by
  have h1 : w.valuation (algebraMap K T e) = 1 := by
    refine le_antisymm ((w.valuation_le_one_iff _).2 (hw.mem e)) ?_
    have := (w.valuation_le_one_iff _).2 (hw.mem e⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using he))] at this
  rw [← h1] at h ⊢
  exact w.valuation.map_eq_of_sub_lt h

theorem valuation_mul_lt {K T : Type} [Field K] [Field T] [Algebra K T] {w : ValuationSubring T} (hw : IsPlace K w) {u : T} (e : K)
    (h : w.valuation u < 1) : w.valuation (algebraMap K T e * u) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (hw.mem e))).trans_lt h

section
variable {k L k' T : Type} [Field k] [Field L] [Field k'] [Field T] [Algebra k L] [Algebra k k']
    [Algebra k T] [Algebra k' T] [IsScalarTower k k' T] [Algebra L T] [IsScalarTower k L T]
    (z : Red L k') (hz : ∀ a : k, z.Sends (algebraMap k L a) (algebraMap k k' a))

def sub : Subalgebra k L := { z.W.toSubring.toSubsemiring with algebraMap_mem' := fun a => (hz a).1 }

def res : sub z hz →ₐ[k] k' := { z.r with commutes' := fun a => (hz a).2 }

def Above (w : Place k' T) : Prop :=
  w.1.comap (algebraMap L T) = z.W ∧ ∀ a b, z.Sends a b → algebraMap L T a - algebraMap k' T b ∈ w.1.nonunits

include hz

theorem IsLinearlyDisjointIn.exists_above (H : IsLinearlyDisjointIn k L k' T) {t : L} (ht : Transcendental k' (algebraMap L T t)) : ∃ w : Place k' T, Above z w := by
  let ν := (mu k L k' T).comp (Algebra.TensorProduct.map (AlgHom.id k' k') (sub z hz).val)
  have hν : Function.Injective ν :=
    H.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := k') (sub z hz).val.toLinearMap Subtype.val_injective)
  let ψ : k' ⊗[k] sub z hz →ₐ[k'] k' := Algebra.TensorProduct.lift (AlgHom.id k' k') (res z hz) fun _ _ => .all _ _
  obtain ⟨w, hw⟩ := exists_valuationSubring ν.toRingHom hν ψ.toRingHom
  have h1 (a b) (h : z.Sends a b) : algebraMap L T a - algebraMap k' T b ∈ w.nonunits := by
    obtain ⟨ha, rfl⟩ := h
    have := (hw (1 ⊗ₜ ⟨a, ha⟩ - res z hz ⟨a, ha⟩ ⊗ₜ 1)).2 (by simp [ψ])
    simp only [ν, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      mu_tmul, map_one, one_mul, mul_one] at this
    exact this
  have h2 (t : L) (ht : Transcendental k' (algebraMap L T t)) (hW : t ∈ z.W) : w ≠ ⊤ := by
    rintro rfl
    have := ((ValuationSubring.mem_nonunits_iff_or _).1 (h1 t _ ⟨hW, rfl⟩)).resolve_right fun h => h trivial
    exact ht (sub_eq_zero.1 this ▸ isAlgebraic_algebraMap _)
  refine ⟨⟨w, ?_, fun c => by simpa [ν] using (hw (c ⊗ₜ 1)).1⟩, ?_, h1⟩
  · refine (z.W.mem_or_inv_mem t).elim (h2 t ht) (h2 _ fun h => ht ?_)
    rwa [map_inv₀, IsAlgebraic.inv_iff] at h
  · ext a
    refine ⟨fun ha => by_contra fun hW => ?_, fun ha => by simpa [ν] using (hw (1 ⊗ₜ ⟨a, ha⟩)).1⟩
    have hi := (z.W.mem_or_inv_mem a).resolve_left hW
    have := h1 _ 0 ⟨hi, (z.ker _).2 (z.W.inv_mem_nonunits_iff.2 (.inr hW))⟩
    rw [map_zero, sub_zero, map_inv₀, ValuationSubring.inv_mem_nonunits_iff] at this
    refine this.elim (fun h => hW ?_) fun h => h ha
    rw [(map_eq_zero _).1 h]
    exact zero_mem _

theorem res_algebraic (h : Algebra.trdeg k L = 1) (hW : z.W ≠ ⊤) (a : sub z hz) : IsAlgebraic k (res z hz a) := by
  by_contra ha
  have ha' : Transcendental k (a : L) := fun h =>
    ha (((isAlgebraic_algHom_iff (sub z hz).val Subtype.val_injective).1 h).algHom _)
  letI := (Polynomial.aeval (R := k) (a : L)).toAlgebra
  refine hW (eq_top_iff.2 fun y _ => ?_)
  obtain ⟨d, hd, hi⟩ := ((alg_of_trdeg h ha').isAlgebraic y).exists_integral_multiple
  have e (p : k[X]) : ((Polynomial.aeval a p : sub z hz) : L) = Polynomial.aeval (a : L) p :=
    (Polynomial.aeval_algHom_apply (sub z hz).val a p).symm
  have hi' : IsIntegral z.W (d • y) := hi.map_of_comp_eq (T := z.W) (Polynomial.aeval a).toRingHom (RingHom.id L) (RingHom.ext e)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi'
  have h1 : Polynomial.aeval (a : L) d ∉ z.W.nonunits := by
    rw [← e]
    refine fun h => ha ⟨d, hd, ?_⟩
    rw [Polynomial.aeval_algHom_apply]
    exact (z.ker _).2 h
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at h1
  have hu' : (u : L) = Polynomial.aeval (a : L) d * y := hu
  have := mul_mem h1.2 u.2
  rwa [hu', inv_mul_cancel_left₀ h1.1] at this

theorem unique_closed [IsAlgClosed k] (h : Algebra.trdeg k L = 1) (hW : z.W ≠ ⊤)
    (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤) {w w' : Place k' T} (hw : Above z w) (hw' : Above z w') :
    w = w' := by
  have key (x : k' ⊗[k] L) : ∃ a : L, ∀ w : Place k' T, Above z w →
      w.1.valuation (mu k L k' T x) = w.1.valuation (algebraMap L T a) := by
    let b := Basis.ofVectorSpace k k'
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by simp⟩
    obtain ⟨m, hm, hmax⟩ := c.support.exists_max_image (fun j => z.W.valuation (c j)) (Finsupp.support_nonempty_iff.2 hc)
    have hm0 : c m ≠ 0 := Finsupp.mem_support_iff.1 hm
    have hd (j) : ∃ d : k, j ∈ c.support → z.Sends (c j / c m) (algebraMap k k' d) := by
      by_cases hj : j ∈ c.support
      · have : c j / c m ∈ z.W := by
          rw [← z.W.valuation_le_one_iff, map_div₀]
          exact div_le_one_of_le₀ (hmax j hj) zero_le
        have h2 := (res_algebraic z hz h hW ⟨_, this⟩).isIntegral
        obtain ⟨d, hd⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h2))
        exact ⟨d, fun _ => ⟨this, hd.symm⟩⟩
      · exact ⟨0, fun h => (hj h).elim⟩
    choose d hd using hd
    have he : ∑ j ∈ c.support, d j • b j ≠ 0 := by
      intro h0
      obtain ⟨h1, h2⟩ := hd m hm
      rw [linearIndependent_iff'.1 b.linearIndependent _ _ h0 m hm, map_zero, z.ker] at h2
      simp [hm0, ValuationSubring.mem_nonunits_iff] at h2
    refine ⟨c m, fun w hw => ?_⟩
    have h1 : w.1.valuation (∑ j ∈ c.support, algebraMap k' T (b j) * algebraMap L T (c j / c m)) = 1 := by
      refine valuation_eq_one w.2 he ?_
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine w.1.valuation.map_sum_lt one_ne_zero fun j hj => ?_
      convert valuation_mul_lt w.2 (b j) ((w.1.mem_nonunits_iff).1 (hw.2 _ _ (hd j hj))) using 2
      rw [Algebra.smul_def, map_mul]
      ring
    rw [← one_mul (w.1.valuation (algebraMap L T _)), ← h1, ← map_mul, Finset.sum_mul, Finsupp.sum, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [mu_tmul, mul_assoc, ← map_mul, div_mul_cancel₀ _ hm0]
  refine Subtype.ext (SetLike.ext fun x => ?_)
  obtain ⟨x, y, -, rfl⟩ := exists_div (k := k) top x
  obtain ⟨a, ha⟩ := key x
  obtain ⟨b, hb⟩ := key y
  have (w : Place k' T) (hw : Above z w) : mu k L k' T x / mu k L k' T y ∈ w.1 ↔ a / b ∈ z.W := by
    rw [← hw.1, ValuationSubring.mem_comap, ← w.1.valuation_le_one_iff, ← w.1.valuation_le_one_iff, map_div₀, map_div₀, map_div₀,
      ha w hw, hb w hw]
  rw [this w hw, this w' hw']

theorem IsLinearlyDisjointIn.unique_top [CharZero k] (H : IsLinearlyDisjointIn k L k' T) (h : Algebra.trdeg k L = 1) (hW : z.W = ⊤) {t : L} (ht : Transcendental k t)
    (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤) {w w' : Place k' T} (hw : Above z w) (hw' : Above z w') :
    w = w' := by
  haveI : IsDomain (k' ⊗[k] L) := H.injective.isDomain _
  have hm (a : L) : a ∈ z.W := hW ▸ ValuationSubring.mem_top a
  let φ : L →ₐ[k] k' := (res z hz).comp ((AlgHom.id k L).codRestrict (sub z hz) hm)
  have h1 (w : Place k' T) (hw : Above z w) (x : k' ⊗[k] L) : w.1.valuation (mu k L k' T x - algebraMap k' T (ev φ x)) < 1 := by
    induction x with
    | tmul c a =>
      rw [mu_tmul, ev_tmul, map_mul, ← mul_sub]
      exact valuation_mul_lt w.2 c ((w.1.mem_nonunits_iff).1 (hw.2 _ _ ⟨hm a, rfl⟩))
    | add x y hx hy =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact w.1.valuation.map_add_lt hx hy
  set π : k' ⊗[k] L := 1 ⊗ₜ t - φ t ⊗ₜ 1 with hπd
  have hπ : mu k L k' T π ≠ 0 := by
    intro h0
    have : algebraMap L T t = algebraMap k' T (φ t) := by simpa [hπd, sub_eq_zero] using h0
    exact H.transcendental ht (this ▸ isAlgebraic_algebraMap _)
  have key (x : k' ⊗[k] L) (hx : x ≠ 0) : ∃ n : ℕ, ∀ w : Place k' T, Above z w →
      w.1.valuation (mu k L k' T x) = w.1.valuation (mu k L k' T π) ^ n := by
    obtain ⟨n, s, y, hs, hy, e⟩ := exists_pow h ht φ (fun h0 => hπ (by rw [hπd, h0, map_zero])) hx
    refine ⟨n, fun w hw => ?_⟩
    have := congrArg (fun x => w.1.valuation (mu k L k' T x)) e
    simpa only [map_mul, map_pow, valuation_eq_one w.2 hs (h1 w hw s), valuation_eq_one w.2 hy (h1 w hw y), one_mul, mul_one]
      using this
  refine Subtype.ext (SetLike.ext fun x => ?_)
  obtain ⟨x, y, hy, rfl⟩ := exists_div (k := k) top x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, ha⟩ := key x hx
  obtain ⟨b, hb⟩ := key y fun h0 => hy (by rw [h0, map_zero])
  have (w : Place k' T) (hw : Above z w) : mu k L k' T x / mu k L k' T y ∈ w.1 ↔ b ≤ a := by
    have h0 : 0 < w.1.valuation (mu k L k' T π) := zero_lt_iff.2 (by simpa using hπ)
    have h2 : w.1.valuation (mu k L k' T π) < 1 := by
      have := h1 w hw π
      rwa [show ev φ π = 0 by simp [hπd], map_zero, sub_zero] at this
    rw [← w.1.valuation_le_one_iff, map_div₀, ha w hw, hb w hw, div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 h2]
  rw [this w hw, this w' hw']
end

end ConstantExtensionPlaces

open ConstantExtensionPlaces in
theorem constExt : ConstExt where
  ex k F k' _ _ _ _ _ _ := ConstantExtensionPlaces.ex k F k'
  curve k F k' F' _ _ _ _ _ _ _ _ i hF hi := by
    letI := i.toAlgebra
    letI := ((algebraMap k' F').comp (algebraMap k k')).toAlgebra
    haveI : IsScalarTower k k' F' := .of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower k F F' := .of_algebraMap_eq fun a => (hi.comm a).symm
    obtain ⟨t₀, ht₀⟩ := hi.free
    have h := trdeg_of_isCurve hF
    have H : IsLinearlyDisjointIn k F k' F' := fun _ _ hb => li h hF.const ht₀ hb
    refine ⟨⟨?_, const_ext h hF.const ht₀ hi.top⟩, H.genus_le hi.top, fun t ht => ⟨H.transcendental ht, ?_⟩⟩
    · obtain ⟨t, ht, _⟩ := hF.finite
      obtain ⟨b⟩ := H.basis h hi.top ht (Module.finBasis _ _)
      exact ⟨_, H.transcendental ht, .of_basis b⟩
    · obtain ⟨b⟩ := H.basis h hi.top ht (Module.Basis.ofVectorSpace _ _)
      exact (Module.finrank_eq_nat_card_basis b).trans (Module.finrank_eq_nat_card_basis (Module.Basis.ofVectorSpace _ _)).symm
  disjoint k L k' L' _ _ _ _ _ _ _ _ i h hc hi := by
    letI := i.toAlgebra
    letI := ((algebraMap k' L').comp (algebraMap k k')).toAlgebra
    haveI : IsScalarTower k k' L' := .of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower k L L' := .of_algebraMap_eq fun a => (hi.comm a).symm
    obtain ⟨t₀, ht₀⟩ := hi.free
    have H : IsLinearlyDisjointIn k L k' L' := fun _ _ hb => li h hc ht₀ hb
    refine ⟨fun _ _ => H _ _, fun T _ f g hfg ⟨t, ht⟩ => ?_, fun z hz hs => ?_⟩
    · letI := f.toAlgebra
      letI := g.toAlgebra
      letI := (g.comp (algebraMap k k')).toAlgebra
      haveI : IsScalarTower k k' T := .of_algebraMap_eq fun _ => rfl
      haveI : IsScalarTower k L T := .of_algebraMap_eq fun a => (hfg a).symm
      have ht' : Transcendental k' (algebraMap L T t) := fun ha =>
        ht (ha.ringHom_of_comp_eq g.rangeRestrictField (RingHom.id T) (RingHom.injective _) rfl)
      exact H.univ hi.top fun _ _ hb => li h hc ht' hb
    · obtain ⟨w, hw⟩ := H.exists_above z hs ht₀
      refine ⟨w, hw, fun w' hw' => ?_⟩
      by_cases hW : z.W = ⊤
      · exact H.unique_top z hs h hW (t := t₀) (fun ha => ht₀ ((ha.algebraMap (A := L')).tower_top k')) hi.top hw' hw
      · haveI := hz.resolve_right hW
        exact unique_closed z hs h hW hi.top hw' hw

end SectionsAndComplements.FunctionField₂
