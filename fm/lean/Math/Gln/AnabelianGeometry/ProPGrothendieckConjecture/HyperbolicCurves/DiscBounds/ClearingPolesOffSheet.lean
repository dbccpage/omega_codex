import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.TwistedTransfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J J' : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p} {b : X.Ω}
theorem valuation_smul_eq_one_iff {s : X.Au} {f : X.Ω} : (s • W).valuation (s f) = 1 ↔ W.valuation f = 1 := by
  simp only [le_antisymm_iff, ← not_lt (a := ValuationSubring.valuation _ _), valuation_smul_apply_lt_one_iff, ValuationSubring.valuation_le_one_iff, apply_mem_smul_valuationSubring_iff]
theorem norm_sub_eq_one_of_norm_lt_one {a y : Qb p} (k : ‖a‖ = 1) (l : ‖y‖ < 1) : ‖a - y‖ = 1 := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, k]; exact l.ne'), norm_neg, k, max_eq_left l.le]
theorem norm_eval_eq_one_of_mem_sheet (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ‖X.ev W b‖ = 1 := by
  simpa using norm_sub_eq_one_of_norm_lt_one norm_one ((norm_sub_rev _ _).trans_lt m.2)
variable (hp : p ≠ 2)
include hp
theorem s1p_fld (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) : J.relIndex (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) ≠ 0 ∧
    ∃ L : IntermediateField (Qb p) X.Ω, AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup L) ∧ X.PointwiseFixingSubgroup L = J ∧ ∀ x, x ∈ L ↔ ∀ s ∈ J, s x = x := by
  have g : AutomorphismCondition X (· ∈ J) := (h.2.2.2.2.2.1 1 one_pos).imp fun S a => ⟨a.1, fun s b => (a.2 s b).1⟩
  obtain ⟨i, L, -, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t J h.1 (re_le h hJ) g
  exact ⟨i, L, e1 ▸ g, e1, Set.ext_iff.1 e2⟩
theorem order_at_unramified_place (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (m : W ∈ X.PP t Bᶜ) {y : X.Ω} (f : ∀ s ∈ J, s y = y) (y0 : y ≠ 0) :
    ∃ k : ℤ, W.valuation (y / (t - X.c (X.ev W t)) ^ k) = 1 := by
  obtain ⟨-, L, g, -, e⟩ := s1p_fld hp h hJ
  have tL : t ∈ L := (e t).2 fun s a => mem_Fx_singleton_iff.1 (hJ a)
  obtain ⟨u0, q, -⟩ := (lp_cg padicSimpson_w0 p X hp L t tL h.1 g W m.1).2.2 (t - X.c (X.ev W t)) ⟨sub_mem tL (L.algebraMap_mem _), valuation_sub_placeValue_lt_one m.1 m.2.1,
    fun w a => valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp h hJ m ((e w).1 a)⟩
  obtain ⟨k, hk⟩ := q y ((e y).2 f) y0
  exact ⟨k, by rw [map_div₀, map_zpow₀, ← hk, div_self (by simpa)]⟩
theorem exists_resolvent_on_sheet (h : IsUnramifiedContinuousRep X t B J' (n := 0) 1) (hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {φ : X.Au → Qb p} (e : ∀ s, s ∈ J' ↔ s ∈ J ∧ φ s = 1) (n : ∀ s ∈ J, φ s ≠ 0)
    (mu : ∀ s ∈ J, ∀ g ∈ J, φ (s * g) = φ s * φ g) : ∃ y ≠ 0, ∀ g ∈ J, g y = X.c (φ g) * y := by
  obtain ⟨i, L, -, e1, e2⟩ := s1p_fld hp h fun s m => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (hJ ((e s).1 m).1)).1
  obtain ⟨ι, _, ⟨i0⟩, q, σ, hq, σ1, hσ⟩ := exists_transversal_perm_action J J' ⟨mt (Subgroup.relIndex_eq_zero_of_le_right hJ) i⟩
  have li := (linearIndependent_monoidHom L X.Ω).comp (fun i => (q i : X.Ω →* X.Ω).comp (L.val : L →* X.Ω)) fun i j a => by
    have := (hσ 1 (one_mem _) i j).2 (e1 ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => by
      rw [mul_one, AlgEquiv.mul_apply, show q i x = q j x from DFunLike.congr_fun a ⟨x, m⟩, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    rwa [σ1] at this
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun a => n _ (hq i0) (by simpa using Fintype.linearIndependent_iff.1 li (fun i => X.c (φ (q i))⁻¹) a i0)
  refine ⟨∑ i, X.c (φ (q i))⁻¹ * q i x, by simpa using hx, fun g m => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (σ g) fun i => X.c (φ (q i))⁻¹ * q i x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := (hσ g m i _).1 rfl
  have a1 := congrArg (q (σ g i)) ((e2 x).1 x.2 _ a)
  have a2 := mu _ (hq (σ g i)) _ ((e _).1 a).1
  rw [← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply] at a1
  rw [← mul_assoc, mul_inv_cancel_left, ((e _).1 a).2, mul_one, mu _ m _ (hq i)] at a2
  rw [map_mul, (mem_Fx_insert_Cs_iff.1 (hJ m)).2, a1, ← a2, ← mul_assoc, ← map_mul, mul_inv, mul_inv_cancel_left₀ (n g m)]
theorem exists_finite_orbit_representatives_places (ht : Transcendental (Qb p) t) {Z : Set (Qb p)} (f : Z.Finite) {A : Set X.ValuationRings} (l : A ⊆ X.PP t Z) (x b : X.Ω) :
    ∃ F ⊆ A, F.Finite ∧ ∀ W ∈ A, ∃ U ∈ F, ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • U = W ∧ s x = x ∧ s b = b := by
  have ev := ((ev_holds₂ p X hp).2 t ht).2.1
  choose U hU using fun z => (ev z).1
  choose! g m e using fun W (a : W ∈ A) => (ev _).2 W ⟨(l a).1, (l a).2.1, rfl⟩ _ (hU _)
  have fi : ((fun W => (X.ev W t, g W x, g W b)) '' A).Finite := (f.prod ((finite_orbit_Fx_singleton ev_holds₂ hp ht x).prod (finite_orbit_Fx_singleton ev_holds₂ hp ht b))).subset (by
    rintro _ ⟨W, a, rfl⟩
    have := mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (m W a)).1
    exact ⟨(l a).2.2, ⟨_, this, rfl⟩, _, this, rfl⟩)
  obtain ⟨F, a, c, d⟩ := Set.exists_subset_image_finite_and.1 ⟨_, subset_rfl, fi, (rfl : (fun W => (X.ev W t, g W x, g W b)) '' A = _)⟩
  refine ⟨F, a, c, fun W w => ?_⟩
  obtain ⟨W', w', k⟩ := d.le ⟨W, w, rfl⟩
  simp only [Prod.mk.injEq] at k
  refine ⟨W', w', (g W)⁻¹ * g W', mul_mem (inv_mem (m W w)) (m _ (a w')), by rw [mul_smul, e _ (a w'), k.1, ← e W w, inv_smul_smul], ?_, ?_⟩ <;>
    simp [k.2]
omit hp
theorem eval_smul_and_smul_mem_sheet {s : X.Au} (st : s t = t) (sV : s • V = V) (sh : IsSheetOverDisc X t B J V ρ b) (sb : s b = b) (m : W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖)) :
    s • W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖) ∧ X.ev (s • W) t = X.res s (X.ev W t) ∧ X.ev (s • W) b = X.res s (X.ev W b) ∧ (W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := by
  have a := ev_smul_apply_eq_res_ev m.1 s m.2.1
  have a' := ev_smul_apply_eq_res_ev sh.2.1.1.1 s sh.2.1.1.2.1
  have c := ev_smul_apply_eq_res_ev m.1 s ((sh.2.2.2.1 _ m.2.2).2.2 W ⟨m.1, m.2.1, rfl⟩).1
  rw [st] at a a'
  rw [sV] at a'
  rw [sb] at c
  have d : s • W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖) := ⟨Pl_smul_valuationSubring m.1 s, st ▸ apply_mem_smul_valuationSubring_iff.2 m.2.1, by
    rw [mem_closedBall_iff_norm, a, a', ← map_sub, norm_padicAbsGaloisGroup_apply]
    exact mem_closedBall_iff_norm.1 m.2.2⟩
  exact ⟨d, a, c, fun k => ⟨d, by rw [c, ← map_one (X.res s), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact k.2⟩⟩
theorem map_prod_eq_of_equivariant {Δ : Subgroup X.Au} {T : Finset (Qb p)} (h : ∀ s ∈ Δ, ∀ z ∈ T, X.res s z ∈ T) {F : Qb p → X.Ω} {s : X.Au} (m : s ∈ Δ) (e : ∀ z, s (F z) = F (X.res s z)) :
    s (∏ z ∈ T, F z) = ∏ z ∈ T, F z := by
  rw [map_prod]
  exact Finset.prod_equiv (X.res s).toEquiv (fun z => ⟨h s m z, fun a => by simpa using h _ (inv_mem m) _ a⟩) fun z _ => e z
include hp
theorem exists_clearing_poles_off_sheet (ht : Transcendental (Qb p) t) (hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (sh : IsSheetOverDisc X t B J V ρ b) {Δ : Subgroup X.Au} {x : X.Ω} (x0 : x ≠ 0)
    (hΔ : ∀ s ∈ Δ, s t = t ∧ s • V = V ∧ s b = b ∧ s x = x) (hx : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, x ∈ W) : ∃ q, (∀ g ∈ J, g q = q) ∧ (∀ s ∈ Δ, s q = q) ∧
    (∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), q ∈ W ∧ q * x ∈ W) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W q‖ = 1 := by
  classical
  have hb := fun W (m : W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖)) => (sh.2.2.2.1 _ m.2.2).2.2 W ⟨m.1, m.2.1, rfl⟩
  let A := {W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖) | x ∉ W}
  obtain ⟨F, l, f, r⟩ := exists_finite_orbit_representatives_places hp ht (((ev_holds₂ p X hp).2 t ht).2.2 x x0) (A := A) (fun W m => ⟨m.1.1, m.1.2.1, fun a =>
    m.2 ((W.valuation_le_one_iff _).1 (a W ⟨m.1.1, m.1.2.1, rfl⟩).le)⟩) x b
  have fT : ((X.ev · b) '' A).Finite := (f.image (X.ev · b)).subset (by
    rintro _ ⟨W, m, rfl⟩
    obtain ⟨U, u, s, a, rfl, -, e⟩ := r W m
    exact ⟨U, u, (mem_smul_and_ev_smul_eq_of_fixed a (l u).1.1 e (hb U (l u).1).1).2.symm⟩)
  let q := ∏ z ∈ fT.toFinset, (b - X.c z)
  have m1 := fun W m z => sub_mem (hb W m).1 (c_mem_valuationSubring m.1 z)
  have mq := fun W m => (prod_mem fun z _ => m1 W m z : q ∈ W)
  have eq := fun W m => (place_ev_prod m.1 _ _ fun z _ => m1 W m z : X.ev W q = _).trans
    (Finset.prod_congr rfl fun z _ => (place_ev_sub m.1 (hb W m).1 (c_mem_valuationSubring m.1 z)).trans (congrArg _ (placeValue_const m.1 z)))
  have gq : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s b = b → s q = q := fun s a e => by simp only [q, map_prod, map_sub, e, (mem_Fx_insert_Cs_iff.1 a).2]
  choose! n hn using fun W (m : W ∈ A) => rankOnePlace_arch m.1.1 ((ev_eq_zero_iff_valuation_lt_one m.1.1 (mq W m.1)).1 ((eq W m.1).trans
    (Finset.prod_eq_zero (fT.mem_toFinset.2 ⟨W, m, rfl⟩) (sub_self _)))) x
  obtain ⟨N, hN⟩ := (f.image n).bddAbove
  refine ⟨q ^ N, fun g m => by rw [map_pow, gq g (hJ m) (sh.2.2.1 g m)], fun s m => ?_, fun W m => ⟨pow_mem (mq W m) _, by_contra fun o => ?_⟩, fun W m => ?_⟩
  · rw [map_pow, map_prod_eq_of_equivariant (fun s m z a => ?_) m fun z => by rw [map_sub, (hΔ s m).2.2.1, c_res_eq_apply_c]]
    obtain ⟨W, w, rfl⟩ := fT.mem_toFinset.1 a
    obtain ⟨a1, a2, a3, a4⟩ := hΔ s m
    have := eval_smul_and_smul_mem_sheet a1 a2 sh a3 w.1
    exact fT.mem_toFinset.2 ⟨_, ⟨this.1, fun k => w.2 (apply_mem_smul_valuationSubring_iff.1 (a4.symm ▸ k))⟩, this.2.2.1⟩
  · obtain ⟨U, u, s, a, rfl, e, e'⟩ := r W ⟨m, fun k => o (mul_mem (pow_mem (mq W m) _) k)⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (hN ⟨U, u, rfl⟩)
    have := (apply_mem_smul_valuationSubring_iff (s := s)).2 (mul_mem (pow_mem (mq U (l u).1) d) (hn U (l u)))
    rw [← mul_assoc, ← pow_add, map_mul, map_pow, gq s a e', e] at this
    exact o this
  · rw [place_ev_pow m.1.1 (mq W m.1), eq W m.1, norm_pow, norm_prod, Finset.prod_eq_one, one_pow]
    intro z a
    obtain ⟨U, u, rfl⟩ := fT.mem_toFinset.1 a
    exact norm_sub_eq_one_of_norm_lt_one (norm_eval_eq_one_of_mem_sheet m) ((hb U u.1).2.resolve_right fun k => u.2 (hx U ⟨u.1, k⟩))
end ProPGrothendieck.HyperbolicCurves
