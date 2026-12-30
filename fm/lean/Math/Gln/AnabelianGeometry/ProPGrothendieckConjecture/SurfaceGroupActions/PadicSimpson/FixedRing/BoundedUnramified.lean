import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Representatives
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
namespace W0
variable (w : W0)
include w
theorem ex : PadicExponential := w.1
theorem dc : SenTheoryCharts.Decompletion₂ := w.2.1
theorem cp : TateSenCompletion := w.2.2.1
theorem tx : TateSenMatrices := w.2.2.2.1
theorem uq : OperatorsCanonical := w.2.2.2.2.1
theorem m1 : SenTheoryCharts.M1 := w.2.2.2.2.2.1
theorem ev : PlaceValuesAndConjugacy := w.2.2.2.2.2.2.1
theorem ku : KummerTowerGroup := w.2.2.2.2.2.2.2.1
theorem gm : MaximumPrinciple₂ := w.2.2.2.2.2.2.2.2.1
theorem lp : SenTheoryCharts.LaurentPolynomialChartBound := w.2.2.2.2.2.2.2.2.2.1
theorem cy : CyclotomicTowerNorms := w.2.2.2.2.2.2.2.2.2.2.1
theorem ab : SenTheoryCharts.AbhyankarTameRoots := w.2.2.2.2.2.2.2.2.2.2.2.1
theorem mo : CompletedChartRingExists := w.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ti : ChartRingLevels := w.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem gl0 : ChartCoverGluing := w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem s1 : S1 := w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end W0
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} {f g : X.Ω}
theorem coe_Qb_eq_algebraMap (a : Qb p) : (a : ℂ_[p]) = algebraMap (Qb p) ℂ_[p] a := rfl
theorem coe_Qb_add (a b : Qb p) : ((a + b : Qb p) : ℂ_[p]) = a + b := map_add (algebraMap (Qb p) ℂ_[p]) a b
theorem coe_Qb_sub (a b : Qb p) : ((a - b : Qb p) : ℂ_[p]) = a - b := map_sub (algebraMap (Qb p) ℂ_[p]) a b
theorem coe_Qb_mul (a b : Qb p) : ((a * b : Qb p) : ℂ_[p]) = a * b := map_mul (algebraMap (Qb p) ℂ_[p]) a b
theorem mem_valuationSubring_of_mem_Rb (h : f ∈ c.Rb) (V : c.Y) : f ∈ V.1 := by obtain ⟨-, _, b⟩ := h; exact (b V V.2).1
def boundedUnramifiedSubring (c : AnnulusChart X) : Subring X.Ω where
  carrier := c.Rb
  mul_mem' := fun ⟨h, _, h'⟩ ⟨k, _, k'⟩ => ⟨(unramifiedSubfield c).mul_mem h k, _, chart_Bd_mul h' k'⟩
  one_mem' := ⟨(unramifiedSubfield c).one_mem, _, chart_Bd_one⟩
  add_mem' := fun ⟨h, _, h'⟩ ⟨k, _, k'⟩ => ⟨(unramifiedSubfield c).add_mem h k, _, chart_Bd_add (chart_Bd_mono h' (le_max_left _ _)) (chart_Bd_mono k' (le_max_right _ _))⟩
  zero_mem' := ⟨(unramifiedSubfield c).zero_mem, _, chart_Bd_zero le_rfl⟩
  neg_mem' := fun ⟨h, _, h'⟩ => ⟨(unramifiedSubfield c).neg_mem h, _, chart_Bd_neg h'⟩
theorem const_mem_Rb (a : Qb p) : X.c a ∈ c.Rb := ⟨const_mem_unramified c a, _, chart_Bd_c_norm a⟩
theorem tau_zero_mem_Om : c.τ 0 ∈ c.UnramifiedElements := fun _ _ _ hs _ => mem_Fx_iff_forall_apply_eq.1 hs _ (.inl rfl)
theorem tau_zero_mem_Rb : c.τ 0 ∈ c.Rb := ⟨tau_zero_mem_Om, _, chart_Bd_tau_zero_one⟩
theorem mem_Om_of_mem_adjoin_tau (h : f ∈ (Qb p)⟮c.τ 0⟯) : f ∈ c.UnramifiedElements := fun _ _ _ hs _ => apply_eq_self_of_mem_adjoin hs h
theorem mem_fx_insert_tau_iff {s : X.Au} : s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) ↔ s ∈ c.G ∧ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by rw [Fx_insert_eq_inf]; rfl
theorem apply_mem_Om_of_mem_G {s : X.Au} (hs : s ∈ c.G) (h : f ∈ c.UnramifiedElements) : s f ∈ c.UnramifiedElements := fun V hV t ht e => by
  have := h (s⁻¹ • V) (smul_mem_Y0_of_mem_G (inv_mem hs) hV) (s⁻¹ * t * s) (mem_fx_insert_tau_iff.2 ⟨mul_mem (mul_mem (inv_mem hs) (mem_fx_insert_tau_iff.1 ht).1) hs,
    by simpa using Fx_Cs_normal.conj_mem _ (mem_fx_insert_tau_iff.1 ht).2 s⁻¹⟩) (by rw [mul_smul, mul_smul, smul_inv_smul, e])
  conv_rhs => rw [← this]
  simp
theorem boundedUnramifiedSubring_smul {s : X.Au} (hs : s ∈ c.G) (h : f ∈ c.Rb) : s f ∈ c.Rb := ⟨apply_mem_Om_of_mem_G hs h.1, h.2.imp fun _ => Bd_apply_of_mem_G hs⟩
variable (M : CompletedChartRing c)
theorem norm_e_le_norm (V : c.Y) (a : M.A) : ‖M.e V a‖ ≤ ‖a‖ := (M.nm a _).1 le_rfl V
theorem continuous_e₂ (V : c.Y) : Continuous (M.e V) := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using norm_e_le_norm M V a
theorem continuous_k : Continuous M.k := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using M.k_norm a
include M in
theorem nonempty_Y : Nonempty c.Y := by
  by_contra h
  exact absurd ((M.nm 0 (-1)).2 fun V => (h ⟨V⟩).elim) (by norm_num)
theorem norm_k_eq (z : ℂ_[p]) : ‖M.k z‖ = ‖z‖ := (M.k_norm z).antisymm ((nonempty_Y M).elim fun V => by simpa [M.ek] using norm_e_le_norm M V (M.k z))
theorem norm_one_completion : ‖(1 : M.A)‖ = 1 := by simpa using norm_k_eq M 1
theorem norm_k_mul (z : ℂ_[p]) (a : M.A) : ‖M.k z * a‖ = ‖z‖ * ‖a‖ := by
  refine ((norm_mul_le _ _).trans (by rw [norm_k_eq])).antisymm ?_
  rcases eq_or_ne z 0 with rfl | h
  · simp
  rw [← le_div_iff₀' (norm_pos_iff.2 h), M.nm]
  intro V
  rw [le_div_iff₀' (norm_pos_iff.2 h), ← norm_mul]
  simpa [M.ek] using norm_e_le_norm M V (M.k z * a)
def boundedUnramifiedMap : boundedUnramifiedSubring c →+* M.A where
  toFun f := M.j f
  map_one' := M.inj fun V => by rw [M.ej _ (1 : boundedUnramifiedSubring c).2]; simp [placeValue_one V.2.1]
  map_zero' := M.inj fun V => by rw [M.ej _ (0 : boundedUnramifiedSubring c).2]; simp [place_ev_zero V.2.1]
  map_mul' a b := M.inj fun V => by
    rw [M.ej _ (a * b).2, map_mul, M.ej _ a.2, M.ej _ b.2]; simp [place_ev_mul V.2.1 (mem_valuationSubring_of_mem_Rb a.2 V) (mem_valuationSubring_of_mem_Rb b.2 V), coe_Qb_mul]
  map_add' a b := M.inj fun V => by
    rw [M.ej _ (a + b).2, map_add, M.ej _ a.2, M.ej _ b.2]; simp [place_ev_add V.2.1 (mem_valuationSubring_of_mem_Rb a.2 V) (mem_valuationSubring_of_mem_Rb b.2 V), coe_Qb_add]
theorem boundedUnramifiedMap_one : M.j 1 = 1 := map_one (boundedUnramifiedMap M)
theorem boundedUnramifiedMap_zero : M.j 0 = 0 := map_zero (boundedUnramifiedMap M)
theorem boundedUnramifiedMap_add (h : f ∈ c.Rb) (k : g ∈ c.Rb) : M.j (f + g) = M.j f + M.j g := map_add (boundedUnramifiedMap M) ⟨f, h⟩ ⟨g, k⟩
theorem boundedUnramifiedMap_sub (h : f ∈ c.Rb) (k : g ∈ c.Rb) : M.j (f - g) = M.j f - M.j g := map_sub (boundedUnramifiedMap M) ⟨f, h⟩ ⟨g, k⟩
theorem boundedUnramifiedMap_mul (h : f ∈ c.Rb) (k : g ∈ c.Rb) : M.j (f * g) = M.j f * M.j g := map_mul (boundedUnramifiedMap M) ⟨f, h⟩ ⟨g, k⟩
theorem boundedUnramifiedMap_neg (h : f ∈ c.Rb) : M.j (-f) = -M.j f := map_neg (boundedUnramifiedMap M) ⟨f, h⟩
theorem boundedUnramifiedMap_pow (h : f ∈ c.Rb) (n : ℕ) : M.j (f ^ n) = M.j f ^ n := map_pow (boundedUnramifiedMap M) ⟨f, h⟩ n
theorem boundedUnramifiedMap_sum {ι : Type*} (s : Finset ι) (u : ι → X.Ω) (h : ∀ i ∈ s, u i ∈ c.Rb) : M.j (∑ i ∈ s, u i) = ∑ i ∈ s, M.j (u i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using boundedUnramifiedMap_zero M
  | cons a s n ih =>
    rw [Finset.sum_cons, Finset.sum_cons, boundedUnramifiedMap_add M (h a (by simp)) ((boundedUnramifiedSubring c).sum_mem fun i m => h i (by simp [m])), ih fun i m => h i (by simp [m])]
theorem boundedUnramifiedMap_prod {ι : Type*} (s : Finset ι) (u : ι → X.Ω) (h : ∀ i ∈ s, u i ∈ c.Rb) : M.j (∏ i ∈ s, u i) = ∏ i ∈ s, M.j (u i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using boundedUnramifiedMap_one M
  | cons a s n ih =>
    rw [Finset.prod_cons, Finset.prod_cons, boundedUnramifiedMap_mul M (h a (by simp)) ((boundedUnramifiedSubring c).prod_mem fun i m => h i (by simp [m])), ih fun i m => h i (by simp [m])]
theorem boundedUnramifiedMap_c (a : Qb p) : M.j (X.c a) = M.k a := M.inj fun V => by rw [M.ej _ (const_mem_Rb a), M.ek, placeValue_const V.2.1]
theorem boundedUnramifiedMap_inv (h : f ∈ c.Rb) (k : f⁻¹ ∈ c.Rb) (n : f ≠ 0) : M.j f * M.j f⁻¹ = 1 := by rw [← boundedUnramifiedMap_mul M h k, mul_inv_cancel₀ n, boundedUnramifiedMap_one]
theorem boundedUnramifiedMap_norm (h : f ∈ c.Rb) {r : ℝ} : ‖M.j f‖ ≤ r ↔ c.Bd f r := by
  rw [M.nm]
  exact ⟨fun b V m => ⟨mem_valuationSubring_of_mem_Rb h ⟨V, m⟩, by simpa [M.ej _ h] using b ⟨V, m⟩⟩, fun b V => by simpa [M.ej _ h] using (b V V.2).2⟩
theorem e_smul_smul_eq_res_smul (s : c.G) (V : c.Y) (a : M.A) : M.e ⟨s.1 • V.1, smul_mem_Y_of_mem_G s.2 V.2⟩ (s • a) = X.res s • M.e V a := M.eq s V _ a rfl
theorem e_smul_eq_res_smul_e_inv_smul (s : c.G) (W : c.Y) (a : M.A) : M.e W (s • a) = X.res s • M.e ⟨s.1⁻¹ • W.1, smul_mem_Y_of_mem_G (inv_mem s.2) W.2⟩ a := M.eq s _ W a (by simp)
theorem e_smul_eq_of_mem_fx_Cs {s : c.G} (h : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (V W : c.Y) (e : W.1 = s.1 • V.1) (a : M.A) : M.e W (s • a) = M.e V a := by rw [M.eq s V W a e, res_eq_one_iff_fixes_Cs.2 h]; exact one_smul (padicAbsGaloisGroup p) _
theorem norm_G_smul_le (s : c.G) (a : M.A) : ‖s • a‖ ≤ ‖a‖ := (M.nm _ _).2 fun W => by rw [e_smul_eq_res_smul_e_inv_smul, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.norm_padicAbsGalois_smul]; exact norm_e_le_norm M _ a
theorem norm_G_smul_eq (s : c.G) (a : M.A) : ‖s • a‖ = ‖a‖ := (norm_G_smul_le M s a).antisymm (by simpa using norm_G_smul_le M s⁻¹ (s • a))
theorem continuous_G_smul (s : c.G) : Continuous fun a : M.A => s • a :=
  AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom c.G M.A s) 1 fun a => by simp [norm_G_smul_eq]
theorem G_smul_padic_smul_comm (s : c.G) (x : ℚ_[p]) (a : M.A) : s • x • a = x • s • a := act_smul (norm_G_smul_eq M) s x a
theorem smul_j_eq_j_apply (s : c.G) (h : f ∈ c.Rb) : s • M.j f = M.j (s.1 f) := M.inj fun W => by
  rw [e_smul_eq_res_smul_e_inv_smul, M.ej _ h, M.ej _ (boundedUnramifiedSubring_smul s.2 h), AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGalois_smul_coe, ← ev_smul_apply_eq_res_ev (smul_mem_Y_of_mem_G (inv_mem s.2) W.2).1 s.1 (mem_valuationSubring_of_mem_Rb h ⟨_, smul_mem_Y_of_mem_G (inv_mem s.2) W.2⟩), smul_inv_smul]
theorem smul_k_eq_of_mem_fx_Cs {s : c.G} (h : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (z : ℂ_[p]) : s • M.k z = M.k z := by rw [M.k_act (fun _ a _ b => smul_mem_Y_of_mem_G a b), res_eq_one_iff_fixes_Cs.2 h]; exact congrArg M.k (one_smul (padicAbsGaloisGroup p) z)
theorem constantMap_algebraMap (x : ℚ_[p]) : M.k (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] M.A x := by
  have := (Padic.denseRange_ratCast p).equalizer ((continuous_k M).comp (continuous_algebraMap ℚ_[p] ℂ_[p])) (continuous_algebraMap ℚ_[p] M.A)
    (funext fun q => by
      have := RingHom.ext_rat ((M.k.comp (algebraMap ℚ_[p] ℂ_[p])).comp (Rat.castHom ℚ_[p])) ((algebraMap ℚ_[p] M.A).comp (Rat.castHom ℚ_[p]))
      exact DFunLike.congr_fun this q)
  exact congrFun this x
theorem padic_smul_eq_k_mul (x : ℚ_[p]) (a : M.A) : x • a = M.k (algebraMap ℚ_[p] ℂ_[p] x) * a := by rw [constantMap_algebraMap, Algebra.smul_def]
theorem padicInt_smul_eq_k_zC_mul (x : ℤ_[p]) (a : M.A) : (x : ℚ_[p]) • a = M.k (zC p x) * a := padic_smul_eq_k_mul M x a
theorem eval_padic_smul (V : c.Y) (x : ℚ_[p]) (a : M.A) : M.e V (x • a) = x • M.e V a := by rw [padic_smul_eq_k_mul, map_mul, M.ek, Algebra.smul_def]
theorem boundedUnramifiedMap_inj (gm : MaximumPrinciple₂) (hp : p ≠ 2) (h : f ∈ c.Rb) (k : g ∈ c.Rb) (e : M.j f = M.j g) : f = g :=
  sub_eq_zero.1 ((gm p X hp c).2.1 _ ((boundedUnramifiedMap_norm M ((boundedUnramifiedSubring c).sub_mem h k)).1 (by rw [boundedUnramifiedMap_sub M h k, e]; simp)))
theorem exists_mem_Rb_norm_sub_j_le (a : M.A) {δ : ℝ} (h : 0 < δ) : ∃ f ∈ c.Rb, ‖a - M.j f‖ ≤ δ := by
  obtain ⟨_, m, f, hf, rfl⟩ := Metric.dense_iff.1 M.de a δ h
  exact ⟨f, hf, by rw [← dist_eq_norm, dist_comm]; exact m.le⟩
theorem gf_k (z : ℂ_[p]) : ModelElementCondition c M (M.k z) := fun _ h => smul_k_eq_of_mem_fx_Cs M h z
theorem gf_j_of_mem_adjoin (h : f ∈ c.Rb) (k : f ∈ (Qb p)⟮c.τ 0⟯) : ModelElementCondition c M (M.j f) := fun s hs => by rw [smul_j_eq_j_apply M s h, apply_eq_self_of_mem_adjoin (mem_fx_insert_tau_iff.2 ⟨s.2, hs⟩) k]
def galoisFixedSubring : Subring M.A where
  carrier := {a | ModelElementCondition c M a}
  mul_mem' a b s h := by rw [smul_mul', a s h, b s h]
  one_mem' s _ := smul_one s
  add_mem' a b s h := by rw [smul_add, a s h, b s h]
  zero_mem' s _ := smul_zero s
  neg_mem' a s h := by rw [smul_neg, a s h]
theorem galoisFixedSubring_closed : IsClosed {a | ModelElementCondition c M a} := by
  simp only [ModelElementCondition, Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_eq (continuous_G_smul M s) continuous_id
end
end ProPGrothendieck.PadicSimpsonCocycles
