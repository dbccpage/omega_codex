import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.RestrictionMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.SplittingTransfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Kummer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] (ex : PadicExponential) (hp : p ≠ 2) {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] [CompleteSpace A] (o : ‖(1 : A)‖ ≤ 1)
include ex hp o
theorem exp_matrix_fin_one_apply (m : Matrix (Fin 1) (Fin 1) A) (h : ‖m 0 0‖ ≤ (p : ℝ)⁻¹) : exp m 0 0 = exp (m 0 0) := by
  have e : Matrix.scalar (Fin 1) (m 0 0) = m := by ext i j; fin_cases i; fin_cases j; simp
  have n : ∀ x : A, ‖(show Mx (Fin 1) A from Matrix.scalar (Fin 1) x)‖ ≤ ‖x‖ := fun x => (Mx.le_iff _ (norm_nonneg _)).2 fun i j => by
    fin_cases i; fin_cases j; exact le_of_eq (by simp)
  have := exp_nat (E' := Mx (Fin 1) A) ex hp o (Mx.one_le o) (Matrix.scalar (Fin 1))
    (AddMonoidHomClass.continuous_of_bound (show A →+* Mx (Fin 1) A from Matrix.scalar (Fin 1)) 1 fun x => by rw [one_mul]; exact n x) h ((n _).trans h)
  have q : Matrix.scalar (Fin 1) (exp (m 0 0)) = exp (Matrix.scalar (Fin 1) (m 0 0)) := this
  rw [e] at q
  rw [← q]; simp
theorem mul_exp_eq_mul_exp_of_mul_eq {ε a b : A} (e : ε * a = ε * b) (ha : ‖a‖ ≤ (p : ℝ)⁻¹) (hb : ‖b‖ ≤ (p : ℝ)⁻¹) : ε * exp a = ε * exp b := by
  have q : ∀ n : ℕ, ε * a ^ n = ε * b ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => linear_combination a * ih + b ^ n * e
  refine (((ex p A hp o).1 a a ha ha).1.mul_left ε).unique ?_
  convert ((ex p A hp o).1 b b hb hb).1.mul_left ε using 2
  rw [mul_smul_comm, mul_smul_comm, q]
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c)
theorem chartRing_norm_one_le : ‖(1 : M.A)‖ ≤ 1 := (M.nm _ _).2 fun V => by simp
theorem chartRing_norm_smul (s : c.G) (a : M.A) : ‖s • a‖ = ‖a‖ := by
  have h : ∀ (s : c.G) (a : M.A), ‖s • a‖ ≤ ‖a‖ := fun s a => (M.nm _ _).2 fun W => by
    rw [M.eq s ⟨_, smul_mem_Y_of_mem_G s⁻¹.2 W.2⟩ W _ (smul_inv_smul s.1 W.1).symm, norm_padicAbsGalois_smul]; exact re_e_le M _ a
  exact le_antisymm (h s a) (by simpa using h s⁻¹ (s • a))
theorem res_smul_eq_self_of_fixes_constants {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (z : ℂ_[p]) : X.res s • z = z := by rw [res_eq_one_iff_fixes_Cs.2 hs]; exact one_smul (padicAbsGaloisGroup p) z
theorem smul_eq_self_of_eval_invariant {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) {a : M.A} (h : ∀ V W : c.Y, W.1 = s.1 • V.1 → M.e W a = M.e V a) : s • a = a := M.inj fun W => by
  have e := (smul_inv_smul s.1 W.1).symm
  rw [M.eq s ⟨_, smul_mem_Y_of_mem_G s⁻¹.2 W.2⟩ W _ e, res_smul_eq_self_of_fixes_constants hs, h ⟨_, smul_mem_Y_of_mem_G s⁻¹.2 W.2⟩ W e]
theorem smul_chartRing_const_eq_self {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (z : ℂ_[p]) : s • M.k z = M.k z := smul_eq_self_of_eval_invariant M hs fun V W _ => by rw [M.ek, M.ek]
theorem exists_norm_kummerCocycle_le_of_fixes (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (c : AnnulusChart X) {δ : ℝ} (h : 0 < δ) : ∃ x ∈ c.UnramifiedElements, ∀ s ∈ c.G, s x = x → ‖(c.κ s : ℚ_[p])‖ ≤ δ := by
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h p1
  refine ⟨c.τ m, tau_mem_unramified ev hp m, fun s hs e => ?_⟩
  obtain ⟨u, hu⟩ := (apply_tau_eq_iff_pow_dvd (kummerCocycle_spec c hs) m).1 e
  show ‖c.κ s‖ ≤ _
  rw [hu, norm_mul, norm_pow, PadicInt.norm_p]
  exact (mul_le_of_le_one_right (by positivity) u.2).trans hm.le
theorem norm_kummerCocycle_smul_le (s : X.Au) (a : M.A) : ‖(c.κ s : ℚ_[p]) • a‖ ≤ ‖a‖ := (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (c.κ s).2)
theorem exp_kummerCocycle_smul_cocycle (ex : PadicExponential) (hp : p ≠ 2) {φ : M.A} (hφ : ModelElementCondition c M φ) (n : ‖φ‖ ≤ (p : ℝ)⁻¹) (s : c.G) :
    ‖exp ((c.κ s : ℚ_[p]) • φ) - 1‖ ≤ ‖(c.κ s : ℚ_[p])‖ * ‖φ‖ ∧ exp ((c.κ s : ℚ_[p]) • φ) * exp ((c.κ s : ℚ_[p]) • -φ) = 1 ∧
    ∀ s' : c.G, s'.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → exp ((c.κ (s' * s).1 : ℚ_[p]) • φ) = exp ((c.κ s' : ℚ_[p]) • φ) * s' • exp ((c.κ s : ℚ_[p]) • φ) := by
  have b := fun s => (norm_kummerCocycle_smul_le M s φ).trans n
  refine ⟨by rw [exp_norm ex hp (chartRing_norm_one_le M) (b s)]; exact norm_smul_le _ _, ?_, fun s' h => ?_⟩
  · rw [← ((ex p _ hp (chartRing_norm_one_le M)).1 _ _ (b s) (by rw [smul_neg, norm_neg]; exact b s)).2.2 (Commute.all _ _)]; simp
  · rw [act_exp ex hp (chartRing_norm_one_le M) (chartRing_norm_smul M) s' (b s), act_smul (chartRing_norm_smul M), hφ s' h, ← ((ex p _ hp (chartRing_norm_one_le M)).1 _ _ (b s') (b s)).2.2 (Commute.all _ _),
      Subgroup.coe_mul, kummer_kappa_mul c s'.2 s.2, chi_eq_one_of_mem_fixing h, ← add_smul]
    simp
theorem higgsField_eq_of_germ_eq {t : X.Ω} {n : ℕ} {ρ ρ' : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : AutomorphismCondition X fun s => ρ s = ρ' s) (V : X.ValuationRings) : th X t ρ V = th X t ρ' V := by
  have k : ∀ {ρ ρ' : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]}, (AutomorphismCondition X fun s => ρ s = ρ' s) → ∀ θ, IsHiggsFieldAt X t ρ V θ → IsHiggsFieldAt X t ρ' V θ := by
    rintro ρ ρ' ⟨T, hT, h⟩ θ ⟨c, M, W, S, d, η, D, a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨c, M, W, S ∪ T, d, η, D, a1, a2, a3.union hT, a4, a5, a6, a7, fun s hs => ?_⟩
    rw [← h s (Fx_antitone (Set.union_subset_union_left _ Set.subset_union_right) hs)]
    exact a8 s (Fx_antitone (Set.union_subset_union_left _ Set.subset_union_left) hs)
  unfold th
  congr 1
  exact funext fun θ => propext ⟨k h θ, k (h.imp fun _ a => ⟨a.1, fun s b => (a.2 s b).symm⟩) θ⟩
theorem smul_higgsField_mul_eq_of_solution (hp : p ≠ 2) (ck : CircleChartsWithDerivation) (hu : FirstAuxiliaryReduction) {t : X.Ω} {B J n} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) {z r : Qb p} (g : c.g = Polynomial.X) (e : t = X.c z + X.c r * c.τ 0)
    (W : c.Y) (hW : W.1 ∈ X.PP t Bᶜ) {S : Set X.Ω} {d η : Matrix (Fin n) (Fin n) M.A} (hS : S.Finite) (hd : (d.map (M.e W)).det ≠ 0)
    (q : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → η.map (s • ·) = η ∧ (∀ i j, ‖(c.κ s : ℚ_[p]) • η i j‖ ≤ (p : ℝ)⁻¹) ∧ (ρ s).map M.k * d.map (s • ·) = d * exp ((c.κ s : ℚ_[p]) • η)) :
    ((X.ev W t - z : Qb p) : ℂ_[p]) • th X t ρ W * d.map (M.e W) = (d * η).map (M.e W) := by
  obtain ⟨r0, -, y, -, k⟩ := (ck p X hp t h.1).2.2 c z r g e
  have n : ‖X.ev W t - z‖ = ‖r‖ := (y.le W.2).2.2
  have n0 : ((X.ev W t - z : Qb p) : ℂ_[p]) ≠ 0 := by
    rw [← norm_pos_iff, PadicComplex.norm_extends, n]; exact norm_pos_iff.2 r0
  have u : ((X.ev W t - z : Qb p) : ℂ_[p]) • (((X.ev W t - z : Qb p) : ℂ_[p])⁻¹ • (d * η).map (M.e W) * (d.map (M.e W))⁻¹) * d.map (M.e W) = (d * η).map (M.e W) := by
    rw [smul_mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hd), mul_one, smul_inv_smul₀ n0]
  have v := k M _ ρ W _ ⟨S, d, η, hS, hd, u, q⟩
  rwa [(hu p X hp t B J _ ρ h W hW).unique (show IsHiggsFieldAt X t ρ W (th X t ρ W) from Classical.epsilon_spec ⟨_, v⟩) v]
section
variable {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {ψ f : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, f s; 0, 1])
include h
theorem character_mul_and_cocycle_mul {s s' : X.Au} (a : s ∈ J) (b : s' ∈ J) : ψ (s * s') = ψ s * ψ s' ∧ f (s * s') = ψ s * f s' + f s := by
  have := h.2.2.2.2.1 s a s' b
  exact ⟨by simpa using congrFun (congrFun this 0) 0, by simpa using congrFun (congrFun this 0) 1⟩
theorem rankOne_character_one : ψ 1 = 1 := by simpa using congrFun (congrFun h.2.2.2.1 0) 0
theorem isUnramifiedContinuousRep_character : IsUnramifiedContinuousRep X t B J fun s => !![ψ s] := by
  have o : ∀ s, ψ s = 1 → !![ψ s] = 1 := fun s e => by ext i j; fin_cases i; fin_cases j; simp [e]
  refine ⟨h.1, h.2.1, h.2.2.1, o _ (rankOne_character_one h), fun s a s' b => ?_, fun ε e => ?_, fun V m s a b => ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [(character_mul_and_cocycle_mul h a b).1]
  · obtain ⟨S, a, b⟩ := h.2.2.2.2.2.1 ε e
    refine ⟨S, a, fun s m => ⟨(b s m).1, fun i j => ?_⟩⟩
    fin_cases i; fin_cases j; simpa using (b s m).2 0 0
  · have := h.2.2.2.2.2.2 V m s a b
    exact ⟨this.1, o _ (by simpa using congrFun (congrFun this.2 0) 0)⟩
theorem rankOneTrace_rc0 : IsUnramifiedContinuousRep X t B J (n := 0) 1 :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, fun _ _ _ _ => by simp, fun ε e => (h.2.2.2.2.2.1 ε e).imp fun _ a => ⟨a.1, fun s m => ⟨(a.2 s m).1, fun i => i.elim0⟩⟩,
    fun V m s a b => ⟨(h.2.2.2.2.2.2 V m s a b).1, rfl⟩⟩
theorem norm_rankOne_character_eq_one (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) {s : X.Au} (a : s ∈ J) : ‖ψ s‖ = 1 := by
  obtain ⟨S, hS, b⟩ := h.2.2.2.2.2.1 (1 / 2) (by norm_num)
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (finiteIndex_Fx_subgroupOf ev hp h.1 hJ hS).index_ne_zero a
  have e : ∀ n, ψ (s ^ n) = ψ s ^ n := fun n => by
    induction n with
    | zero => simpa using rankOne_character_one h
    | succ n ih => rw [pow_succ, (character_mul_and_cocycle_mul h (pow_mem a n) a).1, ih, pow_succ]
  have l : ‖ψ s ^ n - 1‖ ≤ 1 / 2 := by simpa [e] using (b _ ((Fx_union_eq_inf S _).ge ⟨m.1, h.2.2.1 m.2⟩)).2 0 0
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := ψ s ^ n - 1) (y := 1) (by rw [norm_one]; linarith)
  rw [sub_add_cancel, norm_one, max_eq_right (by linarith), norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 this
theorem higgsField_character_smul_place (hp : p ≠ 2) (hf : FieldNaturality) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) {s : X.Au} (a : s ∈ J) {V : X.ValuationRings} (m : V ∈ X.PP t Bᶜ) : th X t (fun s => !![ψ s]) (s • V) = th X t (fun s => !![ψ s]) V := by
  have q := (hf p X hp t B J _ _ (isUnramifiedContinuousRep_character h) V m).2.1 s
  rw [chi_eq_one_of_mem_fixing (h.2.2.1 a), mem_Fx_singleton_iff.1 (hJ a)] at q
  simp only [res_smul_eq_self_of_fixes_constants (h.2.2.1 a), one_smul, Units.val_one, map_one, Matrix.map_id'] at q
  rw [← q]
  obtain ⟨S, hS, b⟩ := h.2.2.2.2.2.1 1 one_pos
  refine higgsField_eq_of_germ_eq ⟨S, hS, fun g k => ?_⟩ _
  have k := (b g k).1
  have i := (character_mul_and_cocycle_mul h (inv_mem a) a).1
  rw [inv_mul_cancel, rankOne_character_one h] at i
  simp only [(character_mul_and_cocycle_mul h (mul_mem (inv_mem a) k) a).1, (character_mul_and_cocycle_mul h (inv_mem a) k).1, mul_right_comm _ (ψ g), ← i, one_mul]
end
end
end ProPGrothendieck.PadicSimpsonCocycles
