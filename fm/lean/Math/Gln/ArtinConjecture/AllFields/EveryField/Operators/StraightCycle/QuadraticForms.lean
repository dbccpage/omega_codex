import Gln.ArtinConjecture.AllFields.EveryField.Operators.StraightCycle.ThetaBounds
import Gln.ArtinConjecture.AllFields.EveryField.Operators.GaussianIntegralDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartzBasic
noncomputable section
open MeasureTheory Function Matrix Filter Topology NumberField
open scoped Classical ComplexOrder
namespace ArtinAllFields.EF.Op.StraightCycle
open ArtinSoluble.L.Op (IsThetaAdmissible frac IsForm gauss_push)
open ArtinSoluble.Z.K (herm gauss)
variable {k L I D X : Type} [Field k] [NumberField k] [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {σ : k →+* ℂ} {δ : D → I → k} (G : CurvedCycle.Data L σ δ) (c : ℝ)
local notation "J" => L ⊕ I ⊕ I

def OccursInForm (T : Set L) : J → Prop := Sum.elim (· ∉ T) (Sum.elim (fun _ => ∀ i, i ∉ T) fun _ => ∃ i, i ∉ T)

variable (k I) in
def ker (T : Set L) : Submodule k (J → k) := .pi {j | OccursInForm T j} fun _ => ⊥

theorem ker_empty : ker k I (∅ : Set L) = ⊥ := eq_bot_iff.2 fun _ h => funext fun j => h j (by rcases j with _ | _ | _ <;> simp [OccursInForm])

theorem ker_eq {T : Set L} (a : T ≠ ∅) (b : T ≠ .univ) : ker k I T = CurvedCycle.sub k I T := by
  rw [Ne, Set.eq_empty_iff_forall_notMem] at a
  rw [Set.ne_univ_iff_exists_notMem] at b
  unfold ker CurvedCycle.sub; congr 2; funext j
  rcases j with _ | _ | _ <;> simp [OccursInForm, a, b]

theorem admissible_kernels_of_chain [Finite X] {T : X → Set L} (ch : ∀ x y, T x ⊆ T y ∨ T y ⊆ T x) (ne : ∀ x, T x ≠ .univ) : IsThetaAdmissible 1 (Set.range fun x => ker k I (T x)) G.ϕ := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ x, T x ≠ ∅ → i ∈ T x := by
    by_cases! h : ∀ x, T x = ∅; · simp [h]
    obtain ⟨x, ⟨i, hi⟩, m⟩ := (Set.toFinite {x | (T x).Nonempty}).exists_minimalFor T _ h
    exact ⟨i, fun y k => (ch x y).elim (· hi) (m (Set.nonempty_iff_ne_empty.2 k) · hi)⟩
  have f := G.fair {i} (by simp) (by simp)
  refine ⟨f.tame, f.origin, Set.forall_mem_range.2 fun x => ?_, fun 𝒯 s n => ?_⟩
  · by_cases h : T x = ∅; · simp [h, ker_empty, f.origin]
    exact (G.fair _ h (ne x)).miss _ (ker_eq h (ne x))
  obtain ⟨m, m0, h⟩ := f.kill _ subset_rfl ((Submodule.ne_bot_iff _).2 ⟨Pi.single (.inl i) 1, by
    rw [sInf_singleton]; exact fun j l => Pi.single_eq_of_ne (by rintro rfl; exact l rfl) _, by simp⟩)
  refine ⟨m, m0, h.mono f.tame (le_sInf fun U hU => ?_) dvd_rfl⟩
  obtain ⟨x, rfl⟩ := s hU
  have := hi x fun e => n (le_bot_iff.1 ((sInf_le hU).trans (by simp [e, ker_empty])))
  rw [sInf_singleton]
  exact fun v h j l => h j (by rcases j with _ | _ | _ <;> simp [OccursInForm] at l ⊢ <;> grind)

def nu (d : D) : Matrix J J ℂ := (G.ν (δ d)).map σ
def mv (τ : D → ℝ) : Matrix J J ℂ := 1 - mix τ (nu G)
def sc : J → ℝ := Sum.elim 1 (Sum.elim 1 fun _ => c)
def sq (τ : D → ℝ) (j : J) : Matrix J J ℂ := (sc c j : ℂ) • vecMulVec (mv G τ j) (star (mv G τ j))
def dq (d : D) (h : ℝ) (τ : D → ℝ) (j : J) : Matrix J J ℂ :=
  of fun a b => sc c j * (h * nu G d j a * star (nu G d j b) - nu G d j a * star (mv G τ j b) - mv G τ j a * star (nu G d j b))

theorem mv_add (τ d h) : mv G (τ + Pi.single d h) = mv G τ - (h : ℂ) • nu G d := by
  simp [mv, mix_eq, add_smul, Finset.sum_add_distrib, sub_sub, Pi.single_apply]

theorem mv_apply (τ a b) : mv G τ a b = (1 : Matrix J J ℂ) a b - ∑ d, τ d • nu G d a b := by simp [mv, mix, Matrix.sum_apply]

theorem mix_sq_add (w τ d h) : mix w (sq G c (τ + Pi.single d h)) = mix w (sq G c τ) + (h : ℂ) • mix w (dq G c d h τ) := by
  simp only [mix, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b; simp [sq, dq, mv_add, vecMulVec_apply]; ring

theorem continuous_sq (w) : Continuous fun τ => mix w (sq G c τ) :=
  continuous_finsetSum _ fun j _ => continuous_matrix fun a b => by simp only [sq, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, mv_apply]; fun_prop

theorem continuous_mix_formDerivative [TopologicalSpace X] {h : X → ℝ} {τ : X → D → ℝ} (a : Continuous h) (b : Continuous τ) (w d) : Continuous fun x => mix w (dq G c d (h x) (τ x)) :=
  continuous_finsetSum _ fun j _ => continuous_matrix fun a b => by simp only [dq, Matrix.smul_apply, of_apply, mv_apply]; fun_prop

theorem form_eq {c' ρ : ℝ} {s : L → ℝ} {w : J → ℝ} (h : ∀ j, Sum.elim s (Sum.elim (fun _ => ρ) fun _ => c') j = w j * sc c j) (τ) : G.form c' s ρ τ = mix w (sq G c τ) := by
  change (mv G τ)ᵀ * diagonal _ * (mv G τ).map star = _
  ext a b
  rw [Matrix.mul_apply, mix, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [h, sq, vecMulVec_apply]; ring

theorem ν_mul (m m') : G.ν m * G.ν m' = 0 := by
  simp [CurvedCycle.Rad.ν, Finset.sum_mul_sum, fromBlocks_multiply, fromCols_mul_fromRows, G.zero]

theorem nu_mul (d d') : nu G d * nu G d' = 0 := by rw [nu, nu, ← Matrix.map_mul, ν_mul]; simp

theorem herm_sq (w τ z z') : herm (mix w (sq G c τ)) z z' = ∑ j, (w j * sc c j : ℝ) * ((mv G τ *ᵥ z) j * star ((mv G τ *ᵥ z') j)) := by
  rw [herm, mix, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sq, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, star_dotProduct_star, smul_eq_mul, dotProduct_comm z (mv G τ j), dotProduct_comm z', Complex.ofReal_mul]
  simp only [mulVec]; ring

theorem isForm {c} (c0 : 0 < c) (T : Set L) {w : J → ℝ} (w0 : ∀ j, 0 ≤ w j) (h : ∀ j, w j = 0 ↔ ¬ OccursInForm T j) (τ) : IsForm σ (ker k I T) (mix w (sq G c τ)) := by
  have s0 (j : J) : 0 < sc c j := by rcases j with _ | _ | _ <;> simp [sc, c0]
  refine ⟨posSemidef_sum _ fun j _ => ((posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.2 (s0 j).le)).smul (Complex.zero_le_real.2 (w0 j)), fun z => ?_⟩
  let Z : Submodule ℂ (J → ℂ) := .pi {j | OccursInForm T j} fun _ => ⊥
  have st {z} (h : z ∈ Z) : mix τ (nu G) *ᵥ z ∈ Z := by
    simp only [mix, sum_mulVec, smul_mulVec]
    refine Z.sum_mem fun d _ => Z.smul_mem _ fun j (hj : OccursInForm T j) => Fintype.sum_eq_zero _ fun a => ?_
    by_cases ha : OccursInForm T a; · exact mul_eq_zero_of_right _ (h a ha)
    refine mul_eq_zero_of_left ?_ _
    rcases j with j | j | j <;> rcases a with a | a | a <;> simp [nu, CurvedCycle.Rad.ν, Matrix.sum_apply]
    exacts [(ha ⟨j, hj⟩).elim, (ha (hj a)).elim]
  trans mv G τ *ᵥ z ∈ Z
  · rw [herm_sq, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (Complex.zero_le_real.2 (mul_nonneg (w0 j) (s0 j).le)) (mul_star_self_nonneg _)]
    exact forall_congr' fun j => show _ ↔ OccursInForm T j → (mv G τ *ᵥ z) j = 0 by simp [h, (s0 j).ne']; tauto
  trans z ∈ Z
  · rw [mv, sub_mulVec, one_mulVec]
    refine ⟨fun h => ?_, fun h => Z.sub_mem h (st h)⟩
    simpa [mulVec_sub, show mix τ (nu G) * mix τ (nu G) = 0 by simp [mix, Finset.sum_mul_sum, nu_mul]] using Z.add_mem h (st h)
  refine ⟨fun h => ?_, fun h => (Submodule.span_le (p := Z)).2 (Set.forall_mem_image.2 fun v (h : v ∈ ker k I T) j l => (map_eq_zero σ).2 (h j l)) h⟩
  rw [pi_eq_sum_univ z]
  refine sum_mem fun j _ => ?_
  by_cases l : OccursInForm T j; · simp [show z j = 0 from h j l]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun a => if j = a then 1 else 0, fun a m => if_neg (by rintro rfl; exact l m), by ext; simp⟩)

theorem gauss_period (w : J → J → ℝ) (c : J → ℝ) (τ : J → D → ℝ) (d : D) :
    gauss (fun j => mix (w j) (sq G (c j) (τ j + Pi.single d 1))) (frac σ G.ϕ G.P G.R) = gauss (fun j => mix (w j) (sq G (c j) (τ j))) (frac σ G.ϕ G.P G.R) := by
  obtain ⟨γ, hγ⟩ : IsUnit (1 + G.ν (δ d)) := IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, ν_mul]⟩
  have e : (GeneralLinearGroup.map σ γ).val = 1 + nu G d := show σ.mapMatrix γ.val = _ by rw [hγ, map_add, map_one]; rfl
  have m (γ : GL J k) (l) : σ ∘ (γ.val *ᵥ l) = (GeneralLinearGroup.map σ γ).val *ᵥ σ ∘ l := funext (σ.map_mulVec _ _)
  refine Eq.trans (congrArg _ (funext₂ fun z u => ?_)) (gauss_push (GeneralLinearGroup.map σ γ) (fun j z z' => ?_) _); swap
  · have : mv G (τ j + Pi.single d 1) * (1 + nu G d) = mv G (τ j) := by
      rw [mv_add]; simp [mv, mix, mul_add, sub_mul, Finset.sum_mul, nu_mul]
    simp only [herm_sq, mulVec_mulVec, e, this]
  obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 (GeneralLinearGroup.map σ γ).isUnit z
  have x : extend (σ ∘ ·) G.ϕ 0 ((GeneralLinearGroup.map σ γ).val *ᵥ z) = extend (σ ∘ ·) G.ϕ 0 z := by
    obtain ⟨l, rfl⟩ | h := em (∃ l, σ ∘ l = z)
    · rw [← m, σ.injective.comp_left.extend_apply, σ.injective.comp_left.extend_apply, hγ, add_mulVec, one_mulVec, G.inv]
    rw [extend_apply' _ _ _ h, extend_apply']; · rfl
    exact fun ⟨l, k⟩ => h ⟨γ⁻¹.val *ᵥ l, by rw [m, k, map_inv, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have d1 : (1 + nu G d).det = 1 := by
    simpa [eval_charpoly, sub_eq_zero] using congrArg (Polynomial.eval 1) (isNilpotent_charpoly_sub_pow_of_isNilpotent (M := -nu G d) ⟨2, by simp [pow_two, nu_mul]⟩).eq_zero
  simp only [ArtinSoluble.Z.K.push, LinearMap.coe_mk, AddHom.coe_mk, mulVec_mulVec, Units.inv_mul, one_mulVec, frac, x]
  rw [e, d1, one_mul, add_mulVec, one_mulVec, vecMul_add, vecMul_one, nu, G.invP, G.invR]

def extendedWeights (s : L → ℝ) : J → ℝ := Sum.elim s (Sum.elim (fun _ => ⨅ i, s i) fun _ => ⨆ i, s i)

theorem exists_extendedWeights_eq (s : L → ℝ) (j : J) : ∃ i, ∀ s' : L → ℝ, (∀ a b, s a ≤ s b → s' a ≤ s' b) → extendedWeights s' j = s' i := by
  rcases j with i | _ | _
  · exact ⟨i, fun _ _ => rfl⟩
  · exact (Finite.exists_min s).imp fun i h s' k => (Finite.ciInf_le s' i).antisymm (le_ciInf fun a => k _ _ (h a))
  · exact (Finite.exists_max s).imp fun i h s' k => (ciSup_le fun a => k _ _ (h a)).antisymm (Finite.le_ciSup s' i)

theorem on_lt (s : L → ℝ) (u) (j : J) : OccursInForm {i | s i < u} j ↔ u ≤ extendedWeights s j := by
  rcases j with _ | _ | _ <;> simp [OccursInForm, extendedWeights, ← Finset.inf'_univ_eq_ciInf, ← Finset.sup'_univ_eq_ciSup]

theorem on_le (s : L → ℝ) (u) (j : J) : OccursInForm {i | s i ≤ u} j ↔ u < extendedWeights s j := by
  rcases j with _ | _ | _ <;> simp [OccursInForm, extendedWeights, ← Finset.inf'_univ_eq_ciInf, ← Finset.sup'_univ_eq_ciSup]

theorem u_eq (z x) : G.u c z x = mix (extendedWeights (x ∘ .inr)) (sq G c (x ∘ .inl)) *ᵥ star z :=
  congrArg (· *ᵥ star z) (form_eq G c (by rintro (_ | _ | _) <;> simp [extendedWeights, sc, mul_comm]) _)

theorem fderiv_of_quot {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {q : ℝ → F} {x v : E}
    (d : Differentiable ℝ f) (c : Continuous q) (h : ∀ t, f (x + t • v) = f x + t • q t) : fderiv ℝ f x v = q 0 :=
  tendsto_nhds_unique ((d x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    (tendsto_nhdsWithin_congr (fun t (n : t ≠ 0) => by simp [h, n]) c.continuousWithinAt)

theorem fderiv_u (z τ) {s : L → ℝ} (hs : Injective s) (x : D ⊕ L) : fderiv ℝ (G.u c z) (Sum.elim τ s) (Pi.single x 1) =
    Sum.elim (fun d => mix (extendedWeights s) (dq G c d 0 τ)) (fun i => mix (fun j => if extendedWeights s j = s i then 1 else 0) (sq G c τ)) x *ᵥ star z := by
  choose a ha using exists_extendedWeights_eq (I := I) s
  let f (x : D ⊕ L → ℝ) := mix (fun j => x (.inr (a j))) (sq G c (x ∘ .inl)) *ᵥ star z
  have ev : ∀ᶠ x in 𝓝 (Sum.elim τ s), ∀ a b, s a ≤ s b → x (.inr a) ≤ x (.inr b) := by
    simp only [eventually_all]
    intro a b h
    obtain h | h := h.eq_or_lt; · simp [hs h]
    exact ((continuousAt_apply (Sum.inr a) (Sum.elim τ s)).eventually_lt (continuousAt_apply (Sum.inr b) _) h).mono fun _ => le_of_lt
  have e : G.u c z =ᶠ[𝓝 (Sum.elim τ s)] f := ev.mono fun x h => by rw [u_eq, funext fun j => ha j (x ∘ .inr) h]; rfl
  have df : Differentiable ℝ f := differentiable_pi.2 fun j => by
    simp only [f, mulVec, dotProduct, mix_eq, Matrix.sum_apply, sq, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, mv_apply, Function.comp_apply]; fun_prop
  rw [e.fderiv_eq, funext fun j => ha j s fun _ _ => id]
  rcases x with d | i
  · refine fderiv_of_quot df (q := fun h => mix (fun j => s (a j)) (dq G c d h τ) *ᵥ star z)
      ((continuous_mix_formDerivative G c continuous_id continuous_const _ d).matrix_mulVec continuous_const) fun t => ?_
    have : (Sum.elim τ s + t • Pi.single (.inl d) 1) ∘ Sum.inl = τ + Pi.single d t := by ext; simp [Pi.single_apply]
    simp only [f, this, mix_sq_add]; simp [add_mulVec, smul_mulVec]
  · refine fderiv_of_quot df continuous_const fun t => ?_
    have : (Sum.elim τ s + t • Pi.single (.inr i) 1) ∘ Sum.inl = τ := by ext; simp
    simp only [f, this, ← smul_mulVec, ← add_mulVec, Sum.elim_inr, mix_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 2; funext j; simp [add_smul, Pi.single_apply, hs.eq_iff]

end ArtinAllFields.EF.Op.StraightCycle
