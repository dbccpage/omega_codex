import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology.Basis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology.RegularSequence
noncomputable section
open Filter Topology Matrix
namespace ArtinSoluble.L.Crys.Site.Loc
open Chars FoxCalculus₃
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ₀ : S.X} {n m : ℕ}
local notation "𝗋" => IsJet.r (C := C) (A := A)

variable (S m) in
structure Dual where
  g : Fin m → S.H S.v
  F : Fin m → S.G →ₜ* Multiplicative ℤ_[p]
  dual : ∀ k l, (F k (S.π _ (g l))).toAdd = if k = l then 1 else 0
  dense : ∀ x, S.π S.v x ∈ closure (Subgroup.closure (.range fun k => S.π _ (g k)) : Set S.G)

theorem Dual.free (B : Dual S m) : IsFreeFamily p fun k => S.π _ (B.g k) :=
  fun k => ⟨B.F k, (B.dual k k).trans (if_pos rfl), fun l h => (B.dual k l).trans (if_neg h.symm)⟩

theorem Dual.ind (B : Dual S m) (Q : S.G → Prop) (c : IsClosed {a | Q a}) (one : Q 1) (mul : ∀ k a, Q a → Q (S.π _ (B.g k) * a)) (x) : Q (S.π S.v x) := by
  refine closure_minimal (fun a h => ?_) c ((closure_submonoidClosure_eq_closure_subgroupClosure _).ge (B.dense x))
  induction h using Submonoid.closure_induction_left with
  | one => exact one
  | mul_left _ h a _ ih => obtain ⟨k, rfl⟩ := h; exact mul k a ih

variable (S) in
theorem eps_pow {N : ℕ} (h : ∀ g, (S.eps (S.π S.v g) : C) ^ N = 1) : N = 0 := by
  have := S.charZero
  simpa [w_pow, w_eps] using w_of_units (χ := S.eps ^ N) (u := S.v) 0 (by simp [h]) (S.K S.v).val

theorem Dual.card (B : Dual S m) : m = 2 * S.a S.v + 1 := by
  obtain ⟨D⟩ := pres' S S.v ℚ_[p]
  have o : IsChar p fun _ : S.H S.v => (1 : ℚ_[p]) := ⟨by simp, continuous_const, by simp⟩
  have c (F : S.G →ₜ* Multiplicative ℤ_[p]) : Continuous fun a => ((F a).toAdd : ℚ_[p]) := continuous_subtype_val.comp F.continuous
  let f (y : Fin m → ℚ_[p]) (a : S.G) := ∑ k, (B.F k a).toAdd * y k
  have cf (y) : Continuous (f y) := continuous_finsetSum _ fun k _ => (c _).mul_const _
  have mf (y a b) : f y (a * b) = f y a + f y b := by simp [f, add_mul, Finset.sum_add_distrib]
  have gf (y k) : f y (S.π _ (B.g k)) = y k := by simp [f, B.dual, apply_ite fun x : ℤ_[p] => (x : ℚ_[p])]
  let M : Matrix _ (Fin m) ℚ_[p] := fun i k => (B.F k (S.π _ (D.x i))).toAdd
  have z (y) : D.rel _ ⬝ᵥ M.mulVecLin y = 0 ∧ ∀ g, D.foxDerivative₃ _ g ⬝ᵥ M.mulVecLin y = f y (S.π _ g) :=
    D.fox_dotProduct_of_cocycle (c := fun g => f y (S.π S.v g)) o ⟨(cf y).comp (map_continuous _), by simp [mf]⟩
  have := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv ℚ_[p] _).map_ne_zero_iff.2 (mt (D.rel_eq_zero o).1 fun e =>
    one_ne_zero (eps_pow S (N := 1) fun g => by rw [eps_eq, ← show (1 : ℚ_[p]) = FoxCalculus₃.eps g from congrFun e g]; simp)))
  rw [show LinearMap.ker _ = M.mulVecLin.range from le_antisymm (fun y h => ?_) (by rintro _ ⟨y, rfl⟩; exact (z y).1),
    M.mulVecLin.finrank_range_of_inj fun a b e => funext fun k => by rw [← gf a, ← (z a).2, e, (z b).2, gf]] at this
  · simpa using this
  obtain ⟨h, ch, e⟩ : ∃ h, IsCharCocycle _ h ∧ ∀ i, h (D.x i) = y i := ⟨_, D.cocycle_foxDerivative_dotProduct o h⟩
  obtain ⟨R, R0, hR⟩ := (isCompact_range ch.1).isBounded.exists_pos_norm_le
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℚ_[p] R
  let h' (g : S.H S.v) : ℤ_[p] := ⟨h g / t, (norm_div _ _).trans_le (div_le_one_of_le₀ ((hR _ ⟨g, rfl⟩).trans ht.le) (norm_nonneg t))⟩
  obtain ⟨F, hF⟩ := S.wide (Pi.mulSingle S.v ⟨.mk' (fun g => .ofAdd (h' g)) fun a b =>
    PadicInt.ext (show h _ / t = h a / t + h b / t by rw [ch.2, one_mul, add_div]), (ch.1.div_const t).subtype_mk _⟩)
  let w (k : Fin m) : ℚ_[p] := (F (S.π _ (B.g k))).toAdd * t
  refine ⟨w, funext fun i => (B.ind (fun a => f w a = (F a).toAdd * t) (isClosed_eq (cf w) ((c F).mul_const t)) (by simp [f])
    (fun k a h => by rw [mf, gf, h]; simp [w, add_mul]) (D.x i)).trans ?_⟩
  rw [hF, Pi.mulSingle_eq_same, ← e]; exact div_mul_cancel₀ _ (norm_pos_iff.1 (R0.trans ht))

variable (S) in
theorem exists_dual : ∃ B : Dual S (2 * S.a S.v + 1), ∀ k, ¬ IsOfFinOrder (S.eps (S.π _ (B.g k))) := by
  obtain ⟨m, ⟨B⟩⟩ : ∃ m, Nonempty (Dual S m) := by
    let N := (S.π S.v).toMonoidHom.range
    have := IsFiniteZpModule.subgroup N (isCompact_range (S.π S.v).continuous).isClosed
    let π : S.H S.v →ₜ* N := ⟨(S.π S.v).toMonoidHom.rangeRestrict, (S.π S.v).continuous.subtype_mk _⟩
    obtain ⟨m, g, h⟩ := exists_torusBasis N
    obtain ⟨g, rfl⟩ := (show Function.Surjective π from MonoidHom.rangeRestrict_surjective _).comp_left g
    choose f a b using h.free
    choose F hF using fun k => S.wide (Pi.mulSingle S.v ((f k).comp π))
    refine ⟨m, ⟨g, F, fun k l => ?_, fun x => map_mem_closure (f := N.subtype) continuous_subtype_val (h.dense (π x))
      fun a m => by
        have := Subgroup.mem_map_of_mem N.subtype m; rwa [MonoidHom.map_closure, ← Set.range_comp] at this⟩⟩
    rw [hF, Pi.mulSingle_eq_same]; split_ifs with e; exacts [e ▸ a k, b k l (Ne.symm e)]
  rw [← B.card]
  obtain ⟨i, hi⟩ : ∃ k, ¬ IsOfFinOrder (S.eps (S.π _ (B.g k))) := by
    by_contra! h
    obtain ⟨N, N0, e⟩ := (IsOfFinOrder.pi h).exists_pow_eq_one
    exact N0.ne' (eps_pow S fun g => congrArg Units.val (B.ind (S.eps · ^ N = 1) (isClosed_eq (by fun_prop) continuous_const) (by simp)
      (fun k a h => by rw [map_mul, mul_pow, h, mul_one]; exact congrFun e k) g))
  classical
  let c (k : Fin m) : ℕ := if IsOfFinOrder (S.eps (S.π _ (B.g k))) then 1 else 0
  have c0 : c i = 0 := if_neg hi
  refine ⟨⟨fun k => B.g k * B.g i ^ c k, fun k => if k = i then B.F i * (∏ j, B.F j ^ c j)⁻¹ else B.F k, fun k l => ?_,
    fun x => closure_mono ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun k => ?_)) (B.dense x)⟩, fun k => ?_⟩
  · have e (a : S.G) : (B.F i * (∏ j, B.F j ^ c j)⁻¹) a = B.F i a * (∏ j, (B.F j ^ c j) a)⁻¹ :=
      congrArg (B.F i a * ·⁻¹) (map_prod (MonoidHom.mk' (fun F : S.G →ₜ* Multiplicative ℤ_[p] => F a) fun _ _ => rfl) _ _)
    by_cases h : k = i
    · simp only [h, if_true, e]; simp [B.dual, Finset.sum_add_distrib, c0]
    · simp [h, B.dual]
  · refine (mul_mem_cancel_right (pow_mem (x := S.π _ (B.g i)) ?_ (c k))).1 ?_ <;> apply Subgroup.subset_closure
    exacts [⟨i, by simp [c0]⟩, ⟨k, by simp⟩]
  · simp only [c]; split_ifs with h
    exacts [fun e => hi (by simpa only [map_mul, pow_one, inv_mul_cancel_left] using h.inv.mul e), by rwa [pow_zero, mul_one]]

def Dual.t (B : Dual S m) (χ₀ χ : S.X) (k : Fin m) : C := χ (S.π _ (B.g k)) - χ₀ (S.π _ (B.g k))

variable {i : ν} (P : BallNeighbourhood χ₀)

theorem Dual.expand (B : Dual S m) (h : S.Special i χ₀) (μ : Meas p C (S.H S.v)) (z : μ.int (fun g => (S.eps (S.π _ g) : C)) = 0) :
    ∃ q : S.X → Fin m → C, (∀ k, P.Reg (q · k)) ∧ (∀ χ ∈ P.U, μ.int (tw₀ (S.v, i) χ) = q χ ⬝ᵥ B.t χ₀ χ) ∧
    ∀ k, q χ₀ k * χ₀ (S.π _ (B.g k)) = μ.int fun g => S.eps (S.π _ g) * algebraMap ℚ_[p] C (B.F k (S.π _ g)).toAdd := by
  have := Module.punctured_nhds_neBot ℚ_[p] C 0
  obtain ⟨q, a, e⟩ := exists_div (f := fun χ => μ.int (tw₀ (S.v, i) χ)) B.free P.pos P.lt P.mem
    (hol_int μ ((isChar₀ (S.v, i) 1).cont.congr fun _ => one_mul _) _ P.aff) fun χ _ e => (congrArg μ.int (funext fun g => by
      rw [← h.eq, ← B.ind (fun a => χ a = χ₀ a) (isClosed_eq χ.continuous χ₀.continuous) (by simp) (by simp [e]) g]; rfl)).trans z
  refine ⟨fun χ k => q k χ, fun k => .of_approx (a k), e, fun k => ?_⟩
  obtain ⟨η, ev, t⟩ := exists_path B.free P.pos P.lt P.mem k
  refine tendsto_nhds_unique ((t _ (a k)).mul_const _) (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm'
    (ev.mono fun x ⟨x0, m, b, e1, e2⟩ => le_of_mul_le_mul_right ?_ (norm_pos_iff.2 x0)) (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)))
  have c : Continuous fun a => algebraMap ℚ_[p] C (B.F k a).toAdd := (continuous_algebraMap ℚ_[p] C).comp (continuous_subtype_val.comp (B.F k).continuous)
  have c1 := (isChar₀ (S.v, i) (χ₀ * η x)).cont
  have c2 := (isChar S.v S.eps).cont
  have c3 := c2.fun_mul (c.comp' (map_continuous (S.π S.v)))
  have := μ.norm_le ((c1.fun_sub c2).fun_sub (c3.mul_const x)) (mul_self_nonneg ‖x‖) fun g => by
    refine le_trans (congrArg _ ?_).le ((norm_mul_le_of_le (norm_eq_one S.eps (S.π _ g)).le (B.ind
      (fun a => ‖η x a - 1 - algebraMap ℚ_[p] C (B.F k a).toAdd * x‖ ≤ ‖x‖ * ‖x‖)
      (isClosed_le (((continuous_val _).sub continuous_const).sub (c.mul_const x)).norm continuous_const) (by simp [mul_self_nonneg]) (fun l a h => ?_) g)).trans_eq (one_mul _))
    · simp [tw₀, ← h.eq]; ring
    rcases eq_or_ne l k with rfl | ne
    · exact Pow.add_le h (norm_mul_le_of_le (b a trivial) (le_refl ‖x‖)) (by simp [e1, B.dual]; ring)
    · simpa [e2 l ne, B.dual, ne.symm] using h
  rw [μ.sub (c1.fun_sub c2) (c3.mul_const x), μ.sub c1 c2, μ.mul_const c3, z, e _ m, Fintype.sum_eq_single k fun l n => by simp [e2 l n]] at this
  rw [← norm_mul]; exact le_trans (congrArg _ (by simp [e1]; ring)).le this

theorem eventually_mem_zariski : ∀ᶠ χ in P.ballZariskiNhds, χ ∈ P.U := ⟨_, .const 1, one_ne_zero, fun _ h _ => h⟩

theorem Dual.regular (B : Dual S m) (cl : χ₀ ∈ S.clean) (seq : ∀ k, ∀ᶠ n in atTop, B.t χ₀ (S.seq χ₀ n) k ≠ 0) (s : Finset _) (f : Fin m → S.X → C)
    (r : ∀ k, P.Reg (f k)) (l) (hl : l ∉ s) (h : ∀ᶠ χ in P.ballZariskiNhds, χ ∈ S.gen → (∀ k, B.t χ₀ χ k ≠ 0) → f l χ * B.t χ₀ χ l = ∑ k ∈ s, f k χ * B.t χ₀ χ k) :
    ∃ q : _ → S.X → C, (∀ k, P.Reg (q k)) ∧ ∀ᶠ χ in P.ballZariskiNhds, f l χ = ∑ k ∈ s, q k χ * B.t χ₀ χ k := by
  have ht (k) : Hol (B.t χ₀ · k) := (Hol.apply _).sub (.const _)
  obtain ⟨a, aa, a0, ae⟩ := ((r l).mul (.of_hol (ht l))).sub (.sum s fun k _ => (r k).mul (.of_hol (ht k)))
  obtain ⟨b, ab, b0, af⟩ := r l
  obtain ⟨c, ac, c0, h⟩ := h
  obtain ⟨n, m, gen, t0, c1⟩ := ((seq_mem P).and ((seq_gen cl).and ((eventually_all.2 seq).and ((tendsto_approx P ac).eventually_ne c0)))).exists
  let Q : BallNeighbourhood (S.seq χ₀ n) := { P with mem := m }
  have g : ∀ᶠ χ in Q.ballZariskiNhds, χ ∈ S.gen := (eventually_clean gen.1 Q).and (eventually_all.2 fun u => eventually_all.2 fun σ =>
    ((Set.finite_Icc _ _).subset fun k (h : k ∈ {k : ℤ | |k| ≤ S.top + 1}) => abs_le.1 h).eventually_all.2 fun k h =>
      ((BallNeighbourhood.Reg.of_hol ((S.hol_w u σ).sub (.const (k : C)))).ne (sub_ne_zero.2 (gen.2 u σ k h))).mono fun _ => sub_ne_zero.1)
  obtain ⟨d, ad, d0, h⟩ := (eventually_all.2 fun k => (BallNeighbourhood.Reg.of_hol (ht k)).ne (t0 k)).mp (g.mp ⟨c, ac, c1, h⟩)
  have z := ae.eq_zero_of_mul ad P.pos m d0 fun χ m n => smul_eq_zero_of_right _ (sub_eq_zero.2 (h χ m n))
  obtain ⟨q, aq, e⟩ := exists_div_of_ne B.free P.pos P.lt P.mem (aa.mul P.aff af) hl fun χ m e ne => by
    have := z χ m; dsimp only at this
    rw [Finset.sum_eq_zero fun k h => by simp [t, e k h], smul_eq_mul] at this
    exact mul_right_cancel₀ (b := B.t χ₀ χ l) (sub_ne_zero.2 ne) (by rw [smul_eq_mul]; linear_combination b χ * this)
  have u := BallNeighbourhood.Reg.of_approx (aa.mul P.aff ab)
  refine ⟨_, fun k => (u.inv (mul_ne_zero a0 b0)).mul (.of_approx (aq k)), ?_⟩
  filter_upwards [eventually_mem_zariski P, u.ne (mul_ne_zero a0 b0)] with χ m ne
  simp only [mul_assoc, ← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ ne]; exact e χ m

theorem Dual.exists_matrix (B : Dual S (n + 1)) (h : S.Special i χ₀) (D : FoxCalculus₃.Pres p n fun g => (S.eps (S.π S.v g) : C)) {o} (ne : (S.eps (S.π _ (D.x o)) : C) ≠ 1) :
    ∃ a b : S.X → Matrix (Fin (n + 1)) (Fin (n + 1)) C, (∀ j k, P.Reg (a · j k)) ∧ (∀ j k, P.Reg (b · j k)) ∧
      ∀ᶠ χ in P.ballZariskiNhds, b χ * a χ = 1 ∧ D.rel (tw₀ (S.v, i) χ) ∘ o.succAbove = a χ *ᵥ B.t χ₀ χ := by
  have ε := isChar S.v S.eps
  choose q r e d using fun j => B.expand P h (D.r (o.succAbove j)) (congrFun ((D.rel_eq_zero ε).2 rfl) _)
  have det (a : S.X → Matrix (Fin (n + 1)) (Fin (n + 1)) C) (r : ∀ j k, P.Reg (a · j k)) : P.Reg fun χ => (a χ).det :=
    BallNeighbourhood.Reg.congr (of fun j k => (⟨_, r j k⟩ : P.regularFunctions₂ C)).det.2 (.of_forall fun χ => ((Pi.evalRingHom _ χ).comp (P.regularFunctions₂ C).subtype).map_det _)
  let a (χ : S.X) := of (q · χ)
  have a0 : (a χ₀).det ≠ 0 := fun z => by
    obtain ⟨v, v0, z⟩ := exists_mulVec_eq_zero_iff.2 z
    have c (k) : Continuous fun g => S.eps (S.π S.v g) * algebraMap ℚ_[p] C (B.F k (S.π _ g)).toAdd :=
      ε.cont.mul ((continuous_algebraMap ℚ_[p] C).comp (continuous_subtype_val.comp ((B.F k).comp (S.π S.v)).continuous))
    have c' (k) := (c k).mul_const ((χ₀ (S.π _ (B.g k)) : C)⁻¹ * v k)
    have := D.nondeg ⟨ε, ε, continuous_finsetSum .univ fun k _ => c' k, fun a b => by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by simp; ring⟩ ne
      fun j => (Meas.sum _ _ c').trans (Eq.trans (Finset.sum_congr rfl fun k _ => by rw [Meas.mul_const _ (c k), ← d]; simp [mul_assoc, a]) (congrFun z j))
    exact v0 (funext fun k => by simpa [B.dual, apply_ite fun x : ℤ_[p] => (x : ℚ_[p])] using this (B.g k))
  refine ⟨a, fun χ => (a χ)⁻¹, r, fun j k => ?_, ((eventually_mem_zariski P).and ((det a r).ne a0)).mono fun χ h => ⟨nonsing_inv_mul _ h.2.isUnit, funext fun j => e j χ h.1⟩⟩
  simp only [inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv]
  exact ((det a r).inv a0).smul (det _ fun x y => by simp only [updateRow_apply]; split_ifs; exacts [.const _, r x y])

theorem coll' (h : S.Special i χ₀) : ∃ K : S.Coll i P, ∀ χ ∈ S.gen, ∃ k, K.t k χ ≠ 0 := by
  obtain ⟨D⟩ := pres S S.v
  obtain ⟨B, inf⟩ := exists_dual S
  have seq (k) : ∀ᶠ n in atTop, B.t χ₀ (S.seq χ₀ n) k ≠ 0 := .of_forall fun n e => inf k (isOfFinOrder_iff_pow_eq_one.2
    ⟨p ^ n, Nat.pos_of_neZero _, Units.ext (by simpa [Dual.t, Site.seq, sub_eq_zero] using e)⟩)
  have ch := isChar₀ (S.v, i)
  let d (χ : S.X) (g : S.H S.v) := tw₀ (S.v, i) χ g - 1
  have rd (g) : P.Reg (d · g) := .of_hol (((Hol.apply (C := C) (S.π S.v g)).mul (.const (S.ψ₀ (S.v, i) g))).sub (.const _))
  have cb (χ : S.X) := D.fox_dotProduct_of_cocycle (c := d χ) (ch χ) (ch χ).cob
  have d0 : d χ₀ (S.base S.v) ≠ 0 := base_ne h.clean (S.v, i)
  obtain ⟨o, d1⟩ : ∃ o, d χ₀ (D.x o) ≠ 0 := by contrapose! d0; rw [← (cb χ₀).2]; simp [dotProduct, d0]
  obtain ⟨a, b, ra, rb, inv⟩ := B.exists_matrix P h D (o := o) (h.eq _ ▸ sub_ne_zero.1 d1)
  let β (χ : S.X) : (S.H S.v → C) →ₗ[C] Fin (2 * S.a S.v + 1) → C := .pi fun j =>
    LinearMap.proj (R := C) (φ := fun _ => C) (D.x (o.succAbove j)) - (d χ (D.x (o.succAbove j)) * (d χ (D.x o))⁻¹) • .proj (D.x o)
  have eβ (χ c j) : β χ c j = c (D.x (o.succAbove j)) - d χ (D.x (o.succAbove j)) * (d χ (D.x o))⁻¹ * c (D.x o) := rfl
  have dot {χ} (ne : d χ (D.x o) ≠ 0) (c) (v : _ → C) : v ∘ o.succAbove ⬝ᵥ β χ c = v ⬝ᵥ c ∘ D.x - v ⬝ᵥ d χ ∘ D.x * (d χ (D.x o))⁻¹ * c (D.x o) := by
    simp [dotProduct, Fin.sum_univ_succAbove _ o, eβ, mul_sub, add_mul, Finset.sum_mul, mul_assoc, ne]
  obtain ⟨α, rα, eα⟩ : ∃ α : _ → S.X → (S.H S.v → C) →ₗ[C] C, (∀ k, P.Form (α k)) ∧ ∀ k χ c, α k χ c = (β χ c ᵥ* a χ) k :=
    ⟨_, fun k => IsForm.sum .univ fun j _ => ((BallNeighbourhood.Form.proj (D.x (o.succAbove j))).sub ((BallNeighbourhood.Form.proj (D.x o)).smul
      ((rd (D.x (o.succAbove j))).mul ((rd _).inv d1)))).smul (ra j k), fun k χ c => (LinearMap.sum_apply _ _ _).trans (dotProduct_comm (a χ · k) (β χ c))⟩
  have rel : ∀ᶠ χ in P.ballZariskiNhds, ∀ c, ∑ k, B.t χ₀ χ k * α k χ c = D.rel (tw₀ (S.v, i) χ) ⬝ᵥ c ∘ D.x := by
    filter_upwards [inv, (rd _).ne d1] with χ e ne c
    simp only [eα]; rw [← dotProduct, dotProduct_comm, ← dotProduct_mulVec, ← e.2, dotProduct_comm, dot ne, (cb χ).1]; simp
  have ru (g j) : P.Reg fun χ => D.foxDerivative₃ (tw₀ (S.v, i) χ) g j := .of_hol (hol_int (D.u g j) ((ch 1).cont.congr fun _ => one_mul _))
  have gen (χ : S.X) (m : χ ∈ S.gen) : ∃ k, B.t χ₀ χ k ≠ 0 := by
    obtain ⟨g, ne⟩ := GeneralAt.ne (b := (S.v, i)) (m.2 S.v)
    contrapose! ne; simp only [Dual.t, sub_eq_zero, Units.val_inj] at ne
    rw [B.ind (fun a => χ a = χ₀ a) (isClosed_eq χ.continuous χ₀.continuous) (by simp) (by simp [ne]) g, h.eq]
  refine ⟨⟨fun k χ => B.t χ₀ χ k, α, fun k χ g => (b χ *ᵥ (D.foxDerivative₃ (tw₀ (S.v, i) χ) g - (d χ g * (d χ (S.base S.v))⁻¹) • D.foxDerivative₃ (tw₀ (S.v, i) χ) (S.base S.v)) ∘ o.succAbove) k,
    fun k => .of_hol ((Hol.apply _).sub (.const _)), rα, fun k g => reg_dot (rb k) fun j => (ru g _).sub (((rd g).mul ((rd _).inv d0)).mul (ru _ _)),
    fun _ => sub_self _, ?_, fun k l => ?_, fun j x hx => ?_, seq, B.regular P h.clean seq⟩, gen⟩
  · filter_upwards [inv, rel, (rd _).ne d0, (rd _).ne d1] with χ e rel n0 n1 c m
    have z := D.fox_dotProduct_of_cocycle (ch χ) ⟨m.1, m.2.2⟩
    refine ⟨funext fun g => ?_, (rel c).trans z.1⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eα]
    rw [← dotProduct, dotProduct_mulVec, vecMul_vecMul, mul_eq_one_comm.1 e.1, vecMul_one, dotProduct_comm, dot n1]
    simp [z.2, (cb χ).2, m.2.1, n0]
  · let v (χ : S.X) (k j) := algebraMap C A (b χ k j)
    let r (χ : S.X) := D.rel (tw (S.v, i) χ) ∘ o.succAbove
    let y (χ : S.X) := (r χ ⬝ᵥ v χ l) • v χ k - (r χ ⬝ᵥ v χ k) • v χ l
    have rv (k j) : P.Reg (v · k j) := (rb k j).map (algebraMapCLM C A)
    have rr (k) : P.Reg fun χ => r χ ⬝ᵥ v χ k := reg_dot (fun _ => reg_int (S.v, i) _) (rv k)
    obtain ⟨c, hc, rc⟩ : ∃ c : S.X → S.H S.v → A, (∀ χ, IsCharCocycle (tw (S.v, i) χ) (c χ) ∧ ∀ j, c χ (D.x j) = o.insertNth (α := fun _ => A) 0 (y χ) j) ∧ ∀ g, P.Reg (c · g) := by
      refine ⟨_, fun χ => D.cocycle_foxDerivative_dotProduct (isChar_tw (S.v, i) χ) (Eq.trans (b := r χ ⬝ᵥ y χ) (by simp [dotProduct, Fin.sum_univ_succAbove _ o, r]) (by simp [y, mul_comm])),
        fun g => reg_dot (fun _ => reg_int (S.v, i) _) ?_⟩
      simp only [Fin.forall_iff_succAbove o, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact ⟨.const _, fun j => ((rr l).mul (rv k j)).sub ((rr k).mul (rv l j))⟩
    have rA (g) : P.Reg (tw (S.v, i) · g - 1) := .of_hol (((Hol.apply (C := C) (S.π S.v g)).smul (.const (S.ψ (S.v, i) g : A))).sub (.const _))
    obtain ⟨ri, e⟩ := reg_inverse (rA (S.base S.v)) (by rwa [map_sub, map_one, r_tw])
    refine ⟨fun χ g => c χ g - Ring.inverse (tw (S.v, i) χ (S.base S.v) - 1) * (tw (S.v, i) χ g - 1) * c χ (S.base S.v),
      ⟨fun g => (rc g).sub ((ri.mul (rA g)).mul (rc _)), e.mono fun χ e => show _ ∈ coc (S.base S.v) (tw (S.v, i) χ) from
        ⟨(hc χ).1.1.sub (((isChar_tw (S.v, i) χ).cob.1.const_mul _).mul_const _), by simp [e], fun a b => by
          simp only [(hc χ).1.2]; rw [(isChar_tw (S.v, i) χ).mul]; ring⟩⟩, ?_⟩
    filter_upwards [inv, (rd _).ne d1] with χ e ne j
    have t (k) : 𝗋 (r χ ⬝ᵥ v χ k) = B.t χ₀ χ k := by
      rw [← one_mulVec (B.t χ₀ χ), ← e.1, ← mulVec_mulVec, ← e.2, ← red_rel (S.v, i) D]; simp [mulVec, dotProduct, r, v, mul_comm]
    have dA (g) : 𝗋 (tw (S.v, i) χ g) - 1 = d χ g := by rw [r_tw]
    rw [eα, show β χ _ = B.t χ₀ χ l • b χ k - B.t χ₀ χ k • b χ l from funext fun j => ?_, sub_vecMul, smul_vecMul, smul_vecMul,
      ← mul_apply_eq_vecMul, ← mul_apply_eq_vecMul, e.1]
    · simp [Matrix.one_apply, eq_comm]
    · simp [-r_tw, eβ, (hc χ).2, y, t, dA]; simp only [v, AlgHom.commutes, Algebra.algebraMap_self_apply]; field_simp; ring
  have co (χ : S.X) : IsCorner p (tw₀ (S.v, i) χ) (tw₀ (S.v, j) χ) fun g : S.H S.v => χ (S.π S.v g) * x g :=
    ⟨ch χ, isChar₀ (S.v, j) χ, (isChar S.v χ).cont.mul hx.cont, fun a b => by simp [tw₀, hx.mul]; ring⟩
  obtain ⟨ξ, rξ, eξ⟩ : ∃ ξ : S.X → (S.H S.v → C) →ₗ[C] C, P.Form ξ ∧ ∀ χ k, ξ χ k = -(D.rel (fun g => χ (S.π S.v g) * x g) ⬝ᵥ k ∘ D.x) :=
    ⟨_, IsForm.sum .univ fun l _ => (BallNeighbourhood.Form.proj (D.x l)).smul (BallNeighbourhood.Reg.of_hol (hol_int (D.r l) hx.cont)).neg, by simp [dotProduct, Pres.rel]⟩
  refine ⟨ξ, rξ, rel.mono fun χ rel k m e l => ?_, fun k m z => ?_⟩
  · rw [rel, eξ]; exact eq_neg_of_add_eq_zero_left (D.of_lifts (co χ) ⟨m.1, m.2.2⟩ l.cont fun a b => by simp only [l.mul, tw₀]; ring)
  obtain ⟨e, c, l⟩ := D.exists_lifts (co χ₀) ⟨m.1, m.2.2⟩ (by rwa [eξ, neg_eq_zero] at z)
  exact ⟨fun g => e g - d χ₀ g * (e (S.base S.v) / d χ₀ (S.base S.v)), c.sub ((ch χ₀).cob.1.mul_const _), by simp [mul_div_cancel₀ _ d0], fun a b => by
    simp only [l, (show IsCharCocycle _ (d χ₀) from (ch χ₀).cob).2, tw₀]; ring⟩

theorem coll (h : S.Special i χ₀) : Nonempty (S.Coll i P) := (coll' P h).nonempty

end ArtinSoluble.L.Crys.Site.Loc
