import Gln.GaussianModel.AllRanks.Chart.Decay.Thick
import Gln.GaussianModel.AllRanks.Limit.MultilinearExtension
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries

noncomputable section

namespace Grand.Tube

open 𝔸 Limit Ample
open Matrix hiding vec single
open Test (columns toComplex transform cellPoint)

variable {n : ℕ} [HasField n] {P ι κ : Type} [Setting n P] [Fintype κ] {R T : ι → ℝ} {M : ι → ℕ} [∀ i, NeZero (M i)] {ε : ℝ}

variable (P) in
def product {N : Window} (χ : κ → AtomicBall n N → ℝ) (Ψ : Test (Fin n × κ) ℂ) : Class P :=
  extension (fun φ => ∏ a, cls fun p : P => half (χ a) (φ a) (chain p)) Ψ

variable (P) in
theorem linearAt_half {χ : ∀ i, AtomicBall n (.sym (M i)) → ℝ} (h : Basic R (fun i => .sym (M i)) χ) :
    ∃ b : ι → ℝ, Bounded R b ∧ ∀ᶠ l in .atTop, ∀ i, LinearAt (fun φ => cls fun p : P => half (χ i) φ (chain p)) (M i) l (b i) := by
  obtain ⟨r, C, -, k⟩ := linearAt_cls P
  obtain ⟨l, b, a, t⟩ := h.tameLE_half P r
  have f {i} {φ : Test (Fin n) ℝ} (d : φ.level ∣ M i) : (Window.sym (M i)).Fits φ := Window.fits_of_level d d
  exact ⟨_, (Bounded.const C).mul (a.abs.rpow (inv_root_pos P).le), (Filter.eventually_ge_atTop l).mono fun _ e i => (k (abs_nonneg _)
    (fun φ ψ a b p => half_add (f a) (f b) (h.converges_half i p (f a)) (h.converges_half i p (f b))) (fun _ _ _ _ => half_smul ..) fun φ d =>
      ⟨tame_iff.2 fun k => let ⟨_, _, _, t⟩ := h.tameLE_half P k; ⟨_, t i φ (f d)⟩,
        (t i φ (f d)).mono (mul_le_mul_of_nonneg_right (le_abs_self _) (φ.seminorm_nonneg l))⟩).mono e le_rfl⟩

section

variable [Nonempty κ] {χ : κ → ∀ i, AtomicBall n (.sym (M i)) → ℝ} (P) (h : ∀ a, Basic R (fun i => .sym (M i)) (χ a))

include h

theorem multiAt_half : ∃ l, ∃ b : ι → ℝ, Bounded R b ∧ ∀ i, MultiAt (fun φ : κ → _ => ∏ a, cls fun p : P => half (χ a i) (φ a) (chain p)) (M i) l (b i) := by
  choose b u v using fun a => linearAt_half P (h a)
  exact (Filter.eventually_all.2 v).exists.imp fun l v => ⟨_, .prod fun a _ => u a, fun i => LinearAt.prod (v · i)⟩

theorem linearAt_product (i) : ∃ l A, LinearAt (product P (χ · i)) (M i) l A := by
  obtain ⟨_, _, -, m⟩ := multiAt_half P h
  obtain ⟨k, _, g⟩ := (m i).grows (NeZero.ne _)
  obtain ⟨l, _, -, k⟩ := linearAt_waveSum P (Fin n × κ) ℂ k
  exact ⟨l, _, k g⟩

theorem bounded_product {Ψ : ι → Test (Fin n × κ) ℂ} (d : ∀ i, (Ψ i).level ∣ M i) (b : ∀ l, Bounded R fun i => (Ψ i).seminorm l) :
    Bounded R fun i => product P (χ · i) (Ψ i) := by
  obtain ⟨l, _, a, m⟩ := multiAt_half P h
  obtain ⟨_, C, -, g⟩ := MultiAt.exists_grows P (Fin n) κ ℝ l
  exact bounded_waveSum (fun i => g (NeZero.ne _) (m i)) d ((h (Classical.arbitrary κ)).size.of_nonneg (fun _ => by positivity) fun i => den_le_size (.sym (M i)))
    ((Bounded.const C).mul a) b

theorem product_columns {i} {φ : κ → Test (Fin n) ℝ} (d : ∀ a, (φ a).level ∣ M i) :
    product P (χ · i) (columns fun a => toComplex (φ a)) = ∏ a, cls fun p : P => half (χ a i) (φ a) (chain p) := by
  obtain ⟨_, _, -, m⟩ := multiAt_half P h
  rw [show (columns fun a => toComplex (φ a)) = toComplex (columns φ) by ext; simp]
  exact (waveSum_toComplex _).trans ((m i).extension_columns (NeZero.ne _) d)

theorem product_transform {i} {θ : κ → Test (Fin n) ℝ} (d : ∀ a, (θ a).level ∣ M i) :
    product P (χ · i) (transform (columns fun a => toComplex (θ a))) = ∏ a, cls fun p : P => half (χ a i) (θ a).mirror (chain p) := by
  classical
  obtain ⟨_, _, L⟩ := linearAt_product P h i
  let φ (a) (s : Bool) := Test.map (bif s then Complex.imCLM else Complex.reCLM) (transform (toComplex (θ a)))
  have l (a s) : (φ a s).level ∣ M i := (Test.level_map_dvd ..).trans ((Test.level_transform_dvd _).trans ((Test.level_map_dvd ..).trans (d a)))
  have e (a) : transform (toComplex (θ a)) = ∑ s, (bif s then Complex.I else 1) • toComplex (φ a s) := by ext; simp [φ, Complex.ext_iff]
  have l' (s : κ → Bool) := Test.level_columns_dvd (φ := fun a => toComplex (φ a (s a))) fun a => (Test.level_map_dvd ..).trans (l a _)
  rw [Test.transform_columns, funext e, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ]
  rw [L.map_sum fun s => (Test.level_smul_dvd ..).trans (l' s)]
  simp only [L.map_smul _ (l' _), product_columns P h fun a => l a _, ← Finset.prod_smul]
  refine (Fintype.prod_sum fun a s => (bif s then Complex.I else 1) • cls fun p : P => half (χ a i) (φ a s) (chain p)).symm.trans (Finset.prod_congr rfl fun a _ => ?_)
  have z : (φ a true).mirror.mirror = (0 : ℝ) • 0 := by ext; simp [Test.mirror_mirror, φ, ← Test.conj_transform]
  have o (c) : half (χ a i) (φ a true) c = 0 := by rw [← half_mirror_mirror (l a true), z, half_smul, zero_mul]
  simp only [Fintype.sum_bool, o, cls_zero, smul_zero, zero_add, Bool.cond_false, one_smul]
  rfl

end

variable (R M) in
structure Steady (Ψ : ι → Test (Fin n × κ) ℂ) : Prop where
  level (i) : (Ψ i).level ∣ M i
  size : ∃ C : ℕ, ∀ l, ∃ A, ∀ i, (Ψ i).seminorm l ≤ A * big (R i) ^ C

variable {Ψ : ι → Test (Fin n × κ) ℂ}

theorem Steady.dual (h : Steady R M Ψ) (hM : Bounded R fun i => (M i : ℝ)) : Steady R M fun i => (transform (Ψ i)).reflect := by
  obtain ⟨C, s⟩ := h.size
  obtain ⟨D, hD⟩ := (hM.pow (Fintype.card (Fin n × κ))).exists_le
  refine ⟨fun i => (Test.level_reflect_dvd _).trans ((Test.level_transform_dvd _).trans (h.level i)), D + C, fun k => ?_⟩
  obtain ⟨l, B, o, t⟩ := Test.seminorm_transform_le (Fin n × κ) ℂ k
  obtain ⟨A, s⟩ := s l
  refine ⟨B * A, fun i => ?_⟩
  have := (Ψ i).seminorm_nonneg l
  have := big_pos (R i)
  grw [Test.seminorm_reflect_le, t, Nat.le_of_dvd (NeZero.pos _) (h.level i), hD, s]
  apply le_of_eq; ring

namespace Tiles

variable (τ : Tiles (Fin n) κ ε)

def factor {M : ℕ} (j : τ.J) (y : Fin n × κ → ZMod (M ^ 2)) (a : κ) : Test (Fin n) ℝ := Test.cell (τ.fn j a) (cellPoint (M : ℚ)⁻¹ fun i => y (i, a)) M

theorem level_factor {M : ℕ} [NeZero M] (j) (y : Fin n × κ → ZMod (M ^ 2)) (a) : (τ.factor j y a).level ∣ M :=
  Test.level_cell_dvd _ (Window.inCell_lift (N := .sym M) _).mem dvd_rfl

theorem negligible (s : Steady R M Ψ) (hM : Bounded R fun i => (M i : ℝ)) (hT : Bounded T R) (T0 : ∀ i, 0 ≤ T i) {u : κ → ι → Test (Fin n) ℝ → P → ℝ}
    (tame : ∀ a (I : Type) (S : I → ℝ) (e : I → ι) (θ : I → Test (Fin n) ℝ), (Bounded S fun k => R (e k)) → (∀ k, (θ k).level ∣ M (e k)) →
      (∀ l, Bounded S fun k => (θ k).gauge l) → BoundedTame S fun k => u a (e k) (θ k))
    {F : ι → Test (Fin n × κ) ℂ → Class P} (lin : ∀ i, ∃ l A, LinearAt (F i) (M i) l A)
    (val : ∀ i (θ : κ → Test (Fin n) ℝ), (∀ a, (θ a).level ∣ M i) → F i (columns fun a => toComplex (θ a)) = ∏ a, cls (u a i (θ a)))
    (l : ℕ) (A : ℝ) {b : ι → ℝ} (hb : Bounded R b)
    (small : ∀ i j (y : Fin n × κ → ZMod (M i ^ 2)), τ.coeff j ((Ψ i).slice (cellPoint (M i : ℚ)⁻¹ y)) ≠ 0 → max A (4 * τ.scale j ^ 2) ≤ T i →
      ∀ K, (∀ a, (τ.factor j y a).gauge l ≤ K) → ∀ p, ∃ a, |u a i (τ.factor j y a) p| ≤ b i * K * Real.exp (-T i / 4) * z p) :
    Negligible R fun i => F i (Ψ i) := by
  classical
  let I := Σ x : ι × τ.J, Fin n × κ → ZMod (M x.1 ^ 2)
  let X (x : ι × τ.J) := max |R x.1| |τ.scale x.2|
  let c (q : I) := τ.coeff q.1.2 ((Ψ q.1.1).slice (cellPoint (M q.1.1 : ℚ)⁻¹ q.2))
  have XR : Bounded X fun x => R x.1 := Bounded.self.of_abs_le fun _ => le_max_left ..
  have XS : Bounded X fun x => τ.scale x.2 := Bounded.self.of_abs_le fun _ => le_max_right ..
  have up {f : ι → ℝ} (h : Bounded R f) : Bounded (fun q : I => X q.1) fun q => f q.1.1 := ((h.comp _).trans XR).comp Sigma.fst
  have g (a l) : Bounded (fun q : I => X q.1) fun q => (τ.factor q.1.2 q.2 a).gauge l :=
    (((up hM).pow l).mul ((((τ.bounded a l).comp _).trans XS).comp Sigma.fst)).of_nonneg (fun _ => Test.gauge_nonneg ..)
      fun q => Test.gauge_le (τ.level_factor ..) (NeZero.ne _) (Test.seminorm_cell_le ..)
  have t (a) := tame a I _ _ _ (up .self) (fun q => τ.level_factor q.1.2 q.2 a) (g a)
  obtain ⟨C, hC⟩ := s.size
  have c₁ : Negligible (fun q : I => τ.scale q.1.2) fun q => ‖c q‖ / big (R q.1.1) ^ C := fun K => by
    obtain ⟨l, B, h⟩ := τ.decay K
    obtain ⟨A, k⟩ := hC l
    refine ⟨|B| * A, fun q => ?_⟩
    have := big_pos (R q.1.1)
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity), mul_assoc]
    exact (h ..).trans (mul_le_mul (le_abs_self B) ((Test.size_le_seminorm ..).trans (k _)) (Schwartz.size_nonneg ..) (abs_nonneg B))
  have c₂ (q : I) : ‖c q‖ ≤ ‖c q‖ / big (R q.1.1) ^ C * big (R q.1.1) ^ C := (div_mul_cancel₀ _ (pow_pos (big_pos _) C).ne').ge
  have r := up (Bounded.self.big.pow C)
  have key : Negligible (fun q : I => X q.1) fun q => c q • ∏ a, cls (u a q.1.1 (τ.factor q.1.2 q.2 a)) := by
    refine .by_cases (fun q => max A (4 * τ.scale q.1.2 ^ 2) ≤ T q.1.1) (.by_cases (fun q => c q.1 = 0) (Negligible.zero.congr fun q => by simp [q.2]) ?_) ?_
    · let I' := {q : {q : I // max A (4 * τ.scale q.1.2 ^ 2) ≤ T q.1.1} // c q ≠ 0}
      let e (q : I') := q.1.1
      have w : Bounded (fun q : I' => T (e q).1.1) fun q => X (e q).1 := (hT.comp _).abs.max <| ((Bounded.const 1).add .self).of_nonneg (fun _ => abs_nonneg _)
        fun q => by nlinarith [le_of_max_le_right q.1.2, sq_abs (τ.scale q.1.1.1.2), sq_nonneg (|τ.scale q.1.1.1.2| - 1)]
      obtain ⟨Z, hZ⟩ := (tame_z (P := P)).exists_size
      have v := ((((up hb).mul (.sum (s := .univ) fun a _ => g a l)).comp e).mul_negligible (negligible_exp_neg (c := 4⁻¹) w (fun _ => T0 _) (by norm_num))).abs.mul_bounded (.const Z)
      refine (((((c₁.bounded.trans (XS.comp _)).mul r).of_le c₂).comp e).smul_negligible (negligible_prod_cls (fun a => (t a).comp e)
        (fun a => ⟨_, v, fun _ _ m => Set.mem_ofPred.1 m⟩) fun q p => ?_))
      refine (small _ _ _ q.2 q.1.2 _ (fun a => Finset.single_le_sum (f := fun a => (τ.factor (e q).1.2 (e q).2 a).gauge l) (fun _ _ => Test.gauge_nonneg ..)
        (Finset.mem_univ a)) p).imp fun a h => h.trans ?_
      rw [mul_assoc _ Z, inv_mul_eq_div, ← neg_div]
      exact mul_le_mul (le_abs_self _) (le_of_abs_le (hZ p)) (Chain.z_nonneg _) (abs_nonneg _)
    let I' := {q : I // ¬max A (4 * τ.scale q.1.2 ^ 2) ≤ T q.1.1}
    have w : Bounded (fun q : I' => τ.scale q.1.1.2) fun q => X q.1.1 := ((hT.comp _).trans
      (((Bounded.const A).max ((Bounded.const 4).mul (Bounded.self.pow 2))).of_nonneg (fun _ => T0 _) fun q : I' => le_of_not_ge q.2)).abs.max Bounded.self.abs
    exact ((((c₁.comp _).trans w).mul_bounded (r.comp _)).of_le fun q => c₂ q.1).smul_bounded (.prod fun a _ => (t a).cls.comp _)
  have f := Negligible.sum_many (R := X) (f := fun x y => c ⟨x, y⟩ • ∏ a, cls (u a x.1 (τ.factor x.2 y a)))
    (((((hM.comp _).trans XR).pow 2).pow (n * Fintype.card κ)).congr (by simp)) key
  refine (Negligible.tsum (f := fun i j => ∑ y, c ⟨(i, j), y⟩ • ∏ a, cls (u a i (τ.factor j y a))) τ.counted f XR XS).congr fun i => ?_
  obtain ⟨_, _, L⟩ := lin i
  refine ((L.hasSum (τ.sums (s.level i))).prod_fiberwise fun j => (hasSum_fintype _).congr_fun fun y => ?_).tsum_eq
  exact (L.map_smul _ (Test.level_columns_dvd fun a => (Test.level_map_dvd ..).trans (τ.level_factor j y a))).trans (congrArg _ (val i _ (τ.level_factor j y)))

variable {τ} {M : ℕ} [NeZero M] {j : τ.J} {y : Fin n × κ → ZMod (M ^ 2)} {T : ℝ} {Θ : Test (Fin n × κ) ℂ} {I : Type} {A : I → Matrix (Fin n) (Fin n) ℤ}
omit [HasField n]

theorem of_factor {a ξ} (z : τ.factor j y a ξ ≠ 0) : τ.fn j a (real ξ) ≠ 0 ∧ (Window.sym M).InCell (finite ξ) fun i => y (i, a) := by
  classical
  exact (ite_ne_right_iff.1 ((Test.cell_apply _ _ (NeZero.ne (M : ℚ)) ξ).symm.trans_ne z)).symm

theorem onCells (l : 4 * τ.scale j ^ 2 ≤ T) : OnCells (M := M) T (τ.factor j y) fun a i => y (i, a) :=
  fun _ _ z => (of_factor z).imp_left fun z => by grw [τ.norm_le z, l]

theorem independent {ℓ : Fin 2 → ℕ} (prime : ∀ i, (ℓ i).Prime) (ne : ℓ 0 ≠ ℓ 1) (d : Θ.level ∣ M) 
    (h : ∀ i X, Θ.mat X ≠ 0 → ∀ {w}, Chain.IsLocal (ℓ i) w → (∀ k, ((A k).map Int.cast *ᵥ w) ᵥ* X.map Prod.snd = 0) → w = 0)
    (z : τ.coeff j (Θ.slice (cellPoint (M : ℚ)⁻¹ y)) ≠ 0) : Independent (M := M) A fun a i => y (i, a) := fun p => by
  obtain ⟨k, e⟩ : ∃ k, ℓ k ≠ p := (ne.ne_or_ne p).elim (⟨0, ·⟩) (⟨1, ·⟩)
  obtain ⟨X, z, -⟩ := τ.meets z
  have := Fact.mk (prime k)
  refine ⟨_, e, this, fun w ⟨i, v⟩ => ?_⟩
  by_contra! o
  choose ξ m o using o
  have per := (Test.hasLevel_iff.2 ⟨NeZero.ne M, d⟩).periodic (x := vec X fun q => ξ q.2 q.1) (y := vec X (cellPoint (M : ℚ)⁻¹ y)) rfl
    (mem_lattice.2 fun q => mem_lattice.1 (m q.2) q.1)
  refine v (single_injective (ℓ k) (.trans (congrFun (h k (of fun i a => (X (i, a), ξ a i)) (fun e => z (per.symm.trans e))
    (w := fun i => single (ℓ k) (ev (ℓ k) (w i))) (tendsto_pi_nhds.2 fun i => ?_) fun b => funext fun a => ?_) i) (map_zero _).symm))
  · refine (((continuous_single (ℓ k)).tendsto' _ 0 (by rw [zero_mul, map_zero])).comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const (ev (ℓ k) (w i)))).congr fun j => ?_
    rw [Pi.smul_apply, nsmul_eq_mul, mul_single, map_natCast, Nat.cast_pow]; rfl
  · refine .trans ?_ ((congrArg (single (ℓ k)) (o a b)).trans (map_zero _))
    simp only [vecMul, mulVec, dotProduct, map_sum, map_mul (ev (ℓ k)), ← mul_single]
    simp only [mul_comm (ξ a _)]; rfl

theorem transverse {C : ℝ} {τ : Tiles (Fin n) κ (2 * (n + 1) * C)⁻¹} {j} (o : 0 < C)
    (h : ∀ X, Θ.mat X ≠ 0 → ∀ e, ∃ i, max ‖e‖ ‖ofInt (A i) *ᵥ e‖ ≤ C * ‖(ofInt (A i) *ᵥ e) ᵥ* X.map Prod.fst‖)
    (z : τ.coeff j (Θ.slice (cellPoint (M : ℚ)⁻¹ y)) ≠ 0) (l : n * (2 * C) ^ 2 ≤ T) : Transverse A T (τ.factor j y) := fun x w => by
  obtain ⟨X, z, m⟩ := τ.meets z
  obtain ⟨i, k⟩ := h (of fun i a => (X (i, a), cellPoint (M : ℚ)⁻¹ y (i, a))) z x
  refine exists_comm.2 ⟨i, ?_⟩
  generalize ofInt (A i) *ᵥ x = e at k ⊢
  obtain ⟨hx, he⟩ := max_le_iff.1 (le_refl (max ‖x‖ ‖e‖))
  generalize max ‖x‖ ‖e‖ = s at k hx he
  have p := (norm_pos_iff.2 w).trans_le hx
  obtain ⟨a, k⟩ := not_forall.1 (mt (pi_norm_lt_iff (by positivity)).2 ((div_le_iff₀' o).2 k).not_gt)
  replace k : s / C ≤ |e ⬝ᵥ fun i => X (i, a)| := not_lt.1 k
  refine ⟨a, fun ξ z => ?_⟩
  have u : |e ⬝ᵥ (fun i => X (i, a)) - e ⬝ᵥ real ξ| ≤ (n + 1) * (s * (2 * (n + 1) * C)⁻¹) := by
    rw [← dotProduct_sub]
    refine (norm_sum_le_of_le (E := ℝ) _ fun i _ => norm_mul_le_of_le ((norm_le_pi_norm e i).trans he) ((PiLp.norm_apply_le _ i).trans (τ.near (m a) (of_factor z).1))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr; linarith
  rw [show (n + 1) * (s * (2 * (n + 1) * C)⁻¹) = s / C / 2 by field_simp] at u
  have v : ‖x‖ ≤ 2 * |e ⬝ᵥ real ξ| * C := hx.trans ((div_le_iff₀ o).1 (by linarith [abs_sub_abs_le_abs_sub (e ⬝ᵥ fun i => X (i, a)) (e ⬝ᵥ real ξ)]))
  refine (le_of_abs_le (norm_sum_le_of_le (E := ℝ) .univ fun i _ => norm_mul_le_of_le ((norm_le_pi_norm x i).trans v) ((norm_le_pi_norm x i).trans v))).trans ?_
  grw [← l, dotProduct_comm _ e, ← sq_abs (e ⬝ᵥ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  apply le_of_eq; ring

end Tiles

end Grand.Tube
