import Gln.GaussianModel.AllRanks.Zeros.AdmissibleFunction
import Gln.GaussianModel.AllRanks.Chart.Cover

noncomputable section
namespace Grand.Zero
open Matrix Filter Topology 𝔸 Zeta Limit Tube Series
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
open scoped SchwartzMap
variable {n k r M : ℕ} {N : Window} {ι κ B B' : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup B'] [NormedSpace ℂ B'] {x y : Coord n}

theorem box_near {b : Box n} (h : x ∈ b) (h' : y ∈ b) : n * ‖x - y‖ * b.height ≤ 1 / 400 := by
  have := b.height_pos
  grw [norm_sub_le_norm_sub_add_norm_sub x b.center, norm_sub_rev b.center]
  linarith [Box.near h, Box.near h', b.slack_le]

theorem hasHeights_atlas [Finite κ] {e : ι → (atlas n).Index} (c : ι → κ) (inj : Function.Injective fun i => (e i, c i))
    (live : ∀ i, ∃ x : Coord n, x.Valid ∧ ((atlas n).box (e i)).ω x ≠ 0) : HasHeights (fun i => ((atlas n).box (e i)).height) fun i => ((atlas n).box (e i)).center := by
  have k := ((atlas n).counted.prod (T := fun p => ((atlas n).box p.1).height) (Counted.of_finite (S := fun _ : κ => 0)) .self (.const _)).comp inj
  refine ⟨k, ⟨_, .self, fun _ => (Box.center_le _).1⟩, 3, fun i γ R r h => ?_⟩
  obtain ⟨x, v, z⟩ := live i
  set b := (atlas n).box (e i)
  have m := b.mem_of_ne v z
  have q {x y} (a : x ∈ b) (c : y ∈ b) (t) : quad (x.act γ).Q t ≤ 2 * quad (y.act γ).Q t := by
    simp only [Coord.quad_act]; linarith [Box.quad_le a c (ofInt γ.1 *ᵥ t), c.1.nonneg (ofInt γ.1 *ᵥ t)]
  have := (atlas n).height_lt z ⟨h.1.of_le (v.act γ) one_le_two (q b.center_mem m) (q m b.center_mem), fun ξ => by
    have a := abs_dot_le (Coord.abs_q'_le (x - b.center)) ξ ξ
    have l := h.blur ξ
    have := mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by positivity) b.one_le).trans (box_near m b.center_mem)) (dot_nonneg ξ)
    rw [← quad, Coord.q'_sub, quad_sub, Fintype.card_fin] at a
    rw [Coord.q'_act] at l ⊢
    nlinarith [le_abs_self (quad x.q' ξ - quad b.center.q' ξ), dot_nonneg ξ]⟩
  rw [abs_of_pos b.height_pos]
  refine this.le.trans ?_
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul r r zero_le_two (by linarith)) (show 0 ≤ R by linarith)]

def StepMeetsChart (a : ℤ × Index n N) : Prop :=
  ∃ x : Coord n, x.Valid ∧ ((atlas n).box a.2.1).ω x ≠ 0 ∧ stepAt (a.1 + 1) (a.2.2.1.ball x).density ≠ stepAt a.1 (a.2.2.1.ball x).density

theorem bounds_of_step {j : ℤ} {Δ : ℝ} (h : stepAt (j + 1) Δ ≠ stepAt j Δ) : 25 / 26 * (11 / 10) ^ j < Δ ∧ Δ < 26 / 25 * (11 / 10) ^ (j + 1) := by
  have : (11 / 10 : ℝ) ^ j ≤ (11 / 10) ^ (j + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  constructor <;> refine not_le.1 fun l => h ?_
  · rw [stepAt_eq_one l, stepAt_eq_one (by linarith)]
  · rw [stepAt_eq_zero l, stepAt_eq_zero (by linarith)]

theorem StepMeetsChart.density {a : ℤ × Index n N} (h : StepMeetsChart a) : (11 / 10) ^ a.1 ≤ 2 * (Nat.card a.2.2.1.tors * ((atlas n).box a.2.1).center.density) ∧
    Nat.card a.2.2.1.tors * ((atlas n).box a.2.1).center.density ≤ 2 * (11 / 10) ^ a.1 := by
  obtain ⟨x, v, z, s⟩ := h
  have m := Box.mem_of_ne _ v z
  have := bounds_of_step s
  rw [Datum.density_ball _ (Box.proper m), zpow_add_one₀ (by norm_num)] at this
  have c := (Nat.card a.2.2.1.tors).cast_nonneg (α := ℝ)
  have p : (0 : ℝ) < (11 / 10) ^ a.1 := by positivity
  constructor <;> linarith [this.1, this.2, mul_le_mul_of_nonneg_left (Box.density_le m (Box.center_mem _)) c, mul_le_mul_of_nonneg_left (Box.density_le (Box.center_mem _) m) c]

theorem StepMeetsChart.density_le {a : ℤ × Index n N} (h : StepMeetsChart a) {j} (l : a.1 ≤ j) : ((atlas n).box a.2.1).center.density ≤ 2 * (11 / 10) ^ j :=
  (le_mul_of_one_le_left (Coord.density_pos (Box.center_le _).posDef).le (Nat.one_le_cast.2 Nat.card_pos)).trans (h.density.2.trans (by gcongr; norm_num))

theorem StepMeetsChart.le_density {a : ℤ × Index n N} (h : StepMeetsChart a) {j} (l : j ≤ a.1) : 1 ≤ 2 * N.size ^ n / (11 / 10) ^ j * ((atlas n).box a.2.1).center.density := by
  have := Coord.density_pos ((atlas n).box a.2.1).center_le.posDef
  rw [div_mul_eq_mul_div, one_le_div (by positivity), mul_assoc]
  exact (zpow_le_zpow_right₀ (by norm_num) l).trans (h.density.1.trans (by gcongr; exact mod_cast Datum.card_tors_le _))

theorem hasHeights_box_of_live {e : κ → ℤ × Index n N} (inj : e.Injective) (h : ∀ i, StepMeetsChart (e i)) :
    HasHeights (fun i => ((atlas n).box (e i).2.1).height) fun i => ((atlas n).box (e i).2.1).center := by
  refine hasHeights_atlas (fun i => ((e i).2.2, ((e i).1 : ZMod 20))) (fun a b q => ?_) fun i => (h i).imp fun _ h => ⟨h.1, h.2.1⟩
  have {a b} (u : (e a).2 = (e b).2) : (e a).1 < (e b).1 + 20 := (zpow_lt_zpow_iff_right₀ (a := (11 / 10 : ℝ)) (by norm_num)).1 <| by
    have l := (h a).density.1
    have p : (0 : ℝ) < (11 / 10) ^ (e b).1 := by positivity
    rw [u] at l
    rw [zpow_add₀ (by norm_num)]
    linarith [(h b).density.2]
  have u : (e a).2 = (e b).2 := Prod.ext congr($q.1) congr($q.2.1)
  have m := (ZMod.intCast_eq_intCast_iff_dvd_sub (e a).1 (e b).1 20).1 congr($q.2.2)
  exact inj (Prod.ext (by have p := this u; have := this u.symm; omega) u)

def push (L : B →L[ℂ] B') (φ : Test (Fin n × Fin k) B) : Test (Fin n × Fin k) B' := Test.map (L.restrictScalars ℝ) φ

@[simp] theorem mat_push (L : B →L[ℂ] B') (φ : Test (Fin n × Fin k) B) (X) : (push L φ).mat X = L (φ.mat X) := rfl

theorem level_push (L : B →L[ℂ] B') (φ : Test (Fin n × Fin k) B) : (push L φ).level ∣ φ.level := level_mapSlices (SchwartzMap.postcompCLM L).toLinearMap φ

variable [HasField n]

theorem straight_push (U : Chart n N) (L : B →L[ℂ] B') (φ : Test (Fin n × Fin k) B) : straight U (push L φ) = push L (straight U φ) := rfl

theorem theta_push [CompleteSpace B] (L : B →L[ℂ] B') (φ : Test (Fin n × Fin k) B) : theta (push L φ).mat = fun γ => L (theta φ.mat γ) := theta_map L φ

structure Family (φ : ℤ × ι → Test (Fin n × Fin k) B) : Prop where
  level : ∃ M ≠ 0, ∀ a, (φ a).level ∣ M
  sparse {κ : Type} {e : κ → ℤ × ι} (j) : e.Injective → (∀ a, (e a).1 ≤ j) → Sparse fun a => (φ (e a)).mat
  crowded {κ : Type} {e : κ → ℤ × ι} (j) : e.Injective → (∀ a, j ≤ (e a).1) → Crowded fun a => (φ (e a)).mat

theorem sparse_of_sparse_subtype {F : κ → Matrix (Fin n) (Fin k) 𝔸 → B} (p : κ → Prop) (z : ∀ a, ¬p a → ∀ X, F a X = 0) (h : Sparse fun a : {a // p a} => F a) : Sparse F :=
  h.extend Subtype.val_injective fun a m => z a fun h => m ⟨⟨a, h⟩, rfl⟩

theorem Uniform.family [NeZero M] [CompleteSpace B] {h : 3 ≤ (Window.sym M).size} {φ : ℤ × Index n (.sym M) → Test (Fin n × Fin k) B}
    (u : Uniform M (fun a => ((atlas n).box a.2.1).height) (fun a => ((atlas n).box a.2.1).center) φ)
    (z : ∀ a, φ a ≠ 0 → StepMeetsChart a ∧ OneLeg (.of h a.2) ∧ Regular (straight (.of h a.2) (φ a)).mat ∧ Regular (Test.fieldFourierTransform (straight (.of h a.2) (φ a))).mat) :
    Family fun a => straight (.of h a.2) (φ a) where
  level := ⟨_, mul_ne_zero (fieldLevel_ne_zero n) u.1, fun a => level_straight _ (u.level a)⟩
  sparse {_ e} _ i l := sparse_of_sparse_subtype (fun a => φ (e a) ≠ 0) (fun _ h _ => by rw [not_not.1 h]; rfl) <|
    (u.comp fun a : {a // φ (e a) ≠ 0} => e a).sparse (hasHeights_box_of_live (i.comp Subtype.val_injective) fun a => (z _ a.2).1) (acts_frame fun a => (z _ a.2).2.1)
      (fun a => (z _ a.2).2.2.1) fun a => (z _ a.2).1.density_le (l a)
  crowded {_ e} _ i l := Crowded.extend (e := Subtype.val (p := fun a => φ (e a) ≠ 0))
    ((u.comp fun a : {a // φ (e a) ≠ 0} => e a).crowded (hasHeights_box_of_live (i.comp Subtype.val_injective) fun a => (z _ a.2).1) (acts_frame fun a => (z _ a.2).2.1)
      (fun a => (z _ a.2).2.2.2) fun a => (z _ a.2).1.le_density (l a))
    Subtype.val_injective fun a m _ => by rw [not_not.1 fun h : φ (e a) ≠ 0 => m ⟨⟨a, h⟩, rfl⟩]; rfl

def SparseFaces (φ : ℤ × ι → Test (Fin n × Fin (k + 1)) B) : Prop :=
  ∀ {κ : Type} {e : κ → ℤ × ι} (j), e.Injective → (∀ a, (e a).1 ≤ j) → ∀ f, Sparse fun a => face f (φ (e a)).mat

theorem Uniform.sparseFaces [NeZero M] {h : 3 ≤ (Window.sym M).size} {φ : ℤ × Index n (.sym M) → Test (Fin n × Fin (k + 1)) B}
    (u : Uniform M (fun a => ((atlas n).box a.2.1).height) (fun a => ((atlas n).box a.2.1).center) φ)
    (z : ∀ a, φ a ≠ 0 → StepMeetsChart a ∧ OneLeg (.of h a.2) ∧
      ∀ v : Fin n → 𝔸, Regular fun X : Matrix (Fin n) (Fin k) 𝔸 => (straight (.of h a.2) (φ a)).mat (of fun a => Fin.snoc (X a) (v a))) :
    SparseFaces fun a => straight (.of h a.2) (φ a) :=
  fun {_ e} _ i l f => sparse_of_sparse_subtype (fun a => φ (e a) ≠ 0) (fun _ h _ => by simp [not_not.1 h, face, Test.mat]) <|
    (u.comp fun a : {a // φ (e a) ≠ 0} => e a).sparse_face (hasHeights_box_of_live (i.comp Subtype.val_injective) fun a => (z _ a.2).1) (acts_frame fun a => (z _ a.2).2.1)
      (fun a => (z _ a.2).2.2) (fun a => (z _ a.2).1.density_le (l a)) f

theorem Family.push [CompleteSpace B] {φ : ℤ × ι → Test (Fin n × Fin k) B} (h : Family φ) (L : B →L[ℂ] B') : Family fun a => push L (φ a) :=
  have b (a γ) : ‖theta (Zero.push L (φ a)).mat γ‖ ≤ ‖L‖₊ * ‖theta (φ a).mat γ‖ := theta_push L (φ a) ▸ L.le_opNorm _
  ⟨h.1.imp fun _ l => ⟨l.1, fun a => (level_push ..).trans (l.2 a)⟩, fun j i l => (h.2 j i l).mono _ fun _ => b _, fun j i l => (h.3 j i l).mono _ fun _ => b _⟩

theorem Sparse.continuous [CompleteSpace B] {φ : ι → Test (Fin n × Fin k) B} (h : Sparse (φ · |>.mat)) : Continuous (thetas (φ · |>.mat)) :=
  let ⟨K, _, s, h⟩ := Frequently.exists h
  continuous_thetas s (b := (size ·⁻¹ ^ K)) (by fun_prop) fun U γ m => h U γ m _ (le_size _)

theorem Crowded.continuous [CompleteSpace B] {φ : ι → Test (Fin n × Fin k) B} (h : Crowded (φ · |>.mat)) : Continuous (thetas (φ · |>.mat)) :=
  let ⟨K, _, s, h⟩ := Frequently.exists h
  continuous_thetas s (b := fun γ => size γ ^ K / detNorm γ ^ frank n) (.div (by fun_prop) (by fun_prop) fun γ => (pow_pos (detNorm_pos γ) _).ne') fun U γ m => h U γ m _ (le_size _)

section
omit [HasField n]

def HasSharp (b : Box n) : Prop := ∃ y ∈ b, y.q = 0 ∧ y.q' = 0

open Classical in
def anchor (b : Box n) : Matrix (Fin n) (Fin n) ℝ := if h : HasSharp b then h.choose.g else 0

theorem HasSharp.spec {b : Box n} (h : HasSharp b) : ∃ y ∈ b, y.q = 0 ∧ y.q' = 0 ∧ anchor b = y.g :=
  ⟨_, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2, by simp [anchor, h]⟩

theorem near_anchor [NeZero n] {b : Box n} (h : ¬HasSharp b) (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) : near r (anchor b) Φ = 0 := near_of_singular _ (by simp [anchor, h])

theorem HasSharp.isNear {b : Box n} (h : HasSharp b) (m : x ∈ b) : IsNear k (anchor b) x.g := by
  obtain ⟨y, h, q, q', e⟩ := h.spec
  have s := (Box.heightLE h).1
  refine e ▸ isNear_of_le (sharp_bounds s q q').1 fun t => ?_
  have a := abs_dot_le (Coord.abs_g_le (x - y)) ((x.g - y.g) *ᵥ t) t
  have l := s.lower t
  have c := box_near m h
  rw [Coord.g_sub, abs_of_nonneg (dot_nonneg _), Fintype.card_fin] at a
  rw [Coord.Q, q, q', quad_form_sharp] at l
  linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ n * ‖x - y‖ by positivity), mul_le_mul_of_nonneg_right c (dot_nonneg (y.g *ᵥ t)), dot_nonneg (y.g *ᵥ t),
    mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by positivity) b.one_le).trans c) (dot_nonneg ((x.g - y.g) *ᵥ t))]

theorem decays_anchor [NeZero n] (U : ι → Box n) (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) : Decays (U · |>.height) (U · |>.center) fun i => near r (anchor (U i)) Φ := by
  refine .of_subtype (HasSharp <| U ·) ?_ fun _ h => near_anchor h Φ
  choose y m q q' e using fun i : {i // HasSharp (U i)} => i.2.spec
  simp only [e]
  exact decays_near _ m q q' Φ

variable [NeZero M]

theorem uniform_mapSlices {H : ι → ℝ} {x : ι → Coord n} {T : ι → 𝓢(Euc (Fin n × Fin k), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin k), B)} (d : ι → Tube.Datum n (.sym M))
    {Ψ} (h : ∀ (d : Tube.Datum n (.sym M)) t, Decays H x (T · (cellSum d Ψ t))) : Uniform M H x fun i => mapSlices (T i) (pullTest (d i) Ψ) :=
  ⟨NeZero.ne M, fun _ => (level_mapSlices ..).trans (level_pullTest ..), .of_exists (fun a : _ × _ => (h a.1 a.2).comp Prod.fst) fun p =>
    (slice_pullTest_cases (d p.1) Ψ p.2).imp (fun e => by simp [e]) fun ⟨t, e⟩ => ⟨(d p.1, t), by simp [e]⟩⟩

end

variable [NeZero M]

def chartTest (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) : Test (Fin n × Fin k) (Jet 2 (Mat n)) := straight U (labelTest U.datum (anchor U.box) Ψ)

variable {U : Chart n (.sym M)} {Ψ : Test (Fin n × Fin k) ℂ} {ℓ : Fin 2 → ℕ}

omit [HasField n] in
theorem labelTest_apply (h : HasSharp U.box) (m : x ∈ U.box) (t y) :
    labelTest U.datum (anchor U.box) Ψ (𝔸.vec t y) (of.symm x.g) = pullTest U.datum Ψ (𝔸.vec (act k x.g t) y) :=
  near_apply ((pullTest U.datum Ψ).slice y) (h.isNear m) t

variable [CompleteSpace B]

theorem uniform_label (U : ι → Chart n (.sym M)) {L : ι → Jet 2 (Mat n) →L[ℂ] B} (b : Bounded (U · |>.height) L) (Ψ : Test (Fin n × Fin k) ℂ) :
    Uniform M (U · |>.height) (U · |>.box.center) fun i => push (L i) (labelTest (U i).datum (anchor (U i).box) Ψ) :=
  have := HasField.neZero n
  uniform_mapSlices (T := fun i => (SchwartzMap.postcompCLM (L i)).toLinearMap ∘ₗ nearMap 2 (anchor (U i).box)) _ fun _ _ => (decays_anchor _ _).map b

theorem regular_transform_label [NeZero k] (a : Admissible ℓ Ψ) (l : Ψ.level ∣ M) {L : Jet 2 (Mat n) →L[ℂ] B}
    (h : ∀ w : Jet 2 (Mat n), (∀ g : Mat n, (∀ a, Commute (of g * (U.frameIn ℝ).1) (multIn n ℝ a)) → w g = 0) → L w = 0) :
    Regular (Test.fieldFourierTransform (push L (chartTest U Ψ))).mat := fun X v p q => by
  rw [push, Test.fieldFourierTransform_map]
  exact h _ fun g c => regular_transform_jet a l _ c X v p q

end Grand.Zero
