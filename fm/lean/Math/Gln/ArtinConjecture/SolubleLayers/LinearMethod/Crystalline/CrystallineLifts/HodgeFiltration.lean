import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.Devissage
set_option linter.unusedSectionVars false
open TensorProduct Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
variable {k A B G ν : Type} [NormedField k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Module.Finite k A] [Fintype ν] [DecidableEq ν] [Group G] [TopologicalSpace G] [R : Aug k A]

variable (k B G ν) in
structure Fund where
  σ : G → B →ₐ[k] B
  σ_mul : ∀ g h x, σ (g * h) x = σ g (σ h x)
  χ : ν → G →ₜ* kˣ
  (E P Cr : Subalgebra k B)
  le : E ≤ Cr
  σE : ∀ g, ∀ x ∈ E, σ g x ∈ E
  σP : ∀ g, ∀ x ∈ P, σ g x ∈ P
  surj : ∀ x, ∃ b ∈ E, b - x ∈ P
  const : ∀ x ∈ E, x ∈ P → ∃ a : k, x = a • 1
  cont : ∀ f : G → k, (f · • (1 : B)) ∈ Submodule.span k {w | ∃ j x y, w = fun g => (χ j g : k) • (x * σ g y)} → Continuous f
  nontrivial : Nontrivial B

variable (k B) in
def inc : Matrix ν ν A →ₐ[A] Matrix ν ν (A ⊗[k] B) := (Algebra.ofId A _).mapMatrix
theorem inc_apply (M : Matrix ν ν A) (i j) : inc k B M i j = algebraMap _ _ (M i j) := rfl
theorem inc_mul (M : Matrix ν ν A) (Y i j) : (inc k B M * Y : Matrix ν ν _) i j = ∑ l, M i l • (Y : Matrix ν ν (A ⊗[k] B)) l j := by
  simp only [mul_apply, inc_apply, Algebra.smul_def]
theorem inc_diag (d : ν → A) : inc k B (diagonal d) = diagonal fun i => algebraMap _ _ (d i) := diagonal_map (map_zero _)
theorem diag_mul (d : ν → A) (Y : Matrix ν ν (A ⊗[k] B)) (i j) : (inc k B (diagonal d) * Y) i j = d i • Y i j := by
  rw [inc_diag, diagonal_mul, Algebra.smul_def]
theorem mul_diag (d : ν → A) (Y : Matrix ν ν (A ⊗[k] B)) (i j) : (Y * inc k B (diagonal d)) i j = d j • Y i j := by
  rw [inc_diag, mul_diagonal, Algebra.smul_def, mul_comm]
theorem inc_mem {S} (M : Matrix ν ν A) : inc k B M ∈ (tensorSubalgebra A S).matrix := fun _ _ => (tensorSubalgebra A S).algebraMap_mem _
theorem rd_mapMatrix_smul_eq_zero {ϑ} (h : R.r ϑ = 0) (Y : Matrix ν ν (A ⊗[k] B)) : rd.mapMatrix (ϑ • Y) = 0 := by ext; simp [h]

namespace Fund
variable (F : Fund k B G ν) {U V V₀ : G → Matrix ν ν A} {Y W : Matrix ν ν (A ⊗[k] B)} {S : Subalgebra k B} {ϑ : A}

def act (g : G) : Matrix ν ν (A ⊗[k] B) →ₐ[A] Matrix ν ν (A ⊗[k] B) := (tm A (F.σ g)).mapMatrix
theorem act_apply (g i j) : F.act g Y i j = tm A (F.σ g) (Y i j) := rfl
@[simp] theorem act_inc (g) (M : Matrix ν ν A) : F.act g (inc k B M) = inc k B M := ext fun _ _ => AlgHom.commutes (tm A _) _
theorem act_mul (g h) : F.act (g * h) Y = F.act g (F.act h Y) := by
  ext i j; simp only [act_apply]; induction Y i j <;> simp [F.σ_mul, *]

variable (A) in
def seed (g : G) : Matrix ν ν A := diagonal fun i => algebraMap k A (F.χ i g)

variable (S U V Y) in
structure Iso : Prop where
  mem : Y ∈ (tensorSubalgebra A S).matrix
  red : rd.mapMatrix Y = 1
  eq : ∀ g, inc k B (U g) * F.act g Y = Y * inc k B (V g)

variable (U) in
def Const : Prop := ∃ W, F.Iso U (F.seed A) W F.Cr

variable (U) in
structure Rep : Prop where
  mul : ∀ g h, U (g * h) = U g * U h
  cont : ∀ (μ : A →ₗ[k] k) i j, Continuous fun g => μ (U g i j)
  red : ∀ g, R.r.mapMatrix (U g) = diagonal fun i => (F.χ i g : k)

def ExponentialImage (i j : ν) : Submodule k (G → k) where
  carrier := {x | ∃ b ∈ F.E, ∃ z, b - z ∈ F.P ∧ ∀ g, (F.χ i g : k) • F.σ g z = (F.χ j g : k) • z ∧ (F.χ j g : k) • b - (F.χ i g : k) • F.σ g b = x g • 1}
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  add_mem' := fun ⟨b, m, z, n, h⟩ ⟨b', m', z', n', h'⟩ => ⟨_, add_mem m m', z + z', by rw [add_sub_add_comm]; exact add_mem n n', fun g =>
    ⟨by simp [(h g).1, (h' g).1], by rw [Pi.add_apply, add_smul, ← (h g).2, ← (h' g).2, map_add]; module⟩⟩
  smul_mem' a _ := fun ⟨b, m, z, n, h⟩ => ⟨_, F.E.smul_mem m a, a • z, by rw [← smul_sub]; exact F.P.smul_mem n a, fun g =>
    ⟨by rw [map_smul, smul_comm, (h g).1, smul_comm], by rw [Pi.smul_apply, smul_assoc, ← (h g).2, map_smul]; module⟩⟩

variable {F}

theorem Rep.entry (h : F.Rep U) (g i j) : R.r (U g i j) = if i = j then (F.χ i g : k) else 0 := congrFun₂ (h.red g) i j
theorem Rep.det (h : F.Rep U) (g) : R.r (U g).det = ∏ i, (F.χ i g : k) := by rw [AlgHom.map_det, h.red, det_diagonal]
theorem Rep.unit (h : F.Rep U) (g) : IsUnit (U g).det := r_unit (k := k) (by simp [h.det, Finset.prod_eq_zero_iff])

theorem Iso.trans (a : F.Iso U V Y S) (b : F.Iso V V₀ W S) : F.Iso U V₀ (Y * W) S :=
  ⟨mul_mem a.1 b.1, by rw [map_mul, a.2, b.2, mul_one], fun g => by rw [map_mul, ← mul_assoc, a.3, mul_assoc, b.3, mul_assoc]⟩

theorem Iso.const (a : F.Iso U V Y F.E) : F.Const V → F.Const U := fun ⟨_, b⟩ => ⟨_, .trans ⟨fun i j μ => F.le (a.1 i j μ), a.2, a.3⟩ b⟩

theorem Const.rep : F.Const U → F.Rep U := by
  rintro ⟨W, -, r, e⟩
  have := F.nontrivial
  obtain ⟨W', a, b⟩ := isUnit_iff_exists.1 (isUnit_of_rd_mapMatrix_eq_one r)
  refine ⟨fun g h => ?_, fun μ i j => F.cont _ ?_, fun g => ?_⟩
  · have : inc k B (U (g * h)) = inc k B (U g * U h) := ((isUnit_of_rd_mapMatrix_eq_one r).map (F.act (g * h))).mul_right_cancel <| by
      rw [e, map_mul, act_mul, mul_assoc, ← F.act_inc g (U h), ← map_mul, e, map_mul, ← mul_assoc, e, act_inc, mul_assoc, ← map_mul]
      simp [seed]
    exact ext fun i j => Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k B).injective (congrFun₂ this i j)
  · have : (fun g => μ (U g i j) • (1 : B)) = ∑ l, fun g => (F.χ l g : k) • co μ (W i l * tm A (F.σ g) (W' l j)) := funext fun g => by
      have := congrArg (fun M => co μ ((M * F.act g W' : Matrix ν ν _) i j)) (e g)
      rw [mul_assoc, ← map_mul, a, map_one, mul_one, mul_apply] at this
      simpa [seed, mul_diag, inc_apply, act_apply] using this
    rw [this]
    refine sum_mem fun l _ => ?_
    induction W i l with
    | zero => simpa using! zero_mem _
    | add _ _ a b => simpa [add_mul] using! add_mem a b
    | tmul a x => induction W' l j with
      | zero => simpa using! zero_mem _
      | add _ _ a b => simpa [mul_add] using! add_mem a b
      | tmul b y => exact Submodule.subset_span ⟨l, μ (a * b) • x, y, by simp⟩
  · have r (i j) : rd (W i j) = if i = j then 1 else 0 := congrFun₂ r i j
    ext i j
    have := congrArg rd (congrFun₂ (e g) i j)
    refine smul_left_injective k (one_ne_zero' B) ?_
    by_cases h : i = j <;> simpa [seed, mul_diag, inc_mul, act_apply, r, h] using this

theorem nil_smul {T : Type} [Ring T] [Algebra A T] (h : R.r ϑ = 0) (x : T) : IsNilpotent (ϑ • x) := (R.nil ϑ h).imp fun _ h => by simp [smul_pow, h]

theorem solve (h : R.r ϑ = 0) (w w' : Matrix ν ν (A ⊗[k] B)) {b₀ : ν → ν → B} (m : ∀ i j, b₀ i j ∈ F.E) (n : ∀ i j, b₀ i j - rd (w i j) ∈ F.P) :
    ∃ b ∈ (tensorSubalgebra A F.E).matrix, (∀ i j, rd (b i j) = b₀ i j) ∧ b - w - ϑ • (b * w') ∈ (tensorSubalgebra A F.P).matrix := by
  obtain ⟨s, hs⟩ : ∃ s : B →ₗ[k] B, ∀ x, s x ∈ F.E ∧ s x - x ∈ F.P := by
    obtain ⟨s, h⟩ := Module.projective_lifting_property (F.P.toSubmodule.mkQ ∘ₗ F.E.toSubmodule.subtype) F.P.toSubmodule.mkQ <| by
      rintro ⟨x⟩; obtain ⟨b, m, h⟩ := F.surj x; exact ⟨⟨b, m⟩, (Submodule.Quotient.eq _).2 h⟩
    exact ⟨F.E.toSubmodule.subtype ∘ₗ s, fun x => ⟨(s x).2, (Submodule.Quotient.eq F.P.toSubmodule).1 (LinearMap.congr_fun h x)⟩⟩
  have c (μ x) : co μ (s.baseChange A x) = s (co μ x) := by induction x <;> simp [*]
  have d (x) : rd (s.baseChange A x) = s (rd x) := by induction x <;> simp [*]
  obtain ⟨b, e⟩ := ((Module.End.isUnit_iff _).1 (nil_smul (T := Module.End A _) h ((s.baseChange A).mapMatrix ∘ₗ .mulRight A w')).isUnit_one_sub).2
    (of fun i j => 1 ⊗ₜ (b₀ i j - s (rd (w i j))) + s.baseChange A (w i j))
  replace e (i j) : b i j = 1 ⊗ₜ (b₀ i j - s (rd (w i j))) + s.baseChange A ((w + ϑ • (b * w')) i j) := by
    simpa [sub_eq_iff_eq_add, add_assoc] using congrFun₂ e i j
  refine ⟨b, fun i j μ => ?_, fun i j => by rw [e]; simp [d, h], fun i j μ => ?_⟩
  · rw [e, map_add, c]; exact add_mem (F.E.smul_mem (sub_mem (m i j) (hs _).1) _) (hs _).1
  · rw [sub_sub, Matrix.sub_apply, e, map_sub, map_add, c, add_sub_assoc, ← sub_sub_sub_cancel_right (b₀ i j) _ (rd (w i j))]
    exact add_mem (F.P.smul_mem (sub_mem (n i j) (hs _).2) _) (hs _).2

theorem Const.core (hV : F.Const V) (h : R.r ϑ = 0) (n : Matrix ν ν A) (hn : ∀ g, V g * n = n * V g) {x : ν → ν → G → k} (hx : ∀ i j, x i j ∈ F.ExponentialImage i j) :
    ∃ b ∈ (tensorSubalgebra A F.E).matrix, ∀ g, ∃ c : Matrix ν ν A, (∀ i j, R.r (c i j) = x i j g) ∧
      inc k B c * (1 + ϑ • (inc k B n * F.act g b)) = b * inc k B (V g) - inc k B (V g) * F.act g b := by
  have := F.nontrivial
  choose b₀ m z mz ez eb using hx
  obtain ⟨w, rw, ew⟩ : ∃ w, rd.mapMatrix w = of z ∧ ∀ g, inc k B (V g) * F.act g w = w * inc k B (V g) := by
    obtain ⟨W, -, r, e⟩ := hV
    let Z : Matrix ν ν (A ⊗[k] B) := of fun i j => 1 ⊗ₜ z i j
    obtain ⟨w, (hw : w * W = _)⟩ := (IsUnit.isUnit_iff_mulRight_bijective.1 (isUnit_of_rd_mapMatrix_eq_one r)).2 (W * Z)
    refine ⟨w, ?_, fun g => ((isUnit_of_rd_mapMatrix_eq_one r).map (F.act g)).mul_right_cancel ?_⟩
    · rw [← mul_one (rd.mapMatrix w), ← r, ← map_mul, hw, map_mul, r, one_mul]; ext; simp [Z]
    rw [mul_assoc, ← map_mul, hw, map_mul, ← mul_assoc, mul_assoc w, e, ← mul_assoc, hw, mul_assoc, mul_assoc]
    congr 1; ext i j
    simp only [seed, diag_mul, mul_diag, act_apply, Z, of_apply, tensorMap_tmul₃, algebraMap_smul, ← tmul_smul, ez]
  obtain ⟨b, mb, rb, mq⟩ := solve h w (inc k B n * w) m fun i j => (show rd (w i j) = z i j from congrFun₂ rw i j) ▸ mz i j
  refine ⟨b, mb, fun g => ?_⟩
  have ex {S : Subalgebra k B} (st : ∀ x ∈ S, F.σ g x ∈ S) {b} (m : b ∈ (tensorSubalgebra A S).matrix) : ∃ c ∈ (tensorSubalgebra A S).matrix,
      c * (1 + ϑ • (inc k B n * F.act g b)) = b * inc k B (V g) - inc k B (V g) * F.act g b := by
    have m' : F.act g b ∈ (tensorSubalgebra A S).matrix := fun i j μ => by rw [act_apply, coord_tensorMap]; exact st _ (m i j μ)
    obtain ⟨y, my, -, e⟩ := exists_inv _ (add_mem (one_mem _) (Subalgebra.smul_mem _ (mul_mem (inc_mem n) m') ϑ)) (by simpa using nil_smul h _)
    exact ⟨_, mul_mem (sub_mem (mul_mem m (inc_mem (V g))) (mul_mem (inc_mem (V g)) m')) my, by rw [mul_assoc, e, mul_one]⟩
  obtain ⟨c, mc, e⟩ := ex (F.σE g) mb
  obtain ⟨c', mc', e'⟩ := ex (F.σP g) mq
  obtain rfl : c = c' := (nil_smul h _).isUnit_one_add.mul_right_cancel <| .trans (by
    have e := congrArg (· * (1 - ϑ • (inc k B n * F.act g w))) e
    have : inc k B (V g) * (inc k B n * F.act g w) = inc k B n * (w * inc k B (V g)) := by rw [← mul_assoc, ← map_mul, hn, map_mul, mul_assoc, ew]
    simp only [map_sub, map_smul, map_mul, act_inc, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_one, this, ew] at e ⊢
    linear_combination (norm := module) e) e'.symm
  have (i j : ν) : ∃ a, algebraMap A _ a = c i j := co_ind _ (fun y => ∃ a, algebraMap A _ a = y)
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, map_add ..⟩) fun a μ => by
      obtain ⟨t, e⟩ := F.const _ (mc i j μ) (mc' i j μ)
      exact ⟨t • a, by rw [e]; exact smul_tmul ..⟩
  choose a ha using this
  obtain rfl : inc k B (of a) = c := ext ha
  refine ⟨of a, fun i j => smul_left_injective k (one_ne_zero' B) (.trans ?_ (eb i j g)), e⟩
  rw [mul_add, mul_one, mul_smul_comm] at e
  simpa [h, mul_apply, inc_apply, act_apply, rb, hV.rep.entry] using congrArg rd (congrFun₂ e i j)

theorem Const.modify (hV : F.Const V₀) (h : R.r ϑ = 0) {e₁ e₂ : Matrix ν ν A} (h₁ : ∀ g, V g * e₁ = e₁ * V₀ g) (h₂ : ∀ g, e₂ * V g = V₀ g * e₂)
    {x : ν → ν → G → k} (hx : ∀ i j, x i j ∈ F.ExponentialImage i j) : ∃ (b : _) (c : G → Matrix ν ν A), (∀ g i j, R.r (c g i j) = x i j g) ∧
      F.Iso (fun g => V g + ϑ • (e₁ * c g * e₂)) V (1 + ϑ • (inc k B e₁ * b * inc k B e₂)) F.E := by
  obtain ⟨b, m, H⟩ := hV.core h (e₂ * e₁) (fun g => by rw [← mul_assoc, ← h₂, mul_assoc, h₁, mul_assoc]) hx
  choose c r e using H
  refine ⟨b, c, r, add_mem (one_mem _) (Subalgebra.smul_mem _ (mul_mem (mul_mem (inc_mem _) m) (inc_mem _)) _),
    by rw [map_add, rd_mapMatrix_smul_eq_zero h, map_one, add_zero], fun g => ?_⟩
  have e := congrArg (inc k B e₁ * · * inc k B e₂) (e g)
  have a := congrArg (inc k B · * F.act g b * inc k B e₂) (h₁ g)
  have d := congrArg (inc k B e₁ * b * inc k B ·) (h₂ g)
  simp only [map_add, map_one, map_smul, map_mul, act_inc, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_one, one_mul] at e a d ⊢
  linear_combination (norm := module) ϑ • (e + a - d)

end Fund
end ArtinSoluble.L.Crys.CrystallineLifts
