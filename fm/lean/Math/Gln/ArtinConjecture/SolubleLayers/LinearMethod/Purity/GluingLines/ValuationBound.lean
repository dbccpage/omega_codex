import Gln.ArtinConjecture.SolubleLayers.GaussianForms.IntegralGauge
namespace ArtinSoluble.L.Purity₂.GluingLines.Null
open Matrix Lin
variable {K Γ σ m n q : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  [Fintype m] [Fintype n] [Fintype q] [DecidableEq m] [DecidableEq n] [DecidableEq q] (r : m → σ) (c : n → σ)

def gauge (d : σ → K) (G : Matrix n m K) : Matrix n m K := of fun a b => d (c a) * G a b / d (r b)

theorem det_gauge (d : σ → K) (G : Matrix n m K) (W : Matrix m n K) : (1 + W * gauge r c d G).det = (1 + gauge c r d⁻¹ W * G).det := by
  rw [show gauge r c d G = diagonal (d ∘ c) * G * diagonal (d ∘ r)⁻¹ by ext; simp [gauge, div_eq_mul_inv],
    show gauge c r d⁻¹ W = diagonal (d ∘ r)⁻¹ * W * diagonal (d ∘ c) by ext; simp [gauge], ← Matrix.mul_assoc, det_one_add_mul_comm]
  simp only [Matrix.mul_assoc]

theorem gauge_blk {d : σ → K} (h : ∀ s, d s ≠ 0) {w : Matrix m n K} (b : Blk r c w) : gauge c r d w = w := by
  ext i j; by_cases e : r i = c j <;> simp [gauge, e, h, b i j]

theorem gauge_sub (d : σ → K) (G H : Matrix n m K) : gauge r c d (G - H) = gauge r c d G - gauge r c d H := by ext; simp [gauge]; ring

theorem move {G : Matrix n m K} {w : Matrix m n K} (h : (1 + w * G).det ≠ 0) :
    ∃ H : Matrix n m K, ∀ W : Matrix m n K, (1 + W * G).det = (1 + w * G).det * (1 + (W - w) * H).det :=
  ⟨G * (1 + w * G)⁻¹, fun W => by
    rw [mul_comm (G := K), ← det_mul, add_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, Matrix.sub_mul]; simp⟩

def GaussianCovectorBound (b : Γ) (x : K) (G : Matrix n m K) : Prop := ∀ W : Matrix m n K, (∀ i j, v (W i j) ≤ 1) → v (x * (1 + W * G).det) ≤ b

variable {v} {b : Γ} {x : K} {G : Matrix n m K}

theorem le_of_int (hx : v x ≤ b) (h : ∀ i j, v (G i j) ≤ 1) : GaussianCovectorBound v b x G := fun W hW => by
  rw [map_mul, det_apply]
  refine mul_le_of_le_of_le_one hx (v.integer.sum_mem fun _ _ => v.integer.zsmul_mem (prod_mem fun i _ =>
    v.integer.add_mem ?_ (v.integer.sum_mem fun _ _ => v.integer.mul_mem (hW _ _) (h _ _))) _)
  rw [one_apply]; split <;> simp

theorem GaussianCovectorBound.gauge (h : GaussianCovectorBound v b x G) {d : σ → K} (e : ∀ s s', v (d s) ≤ v (d s')) : GaussianCovectorBound v b x (gauge r c d G) := fun W hW => by
  rw [det_gauge]
  refine h _ fun i j => ?_
  simpa [Null.gauge, mul_right_comm] using mul_le_one' (inv_mul_le_one_of_le₀ (e (c j) (r i)) zero_le') (hW i j)

theorem GaussianCovectorBound.minor (h : GaussianCovectorBound v b x G) (f : q → n) (g : q → m) : v (x * (G.submatrix f g).det) ≤ b := by
  let A (s t : Finset q) : Matrix q q K := of fun i j => (if i ∈ s then 0 else (1 : Matrix q q K) i j) + if i ∈ t then 0 else G (f i) (g j)
  suffices ∀ s t, v (x * (A s t).det) ≤ b by simpa [A, submatrix] using this .univ ∅
  intro s
  induction s using Finset.induction with
  | empty =>
    intro t
    have := h ((of fun a j => if a = g j then (1 : K) else 0) * of fun i a => if a = f i then if i ∈ t then (0 : K) else 1 else 0)
      fun i j => v.map_sum_le fun _ _ => by simp only [of_apply]; split_ifs <;> simp
    rw [Matrix.mul_assoc, det_one_add_mul_comm] at this
    convert this; ext i j; simp [A, mul_apply]
  | insert i s hi ih =>
    intro t
    have := det_updateRow_add (A s t) i (A (insert i s) t i) (A s (insert i t) i)
    replace : (A s t).det = (A (insert i s) t).det + (A s (insert i t)).det := by
      convert this <;> ext a j <;> by_cases e : a = i <;> simp [A, e, hi, add_comm]
    simpa [this, mul_add] using v.map_sub_le (ih t) (ih (insert i t))

variable (v G) in
theorem exists_max [Infinite K] : ∃ w₀ : Matrix m n K, ((∀ i j, w₀ i j ∈ ({0, 1} : Set K)) ∧ Blk r c w₀) ∧
    ∀ w : Matrix m n K, Blk r c w → (∀ i j, v (w i j) ≤ 1) → v (1 + w * G).det ≤ v (1 + w₀ * G).det := by
  obtain ⟨w₀, h₀, max⟩ := Set.exists_max_image {w : Matrix m n K | (∀ i j, w i j ∈ ({0, 1} : Set K)) ∧ Blk r c w} (fun w => v (1 + w * G).det)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.toFinite {0, 1}).subset fun _ h => h.1) ⟨0, by simp [Blk]⟩
  refine ⟨w₀, h₀, fun w bl le => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (m × n), ∀ i j, (i, j) ∉ s → w i j ∈ ({0, 1} : Set K) := ⟨.univ, by simp⟩
  induction s using Finset.induction generalizing w with
  | empty => exact max w ⟨by simpa using hs, bl⟩
  | insert a s _ ih =>
    obtain ⟨i, j⟩ := a
    by_cases e : r i = c j; swap
    · exact ih w bl le fun i' j' => by have := bl i j e; have := hs i' j'; clear ih max hs; grind
    obtain ⟨P, hP⟩ : ∃ P : K → Matrix m n K, ∀ u, P u = w + (u - w i j) • vecMulVec (Pi.single i 1) (Pi.single j 1) := ⟨_, fun _ => rfl⟩
    have ap (u a b) : P u a b = if a = i ∧ b = j then u else w a b := by
      by_cases e : a = i <;> by_cases e' : b = j <;> simp [hP, vecMulVec_apply, e, e']
    have key (u) (h : u ∈ ({0, 1} : Set K)) := ih (P u) (fun a b ne => by rw [ap, if_neg (by rintro ⟨rfl, rfl⟩; exact ne e), bl a b ne])
      (fun a b => by rw [ap]; obtain rfl | rfl := h <;> split <;> simp [le]) fun a b o => by
        rw [ap]; split_ifs with ne; exacts [h, hs a b (by simpa [o] using ne)]
    have : (1 + w * G).det = (1 + P 0 * G).det + ((1 + P 1 * G).det - (1 + P 0 * G).det) * w i j := by
      have := (IsForm.det 1 G).affine w
      simp only [one_mul] at this
      simp only [hP, this]; ring
    rw [this]
    exact v.map_add_le (key 0 (by simp)) ((v.map_mul _ _).trans_le (mul_le_of_le_of_le_one (v.map_sub_le (key 1 (by simp)) (key 0 (by simp))) (le i j)))

theorem null [Fintype σ] {I : Type} [Infinite I] {τ : I → K} (hτ : Pairwise fun i j => v (τ i - τ j) = 1) (A : Subring K) (hA : ∀ i, τ i ∈ A)
    (int : ∀ a ∈ A, v a ≤ 1) (h : ∀ w : Matrix m n K, Blk r c w → (∀ i j, w i j ∈ A) → v (x * (1 + w * G).det) ≤ b) :
    ∃ d : σ → K, (∀ s, d s ≠ 0) ∧ GaussianCovectorBound v b x (gauge r c d G) := by
  have : Infinite K := .of_injective τ fun i j e => by_contra fun ne => by simpa [e] using hτ ne
  obtain ⟨w₀, ⟨zo, bl⟩, max⟩ := exists_max v r c G
  have mem (i j) : w₀ i j ∈ A := Set.pair_subset A.zero_mem A.one_mem (zo i j)
  have pos : 0 < v (1 + w₀ * G).det := lt_of_lt_of_le (by simp) (max 0 (fun _ _ _ => rfl) (by simp))
  obtain ⟨H, e⟩ := move (v.pos_iff.1 pos)
  obtain ⟨d, d0, hd⟩ := exists_gauge v (fun i => int _ (hA i)) hτ A hA r c H fun w a b => by
    have := max (w + w₀) (a.add bl) fun i j => int _ (add_mem (b i j) (mem i j))
    rwa [e, map_mul, mul_le_iff_le_one_right pos, add_sub_cancel_right] at this
  refine ⟨d, d0, fun W hW => ?_⟩
  have := le_of_int (G := gauge r c d H) (h w₀ bl mem) hd (W - w₀) fun i j => v.map_sub_le (hW i j) (int _ (mem i j))
  rwa [det_gauge, gauge_sub, gauge_blk r c (by simpa) bl, mul_assoc, ← e, ← det_gauge] at this

end ArtinSoluble.L.Purity₂.GluingLines.Null
