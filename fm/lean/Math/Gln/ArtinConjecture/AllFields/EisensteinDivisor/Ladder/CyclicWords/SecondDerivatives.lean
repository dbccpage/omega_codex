import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.SecondDerivativesAlgebra
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Second
variable {n : ℕ} {R Γ Λ : Type} [CommRing R] [Monoid Γ] [DecidableEq Λ]

structure Ctx (n : ℕ) (R Γ Λ : Type) [CommRing R] [Monoid Γ] [DecidableEq Λ] where
  𝒟 : Fields R
  x : ConeRepresentation n Γ R
  X : Set Γ
  f : Levi n → Γ
  hfX : ∀ a, f a ∈ X
  hf : IsUnit (frameDet (levi x) f)
  b : Γ → Γ → R
  symm : ∀ g h, b g h = b h g
  inv : ∀ z z' : Γ →₀ R, (∀ a, (z.sum fun g c => c * levi x g a) = 0) →
    (∀ a, (z'.sum fun g c => c * levi x g a) = 0) → ∀ u,
    (z.sum fun g c => z'.sum fun h d => c * d * (b (g * u) h - b g (u * h))) = 0
  hloc : ∀ g h, Local 𝒟 x (X ∪ {g, h}) (b g h)
  ℓ : Λ → Γ
  D : Λ → Full n → Derivation ℤ R R
  hD : IsDual 𝒟 x X ℓ D

namespace Ctx
variable (C : Ctx n R Γ Λ) {ξ : Derivation ℤ R R}
def W (p : List Λ) : Γ := (p.map C.ℓ).prod
theorem W_append (p q) : C.W (p ++ q) = C.W p * C.W q := by simp [W]
abbrev y (p : List Λ) := C.x (C.W p)
@[simp] theorem y_nil : C.y [] = 1 := by simp [y, W]
theorem y_single (a) : C.y [a] = C.x (C.ℓ a) := by simp [y, W]
theorem y_append (p q) : C.y (p ++ q) = C.y p * C.y q := by simp [y, W]
theorem y_cons (a q) : C.y (a :: q) = C.y [a] * C.y q := C.y_append [a] q
def bb (p q : List Λ) : R := C.b (C.W p) (C.W q)
theorem secondDerivative_symm (p q) : C.bb p q = C.bb q p := C.symm _ _

def K (p : List Λ) : Submodule R (Derivation ℤ R R) where
  carrier := {ξ | ξ ∈ C.𝒟.S ∧ (∀ g ∈ C.X, ∀ i k, ξ ((C.x g).m i k) = 0) ∧ ∀ a ∈ p, ∀ i k, ξ ((C.y [a]).m i k) = 0}
  zero_mem' := by simp
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun g hg => by simp [h.2.1 g hg, h'.2.1 g hg],
    fun g hg => by simp [h.2.2 g hg, h'.2.2 g hg]⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, fun g hg => by simp [h.2.1 g hg], fun g hg => by simp [h.2.2 g hg]⟩

theorem D_letter (a c a' i k) : C.D a c ((C.y [a']).m i k) = if a' = a ∧ (i, k) = c then 1 else 0 := by
  rw [y_single]; exact C.hD.dual a c a' (i, k)
theorem D_frame (a c) {g} (hg : g ∈ C.X) (i k) : C.D a c ((C.x g).m i k) = 0 := C.hD.frame a c g hg (i, k)
theorem D_mem {a p} (h : a ∉ p) (c) : C.D a c ∈ C.K p :=
  ⟨C.hD.mem a c, fun _ => C.D_frame a c, fun a' h' i k => by simp [D_letter, ne_of_mem_of_not_mem h' h]⟩
theorem kill {p} (h : ξ ∈ C.K p) (q) (hq : q ⊆ p) : der ξ (C.y q) = 0 := by
  induction q with
  | nil => simp
  | cons a q ih =>
    rw [List.cons_subset] at hq
    rw [y_cons, der_mul, ih hq.2, der_eq_zero.2 (h.2.2 a hq.1)]; simp
theorem kill_b {p} (hξ : ξ ∈ C.K p) {g h} (hg : der ξ (C.x g) = 0) (hh : der ξ (C.x h) = 0) : ξ (C.b g h) = 0 :=
  C.hloc g h ξ hξ.1 (by rintro t (ht | rfl | rfl); exacts [hξ.2.1 t ht, der_eq_zero.1 hg, der_eq_zero.1 hh])

def Loc (p : List Λ) (s : R) : Prop := ∀ ξ ∈ C.K p, ξ s = 0
theorem loc_secondDerivative (p q) : C.Loc (p ++ q) (C.bb p q) := fun _ h =>
  C.kill_b h (C.kill h _ (by simp)) (C.kill h _ (by simp))
theorem loc_D {p s} (hs : C.Loc p s) (a c) : C.Loc p (C.D a c s) := fun ξ h => by
  have := hs ⁅ξ, C.D a c⁆ ⟨C.𝒟.lie_mem _ h.1 _ (C.hD.mem a c),
    fun g hg => by simp [Derivation.commutator_apply, C.D_frame _ _ hg, h.2.1 g hg],
    fun g hg => by simp [Derivation.commutator_apply, D_letter, apply_ite ξ, h.2.2 g hg]⟩
  simpa [Derivation.commutator_apply, hs ξ h] using this
theorem D_comm (a c a' c' p q) : C.D a c (C.D a' c' (C.bb p q)) = C.D a' c' (C.D a c (C.bb p q)) := by
  have := C.loc_secondDerivative p q ⁅C.D a c, C.D a' c'⁆ ⟨C.𝒟.lie_mem _ (C.hD.mem _ _) _ (C.hD.mem _ _),
    fun g hg => by simp [Derivation.commutator_apply, C.D_frame _ _ hg],
    fun g _ => by simp [Derivation.commutator_apply, D_letter, apply_ite (C.D _ _)]⟩
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

theorem D_levi (a) {c : Full n} (hc : ¬ Same c.1 c.2) (p) : ∀ i k, Same i k → C.D a c ((C.y p).m i k) = 0 := by
  induction p with
  | nil => exact fun i k _ => der_eq_zero.1 (by simp) i k
  | cons a' p ih =>
    intro i k h
    rw [y_cons, Cone.mul_m, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Same i j
    · have : (i, j) ≠ c := by rintro rfl; exact hc hj
      simp [coneStructureConst, hj, ih j k (Iff.trans (Iff.symm hj) h), D_letter, this]
    · simp [coneStructureConst, h, hj]
theorem D_levi' (a) {c : Full n} (hc : ¬ Same c.1 c.2) (p e) : C.D a c (levi C.x (C.W p) e) = 0 :=
  C.D_levi a hc p _ _ e.2
theorem D_rho (a) {c : Full n} (hc : ¬ Same c.1 c.2) (p r s) : C.D a c (rho (C.y p) r s) = 0 :=
  C.D_levi a hc p _ _ (by simp [Same])
theorem D_chi (a) {c : Full n} (hc : ¬ Same c.1 c.2) (p) : C.D a c (chi (C.y p)) = 0 :=
  C.D_levi a hc p _ _ (by simp [Same])
theorem der_word {a} (p q) (hp : a ∉ p) (hq : a ∉ q) (c) :
    der (C.D a c) (C.y (p ++ a :: q)) = C.y p * E c * C.y q := by
  have : der (C.D a c) (C.y [a]) = E c := by ext; simp [D_letter, E]
  rw [y_append, C.y_cons a, der_mul, der_mul, this, C.kill (C.D_mem hp c) p (by simp), C.kill (C.D_mem hq c) q (by simp)]
  simp [mul_assoc]

def δ (p m q : List Λ) : R := C.bb (p ++ m) q - C.bb p (m ++ q)

theorem lin {a} {c : Full n} (hc : ¬ Same c.1 c.2) (p m) (hm : a ∉ m) :
    ∃ B : Levi n → R, (∀ e, C.Loc (p ++ m) (B e)) ∧
      ∀ q, a ∉ q → C.D a c (C.δ p m q) = ∑ e, levi C.x (C.W q) e * B e := by
  let F : Matrix (Levi n) (Levi n) R := Matrix.of fun a => levi C.x (C.f a)
  obtain ⟨G, GF, FG⟩ : ∃ G, G * F = 1 ∧ F * G = 1 := ⟨F⁻¹, F.nonsing_inv_mul C.hf, F.mul_nonsing_inv C.hf⟩
  have kf : ∀ {ξ p}, ξ ∈ C.K p → ∀ e, der ξ (C.x (C.f e)) = 0 := fun h e => der_eq_zero.2 (h.2.1 _ (C.hfX e))
  have kG : ∀ {ξ p}, ξ ∈ C.K p → ∀ e e', ξ (G e e') = 0 := fun {ξ p} h e e' => by
    have h1 : F.map ξ = 0 := by ext e e'; exact h.2.1 _ (C.hfX e) _ _
    have h2 : (G * F).map ξ = 0 := by rw [GF]; ext; simp [Matrix.one_apply, apply_ite ξ]
    rw [matrix_map_derivation_mul₃, h1, mul_zero, add_zero] at h2
    have : G.map ξ = 0 := by rw [← mul_one (G.map ξ), ← FG, ← mul_assoc, h2, zero_mul]
    exact congrFun₂ this e e'
  let k : Γ → Levi n → R := fun g e' => ∑ e, levi C.x g e * G e e'
  let z : Γ → Γ →₀ R := fun g => Finsupp.single g 1 - ∑ e, Finsupp.single (C.f e) (k g e)
  have hz : ∀ g (φ : Γ → R), ((z g).sum fun t c => c * φ t) = φ g - ∑ e, k g e * φ (C.f e) := fun g φ => by
    change Finsupp.linearCombination R φ (z g) = _
    simp [z]
  have z0 : ∀ g a, ((z g).sum fun t c => c * levi C.x t a) = 0 := fun g a => by
    rw [hz, sub_eq_zero]
    change _ = Matrix.vecMul (Matrix.vecMul (levi C.x g) G) F a
    simp [GF]
  obtain ⟨d, hd⟩ : ∃ d : Γ → Γ → R, ∀ g h, C.b (g * C.W m) h - C.b g (C.W m * h) = d g h := ⟨_, fun _ _ => rfl⟩
  have kd : ∀ {ξ p}, ξ ∈ C.K p → m ⊆ p → ∀ {g h}, der ξ (C.x g) = 0 → der ξ (C.x h) = 0 → ξ (d g h) = 0 := by
    intro ξ p H hp g h hg hh
    have : der ξ (C.x (C.W m)) = 0 := C.kill H m hp
    rw [← hd, map_sub, C.kill_b H (by simp [der_mul, hg, this]) hh, C.kill_b H hg (by simp [der_mul, hh, this]), sub_self]
  refine ⟨fun e => C.D a c (∑ e', G e e' * d (C.W p) (C.f e')), fun e => C.loc_D (fun ξ h => ?_) a c, fun q hq => ?_⟩
  · simp [kG h, fun e => kd h (by simp) (C.kill h p (by simp)) (kf h e)]
  have h := C.D_mem hm c
  have I := C.inv (z (C.W p)) (z (C.W q)) (z0 _) (z0 _) (C.W m)
  simp only [hd, mul_assoc, ← Finsupp.mul_sum, hz] at I
  have kk : ∀ p e, C.D a c (k (C.W p) e) = 0 := fun p e => by simp [k, kG h, C.D_levi' a hc]
  have k1 := fun e e' => kd h (by simp) (kf h e) (kf h e')
  have k2 := fun e => kd h (by simp) (kf h e) (C.kill (C.D_mem hq c) q (by simp))
  have J := congrArg (C.D a c) I
  simp [kk, k1, k2, sub_eq_zero] at J
  rw [δ, bb, bb, W_append, W_append, hd, J]
  simp only [map_sum, Derivation.leibniz, kG h, smul_eq_mul, mul_zero, add_zero, k, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem cut {a a'} {c c' : Full n} (hc : ¬ Same c.1 c.2) (hc' : ¬ Same c'.1 c'.2) (p m q) (hm : a ∉ m) (hq : a ∉ q)
    (h' : a' ∉ p ++ m) : C.D a' c' (C.D a c (C.bb (p ++ m) q)) = C.D a' c' (C.D a c (C.bb p (m ++ q))) := by
  obtain ⟨B, hB, h⟩ := C.lin hc p m hm
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← δ, h q hq]
  simp [C.D_levi' a' hc', fun e => hB e _ (C.D_mem h' c')]

theorem subst {a} (a') {c c' : Full n} (hc : ¬ Same c.1 c.2) (hc' : ¬ Same c'.1 c'.2) (p m) {q q'} (hm : a ∉ m)
    (hq : a ∉ q) (hq' : a ∉ q') (hξ : ξ ∈ C.K (p ++ m)) (H : der ξ (C.y q) = C.y q') :
    ξ (C.D a' c' (C.D a c (C.δ p m q))) = C.D a' c' (C.D a c (C.δ p m q')) := by
  obtain ⟨B, hB, h⟩ := C.lin hc p m hm
  have : ∀ e, ξ (levi C.x (C.W q) e) = levi C.x (C.W q') e := fun e => congrArg (·.m e.1.1 e.1.2) H
  rw [h q hq, h q' hq']
  simp [C.D_levi' a' hc', fun e => C.loc_D (hB e) a' c' ξ hξ, this]
  simp only [mul_comm]

def H (i j : Λ) (t : R) : Matrix (Fin n) (Fin n) R := Matrix.of fun s r => C.D i (col r) (C.D j (row s) t)
theorem H_sub (i j s t) : C.H i j (s - t) = C.H i j s - C.H i j t := by ext; simp [H]
theorem cut_row (i j p m q) (hm : j ∉ m) (hq : j ∉ q) (h' : i ∉ p ++ m) :
    C.H i j (C.bb q (p ++ m)) = C.H i j (C.bb (m ++ q) p) := by
  rw [C.secondDerivative_symm q, C.secondDerivative_symm _ p]
  ext s r; exact C.cut (row_p s) (col_p r) p m q hm hq h'
theorem cut_col (i j p m q) (hm : i ∉ m) (hq : i ∉ q) (h' : j ∉ p ++ m) :
    C.H i j (C.bb (p ++ m) q) = C.H i j (C.bb p (m ++ q)) := by
  ext s r; simp only [H, Matrix.of_apply, C.D_comm i]; exact C.cut (col_p r) (row_p s) p m q hm hq h'

theorem gauge {a a' q} (p) (ha : a ∉ q) (ha' : a' ∉ q) (c) (c' : Fin n → Full n) (α : R) (β : Fin n → R)
    (h : α • der (C.D a c) (C.y p) = ∑ r, β r • der (C.D a' (c' r)) (C.y p)) :
    α * C.D a c (C.bb p q) = ∑ r, β r * C.D a' (c' r) (C.bb p q) := by
  have hξ : α • C.D a c - ∑ r, β r • C.D a' (c' r) ∈ C.K q :=
    sub_mem (Submodule.smul_mem _ _ (C.D_mem ha _)) (sum_mem fun r _ => Submodule.smul_mem _ _ (C.D_mem ha' _))
  have := C.kill_b hξ (g := C.W p) (der_eq_zero.2 fun i k => by
    simpa [sum_m, sum_ap, sub_eq_zero] using congrArg (·.m i k) h) (C.kill hξ q (by simp))
  simpa [sum_ap, sub_eq_zero, bb] using this

theorem gauge_col (i a j v q) (nd : (i :: a :: v ++ q).Nodup) :
    chi (C.y [a]) • C.H a j (C.bb (i :: a :: v) q) = C.H i j (C.bb (i :: a :: v) q) * rho (C.y [i]) := by
  ext s r
  have := C.gauge (a := a) (a' := i) (q := q) (i :: a :: v) (by grind) (by grind) (col r) col (chi (C.y [a]))
    (rho (C.y [i]) · r) (by
      have h1 := C.der_word (a := a) [i] v (by grind) (by grind)
      have h2 := C.der_word (a := i) [] (a :: v) (by simp) (by grind)
      simp only [List.cons_append, List.nil_append] at h1 h2
      simp only [h1, h2, y_nil, one_mul]
      rw [mul_col, C.y_cons a v]
      simp only [Finset.sum_mul, smul_mul_assoc, col_mul, Finset.smul_sum, chi_mul, smul_smul, mul_left_comm])
  have := congrArg (C.D j (row s)) this
  simpa [H, Matrix.mul_apply, C.D_chi j (row_p s), C.D_rho j (row_p s), C.D_comm j _ a, C.D_comm j _ i, mul_comm] using this

theorem gauge_row (i j m a v q) (nd : (j :: m ++ a :: v ++ q).Nodup) :
    chi (C.y (j :: m)) • C.H i j (C.bb (j :: m ++ a :: v) q) =
      rho (C.y (m ++ [a])) * C.H i a (C.bb (j :: m ++ a :: v) q) := by
  ext s r
  have := C.gauge (a := j) (a' := a) (q := q) (j :: m ++ a :: v) (by grind) (by grind) (row s) row (chi (C.y (j :: m)))
    (rho (C.y (m ++ [a])) s) (by
      have h1 := C.der_word (a := a) (j :: m) v (by grind) (by grind)
      have h2 := C.der_word (a := j) [] (m ++ a :: v) (by simp) (by grind)
      simp only [List.cons_append, List.nil_append] at h1 h2 ⊢
      simp only [h1, h2, y_nil, one_mul]
      rw [List.append_cons m a v, C.y_append _ v, ← mul_assoc, row_mul]
      simp only [Finset.sum_mul, smul_mul_assoc, mul_row, Finset.smul_sum, smul_smul, mul_comm])
  have := congrArg (C.D i (col r)) this
  simpa [H, Matrix.mul_apply, C.D_chi i (col_p r), C.D_rho i (col_p r)] using this

def M (i v j v') := C.H i j (C.bb (i :: v) (j :: v'))

theorem slide_col (i a v j v') (nd : (i :: a :: v ++ j :: v').Nodup) :
    chi (C.y [a]) • C.M a v j (v' ++ [i]) = C.M i (a :: v) j v' * rho (C.y [i]) := by
  rw [show C.M a v j (v' ++ [i]) = _ from C.cut_row a j (j :: v') [i] (a :: v) (by grind) (by grind) (by grind)]
  exact C.gauge_col i a j v _ nd
theorem slide_row (i v j a v') (nd : (i :: v ++ j :: a :: v').Nodup) :
    chi (C.y [j]) • C.M i v j (a :: v') = rho (C.y [a]) * C.M i (v ++ [j]) a v' := by
  rw [show C.M i (v ++ [j]) a v' = _ from C.cut_col i a (i :: v) [j] (a :: v') (by grind) (by grind) (by grind),
    M, C.secondDerivative_symm (i :: v), C.secondDerivative_symm (i :: v)]
  exact C.gauge_row i j [] a v' _ (List.nodup_append_comm.1 nd)

def A (a b c v) := chi (C.y [a, b]) • C.M b (c :: v) a [] - rho (C.y [b, c]) * C.M b [] c (v ++ [a])

theorem A_eq {a b c v} (nd : (a :: b :: c :: v).Nodup) :
    C.A a b c v = rho (C.y [b, c]) * C.H b c (C.δ [a, b] [c] v) - chi (C.y [a, b]) • C.H b a (C.δ [a] [b, c] v) := by
  have h1 := C.gauge_row b a [b] c [] v nd
  have h2 := C.cut_row b c (c :: v) [a] [b] (by grind) (by grind) (by grind)
  simp only [A, M, δ, H_sub, List.cons_append, List.nil_append, mul_sub, smul_sub] at h1 h2 ⊢
  rw [h1, h2, C.secondDerivative_symm [a]]; abel

theorem cross {a b c v v'} (nd : (a :: b :: c :: v).Nodup) (nd' : (a :: b :: c :: v').Nodup)
    (hξ : ξ ∈ C.K [a, b, c]) (h : der ξ (C.y v) = C.y v') : (C.A a b c v).map ξ = C.A a b c v' := by
  have h1 : (C.H b a (C.δ [a] [b, c] v)).map ξ = C.H b a (C.δ [a] [b, c] v') := by
    ext s r; exact C.subst b (row_p s) (col_p r) [a] [b, c] (by grind) (by grind) (by grind) hξ h
  have h2 : (C.H b c (C.δ [a, b] [c] v)).map ξ = C.H b c (C.δ [a, b] [c] v') := by
    ext s r
    have := C.subst (a := b) c (col_p r) (row_p s) [a, b] [c] (by grind) (by grind) (by grind) hξ h
    simpa [H, δ, C.D_comm b _ c] using this
  rw [C.A_eq nd, C.A_eq nd', matrix_map_derivation_sub, matrix_map_derivation_mul₃, matrix_map_derivation_smul₂, h1, h2, map_rho, map_chi, C.kill hξ _ (by simp),
    C.kill hξ _ (by simp)]
  simp

theorem exists_field {a p} (h : a ∉ p) (Y : Cone n (0 : R)) : ∃ ξ ∈ C.K p, der ξ (C.y [a]) = Y :=
  ⟨∑ c : Full n, Y.m c.1 c.2 • C.D a c, sum_mem fun _ _ => Submodule.smul_mem _ _ (C.D_mem h _), by
    ext; simp [sum_ap, D_letter]⟩

theorem main {k : Type} [CommRing k] (π : R →+* k) (hu : ∀ g, IsUnit (C.x g)) {a b c d : Λ} (nd : [a, b, c, d].Nodup)
    (h1 : ∀ t ∈ [a, b, c, d], C.x.push π (C.ℓ t) = 1) :
    ∃ lam : k, ∀ i j v v' rest, (a :: b :: c :: rest).Nodup → IsUnit (C.y (a :: b :: c :: rest)).reg →
      (i :: v ++ j :: v') ~r (a :: b :: c :: rest) → ∀ r s,
        π (C.M i v j v' s r) = lam * π (chi (C.y v) * rho (C.y v') s r) := by
  obtain ⟨N, hN, rot⟩ := exists_N (fun p => rho (C.y p)) (fun p => chi (C.y p)) (by simp)
    (fun p q => by rw [y_append, rho_mul]) (fun p q => by rw [y_append, chi_mul]) (fun _ => rho_unit (hu _))
    (fun _ => chi_unit (hu _)) C.M C.slide_col C.slide_row
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) k, ∀ A r s, P A r s = π (A r s) :=
    ⟨π.mapMatrix, fun _ _ _ => rfl⟩
  have Ps : ∀ (t : R) A, P (t • A) = π t • P A := fun t A => by ext; simp [hP]
  have tr : ∀ t ∈ [a, b, c, d], P (rho (C.y [t])) = 1 ∧ π (chi (C.y [t])) = 1 := fun t ht => by
    rw [y_single, ← rho_one, ← chi_one (n := n), ← h1 t ht]
    exact ⟨by ext; rw [hP]; rfl, rfl⟩
  have ta := tr a (by simp); have tb := tr b (by simp); have tc := tr c (by simp); have td := tr d (by simp)
  have yc := fun s t q => C.y_cons s (t :: q)
  have hd : d ∉ [a, b, c] := by clear * - nd; grind
  obtain ⟨lam, hl⟩ : P (N [b, c, d, a]) ∈ Set.range (Matrix.scalar (Fin n)) := by
    refine Matrix.mem_range_scalar_of_commute_single fun r s _ => ?_
    obtain ⟨Y, hY⟩ := rho_surj (Matrix.single r s (1 : R))
    have PY : P (rho Y) = Matrix.single r s 1 := by ext; simp [hY, hP, Matrix.single_apply, apply_ite π]
    obtain ⟨ξ, hξ, e⟩ := C.exists_field hd Y
    have := congrArg (fun A => P (A.map ξ)) (rot [b, c, d, a] [] (List.nodup_append_comm (l₁ := [a]).1 nd) (by simp))
    simpa [yc, rho_mul, matrix_map_derivation_mul₃, map_rho, e, C.kill hξ [a] (by simp), C.kill hξ [b] (by simp), C.kill hξ [c] (by simp),
      ta, tb, tc, td, PY, add_comm, Commute, SemiconjBy] using this
  have hl : P (N [b, c, d, a]) = lam • 1 := by rw [← hl, Matrix.smul_one_eq_diagonal]; rfl
  have hA : ∀ v, (a :: b :: c :: v).Nodup → C.A a b c v = chi (C.y [a, b]) • chi (C.y [c] * C.y v) • N (b :: c :: (v ++ [a])) -
      rho (C.y [b, c]) * (rho (C.y v * C.y [a]) * N (b :: c :: (v ++ [a]))) := fun v h => by
    have := List.nodup_append_comm (l₁ := [a]).1 h
    rw [A, hN b (c :: v) a [] this, hN b [] c (v ++ [a]) this, ← y_append, ← y_append]; simp
  refine ⟨lam, fun i j v v' w nw hr hrot r s => ?_⟩
  have N1 : P (N (b :: c :: (w ++ [a]))) = lam • 1 := by
    have U : IsUnit (P (rho (C.y (a :: b :: c :: w)) - chi (C.y (a :: b :: c :: w)) • 1)) :=
      ((Matrix.isUnit_iff_isUnit_det _).2 hr).map P
    obtain ⟨ξ, hξ, e⟩ := C.exists_field hd (C.y w)
    have := congrArg P (C.cross nd nw hξ e)
    rw [hA _ nd, hA _ nw] at this
    simp only [matrix_map_derivation_sub, matrix_map_derivation_mul₃, matrix_map_derivation_smul₂, map_rho, map_chi, der_mul, e, C.kill hξ [a] (by simp),
      C.kill hξ [a, b] (by simp), C.kill hξ [c] (by simp), C.kill hξ [b, c] (by simp)] at this
    rw [← hl]
    apply U.neg.mul_left_cancel
    simpa [yc, C.y_cons c w, rho_mul, chi_mul, Ps, ta, tb, tc, td, sub_mul] using this.symm
  have N2 : P (N (i :: v ++ j :: v')) = lam • 1 := by
    have r1 : (b :: c :: (w ++ [a])) ~r (a :: b :: c :: w) := List.isRotated_append (l := b :: c :: w) (l' := [a])
    obtain ⟨m, hm⟩ := r1.trans hrot.symm
    obtain ⟨p, q, e1, e2⟩ : ∃ p q, p ++ q = b :: c :: (w ++ [a]) ∧ q ++ p = i :: v ++ j :: v' :=
      ⟨_, _, List.take_append_drop _ _, List.rotate_eq_drop_append_take_mod.symm.trans hm⟩
    have := congrArg P (rot p q (e1 ▸ r1.nodup_iff.2 nw) (by rw [e1]; simp))
    rw [e1, e2, map_mul, map_mul, N1] at this
    apply ((rho_unit (hu (C.W p))).map P).mul_left_cancel
    simpa using this
  rw [← hP, hN _ _ _ _ (hrot.nodup_iff.2 nw), Ps, map_mul, N2]
  simp [hP, mul_left_comm]
end Ctx
end ArtinAllFields.EisensteinLadder.Second
