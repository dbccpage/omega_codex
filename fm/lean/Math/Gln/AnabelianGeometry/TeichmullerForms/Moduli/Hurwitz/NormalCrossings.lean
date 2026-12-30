import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Coordinates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz


variable {k A ι : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] {t : A →ₐ[k] k}

omit [CharZero k] in
theorem mem_pow_of_mul_mem {a u : A} {m : ℕ} (ha : t a ≠ 0) (h : a * u ∈ RingHom.ker t ^ m) :
    u ∈ RingHom.ker t ^ m := by
  have := RingHom.ker_isMaximal_of_surjective t fun c => ⟨_, t.commutes c⟩
  exact (Ideal.IsMaximal.mul_mem_pow _ h).resolve_left ha

theorem mem_pow_of_mul_mem_succ (D : Derivation k A A) {s u : A} (hs : t s = 0) (hD : t (D s) ≠ 0) {m : ℕ}
    (h : s * u ∈ RingHom.ker t ^ (m + 1)) : u ∈ RingHom.ker t ^ m := by
  suffices ∀ (m j : ℕ) (u : A), s * D u + (j + 1) * D s * u ∈ RingHom.ker t ^ m → u ∈ RingHom.ker t ^ m from
    this m 0 u (by simpa [mul_comm] using derivation_mem_pow D h)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro j u h
    have h1 := ih j u (Ideal.pow_le_pow_right m.le_succ h)
    have h2 := ih (j + 1) (D u) (by
      convert sub_mem (derivation_mem_pow D h) (Ideal.mul_mem_left _ ((j + 1) * D (D s)) h1) using 1
      simp; ring)
    refine mem_pow_of_mul_mem ?_ ((Ideal.add_mem_iff_right _ ?_).1 h)
    · simp [hD, Nat.cast_add_one_ne_zero]
    · rw [pow_succ']; exact Ideal.mul_mem_mul hs h2

namespace IsCoordinates
variable [IsDomain A] [Fintype ι] {y : ι → A} (hy : IsCoordinates k y)
include hy

theorem exists_eq_pow {z s : A} (hz : z ≠ 0) (hz0 : t z = 0) (α : Derivation k A A → A)
    (hα : ∀ D, s * D z = z * α D) {D₀} (h₀ : t (α D₀) ≠ 0) :
    t s = 0 ∧ ∃ (m : ℕ) (a u : A), 0 < m ∧ t a ≠ 0 ∧ t u ≠ 0 ∧ a * z = s ^ m * u ∧
      ∀ D, t (α D) = m * t (D s) := by
  have := hy.smooth
  have := Algebra.FiniteType.isNoetherianRing k A
  have krull {u : A} (h : ∀ m : ℕ, u ∈ RingHom.ker t ^ m) : u = 0 :=
    (Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top t)).le (Ideal.mem_iInf.2 h)
  have taylor {u : A} (h0 : t u = 0)
      (h : ∀ (m : ℕ) (D : Derivation k A A), u ∈ RingHom.ker t ^ m → D u ∈ RingHom.ker t ^ m) : u = 0 :=
    krull (Nat.rec (by simp) fun m ih => hy.mem_pow_succ h0 ih fun _ => h m _ ih)
  have hs : t s = 0 := by
    by_contra hs
    exact hz (taylor hz0 fun m D h => mem_pow_of_mul_mem hs (hα D ▸ Ideal.mul_mem_right _ _ h))
  let P (m : ℕ) := ∃ a u, t a ≠ 0 ∧ a * z = s ^ m * u
  obtain ⟨m, ⟨a, u, ha, e⟩, hm⟩ : ∃ m, P m ∧ ¬P (m + 1) := by
    by_contra! h
    refine hz (krull fun m => ?_)
    obtain ⟨a, u, ha, e⟩ : P m := Nat.rec (motive := P) ⟨1, z, by simp⟩ h m
    exact mem_pow_of_mul_mem ha (e ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hs m))
  have hne : s ^ m * u ≠ 0 := e ▸ mul_ne_zero (fun h => ha (by simp [h])) hz
  let β (D : Derivation k A A) := a * (α D - m * D s) + s * D a
  have hβ (D : Derivation k A A) : s * (a * D u) = β D * u := by
    refine mul_left_cancel₀ (left_ne_zero_of_mul hne) ?_
    have h1 : s * D (s ^ m) = m * s ^ m * D s := by rcases m with _ | m <;> simp; ring
    have h2 := congrArg D e
    simp only [Derivation.leibniz, smul_eq_mul] at h2
    linear_combination (a * α D + s * D a) * e - a * s * h2 - a * u * h1 + a * a * hα D
  have hβ0 (D) : t (β D) = 0 := by
    by_contra h
    exact hm ⟨β D * a, a * D u, by rw [map_mul]; exact mul_ne_zero h ha, by
      linear_combination β D * e - s ^ m * hβ D⟩
  have h1 (D) : t (α D) = m * t (D s) := by simpa [β, hs, ha, sub_eq_zero] using hβ0 D
  rw [h1, mul_ne_zero_iff, Nat.cast_ne_zero] at h₀
  refine ⟨hs, m, a, u, Nat.pos_of_ne_zero h₀.1, ha, fun hu => right_ne_zero_of_mul hne ?_, e, h1⟩
  refine taylor hu fun j D h => mem_pow_of_mul_mem ha (mem_pow_of_mul_mem_succ D₀ hs h₀.2 ?_)
  rw [hβ, pow_succ']
  exact Ideal.mul_mem_mul (hβ0 D) h

variable [DecidableEq ι] {z w : ι → A} {θ : ι → Derivation k A A} (hw : ∀ i, w i ≠ 0)
  (hθ : ∀ i j, θ i (z j) = if i = j then w i else 0)
include hw hθ

omit [CharZero k] in
theorem derivation_ext {D D' : Derivation k A A} (h : ∀ j, D (z j) = D' (z j)) : D = D' := by
  let N : Matrix ι ι A := .of fun l j => hy.field l (z j)
  have h1 : .of (fun i l => θ i (y l)) * N = .diagonal w :=
    Matrix.ext fun i j => (hy.derivation_apply _ _).symm.trans (hθ i j)
  have h2 : N.det ≠ 0 := fun h0 => by
    simpa [h0, Finset.prod_eq_zero_iff, hw] using congrArg Matrix.det h1.symm
  have h3 := Matrix.eq_zero_of_vecMul_eq_zero h2 (v := fun l => (D - D') (y l))
    (funext fun j => (hy.derivation_apply _ _).symm.trans (sub_eq_zero.2 (h j)))
  ext f
  rw [← sub_eq_zero, ← Derivation.sub_apply, hy.derivation_apply]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (congrFun h3 l) _

theorem exists_normalCrossings (hz : ∀ i, w i ≠ 1 → w i = z i ∧ t (z i) = 0)
    (hπ : ∀ i (D : Derivation k A A), ∃ D' : Derivation k A A, ∀ j, D' (z j) = if i = j then D (z i) else 0) :
    ∃ s : ι → A, Separates t s ∧ (∀ i, w i = 1 → s i = z i) ∧
      ∀ i, w i ≠ 1 → t (s i) = 0 ∧ ∃ (m : ℕ) (a u : A), 0 < m ∧ t a ≠ 0 ∧ t u ≠ 0 ∧ a * z i = s i ^ m * u := by
  choose π hπ using hπ
  have key (i) (D : Derivation k A A) (f) : D (z i) * θ i f = w i * π i D f :=
    Derivation.congr_fun (hy.derivation_ext hw hθ (D := D (z i) • θ i) (D' := w i • π i D)
      (by simp [hθ, hπ, mul_comm])) f
  have each (i) : ∃ s, (∀ D : Derivation k A A, t (D s) = 0 → ∀ f, t (π i D f) = 0) ∧ (w i = 1 → s = z i) ∧
      (w i ≠ 1 → t s = 0 ∧ ∃ (m : ℕ) (a u : A), 0 < m ∧ t a ≠ 0 ∧ t u ≠ 0 ∧ a * z i = s ^ m * u) := by
    by_cases hi : w i = 1
    · exact ⟨z i, fun D hD f => by simpa [hi, hD] using congrArg t (key i D f).symm, by simp [hi]⟩
    obtain ⟨e, h0⟩ := hz i hi
    have h1 : ∑ l, π i (hy.field l) (y l) = 1 := mul_left_cancel₀ (hw i) (by
      simp only [Finset.mul_sum, ← key, mul_comm _ (θ i _), ← hy.derivation_apply]; simp [hθ])
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ l, t (π i (hy.field l) (y l)) ≠ 0 by simp [← map_sum, h1])
    obtain ⟨hs, m, a, u, hm, ha, hu, h2, h3⟩ := hy.exists_eq_pow (s := θ i (y l)) (e ▸ hw i) h0 (π i · (y l))
      (fun D => by rw [mul_comm, key, e]) hl
    refine ⟨_, fun D hD f => ?_, fun h => (hi h).elim, fun _ => ⟨hs, m, a, u, hm, ha, hu, h2⟩⟩
    have : π i D f * π i (hy.field l) (y l) = π i (hy.field l) f * π i D (y l) :=
      mul_left_cancel₀ (mul_ne_zero (hw i) (hw i)) (by simp only [mul_mul_mul_comm (w i) (w i), ← key]; ring)
    simpa [h3 D, hD, hl] using congrArg t this
  choose s h1 h2 h3 using each
  refine ⟨s, fun δ hδ h0 => ?_, h2, h3⟩
  obtain ⟨D, hD⟩ : ∃ D : Derivation k A A, ∀ f, δ f = t (D f) :=
    ⟨∑ l, δ (y l) • hy.field l, fun f => by simpa using hy.tangent_apply hδ f⟩
  ext f
  rw [hD, hy.derivation_ext hw hθ (D := D) (D' := ∑ i, π i D) (by simp [hπ]),
    derivation_sum_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => h1 i D (hD _ ▸ h0 i) f

end IsCoordinates

end MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
