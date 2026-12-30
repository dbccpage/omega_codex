import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers

open Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements

theorem herm_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : Aᴴ = A) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U * diagonal l * Uᴴ := by
  have h' : A.IsHermitian := h
  refine ⟨h'.eigenvectorUnitary, RCLike.ofReal ∘ h'.eigenvalues, h'.eigenvectorUnitary.2.1, h'.eigenvectorUnitary.2.2, ?_⟩
  simpa [star_eq_conjTranspose] using h'.spectral_theorem

theorem coord_iso {d : ℕ} (l : Fin d → ℂ) (h : ∀ i, l i ≠ 0 → l i = 1) :
    ∃ (e : ℕ) (J : Matrix (Fin d) (Fin e) ℂ), Jᴴ * J = 1 ∧ J * Jᴴ = diagonal l := by
  let f := (Fintype.equivFin {i // l i ≠ 0}).symm
  refine ⟨_, of fun i a => if i = (f a).1 then 1 else 0, ?_, ?_⟩
  · ext a b
    simp [mul_apply, one_apply, Subtype.val_inj, apply_ite, eq_comm]
  · ext i j
    simp only [mul_apply, conjTranspose_apply, of_apply]
    rw [Equiv.sum_comp f (fun x => (if i = x.1 then (1 : ℂ) else 0) * star (if j = x.1 then (1 : ℂ) else 0))]
    by_cases hi : l i = 0
    · rw [Finset.sum_eq_zero, diagonal_apply, hi, ite_self]
      intro x _
      rw [if_neg fun e : i = x.1 => x.2 (e ▸ hi), zero_mul]
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [diagonal_apply, h i hi, apply_ite, eq_comm]
      · intro x _ hx
        rw [if_neg fun e => hx (Subtype.ext e.symm), zero_mul]
      · simp

theorem proj_iso {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (h : IsStarProjection P) :
    ∃ (e : ℕ) (V : Matrix (Fin d) (Fin e) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  obtain ⟨U, l, h1, h2, hP⟩ := herm_diag (A := P) h.isSelfAdjoint.star_eq
  have hD : diagonal l = Uᴴ * P * U := by
    rw [hP]; simp only [← mul_assoc, h1, one_mul]; rw [mul_assoc, h1, mul_one]
  have hl : diagonal l * diagonal l = diagonal l := by
    rw [hD]
    calc Uᴴ * P * U * (Uᴴ * P * U) = Uᴴ * (P * (U * Uᴴ) * P) * U := by simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one, h.isIdempotentElem.eq]
  rw [diagonal_mul_diagonal] at hl
  obtain ⟨e, J, j1, j2⟩ := coord_iso l fun i hi => mul_left_cancel₀ hi (by simpa using congrFun (diagonal_injective hl) i)
  refine ⟨e, U * J, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h1, Matrix.one_mul, j1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J, j2, hP, mul_assoc]

theorem iso_mul {d e : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {V : Matrix (Fin d) (Fin e) ℂ} (h : Vᴴ * V = 1) (c : Commute (V * Vᴴ) A) :
    A * V = V * (Vᴴ * A * V) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]

theorem cut_param : Cut := by
  intro H _ _ d ρ P hP hc
  obtain ⟨e, V, h1, rfl⟩ := proj_iso hP
  have mul : ∀ (B : Matrix (Fin d) (Fin d) ℂ) g, Vᴴ * B * V * (Vᴴ * (ρ g).val * V) = Vᴴ * (B * (ρ g).val) * V := fun B g => by
    rw [Matrix.mul_assoc (Vᴴ * B), ← iso_mul h1 (hc g)]; simp only [Matrix.mul_assoc]
  have mem : ∀ g, Vᴴ * (ρ g).val * V ∈ unitaryGroup (Fin e) ℂ := fun g => by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Vᴴ, mul, ← star_eq_conjTranspose, (ρ g).2.1, Matrix.mul_one, h1]
  refine ⟨e, ⟨⟨⟨fun g => ⟨_, mem g⟩, Subtype.ext ?_⟩, fun a b => Subtype.ext ?_⟩, ?_⟩, V, h1, rfl, fun _ => rfl⟩
  · simp [h1]
  · simp [mul]
  · exact ((continuous_const.matrix_mul (continuous_subtype_val.comp ρ.continuous)).matrix_mul continuous_const).subtype_mk _

theorem spec_proj {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ} (h : Aᴴ = A) (hs : ∀ c : ℂ, A ≠ c • 1) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, IsStarProjection P ∧ P ≠ 0 ∧ 1 - P ≠ 0 ∧ ∀ X, Commute A X → Commute P X := by
  obtain ⟨U, l, h1, h2, rfl⟩ := herm_diag h
  have back : ∀ D : Matrix (Fin d) (Fin d) ℂ, Uᴴ * (U * D * Uᴴ) * U = D := fun D => by
    simp only [← mul_assoc, h1, one_mul]; rw [mul_assoc, h1, mul_one]
  let f : Fin d → ℂ := fun i => if l i = l ⟨0, hd⟩ then 1 else 0
  refine ⟨U * diagonal f * Uᴴ, ⟨?_, ?_⟩, fun e => ?_, fun e => hs (l ⟨0, hd⟩) ?_, fun X c => ?_⟩
  · have : diagonal f * diagonal f = diagonal f := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; by_cases hi : l i = l ⟨0, hd⟩ <;> simp [f, hi]
    calc U * diagonal f * Uᴴ * (U * diagonal f * Uᴴ) = U * (diagonal f * (Uᴴ * U) * diagonal f) * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one, this]
  · have : (diagonal f)ᴴ = diagonal f := by
      rw [diagonal_conjTranspose]; congr 1; ext i; by_cases hi : l i = l ⟨0, hd⟩ <;> simp [f, hi]
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, this, mul_assoc]
  · have := back (diagonal f)
    rw [e] at this
    simpa [f] using congrFun (congrFun this ⟨0, hd⟩) ⟨0, hd⟩
  · have := back (diagonal f)
    rw [← sub_eq_zero.1 e, mul_one, h1] at this
    have hl : diagonal l = l ⟨0, hd⟩ • 1 := by
      rw [smul_one_eq_diagonal]; congr 1; ext i
      simpa [f, eq_comm (a := (1 : ℂ))] using congrFun (congrFun this i) i
    rw [hl]; simp [h2]
  · obtain ⟨Y, rfl⟩ : ∃ Y, X = U * Y * Uᴴ := ⟨Uᴴ * X * U, by simp only [← mul_assoc, h2, one_mul]; rw [mul_assoc, h2, mul_one]⟩
    have mul : ∀ D E : Matrix (Fin d) (Fin d) ℂ, U * D * Uᴴ * (U * E * Uᴴ) = U * (D * E) * Uᴴ := fun D E =>
      calc _ = U * (D * (Uᴴ * U) * E) * Uᴴ := by simp only [mul_assoc]
        _ = _ := by rw [h1, mul_one]
    have c' : diagonal l * Y = Y * diagonal l := by rw [← back (diagonal l * Y), ← mul, c.eq, mul, back]
    have : diagonal f * Y = Y * diagonal f := by
      ext i j
      have := congrFun (congrFun c' i) j
      rw [diagonal_mul, mul_diagonal, mul_comm] at this ⊢
      rcases mul_eq_mul_left_iff.1 this with e | e <;> simp [f, e]
    rw [Commute, SemiconjBy, mul, mul, this]

section
variable {H : Type} [Group H] [TopologicalSpace H]

theorem param_inv {d : ℕ} (ρ : Param H d) (g : H) : (ρ g⁻¹).val = (ρ g).valᴴ := by
  rw [map_inv]; rfl

theorem exists_proj {d : ℕ} (hd : 0 < d) (ρ : Param H d) (h : ¬ Schur ρ) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, IsStarProjection P ∧ P ≠ 0 ∧ 1 - P ≠ 0 ∧ ∀ g, Commute P (ρ g).val := by
  by_contra hn
  have key : ∀ A : Matrix (Fin d) (Fin d) ℂ, Aᴴ = A → (∀ g, Commute A (ρ g).val) → ∃ c : ℂ, A = c • 1 := fun A hA c => by
    by_contra hs
    obtain ⟨P, p1, p2, p3, p4⟩ := spec_proj hd hA fun c e => hs ⟨c, e⟩
    exact hn ⟨P, p1, p2, p3, fun g => p4 _ (c g)⟩
  refine h ⟨hd, fun M c => ?_⟩
  have c' : ∀ g, Commute Mᴴ (ρ g).val := fun g => by
    have := congrArg conjTranspose (c g⁻¹).eq
    rw [param_inv, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  obtain ⟨a, ha⟩ := key (M + Mᴴ) (by simp [add_comm]) fun g => (c g).add_left (c' g)
  obtain ⟨b, hb⟩ := key (Complex.I • (M - Mᴴ)) (by simp [smul_sub]; abel) fun g => ((c g).sub_left (c' g)).smul_left _
  refine ⟨(a - Complex.I * b) / 2, ?_⟩
  ext i j
  have h1 := congrFun (congrFun ha i) j
  have h2 := congrFun (congrFun hb i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h1 h2 ⊢
  linear_combination h1 / 2 - Complex.I * h2 / 2 + (M i j - Mᴴ i j) / 2 * Complex.I_mul_I

theorem trace_cut {d e : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin e) ℂ) : (Vᴴ * A * V).trace = (V * Vᴴ * A).trace := by
  rw [trace_mul_comm, Matrix.mul_assoc]

theorem dec_list (d : ℕ) : ∀ ρ : Param H d, ∃ l : List ((e : ℕ) × Param H e), (∀ g, (ρ g).val.trace = (l.map fun x => (x.2 g).val.trace).sum) ∧
    ∀ x ∈ l, Schur x.2 ∧ ∃ V : Matrix (Fin d) (Fin x.1) ℂ, Vᴴ * V = 1 ∧ ∀ g, (ρ g).val * V = V * (x.2 g).val := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro ρ
  rcases d.eq_zero_or_pos with rfl | hd
  · exact ⟨[], fun g => by simp [trace], by simp⟩
  by_cases hs : Schur ρ
  · refine ⟨[⟨d, ρ⟩], fun g => by simp, fun x hx => ?_⟩
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨hs, 1, by simp, by simp⟩
  obtain ⟨P, p1, p2, p3, p4⟩ := exists_proj hd ρ hs
  have p5 : ∀ g, Commute (1 - P) (ρ g).val := fun g => (Commute.one_left _).sub_left (p4 g)
  obtain ⟨e, σ, V, v1, v2, v3⟩ := cut_param H d ρ P p1 p4
  obtain ⟨e', σ', W, w1, w2, w3⟩ := cut_param H d ρ _ p1.one_sub p5
  have tr : ∀ g, (ρ g).val.trace = (σ g).val.trace + (σ' g).val.trace := fun g => by
    rw [v3, w3, trace_cut, trace_cut, v2, w2, ← trace_add, ← add_mul, add_sub_cancel, one_mul]
  have hd' : d = e + e' := by
    have := tr 1
    simp only [map_one, OneMemClass.coe_one, trace_one, Fintype.card_fin] at this
    exact_mod_cast this
  have he : e ≠ 0 := by rintro rfl; exact p2 (by rw [← v2]; ext; simp [mul_apply])
  have he' : e' ≠ 0 := by rintro rfl; exact p3 (by rw [← w2]; ext; simp [mul_apply])
  obtain ⟨l, l1, l2⟩ := ih e (by omega) σ
  obtain ⟨l', l1', l2'⟩ := ih e' (by omega) σ'
  have lift : ∀ {e : ℕ} (σ : Param H e) (V : Matrix (Fin d) (Fin e) ℂ), Vᴴ * V = 1 → (∀ g, Commute (V * Vᴴ) (ρ g).val) → (∀ g, (σ g).val = Vᴴ * (ρ g).val * V) →
      ∀ x : (e : ℕ) × Param H e, (∃ U : Matrix (Fin e) (Fin x.1) ℂ, Uᴴ * U = 1 ∧ ∀ g, (σ g).val * U = U * (x.2 g).val) →
      ∃ U : Matrix (Fin d) (Fin x.1) ℂ, Uᴴ * U = 1 ∧ ∀ g, (ρ g).val * U = U * (x.2 g).val := by
    intro e σ V v1 c v3 x ⟨U, u1, u2⟩
    refine ⟨V * U, ?_, fun g => ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, v1, Matrix.one_mul, u1]
    · rw [← Matrix.mul_assoc, iso_mul v1 (c g), ← v3, Matrix.mul_assoc, u2, Matrix.mul_assoc]
  refine ⟨l ++ l', fun g => by rw [tr, l1, l1', List.map_append, List.sum_append], fun x hx => ?_⟩
  rcases List.mem_append.1 hx with h | h
  · exact ⟨(l2 x h).1, lift σ V v1 (v2 ▸ p4) v3 x (l2 x h).2⟩
  · exact ⟨(l2' x h).1, lift σ' W w1 (w2 ▸ p5) w3 x (l2' x h).2⟩
end

theorem s_dec : St_dec := by
  refine ⟨cut_param, fun H _ _ d ρ => ?_⟩
  obtain ⟨l, l1, l2⟩ := dec_list d ρ
  exact ⟨l.length, fun i => l[i].1, fun i => l[i].2,
    fun g => (l1 g).trans (Fin.sum_univ_fun_getElem l fun x => (x.2 g).val.trace).symm, fun i => l2 _ (List.getElem_mem _)⟩

end GeneralLinearForms.LanglandsGroupStatements
