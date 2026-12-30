import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.OldformSpan

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Hecke

lemma rec0 {c : ℤ → ℂ} {N : ℕ} (h : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ x y : ℂ, HeckeOperatorOnCoeffs p y c = x • c) (h1 : c 1 = 0) (n : ℕ) (n0 : 0 < n) (hn : n.Coprime N) : c n = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases e : n = 1
  · simpa [e] using h1
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd e
  have m0 : 0 < m := Nat.pos_of_mul_pos_left n0
  have lt : m < p * m := by nlinarith [hp.two_le]
  obtain ⟨x, y, r⟩ := h p hp ((Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_mul_right hn))
  have k := sqrt_mul_heckeOperatorOnCoeffs hp.pos y c m
  have hm := Nat.Coprime.coprime_mul_left hn
  rw [r, Pi.smul_apply, ih m lt m0 hm] at k
  have : (if (p : ℤ) ∣ m then y * c (m / p) else 0) = 0 := by
    split_ifs with d
    · have d := Int.natCast_dvd_natCast.1 d
      rw [← Int.natCast_div, ih _ ((Nat.div_le_self _ _).trans_lt lt) (Nat.div_pos (Nat.le_of_dvd m0 d) hp.pos) (hm.coprime_dvd_left (Nat.div_dvd_of_dvd d)), mul_zero]
    · rfl
  simpa [this, hp.ne_zero] using k

variable {κ : ArchimedeanType} {N M d p : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M} {f g h : ℍ → ℂ} {a : ℕ → ℂ} {δ : ℂ}

variable (κ χ a δ) in
def E : Submodule ℂ (ℍ → ℂ) := S κ χ ⊓ (R κ).eigenspace δ ⊓ ⨅ (p : ℕ) (_ : p.Prime) (_ : ¬p ∣ N), (T κ χ p).eigenspace (a p)
lemma mem_E : f ∈ E κ χ a δ ↔ f ∈ S κ χ ∧ κ.refl f = δ • f ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N → hecke κ χ f p = a p • f := by
  simp only [E, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, and_assoc]; rfl

variable [hκ : H κ]
lemma orth_T (hp : p.Prime) (hN : ¬p ∣ N) (a : f ∈ S κ χ) (b : g ∈ S κ χ) (n : ip κ g f ≠ 0) {x y : ℂ} (e : hecke κ χ f p = x • f) (e' : hecke κ χ g p = y • g) : x = y := by
  have := adj hp hN a b
  rw [e, e', peterssonInner_smul_left₂ _ b.1 a.1, peterssonInner_smul_right _ b.1 a.1, ← mul_assoc, ← eig_conj hp hN b (fun h => n (h ▸ peterssonInner_zero_left a.1)) e'] at this
  exact mul_right_cancel₀ n this
lemma orth_R (a : f ∈ V κ) (b : g ∈ V κ) (n : ip κ g f ≠ 0) {x y : ℂ} (e : κ.refl f = x • f) (e' : κ.refl g = y • g) (hy : y = 1 ∨ y = -1) : x = y := by
  have := ip_refl_refl b a
  rw [e, e', peterssonInner_smul_left₂ _ b (Submodule.smul_mem _ _ a), peterssonInner_smul_right _ b a, ← mul_assoc] at this
  have := (mul_eq_right₀ n).1 this
  rcases hy with rfl | rfl
  · simpa using this
  · simpa [neg_eq_iff_eq_neg] using this
lemma co_eig (hp : p.Prime) (b : f ∈ S κ χ) {x : ℂ} (e : hecke κ χ f p = x • f) : HeckeOperatorOnCoeffs p (χ p) (co κ f) = x • co κ f := by
  rw [← co_eq (ex_T hp.pos (S_ex b)), e, co_smul _ b]
lemma not_mem_old_of_isNew (b : IsNew κ χ f a) : f ∉ Oldforms₂ κ χ := fun o =>
  have s := (form_iff b.pos).1 b.form
  b.ne (eq_zero_of_ip_self_eq_zero₂ s.1 ((new_iff b.pos s).1 b.new f o))

variable (hm : ∀ N (χ : DirichletCharacter ℂ N), 0 < N → St_main κ χ)
include hm
lemma five (hN : 0 < N) (b : g ∈ E κ χ a δ) (h1 : co κ g 1 = 0) : g ∈ Oldforms₂ κ χ := by
  rw [mem_E] at b
  refine hm N χ hN g ((form_iff hN).2 b.1) fun n hn => ?_
  have r := rec0 (fun p hp hpN => ⟨_, _, co_eig hp b.1 (b.2.2 p hp hpN)⟩) h1
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> rcases m.eq_zero_or_pos with rfl | m0
  · exact (S_ex b.1).1
  · exact r m m0 (Nat.isCoprime_iff_coprime.1 hn)
  · exact (S_ex b.1).1
  · rw [co_neg b.1 (by positivity), b.2.1, co_smul _ b.1, Pi.smul_apply, r m m0 (Nat.isCoprime_iff_coprime.1 ((IsCoprime.neg_left_iff _ _).1 hn))]; simp
lemma co_ne (b : IsNew κ χ f a) (e : κ.refl f = δ • f) : co κ f 1 ≠ 0 := fun h =>
  not_mem_old_of_isNew b (five hm b.pos (mem_E.2 ⟨(form_iff b.pos).1 b.form, e, b.eigen⟩) h)
lemma five' (hN : 0 < N) (b : g ∈ E κ χ a δ) (c : h ∈ E κ χ a δ) (h1 : co κ h 1 ≠ 0) : (-(co κ g 1 / co κ h 1)) • h + g ∈ Oldforms₂ κ χ := by
  refine five hm hN (add_mem (Submodule.smul_mem _ _ c) b) ?_
  rw [co_lin _ c.1.1 b.1.1]; simp [h1]
lemma E_perp (b : IsNew κ χ f a) (e : κ.refl f = δ • f) (c : g ∈ E κ χ a δ) : ∀ o ∈ Oldforms₂ κ χ, ip κ o g = 0 := by
  have hN := b.pos
  intro o ho
  rw [oldforms_eq_from_pure_lower_level hN] at ho
  refine ip_eq_zero_of_mem_span ?_ c.1.1.1 ho
  rintro _ ⟨M, d, m, ψ, h, hd, eχ, fh, ⟨lt, pu⟩, rfl⟩
  have s := gen_S hN m hd eχ fh
  refine ⟨s.1, by_contra fun n => not_mem_old_of_isNew b ?_⟩
  obtain ⟨ε, hε, r⟩ := pure_sign pu
  obtain ⟨⟨a', nw⟩, -⟩ := pu
  rw [mem_E] at c
  have m1 : M * 1 ∣ N := by simpa using m
  have hE : h ∈ E κ χ a δ := by
    rw [← dil_one h, mem_E]
    refine ⟨gen_S hN m m1 eχ fh, ?_, fun p hp hpN => ?_⟩
    · rw [orth_R c.1.1 s.1 n c.2.1 (gen_R (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hd) hN) r) hε, gen_R one_pos r]
    · rw [orth_T hp hpN c.1 s n (c.2.2 p hp hpN) (gen_T hN m hd eχ nw.toIsEigen hp hpN), gen_T hN m m1 eχ nw.toIsEigen hp hpN]
  have ho : h ∈ Oldforms₂ κ χ := Submodule.subset_span ⟨M, 1, m, ψ, h, m1, eχ, fh, lt, (dil_one h).symm⟩
  exact (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ _ ho)).1 (five' hm hN (mem_E.2 ⟨(form_iff hN).1 b.form, e, b.eigen⟩) hE (co_ne hm nw r))
lemma E_line (b : IsNew κ χ f a) (e : κ.refl f = δ • f) (c : g ∈ E κ χ a δ) : ∃ y : ℂ, g = y • f := by
  have fE := mem_E.2 ⟨(form_iff b.pos).1 b.form, e, b.eigen⟩
  have m := add_mem (Submodule.smul_mem _ (-(co κ g 1 / co κ f 1)) fE) c
  have := eq_zero_of_ip_self_eq_zero₂ m.1.1.1 (E_perp hm b e m _ (five' hm b.pos c fE (co_ne hm b e)))
  rw [_root_.neg_smul, neg_add_eq_zero] at this
  exact ⟨_, this.symm⟩

lemma normal (b : IsNew κ χ f a) (hδ : δ = 1 ∨ δ = -1) (e : κ.refl f = δ • f) (h1 : co κ f 1 = 1) : ∃ b e ξ, Normal κ χ f b e ξ := by
  have hN := b.pos
  have s := (form_iff hN).1 b.form
  have all (p : ℕ) (hp : p.Prime) : hecke κ χ f p = (√(p : ℝ) * co κ f p : ℂ) • f := by
    obtain ⟨y, hy⟩ := E_line hm b e (g := hecke κ χ f p) (mem_E.2 ⟨T_S hp s, by rw [← T_R hp.pos (S_ex s), e]; exact (T κ χ p).map_smul _ _,
      fun q hq hqN => by rw [T_T hp hq (S_ex s), b.eigen q hq hqN]; exact (T κ χ p).map_smul _ _⟩)
    have k := sqrt_mul_heckeOperatorOnCoeffs hp.pos (χ p) (co κ f) 1
    rw [co_eig hp s hy, ite_eq_right (fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h))] at k
    rw [hy]; congr 1
    refine mul_left_cancel₀ (sq_pos hp.pos) ?_
    rw [← mul_assoc, sq_sq]; simpa [h1] using k
  have dn : (om N * dg (-1) 1).det < 0 := by simpa using hN
  obtain ⟨y, hy⟩ := E_line hm b e (g := act κ f (om N * dg (-1) 1)) (mem_E.2 ⟨by rw [act_mul f dn.ne]; simpa using J_S hN (act_om_mem_S_inv hN s), by
    rw [(hκ.space.2.2.2.1 f _ dn.ne).2.2.2 (.inr (by simp [om, dg])), e, act_smul' _ _ dn]
    rcases hδ with rfl | rfl <;> simp, fun p hp hpN => eig_K hN hp hpN s (b.eigen p hp hpN)⟩)
  have y1 : (conj y * y) • f = (1 : ℂ) • f := by
    rw [mul_smul, ← hy, ← act_smul' _ _ dn, ← hy, ← act_mul f (by simp [hN.ne']), show om N * dg (-1) 1 * (om N * dg (-1) 1) = dg N N by simp [om, dg],
      act_sc f (by simpa using hN), one_smul]
  have y2 : act κ f (om N) = conj y • act κ f (dg (-1) 1) := by
    rw [← act_smul' _ _ (by simp), ← hy, ← act_mul f (by simp [hN.ne'])]; congr 1; simp [om, dg]
  obtain ⟨e', he, r⟩ : ∃ e' : ℕ, e' ≤ 1 ∧ δ = (-1) ^ e' := hδ.elim (fun h => ⟨0, by simp, by simpa⟩) fun h => ⟨1, by simp, by simpa⟩
  refine ⟨fun n => √(n : ℝ) * co κ f n, e', conj y, ⟨⟨hN, b.form, b.ne, fun p hp _ => all p hp⟩, b.new⟩, ⟨by simp [h1], _, S_ex s, fun _ => rfl⟩, all, ⟨he, r ▸ e⟩, ?_, fun z => ?_⟩
  · have := congrArg norm (smul_left_injective ℂ b.ne y1)
    rw [norm_mul, norm_conj, norm_one] at this
    rw [norm_conj]; nlinarith [norm_nonneg y]
  · rw [apply_neg_inv_eq_act_frickeMatrix (κ := κ) f hN, y2, Pi.smul_apply, act_J, smul_eq_mul]; ring

omit hm in
lemma new_smul (b : IsNew κ χ f a) {x : ℂ} (hx : x ≠ 0) : IsNew κ χ (x • f) a := by
  have s := (form_iff b.pos).1 b.form
  have s' := Submodule.smul_mem _ x s
  refine ⟨⟨b.pos, (form_iff b.pos).2 s', smul_ne_zero hx b.ne, fun p hp hpN => ?_⟩, (new_iff b.pos s').2 fun g o => ?_⟩
  · rw [smul_comm, ← b.eigen p hp hpN]; exact (T κ χ p).map_smul _ _
  · rw [peterssonInner_smul_right _ (From_S b.pos _ o).1 s.1, (new_iff b.pos s).1 b.new g o, mul_zero]
lemma one_step : St_one κ χ := by
  intro f pu
  obtain ⟨δ, hδ, e⟩ := pure_sign pu
  obtain ⟨⟨a, b⟩, -⟩ := pu
  have n := co_ne hm b e
  refine ⟨(co κ f 1)⁻¹, normal hm (new_smul b (inv_ne_zero n)) hδ ?_ ?_⟩
  · rw [smul_comm, ← e]; exact (R κ).map_smul _ _
  · rw [co_smul _ ((form_iff b.pos).1 b.form)]; simp [n]

end GeneralLinearForms.ClassicalNewforms.Hecke

theorem GeneralLinearForms.ClassicalNewforms.s_one (h1 : ∀ κ, St_space κ) (h3 : ∀ κ, St_four κ) (h4 : ∀ κ, FormSpaceCharacterization₂ κ) (h5 : ∀ κ, PeterssonInnerProductCore κ) (h6 : All St_level) (h7 : All St_main) : All St_one := fun κ _ _ _ =>
  have : Hecke.H κ := ⟨h1 κ, h3 κ, h4 κ, h5 κ, h6 κ⟩
  Hecke.one_step (h7 κ)
