import Gln.AnabelianGeometry.TeichmullerForms.Prym.Values
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Jacobian
open Rigidity Module Filter RiemannSurface

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {D Z : Divisor k F} {f h x : F}
  {N : Submodule k F} {v w : Place k F}

theorem exists_le_degree_eq (hD : 0 ≤ D) {r : ℤ} (h₀ : 0 ≤ r) (hr : r ≤ D.degree) :
    ∃ E : Divisor k F, 0 ≤ E ∧ E ≤ D ∧ E.degree = r := by
  classical
  lift r to ℕ using h₀
  induction r with
  | zero => exact ⟨0, le_rfl, hD, by simp⟩
  | succ r ih =>
    obtain ⟨E, h₀, le, deg⟩ := ih (by omega)
    obtain ⟨-, v, hv⟩ := Finsupp.lt_def.1 (le.lt_of_ne (by rintro rfl; omega))
    refine ⟨E + .single v 1, add_nonneg h₀ (by simp), fun w => ?_, by simp [deg]⟩
    have := le w
    rw [Finsupp.add_apply, Finsupp.single_apply]
    grind

variable [IsFunctionField k F]

theorem mem_sections_iff_nonneg (hf : f ≠ 0) : f ∈ sections D ↔ 0 ≤ principalDivisor k f + D :=
  mem_sections.trans (or_iff_right hf)

theorem one_mem_sections (hD : 0 ≤ D) : 1 ∈ sections D := fun v => by
  simpa using WithZero.exp_le_exp.2 (hD v)

variable (k) in
theorem principalDivisor_mul (hf : f ≠ 0) (hh : h ≠ 0) :
    principalDivisor k (f * h) = principalDivisor k f + principalDivisor k h :=
  Finsupp.ext fun v => v.ord_mul hf hh

variable (k) in
theorem principalDivisor_inv (f : F) : principalDivisor k f⁻¹ = -principalDivisor k f :=
  Finsupp.ext fun v => v.ord_inv f

theorem sections_sub_single_le (D : Divisor k F) (v : Place k F) : sections (D - .single v 1) ≤ sections D :=
  sections_mono (by simp)

theorem exists_notMem_sections_sub (hf : f ≠ 0) (D : Divisor k F) (S : Finset (Place k F)) :
    ∃ v ∉ S, f ∉ sections (D - .single v 1) := by
  classical
  obtain ⟨v, hv⟩ := (S ∪ (principalDivisor k f + D).support).exists_notMem
  rw [Finset.notMem_union, Finsupp.notMem_support_iff] at hv
  refine ⟨v, hv.1, fun h => ?_⟩
  have := (mem_sections_iff_nonneg hf).1 h v
  rw [add_sub, Finsupp.sub_apply, hv.2] at this
  simp at this

variable [IsAlgClosed k]

theorem finrank_sections_sub_single (hf : f ∈ sections D) (hv : f ∉ sections (D - .single v 1)) :
    finrank k (sections (D - .single v 1)) + 1 = finrank k (sections D) := by
  have h₁ := Submodule.finrank_lt_finrank_of_lt ((sections_sub_single_le D v).lt_of_not_ge fun h => hv (h hf))
  have h₂ := finrank_sections_le (D := D - .single v 1) (D' := D) (by simp)
  rw [sub_sub_cancel, Finsupp.degree_single] at h₂
  omega

theorem exists_sections_sub_single_not_le (hN : ¬sections D ≤ N) (hD : 2 ≤ finrank k (sections D))
    (S : Finset (Place k F)) : ∃ v ∉ S, finrank k (sections (D - .single v 1)) + 1 = finrank k (sections D) ∧
      ¬sections (D - .single v 1) ≤ N := by
  by_contra! H
  have lt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 hN)
  have key {f : F} (hf : f ∈ sections D) (h₀ : f ≠ 0) :
      f ∉ sections D ⊓ N ∧ 1 ≤ finrank k ↥(sections D ⊓ N) := by
    obtain ⟨v, hv, out⟩ := exists_notMem_sections_sub h₀ D S
    have rank := finrank_sections_sub_single hf out
    rw [← Submodule.eq_of_le_of_finrank_le (le_inf (sections_sub_single_le D v) (H v hv rank)) (by omega)]
    exact ⟨out, by omega⟩
  obtain ⟨f, hf, h₀⟩ := (sections D).exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 (by omega))
  obtain ⟨h, hh, h₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 (key hf h₀).2)
  exact (key hh.1 h₁).1 hh

theorem exists_sections_sub_not_le (hN : ¬sections D ≤ N) {r : ℕ} (hr : r < finrank k (sections D)) :
    ∃ E : Divisor k F, 0 ≤ E ∧ E.degree = r ∧ finrank k (sections (D - E)) + r = finrank k (sections D) ∧
      ¬sections (D - E) ≤ N := by
  induction r with
  | zero => exact ⟨0, le_rfl, by simp, by rw [sub_zero]; simpa⟩
  | succ r ih =>
    obtain ⟨E, h₀, deg, rank, hE⟩ := ih (by omega)
    obtain ⟨v, -, e, hv⟩ := exists_sections_sub_single_not_le hE (by omega) ∅
    rw [sub_sub] at e hv
    refine ⟨E + Finsupp.single v (1 : ℤ), add_nonneg h₀ (by simp), by simp [deg], ?_, ?_⟩
    · omega
    · exact hv

theorem principalDivisor_eq_zero (hZ : 0 ≤ Z) (rank : finrank k (sections Z) ≤ 1) (hf : f ∈ sections Z) :
    principalDivisor k f = 0 := by
  have le : k ∙ (1 : F) ≤ sections Z := (Submodule.span_singleton_le_iff_mem _ _).2 (one_mem_sections hZ)
  rw [← Submodule.eq_of_le_of_finrank_le le (by rwa [finrank_span_singleton one_ne_zero]),
    Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  ext
  simp [Algebra.smul_def]

theorem exists_principalDivisor_of_degree_eq_zero (hD : D.degree = 0) (h : finrank k (sections D) ≠ 0) :
    ∃ f : F, f ≠ 0 ∧ principalDivisor k f = -D := by
  obtain ⟨f, hf, h₀⟩ := (sections D).exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 (by omega))
  have : (principalDivisor k f + D).degree = 0 := by simp [hD]
  replace := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => (mem_sections_iff_nonneg h₀).1 hf v).1 this
  exact ⟨f, h₀, eq_neg_of_add_eq_zero_left (Finsupp.ext fun v => by simpa using this v)⟩

variable [CharZero k]

theorem eq_of_principalDivisor_eq (hg : 1 ≤ genus k F) (hf : f ≠ 0)
    (e : principalDivisor k f = .single v 1 - .single w 1) : v = w := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  obtain ⟨u, hu, val⟩ := exists_mem_sections_canonicalDivisor hg hx w
  have h₁ := finrank_sections_sub_single (v := w) hu fun h => by
    simpa using WithZero.exp_le_exp.1 (val.ge.trans (h w))
  have h₂ := riemannRoch hx (.single w 1)
  rw [finrank_sections_canonicalDivisor hx] at h₁
  rw [Finsupp.degree_single] at h₂
  have := principalDivisor_eq_zero (Z := .single w 1) (by simp) (by omega)
    ((mem_sections_iff_nonneg hf).2 (by simp [e]))
  rwa [e, sub_eq_zero, Finsupp.single_left_inj one_ne_zero] at this

structure IsNonspecial (Z : Divisor k F) : Prop where
  nonneg : 0 ≤ Z
  degree_eq : Z.degree = genus k F
  finrank_eq : finrank k (sections Z) = 1

theorem exists_notMem_isNonspecial (hg : 2 ≤ genus k F) (hx : Transcendental k x) (deg : D.degree = 0)
    (hD : ∀ f : F, f ≠ 0 → principalDivisor k f ≠ D) (hN : ¬sections (canonicalDivisor k x + D) ≤ N) :
    ∃ f ∉ N, ∃ E Z : Divisor k F, 0 ≤ E ∧ E.degree + 2 = genus k F ∧ IsNonspecial Z ∧
      principalDivisor k f + (canonicalDivisor k x + D) = E + Z := by
  have h₁ := riemannRoch hx (canonicalDivisor k x + D)
  have h₂ : finrank k (sections (-D)) = 0 := not_not.1 fun h =>
    (exists_principalDivisor_of_degree_eq_zero (by simpa) h).elim fun f h => hD f h.1 (h.2.trans (neg_neg D))
  rw [sub_add_cancel_left, h₂, map_add, degree_canonicalDivisor hx] at h₁
  obtain ⟨E, h₀, d, rank, hE⟩ := exists_sections_sub_not_le hN (r := genus k F - 2) (by omega)
  obtain ⟨f, hf, out⟩ := Set.not_subset.1 hE
  refine ⟨f, out, E, _, h₀, by omega,
    ⟨(mem_sections_iff_nonneg (ne_of_mem_of_not_mem N.zero_mem out).symm).1 hf, ?_, ?_⟩, by abel⟩
  · simp only [map_add, map_sub, degree_principalDivisor, degree_canonicalDivisor hx]
    omega
  · rw [add_comm, finrank_sections_add_principalDivisor]
    omega

theorem exists_notMem_not_principal (hg : 2 ≤ genus k F) (hx : Transcendental k x)
    (hN : ¬sections (2 • canonicalDivisor k x) ≤ N) : ∃ q ∉ N, ∃ D : Divisor k F, D.degree = 0 ∧
      0 ≤ canonicalDivisor k x + D ∧ q ∈ sections (canonicalDivisor k x - D) ∧
        ∀ f : F, f ≠ 0 → principalDivisor k f ≠ D := by
  have deg := degree_canonicalDivisor hx
  generalize canonicalDivisor k x = K at *
  rw [two_nsmul] at hN
  have rank := finrank_sections_of_lt (D := K + K) (by rw [map_add]; omega)
  rw [map_add] at rank
  obtain ⟨v, -, e, hv⟩ := exists_sections_sub_single_not_le hN (by omega) ∅
  obtain ⟨w, ne, -, hw⟩ := exists_sections_sub_single_not_le hv (by omega) {v}
  obtain ⟨q, hq, out⟩ := Set.not_subset.1 hw
  have q₀ := (ne_of_mem_of_not_mem N.zero_mem out).symm
  obtain ⟨E, h₀, le, d⟩ := exists_le_degree_eq ((mem_sections_iff_nonneg q₀).1 hq)
    (r := 2 * genus k F - 3) (by omega) (by simp; omega)
  refine ⟨q, out, ?_⟩
  by_contra! H
  have key (v w) (le : E ≤ principalDivisor k q + (K + K - .single v 1 - .single w 1)) :=
    H (E + .single v 1 - K) (by simp; omega) (by rw [add_sub_cancel]; exact add_nonneg h₀ (by simp))
      ((mem_sections_iff_nonneg q₀).2 ((add_nonneg (sub_nonneg.2 le)
        (by simp : (0 : Divisor k F) ≤ .single w 1)).trans_eq (by abel)))
  obtain ⟨f, hf, e₁⟩ := key v w le
  obtain ⟨h, hh, e₂⟩ := key w v (by rwa [sub_right_comm])
  refine ne (Finset.mem_singleton.2 (eq_of_principalDivisor_eq (by omega) (mul_ne_zero hh (inv_ne_zero hf)) ?_))
  rw [principalDivisor_mul k hh (inv_ne_zero hf), principalDivisor_inv, e₁, e₂]
  abel

theorem exists_notMem_two_isNonspecial (hg : 2 ≤ genus k F) (hx : Transcendental k x)
    (hN : ¬sections (2 • canonicalDivisor k x) ≤ N) : ∃ q ∉ N, ∃ E E' Z Z' : Divisor k F, 0 ≤ E ∧ 0 ≤ E' ∧
      E.degree + 2 = genus k F ∧ IsNonspecial Z ∧ IsNonspecial Z' ∧
        principalDivisor k q + 2 • canonicalDivisor k x = E + Z + (E' + Z') := by
  obtain ⟨q, out, D, deg, pos, hq, hD⟩ := exists_notMem_not_principal hg hx hN
  obtain ⟨f, hf, E, Z, hE, d, hZ, e⟩ := exists_notMem_isNonspecial (N := N.comap (.mulRight k q)) hg hx deg hD
    fun h => out (by simpa using h (one_mem_sections pos))
  obtain ⟨h, hh : f * h ∉ N, E', Z', hE', -, hZ', e'⟩ :=
    exists_notMem_isNonspecial (N := N.comap (.mulLeft k f)) (D := -D) hg hx (by simpa)
      (fun f hf e => hD f⁻¹ (inv_ne_zero hf) (by rw [principalDivisor_inv, e, neg_neg]))
      fun h => hf (h (x := q) (by rwa [← sub_eq_add_neg]))
  have h₀ := mul_ne_zero_iff.1 (ne_of_mem_of_not_mem N.zero_mem hh).symm
  refine ⟨_, hh, E, E', Z, Z', hE, hE', d, hZ, hZ', ?_⟩
  rw [← e, ← e', principalDivisor_mul k h₀.1 h₀.2]
  abel

omit [CharZero k] in
theorem comp_mem_of_eventually_eval_mem {X : Type*} {r : X → F} (hr : ∀ d, r d ∈ sections D)
    {M : Submodule k (X → k)} (H : ∀ᶠ v : Place k F in cofinite,
      (∀ d, r d ∈ v.ring) → (fun d => v.eval (r d)) ∈ M) (μ : Dual k F) : (fun d => μ (r d)) ∈ M := by
  obtain ⟨G, hG, good⟩ := (H.and D.support.eventually_cofinite_notMem).exists_mem
  have reg (v : G) (f : sections D) : f.1 ∈ v.1.ring := v.1.valuation_le_one_iff.1 <| by
    simpa [Finsupp.notMem_support_iff.1 (good v v.2).2] using f.2 v
  let L (v : G) : Dual k (sections D) :=
    ⟨⟨fun f => v.1.eval f, fun f h => eval_add (reg v f) (reg v h)⟩, fun c f => eval_smul _ c _⟩
  have le : Submodule.span k (.range L) ≤ M.comap (.pi fun d => Dual.eval k (sections D) ⟨r d, hr d⟩) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun v => (good v v.2).1 fun d => reg v ⟨_, hr d⟩)
  refine le (x := μ.domRestrict _) (FiniteDimensional.mem_span_of_iInf_ker_le_ker fun f hf => ?_)
  have : f.1 = 0 := eq_of_frequently_eval_eq (k := k) <| Eventually.frequently <| by
    filter_upwards [hG] with v hv
    rw [eval_zero]
    exact (Submodule.mem_iInf _).1 hf ⟨v, hv⟩
  simp [this]

end MainClauses.AnabelianReciprocity.Forms.Prym.Jacobian
