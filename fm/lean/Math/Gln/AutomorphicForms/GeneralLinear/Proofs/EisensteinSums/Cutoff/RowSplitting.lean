import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.RowReplacement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRowCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fT {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (i : Fin n) (r : Fin n → R) (h : ∀ b, f (r b) = if i = b then 1 else 0)
    (a b : Fin n) : f (T i r a b) = (1 : Matrix (Fin n) (Fin n) R') a b := by
  unfold T; rw [Matrix.one_apply]
  by_cases h1 : a = i
  · subst h1; simp [h]
  · rw [if_neg h1]; split_ifs <;> simp

section
variable {v : Pl k}
def mb (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (r : ℝ) : Prop := ∀ a b, ‖A a b‖ ≤ r
theorem mb.add {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r} (h : mb A r) (h' : mb B r) : mb (A + B) r := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (h' a b))
theorem mb.mul {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r s} (h : mb A r) (h' : mb B s) : mb (A * B) (r * s) := fun a b =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ((norm_nonneg _).trans (h a b)) ((norm_nonneg _).trans (h' a b)))
    fun c _ => norm_mul_le_of_le (h a c) (h' c b)
theorem mb.neg {A : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r} (h : mb A r) : mb (-A) r := fun a b => (norm_neg _).trans_le (h a b)
end
theorem archComponent_eq_one_of_near₄ {S : Set (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
theorem near_mul (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M ε} {x y : G k n} (h : Near S 0 M x) (h' : Near S ε M y) : Near S ε M (x * y) :=
  ⟨by simpa [archComponent_eq_one_of_near₄ h] using h'.1, fun v e => by simp [h.2.1 v e, h'.2.1 v e], fun v => by
    rw [map_mul, Units.val_mul, show (gv v x).val * (gv v y).val - 1 = ((gv v x).val - 1) * (gv v y).val + ((gv v y).val - 1) by
      noncomm_ring]
    exact ⟨mul_mem (h.2.2 v).1 (h'.2.2 v).1, mb.add (mul_one ‖pv v M.val‖ ▸ mb.mul (h.2.2 v).2
      fun a b => ((C.ko v _).1 (h'.2.2 v).1 a b).1) (h'.2.2 v).2⟩⟩
theorem near_inv (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M} {x : G k n} (h : Near S 0 M x) : Near S 0 M x⁻¹ :=
  ⟨by simp [archComponent_eq_one_of_near₄ h], fun v e => by simp [h.2.1 v e], fun v => by
    rw [map_inv, show ((gv v x)⁻¹).val - 1 = -(((gv v x).val - 1) * ((gv v x)⁻¹).val) by rw [sub_mul, Units.mul_inv, one_mul, neg_sub]]
    exact ⟨inv_mem (h.2.2 v).1, mb.neg (mul_one ‖pv v M.val‖ ▸ mb.mul (h.2.2 v).2 fun a b => ((C.ko v _).1 (h.2.2 v).1 a b).2)⟩⟩
theorem near_mono {S : Set (Pl k)} {M M' : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y)
    (hM : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near S 0 M' y :=
  ⟨h.1, h.2.1, fun v => ⟨(h.2.2 v).1, fun a b => ((h.2.2 v).2 a b).trans (hM v)⟩⟩

theorem on_near {S : Finset (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : IsTrivialOffPlaces S y := ⟨archComponent_eq_one_of_near₄ h, h.2.1⟩
theorem on_mul {S : Finset (Pl k)} {x y : G k n} (h : IsTrivialOffPlaces S x) (h' : IsTrivialOffPlaces S y) : IsTrivialOffPlaces S (x * y) :=
  ⟨by simp [h.1, h'.1], fun v e => by simp [h.2 v e, h'.2 v e]⟩
theorem on_inv {S : Finset (Pl k)} {x : G k n} (h : IsTrivialOffPlaces S x) : IsTrivialOffPlaces S x⁻¹ := ⟨by simp [h.1], fun v e => by simp [h.2 v e]⟩
theorem comm (C : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {e x : G k n} (h : IsTrivialOffPlaces S e) (hx : Ofs S x) : e * x = x * e :=
  C.ext _ _ (by simp [h.1]) fun v => by
    by_cases hv : v ∈ S
    · simp [hx v hv]
    · simp [h.2 v (by simpa using hv)]
theorem rowCongruent_of_near {S : Finset (Pl k)} {M} {y : G k n} (l : ℕ) (h : Near S 0 M y) : IsRowCongruentToBasisVector S M l y := fun v _ a b _ _ => by
  have := (h.2.2 v).2 a b
  simpa [Matrix.sub_apply, Matrix.one_apply] using this

theorem exists_adele_mul_eq_one_of_components (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (x : Ad k) (h1 : pinf x = 1) (h2 : ∀ v, pv v x ≠ 0) (h3 : ∀ v ∉ S, pv v x = 1) :
    ∃ u, x * u = 1 := by
  obtain ⟨y, y1, y2⟩ := hb.ex 1 (fun v => (pv v x)⁻¹) (Filter.Eventually.mono
    (S.finite_toSet.compl_mem_cofinite : ∀ᶠ v in cofinite, v ∈ ((S : Set (Pl k))ᶜ)) fun v hv => by rw [h3 v (by simpa using hv)]; simp)
  exact ⟨y, hb.ext _ _ (by simp [h1, y1]) fun v => by rw [map_mul, y2, map_one, mul_inv_cancel₀ (h2 v)]⟩

theorem exE (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {M : (Ad k)ˣ} {l : ℕ} (i : Fin n) (hi : i.val = l)
    (lt : ∀ v ∈ S, ‖pv v M.val‖ < 1) {g : G k n} (hg : IsTrivialOffPlaces S g) (hr : IsRowCongruentToBasisVector S M l g) :
    ∃ e : G k n, Near S 0 M e ∧ IsIdentityOffRowSegment l e ∧ ∀ b ≤ i, e.val i b = g.val i b := by
  have pI : ∀ a b, pinf (g.val a b) = if a = b then 1 else 0 := fun a b => by
    have := congrArg (fun y : GL (Fin n) (EE k) => y.val a b) hg.1
    simp only [Units.val_one, Matrix.one_apply] at this
    exact this
  have pO : ∀ v ∉ S, ∀ a b, pv v (g.val a b) = if a = b then 1 else 0 := fun v hv a b => by
    have := congrArg (fun y : GL (Fin n) (v.adicCompletion k) => y.val a b) (hg.2 v (by simpa using hv))
    simp only [Units.val_one, Matrix.one_apply] at this
    exact this
  have pS : ∀ v ∈ S, ∀ b ≤ i, ‖pv v (g.val i b) - (if i = b then 1 else 0)‖ ≤ ‖pv v M.val‖ := fun v hv b hbi =>
    hr v hv i b hi (by rw [← hi]; exact hbi)
  set r : Fin n → Ad k := fun b => if b ≤ i then g.val i b else 0 with hrd
  have ri : r i = g.val i i := by simp [hrd]
  have rI : ∀ b, pinf (r b) = if i = b then 1 else 0 := fun b => by
    by_cases h : b ≤ i
    · simp only [hrd, if_pos h, pI]
    · simp only [hrd, if_neg h, map_zero]; rw [if_neg fun e => h e.ge]
  have rO : ∀ v ∉ S, ∀ b, pv v (r b) = if i = b then 1 else 0 := fun v hv b => by
    by_cases h : b ≤ i
    · simp only [hrd, if_pos h, pO v hv]
    · simp only [hrd, if_neg h, map_zero]; rw [if_neg fun e => h e.ge]
  have rS : ∀ v ∈ S, ∀ b, ‖pv v (r b) - (if i = b then 1 else 0)‖ ≤ ‖pv v M.val‖ := fun v hv b => by
    by_cases h : b ≤ i
    · simp only [hrd, if_pos h]; exact pS v hv b h
    · simp only [hrd, if_neg h, map_zero]; rw [if_neg fun e => h e.ge]; simp
  have r1 : ∀ v ∈ S, ∀ b, ‖pv v (r b)‖ ≤ 1 := fun v hv b => by
    have : pv v (r b) = (pv v (r b) - (if i = b then 1 else 0)) + (if i = b then 1 else 0) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((rS v hv b).trans (lt v hv).le) ?_)
    split_ifs <;> simp
  have r2 : ∀ v ∈ S, 1 ≤ ‖pv v (r i)‖ := fun v hv => by
    by_contra hc
    have h1 := rS v hv i
    rw [if_pos rfl] at h1
    have h2 : ‖(1 : v.adicCompletion k)‖ ≤ max ‖pv v (r i)‖ ‖pv v (r i) - 1‖ := by
      have := IsUltrametricDist.norm_add_le_max (pv v (r i)) (-(pv v (r i) - 1))
      rwa [norm_neg, show pv v (r i) + -(pv v (r i) - 1) = 1 by ring] at this
    rw [norm_one] at h2
    have := max_lt (not_le.1 hc) (h1.trans_lt (lt v hv))
    linarith
  obtain ⟨u, hu⟩ := exists_adele_mul_eq_one_of_components hb S (r i) (by rw [rI, if_pos rfl]) (fun v h0 => by
    by_cases hv : v ∈ S
    · have := r2 v hv; rw [h0, norm_zero] at this; linarith
    · rw [rO v hv, if_pos rfl] at h0; exact one_ne_zero h0) (fun v hv => by rw [rO v hv, if_pos rfl])
  obtain ⟨e, e1, e2⟩ := exT i r u hu
  have u1 : ∀ v ∈ S, ‖pv v u‖ ≤ 1 := fun v hv => by
    have : ‖pv v (r i)‖ * ‖pv v u‖ = 1 := by rw [← norm_mul, ← map_mul, hu, map_one, norm_one]
    rw [← this]; exact le_mul_of_one_le_left (norm_nonneg _) (r2 v hv)
  have gI : glInfiniteComponent e = 1 := Units.ext (Matrix.ext fun a b => by
    show pinf (e.val a b) = _
    rw [e1]; exact fT pinf i r rI a b)
  have gO : ∀ v ∉ S, gv v e = 1 := fun v hv => Units.ext (Matrix.ext fun a b => by
    show pv v (e.val a b) = _
    rw [e1]; exact fT (pv v) i r (rO v hv) a b)
  refine ⟨e, ⟨by rw [gI]; simp, fun v hv => gO v (by simpa using hv), fun v => ?_⟩, fun a b h => ?_, fun b hbi => ?_⟩
  · by_cases hv : v ∈ S
    · refine ⟨(C.ko v _).2 fun a b => ⟨?_, ?_⟩, fun a b => ?_⟩
      · show ‖pv v (e.val a b)‖ ≤ 1
        rw [e1]; unfold T; split_ifs
        · exact r1 v hv b
        · simp
        · simp
      · show ‖pv v (e.inv a b)‖ ≤ 1
        rw [e2]; unfold T; dsimp only; split_ifs
        · exact u1 v hv
        · rw [map_mul, map_neg, norm_mul, norm_neg]; exact mul_le_one₀ (r1 v hv b) (norm_nonneg _) (u1 v hv)
        · simp
        · simp
      · show ‖pv v (e.val a b) - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ _
        rw [e1, Matrix.one_apply]; unfold T
        by_cases h1 : a = i
        · subst h1; rw [if_pos rfl]; exact rS v hv b
        · rw [if_neg h1]; split_ifs <;> simp
    · rw [gO v hv]; simp [one_mem]
  · rw [e1]; unfold T
    by_cases h1 : a = i
    · subst h1
      have hb' : ¬ b ≤ a := by
        rcases h with h | h
        · exact absurd hi h
        · rw [Fin.le_def]; omega
      rw [if_pos rfl, if_neg fun e => hb' e.ge]; simp [hrd, hb']
    · rw [if_neg h1]
  · rw [e1]; unfold T; rw [if_pos rfl]; simp [hrd, hbi]

theorem split (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {M : (Ad k)ˣ} {l : ℕ} (hl : l < n)
    (lt : ∀ v ∈ S, ‖pv v M.val‖ < 1) {g : G k n} (hg : IsTrivialOffPlaces S g) (hq : IsUnipotentFromRow (l + 1) g) (hr : IsRowCongruentToBasisVector S M l g) :
    ∃ e h : G k n, Near S 0 M e ∧ IsIdentityOffRowSegment l e ∧ IsUnipotentFromRow l h ∧ IsTrivialOffPlaces S h ∧ g = h * e := by
  obtain ⟨e, e1, e2, e3⟩ := exE hb C ⟨l, hl⟩ rfl lt hg hr
  exact ⟨e, g * e⁻¹, e1, e2, partialUnipotent_of_rowReplacement e2 ⟨l, hl⟩ rfl hq e3, on_mul hg (on_inv (on_near e1)), by group⟩

end GeneralLinearForms.Proofs₂.OneRowCutoff
