import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)

theorem u3_coef {F : Type} [Field F] (S : Subring F) (s : Multiset F) (h : ∀ r ∈ s, r ∈ S) (n : ℕ) :
    ((s.map fun r => X - C r).prod).coeff n ∈ S := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    have h1 := fun m => ih (fun r hr => h r (Multiset.mem_cons_of_mem hr)) m
    refine S.sub_mem ?_ (S.mul_mem (h a (Multiset.mem_cons_self a s)) (h1 n))
    cases n with
    | zero => rw [mul_coeff_zero, coeff_X_zero, zero_mul]; exact S.zero_mem
    | succ n => rw [coeff_X_mul]; exact h1 n

theorem u3_root {F : Type} [Field F] (W : ValuationSubring F) (Q : F[X]) (hm : Q.Monic) (hc : ∀ n, Q.coeff n ∈ W) {a : F}
    (ha : Q.eval a = 0) : a ∈ W := by
  have hs : (↑Q.coeffs : Set F) ⊆ W.toSubring := fun z hz => by
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.1 (by simpa using hz)
    exact hc n
  have hi : IsIntegral W.toSubring a := ⟨Q.toSubring W.toSubring hs, (monic_toSubring _ _ _).2 hm, by
    rw [eval₂_eq_eval_map]
    show eval a (map W.toSubring.subtype _) = 0
    rw [map_toSubring]; exact ha⟩
  exact mem_valuationSubring_of_isIntegral₆ hi W fun r => r.2

theorem u3_conj {K F : Type} [Field K] [Field F] [Algebra K F] (L : IntermediateField K F) (R : Subring F) (hR : ∀ r ∈ R, r ∈ L)
    (σ : F ≃ₐ[L] F) {a : F} (ha : IsIntegral R a) : IsIntegral R (σ a) := by
  obtain ⟨P, hm, h0⟩ := ha
  refine ⟨P, hm, ?_⟩
  have : (σ : F →+* F).comp (algebraMap R F) = algebraMap R F := by
    ext r; exact σ.commutes ⟨r.1, hR _ r.2⟩
  have h1 := hom_eval₂ P (algebraMap R F) (σ : F →+* F) a
  rw [h0, map_zero, this] at h1
  exact h1.symm

theorem u3_fin {K F : Type} [Field K] [Field F] [Algebra K F] (L : IntermediateField K F) [IsGalois L F] (a : F) :
    (Set.range fun σ : F ≃ₐ[L] F => σ a).Finite := by
  have hi : IsIntegral L a := (IsGalois.to_normal (F := L) (E := F)).isIntegral a
  refine ((minpoly L a).rootSet_finite F).subset ?_
  rintro _ ⟨σ, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero hi, ?_⟩
  have := aeval_algHom_apply (σ : F →ₐ[L] F) a (minpoly L a)
  rw [minpoly.aeval, map_zero] at this
  exact this

theorem u3_sup (S : Set ℝ) (hS : S.Finite) (h : ∀ s ∈ S, s < 1) : ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∀ s ∈ S, s ≤ θ := by
  have hf : (insert 0 S).Finite := hS.insert 0
  have hm := Set.Nonempty.csSup_mem (Set.insert_nonempty 0 S) hf
  refine ⟨sSup (insert 0 S), le_csSup hf.bddAbove (Set.mem_insert _ _), ?_, fun s hs =>
    le_csSup hf.bddAbove (Set.mem_insert_of_mem _ hs)⟩
  rcases hm with h0 | h0
  · rw [h0]; norm_num
  · exact h _ h0

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
variable (p) in
abbrev u3S (y : F) : Subring F := Subring.closure (insert y (Set.range (algebraMap (Qb p) F)))
variable (p) in
abbrev elementSubring (y : F) : Subring F := Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))
variable (p F) in
def auxiliarySubmonoid : Submonoid F where
  carrier := {m | ∃ c : Qb p, c ≠ 0 ∧ ‖c‖ ≤ 1 ∧ m = algebraMap _ F c}
  mul_mem' := by
    rintro _ _ ⟨c, h1, h2, rfl⟩ ⟨d, h3, h4, rfl⟩
    exact ⟨c * d, mul_ne_zero h1 h3, by rw [norm_mul]; exact mul_le_one₀ h2 (norm_nonneg _) h4, (map_mul _ _ _).symm⟩
  one_mem' := ⟨1, one_ne_zero, by simp, (map_one _).symm⟩

theorem u3_M_R (y : F) : ∀ m ∈ auxiliarySubmonoid p F, m ∈ elementSubring p y := by
  rintro _ ⟨c, _, h2, rfl⟩
  exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, h2, rfl⟩)

theorem u3_den (y : F) : ∀ s ∈ u3S p y, ∃ m ∈ auxiliarySubmonoid p F, m * s ∈ elementSubring p y := by
  intro s hs
  induction hs using Subring.closure_induction with
  | mem s hs =>
    rcases hs with rfl | ⟨c, rfl⟩
    · exact ⟨1, (auxiliarySubmonoid p F).one_mem, by rw [one_mul]; exact Subring.subset_closure (Set.mem_insert _ _)⟩
    · by_cases h : ‖c‖ ≤ 1
      · exact ⟨1, (auxiliarySubmonoid p F).one_mem, by rw [one_mul]; exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, h, rfl⟩)⟩
      · have hc0 : c ≠ 0 := by rintro rfl; simp at h
        refine ⟨algebraMap _ F c⁻¹, ⟨c⁻¹, inv_ne_zero hc0, ?_, rfl⟩, ?_⟩
        · rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
        · rw [← map_mul, inv_mul_cancel₀ hc0, map_one]; exact Subring.one_mem _
  | zero => exact ⟨1, (auxiliarySubmonoid p F).one_mem, by rw [mul_zero]; exact Subring.zero_mem _⟩
  | one => exact ⟨1, (auxiliarySubmonoid p F).one_mem, by rw [mul_one]; exact Subring.one_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm, h1⟩ := ha
    obtain ⟨n, hn, h2⟩ := hb
    refine ⟨m * n, (auxiliarySubmonoid p F).mul_mem hm hn, ?_⟩
    have : m * n * (a + b) = n * (m * a) + m * (n * b) := by ring
    rw [this]
    exact Subring.add_mem _ (Subring.mul_mem _ (u3_M_R y n hn) h1) (Subring.mul_mem _ (u3_M_R y m hm) h2)
  | neg a _ ha =>
    obtain ⟨m, hm, h1⟩ := ha
    exact ⟨m, hm, by rw [mul_neg]; exact Subring.neg_mem _ h1⟩
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm, h1⟩ := ha
    obtain ⟨n, hn, h2⟩ := hb
    refine ⟨m * n, (auxiliarySubmonoid p F).mul_mem hm hn, ?_⟩
    have : m * n * (a * b) = (m * a) * (n * b) := by ring
    rw [this]; exact Subring.mul_mem _ h1 h2

theorem u3_S_L (L : IntermediateField (Qb p) F) {y : F} (hy : y ∈ L) : ∀ r ∈ u3S p y, r ∈ L := by
  have : u3S p y ≤ L.toSubring := (Subring.closure_le).2 (by
    rintro z (rfl | ⟨c, rfl⟩)
    · exact hy
    · exact L.algebraMap_mem c)
  exact fun r hr => this hr

theorem u3_R_S (y : F) : elementSubring p y ≤ u3S p y := Subring.closure_mono (Set.insert_subset_insert (Set.image_subset_range _ _))

theorem isIntegral_elementSubring_of_abs_conj_le_one (hv : IsNonarchimedean v) (L : IntermediateField (Qb p) F) [IsGalois L F] {y : F} (hy : y ∈ L)
    (h2 : ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y) {a : F} (ha : IsIntegral (u3S p y) a)
    (hb : ∀ σ : F ≃ₐ[L] F, v (σ a) ≤ 1) : IsIntegral (elementSubring p y) a := by
  have hn : Normal L F := IsGalois.to_normal
  have hi : IsIntegral L a := hn.isIntegral a
  have hPm : ((minpoly L a).map (algebraMap L F)).Monic := (minpoly.monic hi).map _
  have hPF := (hn.splits a).eq_prod_roots_of_monic hPm
  have hroot : ∀ r ∈ ((minpoly L a).map (algebraMap L F)).roots, ∃ σ : F ≃ₐ[L] F, σ a = r := by
    intro r hr
    rw [mem_roots hPm.ne_zero, IsRoot.def, eval_map_algebraMap] at hr
    exact minpoly.exists_algEquiv_of_root' hi.isAlgebraic hr
  have c1 : ∀ n, v (((minpoly L a).map (algebraMap L F)).coeff n) ≤ 1 := fun n => by
    have := u3_coef (normValuationSubring hv).toSubring _ (fun r hr => by
      obtain ⟨σ, rfl⟩ := hroot r hr
      exact (mem_normValuationSubring_iff hv).2 (hb σ)) n
    rw [← hPF] at this
    exact (mem_normValuationSubring_iff hv).1 this
  have c2 : ∀ n, IsIntegral (u3S p y) (((minpoly L a).map (algebraMap L F)).coeff n) := fun n => by
    have := u3_coef (integralClosure (u3S p y) F).toSubring _ (fun r hr => by
      obtain ⟨σ, rfl⟩ := hroot r hr
      exact u3_conj L _ (u3_S_L L hy) σ ha) n
    rw [← hPF] at this
    exact this
  have c4 : ∀ n, IsIntegral (elementSubring p y) (((minpoly L a).map (algebraMap L F)).coeff n) := fun n => by
    obtain ⟨m, ⟨c, hc0, _, rfl⟩, hm⟩ := d1_sc (elementSubring p y) (u3S p y) (auxiliarySubmonoid p F) (u3_M_R y) (u3_den y) (c2 n)
    have c3 : ((minpoly L a).map (algebraMap L F)).coeff n ∈ L := by rw [coeff_map]; exact ((minpoly L a).coeff n).2
    have e1 : c⁻¹ • (algebraMap (Qb p) F c * ((minpoly L a).map (algebraMap L F)).coeff n) =
        ((minpoly L a).map (algebraMap L F)).coeff n := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
    have := h2 _ ⟨L.mul_mem (L.algebraMap_mem c) c3, hm⟩ c⁻¹ (by rw [e1]; exact c1 n)
    rw [e1] at this
    exact this.2
  exact isIntegral_of_forall_valuationSubring_mem fun W hW => u3_root W _ hPm (fun n => mem_valuationSubring_of_isIntegral₆ (c4 n) W hW) (by
    rw [eval_map_algebraMap]; exact minpoly.aeval L a)
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
