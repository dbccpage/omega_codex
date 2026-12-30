import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaReduction
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalIntegrands
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SL2Algebra
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.NRAISp
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
variable {n : ℕ}
theorem ab_one' {x : ℂ} (h : ‖x‖ = 1) (s : ℂ) : ab x s = 1 := by simp [ab, h]
theorem row (w : MaximalCompactGL ℂ (n + 1)) (hw : Rm n * w.1.val = Rm n) (a : Fin n) (c : Fin (n + 1)) :
    w.1.val a.castSucc c = if a.val = c.val then 1 else 0 := by
  have := congrFun (congrFun hw a) c
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.leadingInclusionMatrix_transpose_mul_apply n.le_succ] at this
  have e : a.castLE n.le_succ = a.castSucc := rfl
  rw [e] at this
  rw [this]
  simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.LeadingInclusionMatrix, eq_comm]
theorem sec_D {l' : ℕ → ℤ} {μ' : ℕ → ℂ} {h : Fn (n + 1)} (hs : IsLowerBorelSection (chs l' μ' (n + 1)) h) (w : MaximalCompactGL ℂ (n + 1))
    (hw : Rm n * w.1.val = Rm n) (g : G ℂ (n + 1)) : h (w.1 * g) = chC (l' n) (μ' n) (dt w.1) * h g := by
  have tri : w.1.valᵀ.BlockTriangular id := by
    intro i j hij
    have hj : j.val < n := by
      have : j.val < i.val := hij
      have := i.2
      omega
    have e := row w hw ⟨j.val, hj⟩ i
    have e2 : (⟨j.val, hj⟩ : Fin n).castSucc = j := rfl
    rw [e2] at e
    rw [transpose_apply, e, if_neg]
    have : j.val < i.val := hij
    show ¬ j.val = i.val
    omega
  have d1 : ∀ a : Fin n, w.1.val a.castSucc a.castSucc = 1 := fun a => by rw [row w hw]; simp
  have hdt : dt w.1 = w.1.val (Fin.last n) (Fin.last n) := by
    rw [dt, ← det_transpose, det_of_upperTriangular tri, Fin.prod_univ_castSucc]
    simp [d1]
  have hn : ‖w.1.val (Fin.last n) (Fin.last n)‖ = 1 := by rw [← hdt]; exact ArchimedeanWhittakerTheory.Jac.K_det w.2
  rw [hs.2 w.1 g tri, Fin.prod_univ_castSucc, hdt]
  simp only [d1, ab_one' hn, ab_one' (norm_one (α := ℂ))]
  simp [chs, NRAISp.chC_one]
theorem sec_em {l' : ℕ → ℤ} {μ' : ℕ → ℂ} {h : Fn (n + 1)} (hs : IsLowerBorelSection (chs l' μ' (n + 1)) h) (t : G ℂ n) (ht : t ∈ MaximalCompactGL ℂ n)
    (hd : t.val.IsDiag) (g : G ℂ (n + 1)) : h (em t * g) = (∏ a, chs l' μ' n a (t.val a a)) * h g := by
  have tri : (em t).valᵀ.BlockTriangular id := by
    intro i j hij
    have hne : j ≠ i := fun e => by
      have : j.val < i.val := hij
      rw [e] at this
      exact lt_irrefl _ this
    rw [transpose_apply, em_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    split_ifs with hc
    · exact hd fun e => hne (Fin.ext (by simpa [Fin.ext_iff] using e))
    · simp [one_apply, hne]
  have hn : ∀ a, ‖t.val a a‖ = 1 := fun a => by
    have := ArchimedeanWhittakerTheory.Jac.K_row ht a
    rw [Finset.sum_eq_single a (fun c _ hc => by rw [hd (Ne.symm hc)]; simp) (by simp)] at this
    nlinarith [norm_nonneg (t.val a a), sq_nonneg (‖t.val a a‖ - 1)]
  have d1 : ∀ a : Fin n, (em t).val a.castSucc a.castSucc = t.val a a := fun a => by
    rw [em_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_pos ⟨a.2, a.2⟩]; rfl
  have d2 : (em t).val (Fin.last n) (Fin.last n) = 1 := by
    rw [em_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp)]; simp
  rw [hs.2 (em t) g tri, Fin.prod_univ_castSucc]
  simp only [d1, d2, ab_one' (hn _), ab_one' (norm_one (α := ℂ))]
  simp [chs, NRAISp.chC_one]
end CyclicBaseChange.I.NRAISp
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections NRAISp
theorem pGD : PGD := parts_lemma111
theorem span (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hP : PGF) (hD : PGD) (hK : KP) (hG : GS) (hB : SB) : Span := by
  intro b l μ α n
  induction n with
  | zero =>
    intro _ f _
    refine ⟨fun _ => f 1, ?_⟩
    have hs : ∀ g : Gc 0, g = 1 := fun g => Units.ext (Matrix.ext fun a => a.elim0)
    have e : (f, fun _ : Gc 0 => f 1) = f 1 • ((1 : Fn 0), (1 : Fn 0)) := by
      refine Prod.ext (funext fun g => ?_) (funext fun g => ?_) <;> simp [hs g]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | succ n ih =>
    intro hSm f hf
    have hSn : Sm α μ n := ⟨hSm.1, hSm.2.1, fun a ha => hSm.2.2 a (by omega)⟩
    have hR : (μG ℂ n).IsMulRightInvariant := (hI ℂ n).2.2.2.1
    let U : Submodule ℂ (Fn (n + 1)) := (S b l μ (n + 1)).map (LinearMap.fst ℂ (Fn (n + 1)) (Fn (n + 1)))
    have key := ((hK (n + 1)).2.2.2 l μ).2.2.2.2.2 U ?_ ?_ f hf
    · obtain ⟨u, hu, e⟩ := key
      refine ⟨u.2, ?_⟩
      have : (f, u.2) = u := Prod.ext e.symm rfl
      rwa [this]
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hB b l μ α (n + 1) hSm u hu
      exact ⟨h1, fun k hk => ⟨_, h3 k hk, rfl⟩⟩
    · intro h hh hU
      have hsec := hh.1
      have hcont : Continuous h := hsec.1
      refine ((hK (n + 1)).2.2.2 (-l) (-μ)).1 h hsec fun k₀ hk₀ => ?_
      have hθ : ∀ w : MaximalCompactGL ℂ (n + 1), Rm n * w.1.val = Rm n → ∀ g, h (w.1 * g) = chC (-(l n)) (-(μ n)) (dt w.1) * h g :=
        fun w hw g => sec_D hsec w hw g
      let F : Fn n := fun κ => h (em κ * k₀)
      have hFc : Continuous F := hcont.comp (em_cont.mul continuous_const)
      obtain ⟨f', hf', hfe⟩ := ((hK n).2.2.2 (-l) (-μ)).2.2.2.1 F hFc fun t ht hd k hk => by
        show h (em (t * k) * k₀) = _ * h (em k * k₀)
        rw [em_mul, mul_assoc]
        exact sec_em hsec t ht hd _
      have z : f' = 0 := ((hK n).2.2.2 (-l) (-μ)).2.2.1 f' hf' fun g hg => by
        rw [neg_neg, neg_neg] at hg
        obtain ⟨W, hW⟩ := ih hSn g hg
        have hz : ∀ Φ, PG Φ → pr (GodementSection (chC (l n) (μ n)) g Φ) h = 0 := fun Φ hΦ =>
          hU _ ⟨(GodementSection (chC (l n) (μ n)) g Φ, God b (chC (l n) (μ n)) W Φ),
            Submodule.subset_span ⟨(g, W), hW, Φ, hΦ, rfl⟩, rfl⟩
        have hgs := fun (a : ℝ) (ha : 0 < a) => (hG n l μ α g 0 hSm hg.1).2 1 a ha
        have := van (l0 := l n) (μ0 := μ n) hR hP hg.1.1 hcont hθ hgs hz ⟨k₀, hk₀⟩
        rw [← this]
        refine integral_congr_ae (ae_of_all _ fun κ => ?_)
        show f' κ.1 * g κ.1 = g κ.1 * h (em κ.1 * k₀)
        rw [hfe _ κ.2, mul_comm]
      have h1 : F 1 = 0 := by rw [← hfe 1 (one_mem _), z]; rfl
      simpa [F, em_one] using h1
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set MvPolynomial
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.PolynomialSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
variable {n : ℕ}
abbrev Sg (n : ℕ) := (Fin n × Fin n) × Bool
abbrev MatrixEntryPolynomial (n : ℕ) := MvPolynomial (Sg n) ℂ
abbrev Mx (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev R2 (n : ℕ) := MvPolynomial (Sg n ⊕ Sg n) ℂ
def cj (b : Bool) : ℂ →+* ℂ := if b then starRingEnd ℂ else RingHom.id ℂ
theorem cj_true (z : ℂ) : cj true z = conj z := rfl
theorem cj_false (z : ℂ) : cj false z = z := rfl
theorem continuous_cj₂ (b : Bool) : Continuous (cj b) := by
  cases b
  · exact continuous_id
  · exact Complex.continuous_conj
def vv (x : Mx n) (t : Sg n) : ℂ := cj t.2 (x t.1.1 t.1.2)
theorem ev_eq (p : MatrixEntryPolynomial n) (x : Mx n) : ev p (fun a => x a.1 a.2) = eval (vv x) p := by
  unfold ev
  congr 2
  funext a
  rcases a with ⟨a, b⟩
  cases b <;> simp [vv, cj_true, cj_false]
def gn (A B : Mx n) (t : Sg n) : MatrixEntryPolynomial n := ∑ a, ∑ c, C (cj t.2 (A t.1.1 a * B c t.1.2)) * X ((a, c), t.2)
def sb (A B : Mx n) : MatrixEntryPolynomial n →ₐ[ℂ] MatrixEntryPolynomial n := aeval (gn A B)
theorem eval_translated_variable (A B x : Mx n) (t : Sg n) : eval (vv x) (gn A B t) = vv (A * x * B) t := by
  simp only [gn, vv, Matrix.mul_apply, map_sum, map_mul, eval_C, eval_X, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem eval_sb₂ (A B x : Mx n) (P : MatrixEntryPolynomial n) : eval (vv x) (sb A B P) = eval (vv (A * x * B)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sb]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp => simp only [map_mul, hp, eval_X]; simp only [sb, aeval_X, eval_translated_variable]
theorem twoSidedSubst_X (A B : Mx n) (t : Sg n) : sb A B (X t) = gn A B t := by simp [sb]
theorem sum_comm_pairs₃ {M : Type} [AddCommMonoid M] (T : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ p, ∑ q, ∑ r, ∑ s, T p q r s = ∑ r, ∑ s, ∑ p, ∑ q, T p q r s :=
  calc _ = ∑ p, ∑ r, ∑ q, ∑ s, T p q r s := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ s, T p q r s := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ s, ∑ q, T p q r s := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
theorem twoSidedSubst_twoSidedSubst (A B A' B' : Mx n) (P : MatrixEntryPolynomial n) : sb A B (sb A' B' P) = sb (A' * A) (B * B') P := by
  have : (sb A B).comp (sb A' B') = sb (A' * A) (B * B') := by
    refine MvPolynomial.algHom_ext fun t => ?_
    simp only [AlgHom.comp_apply, twoSidedSubst_X]
    obtain ⟨⟨i, j⟩, b⟩ := t
    have L : sb A B (gn A' B' ((i, j), b)) = ∑ a', ∑ c', ∑ a, ∑ c,
        C (cj b (A' i a' * B' c' j) * cj b (A a' a * B c c')) * X ((a, c), b) := by
      simp only [gn, map_sum, map_mul, algHom_C, twoSidedSubst_X, Finset.mul_sum, mul_assoc, C_mul]
      rfl
    have Rr : gn (A' * A) (B * B') ((i, j), b) = ∑ a, ∑ c, ∑ a', ∑ c',
        C (cj b (A' i a' * B' c' j) * cj b (A a' a * B c c')) * X ((a, c), b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      simp only [← Finset.sum_mul, ← map_sum]
      congr 2
      simp only [← map_mul, ← map_sum]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [L, Rr, sum_comm_pairs₃]
  rw [← this]; rfl
def ph (A B : Mx n) : R2 n →+* ℂ := eval (Sum.elim (vv A) (vv B))
def gq (t : Sg n) : MvPolynomial (Sg n) (R2 n) :=
  ∑ a, ∑ c, C (X (Sum.inl ((t.1.1, a), t.2)) * X (Sum.inr ((c, t.1.2), t.2))) * X ((a, c), t.2)
def universalTwoSidedSubst (P : MatrixEntryPolynomial n) : MvPolynomial (Sg n) (R2 n) := eval₂ (C.comp C) gq P
theorem map_universal_eq_twoSidedSubst (A B : Mx n) (P : MatrixEntryPolynomial n) : MvPolynomial.map (ph A B) (universalTwoSidedSubst P) = sb A B P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [universalTwoSidedSubst, ph, sb]
  | add p q hp hq => simp only [universalTwoSidedSubst, eval₂_add, map_add] at *; rw [hp, hq]
  | mul_X p t hp =>
    simp only [universalTwoSidedSubst, eval₂_mul, eval₂_X, map_mul] at *
    rw [hp, twoSidedSubst_X]
    congr 1
    simp [gq, gn, ph, vv, map_sum, map_mul]
theorem twoSidedSubst_eq_sum_monomial (P : MatrixEntryPolynomial n) : ∃ (S : Finset (Sg n →₀ ℕ)) (c : (Sg n →₀ ℕ) → R2 n), ∀ A B : Mx n,
    sb A B P = ∑ d ∈ S, ph A B (c d) • (monomial d 1 : MatrixEntryPolynomial n) := by
  refine ⟨(universalTwoSidedSubst P).support, fun d => coeff d (universalTwoSidedSubst P), fun A B => ?_⟩
  rw [← map_universal_eq_twoSidedSubst]
  conv_lhs => rw [(universalTwoSidedSubst P).as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_monomial, smul_monomial]
  simp
theorem auxiliary_map_property {Y : Type} [TopologicalSpace Y] {A B : Y → Mx n} (hA : Continuous A) (hB : Continuous B) (c : R2 n) :
    Continuous fun y => ph (A y) (B y) c := by
  have h : Continuous fun y => Sum.elim (vv (A y)) (vv (B y)) := by
    refine continuous_pi fun t => ?_
    rcases t with ⟨⟨⟨i, j⟩, b⟩⟩ | ⟨⟨⟨i, j⟩, b⟩⟩
    · exact (continuous_cj₂ b).comp ((continuous_apply_apply i j).comp hA)
    · exact (continuous_cj₂ b).comp ((continuous_apply_apply i j).comp hB)
  exact (MvPolynomial.continuous_eval c).comp h
theorem eval_aeval {σ τ : Type} (v : σ → ℂ) (g : τ → MvPolynomial σ ℂ) (c : MvPolynomial τ ℂ) :
    eval v (aeval g c) = eval (fun i => eval v (g i)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp => simp only [map_mul, hp, aeval_X, eval_X]
theorem exists_polynomial_eq_inv_on_unitary (B : Mx n) (c : R2 n) : ∃ q : MatrixEntryPolynomial n, ∀ k ∈ MaximalCompactGL ℂ n, ph (k⁻¹).val B c = eval (vv k.val) q := by
  refine ⟨aeval (Sum.elim (fun t => X ((t.1.2, t.1.1), !t.2)) fun t => C (vv B t)) c, fun k hk => ?_⟩
  rw [eval_aeval, ph]
  congr 2
  funext t
  rcases t with ⟨⟨⟨i, j⟩, b⟩⟩ | ⟨⟨⟨i, j⟩, b⟩⟩
  · have e : (k⁻¹).val = k.valᴴ := LocalHarmonicAnalysis.Lr.B.K_inv hk
    simp only [Sum.elim_inl, eval_X, vv, e, conjTranspose_apply]
    cases b <;> simp [cj_true, cj_false]
  · simp
theorem compactPolynomial_of_eval {f : Fn n} (q : MatrixEntryPolynomial n) (h : ∀ k ∈ MaximalCompactGL ℂ n, f k = eval (vv k.val) q) : PK q.totalDegree f :=
  ⟨q, le_rfl, fun k hk => by rw [h k hk, ev_eq]⟩
theorem exists_degree_polynomialOnCompact_sum {ι : Type} (S : Finset ι) (u : ι → Fn n) (hu : ∀ d ∈ S, ∃ q : MatrixEntryPolynomial n, ∀ k ∈ MaximalCompactGL ℂ n, u d k = eval (vv k.val) q) :
    ∃ D, ∀ a : ι → ℂ, PK D fun g => ∑ d ∈ S, a d * u d g := by
  have : ∀ d, ∃ q : MatrixEntryPolynomial n, d ∈ S → ∀ k ∈ MaximalCompactGL ℂ n, u d k = eval (vv k.val) q := fun d => by
    by_cases h : d ∈ S
    · obtain ⟨q, hq⟩ := hu d h; exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using this
  refine ⟨S.sup fun d => (q d).totalDegree, fun a => ⟨∑ d ∈ S, C (a d) * q d, ?_, fun k hk => ?_⟩⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_mono_fun fun d hd => ?_)
    refine (totalDegree_mul _ _).trans ?_
    simp
  · rw [ev_eq, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hq d hd k hk]; simp
end CyclicBaseChange.I.PolynomialSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.CompactPictureSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences (J_conj J_K rho_rev)
variable {n : ℕ}
abbrev J (n : ℕ) : Gc n := Jn n ℂ
theorem J_mul_J₂ : J n * J n = 1 := Jn_mul_self_eq_one
theorem JJg (g : Gc n) : J n * (J n * g) = g := by rw [← mul_assoc, J_mul_J₂, one_mul]
theorem JbJ (b : Gc n) : J n * (J n * b * J n) * J n = b := by
  simp only [mul_assoc, J_mul_J₂, mul_one]; exact JJg b
theorem J_mul_mul_eq_conj_mul (b g : Gc n) : J n * (b * g) = (J n * b * J n) * (J n * g) := by
  simp only [mul_assoc]; rw [JJg]
theorem fac (χ : Fin n → ℂ → ℂ) (b : Gc n) : ∏ a, χ a (b.val a a) * ab (b.val a a) (-rhoB n a) =
    cB (fun a => χ a.rev) (J n * b * J n) := by
  unfold cB
  refine Eq.trans ?_ (Equiv.prod_comp Fin.revPerm fun a => χ a.rev ((J n * b * J n).val a a) *
    (‖(J n * b * J n).val a a‖ : ℂ) ^ ((Module.finrank ℝ ℂ : ℂ) * rhoB n a))
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Fin.revPerm_apply, J_conj, Fin.rev_rev, rho_rev, ab]
theorem low_up {χ : Fin n → ℂ → ℂ} {f : Fn n} (h : ∀ b g : Gc n, b.valᵀ.BlockTriangular id →
    f (b * g) = (∏ a, χ a (b.val a a) * ab (b.val a a) (-rhoB n a)) * f g) :
    Eqv (fun a => χ a.rev) (fun g => f (J n * g)) := fun b g hb => by
  have low : (J n * b * J n).valᵀ.BlockTriangular id := fun i j hij => by
    rw [transpose_apply, J_conj]
    exact hb (Fin.rev_lt_rev.2 hij)
  show f (J n * (b * g)) = _ * f (J n * g)
  rw [J_mul_mul_eq_conj_mul, h _ _ low, fac, JbJ]
theorem up_low {χ : Fin n → ℂ → ℂ} {f : Fn n} (h : Eqv (fun a => χ a.rev) f) (b g : Gc n) (hb : b.valᵀ.BlockTriangular id) :
    f (J n * (b * g)) = (∏ a, χ a (b.val a a) * ab (b.val a a) (-rhoB n a)) * f (J n * g) := by
  rw [J_mul_mul_eq_conj_mul, h _ _ (ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.tri_rev.1 hb), fac]
theorem exists_iwasawa_lower_triangular (g : Gc n) : ∃ b k : Gc n, b.valᵀ.BlockTriangular id ∧ k ∈ MaximalCompactGL ℂ n ∧ g = b * k := by
  obtain ⟨b, k, hk, hb, e⟩ := BadulescuRenardClassification.iwasawa_decomposition₂ (J n * g)
  refine ⟨J n * b * J n, J n * k, fun i j hij => ?_, mul_mem J_K hk, ?_⟩
  · rw [transpose_apply, J_conj]
    exact hb (Fin.rev_lt_rev.2 hij)
  · rw [← J_mul_mul_eq_conj_mul, ← e, JJg]
theorem lowerSection_eq_zero_of_vanish_on_unitary {χ : Fin n → ℂ → ℂ} {f : Fn n} (hf : IsLowerBorelSection χ f) (h : ∀ k ∈ MaximalCompactGL ℂ n, f k = 0) : f = 0 := by
  funext g
  obtain ⟨b, k, hb, hk, rfl⟩ := exists_iwasawa_lower_triangular g
  rw [hf.2 _ _ hb, h k hk, mul_zero]; rfl
theorem complexCharacter_mul_neg (l : ℤ) (u : ℂ) {x : ℂ} (hx : x ≠ 0) : chC l u x * chC (-l) (-u) x = 1 := by
  have h0 : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by simpa using hx
  have h1 : x / ‖x‖ ≠ 0 := div_ne_zero hx h0
  have h2 : ((‖x‖ : ℝ) : ℂ) ^ (2 * u) * ((‖x‖ : ℝ) : ℂ) ^ (2 * -u) = 1 := by
    rw [← Complex.cpow_add _ _ h0]; simp
  simp only [chC]
  rw [mul_mul_mul_comm, h2, _root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ h1), one_mul]
theorem compactPairing_rightTranslate (l : ℕ → ℤ) (μ : ℕ → ℂ) (f h : Fn n) (hf : IsLowerBorelSection (chs l μ n) f) (hh : IsLowerBorelSection (chs (-l) (-μ) n) h) (x : Gc n) :
    pr (rt x f) (rt x h) = pr f h := by
  let φ : Fn n := fun g => f (J n * g) * h (J n * g)
  have cφ : Continuous φ := (hf.1.comp (by fun_prop)).mul (hh.1.comp (by fun_prop))
  have eD : EqD φ := fun b g hb => by
    have e1 := low_up hf.2 b g hb
    have e2 := low_up hh.2 b g hb
    simp only at e1 e2
    show f (J n * (b * g)) * h (J n * (b * g)) = _ * (f (J n * g) * h (J n * g))
    rw [e1, e2, mul_mul_mul_comm]
    congr 1
    simp only [cB]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h0 : b.val a a ≠ 0 := Loc.tri_ne hb a
    have h1 : ((‖b.val a a‖ : ℝ) : ℂ) ≠ 0 := by simpa using h0
    have e := complexCharacter_mul_neg (l a.rev) (μ a.rev) h0
    simp only [chs, Pi.neg_apply]
    rw [mul_mul_mul_comm, e, one_mul, ← Complex.cpow_add _ _ h1]
    congr 1; ring
  have := LocalHarmonicAnalysis.Lr.inv (𝕜 := ℂ) n φ cφ eD x
  let j : MaximalCompactGL ℂ n := ⟨J n, J_K⟩
  calc pr (rt x f) (rt x h) = ∫ k : MaximalCompactGL ℂ n, f (k.1 * x) * h (k.1 * x) ∂hm _ := rfl
    _ = ∫ k : MaximalCompactGL ℂ n, f ((j * k).1 * x) * h ((j * k).1 * x) ∂hm _ :=
        (int_lt (fun k : MaximalCompactGL ℂ n => f (k.1 * x) * h (k.1 * x)) j).symm
    _ = ∫ k : MaximalCompactGL ℂ n, φ (k.1 * x) ∂hm _ := by simp [φ, j, mul_assoc]
    _ = ∫ k : MaximalCompactGL ℂ n, φ k.1 ∂hm _ := this
    _ = ∫ k : MaximalCompactGL ℂ n, f (j * k).1 * h (j * k).1 ∂hm _ := rfl
    _ = pr f h := int_lt (fun k : MaximalCompactGL ℂ n => f k.1 * h k.1) j
theorem isDiag_of_unitary_blockTriangular {t : Gc n} (ht : t ∈ MaximalCompactGL ℂ n) (hb : t.val.BlockTriangular id) : t.val.IsDiag := fun i j hij => by
  rcases lt_or_gt_of_ne hij with h | h
  · have e := K_inv ⟨t, ht⟩ j i
    have z : (t⁻¹).val j i = 0 := (Loc.tri_inv hb).1 h
    have : conj (t.val i j) = 0 := e.symm.trans z
    simpa using this
  · exact hb h
theorem exists_lowerSection_extension {χ : Fin n → ℂ → ℂ} (hq : ∀ a, IsQuasiCharacter₂ (χ a)) {F : Fn n} (c : Continuous F)
    (h : ∀ t ∈ MaximalCompactGL ℂ n, t.val.IsDiag → ∀ k ∈ MaximalCompactGL ℂ n, F (t * k) = (∏ a, χ a (t.val a a)) * F k) :
    ∃ f, IsLowerBorelSection χ f ∧ ∀ k ∈ MaximalCompactGL ℂ n, f k = F k := by
  obtain ⟨f', e, hk, cc⟩ := (ext (𝕜 := ℂ) n).2.2 (fun a => χ a.rev) (fun g => F (J n * g)) (fun a => hq _) (fun t ht hb k hk => by
    have hd : (J n * t * J n).val.IsDiag := fun i j hij => by
      show (J n * t * J n).val i j = 0
      rw [J_conj]
      exact isDiag_of_unitary_blockTriangular ht hb fun e => hij (Fin.rev_injective e)
    show F (J n * (t * k)) = _ * F (J n * k)
    rw [J_mul_mul_eq_conj_mul, h _ (mul_mem (mul_mem J_K ht) J_K) hd _ (mul_mem J_K hk)]
    congr 1
    refine Eq.trans ?_ (Equiv.prod_comp Fin.revPerm fun a => χ a.rev (t.val a a))
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Fin.revPerm_apply, J_conj, Fin.rev_rev])
  have c' : Continuous f' := cc.1 (c.comp (by fun_prop))
  refine ⟨fun g => f' (J n * g), ⟨c'.comp (by fun_prop), fun b g hb => up_low e b g hb⟩, fun k hk' => ?_⟩
  show f' (J n * k) = F k
  rw [hk _ (mul_mem J_K hk'), JJg]
end CyclicBaseChange.I.CompactPictureSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.CompactPictureSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {n : ℕ}
theorem diag_mul {t s : Matrix (Fin n) (Fin n) ℂ} (ht : t.IsDiag) (a b : Fin n) : (t * s) a b = t a a * s a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro c _ h
    rw [ht h.symm, zero_mul]
  · simp
def UnitaryDiagonalTorus (n : ℕ) : Subgroup (Gc n) where
  carrier := {t | t ∈ MaximalCompactGL ℂ n ∧ t.val.IsDiag}
  one_mem' := ⟨one_mem _, fun i j h => by simp [h]⟩
  mul_mem' {t s} ht hs := ⟨mul_mem ht.1 hs.1, fun i j h => by
    show (t.val * s.val) i j = 0
    rw [diag_mul ht.2, hs.2 h, mul_zero]⟩
  inv_mem' {t} ht := ⟨inv_mem ht.1, fun i j h => by
    have := K_inv ⟨t, ht.1⟩ i j
    have e : t.val j i = 0 := ht.2 h.symm
    rw [e] at this
    simpa using this⟩
theorem T_closed : IsClosed {t : Gc n | t.val.IsDiag} := by
  have : {t : Gc n | t.val.IsDiag} = ⋂ (i) (j) (_ : i ≠ j), {t : Gc n | t.val i j = 0} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h i j e => h e, fun h i j e => h i j e⟩
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((Units.continuous_val (M := Matrix (Fin n) (Fin n) ℂ)).matrix_elem i j) continuous_const
instance : CompactSpace (UnitaryDiagonalTorus n) := isCompact_iff_compactSpace.1 (Loc.isCompact_unitaryMaximalCompact.inter_right T_closed)
theorem T_norm (t : UnitaryDiagonalTorus n) (a) : ‖t.1.val a a‖ = 1 := by
  have h : t.1.valᴴ * t.1.val = 1 := Loc.mem_unitaryMaximalCompact.1 t.2.1
  have e := congrFun (congrFun h a) a
  have hd : (t.1.valᴴ).IsDiag := fun i j e => by
    show (t.1.valᴴ) i j = 0
    rw [conjTranspose_apply, show t.1.val j i = 0 from t.2.2 e.symm, star_zero]
  rw [diag_mul hd, conjTranspose_apply, Matrix.one_apply_eq] at e
  have e2 : ((‖t.1.val a a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← e]
    simpa using (Complex.conj_mul' (t.1.val a a)).symm
  have e3 : ‖t.1.val a a‖ ^ 2 = 1 := by exact_mod_cast e2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e3
theorem T_ne (t : UnitaryDiagonalTorus n) (a) : t.1.val a a ≠ 0 := fun h => by
  have := T_norm t a
  rw [h] at this
  simp at this
def cT (l : ℕ → ℤ) (μ : ℕ → ℂ) : UnitaryDiagonalTorus n →* ℂ where
  toFun t := ∏ a, chs l μ n a (t.1.val a a)
  map_one' := Finset.prod_eq_one fun a _ => by simpa [chs] using (E.qc (l a) (μ a)).one
  map_mul' t s := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have : (t * s).1.val a a = t.1.val a a * s.1.val a a := diag_mul t.2.2 a a
    rw [this]
    exact (E.qc _ _).mul _ _ (T_ne t a) (T_ne s a)
theorem cT_eq_prod_chs (l : ℕ → ℤ) (μ : ℕ → ℂ) (t : UnitaryDiagonalTorus n) : cT l μ t = ∏ a, chs l μ n a (t.1.val a a) := rfl
theorem continuous_cT (l : ℕ → ℤ) (μ : ℕ → ℂ) : Continuous (cT (n := n) l μ) := by
  show Continuous fun t : UnitaryDiagonalTorus n => ∏ a, chs l μ n a (t.1.val a a)
  refine continuous_finset_prod _ fun a _ => ?_
  exact ((E.qc _ _).sm.continuousOn).comp_continuous
    (((Units.continuous_val (M := Matrix (Fin n) (Fin n) ℂ)).comp continuous_subtype_val).matrix_elem a a) fun t => T_ne t a
theorem torusCharacter_mul_neg (l : ℕ → ℤ) (μ : ℕ → ℂ) (t : UnitaryDiagonalTorus n) : cT l μ t * cT (-l) (-μ) t = 1 := by
  simp only [cT_eq_prod_chs]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun a _ => complexCharacter_mul_neg _ _ (T_ne t a)
theorem torusCharacter_inv_mul (c : UnitaryDiagonalTorus n →* ℂ) (t : UnitaryDiagonalTorus n) : c t⁻¹ * c t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
def io (t : UnitaryDiagonalTorus n) : MaximalCompactGL ℂ n := ⟨t.1, t.2.1⟩
theorem continuous_torusInclusion : Continuous (io (n := n)) := by
  exact Continuous.subtype_mk continuous_subtype_val _
theorem torusInclusion_mul (t s : UnitaryDiagonalTorus n) : io (t * s) = io t * io s := rfl
theorem torusInclusion_inv (t : UnitaryDiagonalTorus n) : io t⁻¹ = (io t)⁻¹ := rfl
theorem lsec_mul_left_eq_cT_mul {l : ℕ → ℤ} {μ : ℕ → ℂ} {f : Fn n} (h : IsLowerBorelSection (chs l μ n) f) (t : UnitaryDiagonalTorus n) (g : Gc n) :
    f (t.1 * g) = cT l μ t * f g := by
  have lw : t.1.valᵀ.BlockTriangular id := fun i j hij => t.2.2 (ne_of_lt hij)
  rw [h.2 t.1 g lw]
  congr 1
  rw [cT_eq_prod_chs]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [ab, T_norm]
def TorusCharacterAverage (c : UnitaryDiagonalTorus n →* ℂ) (hc : Continuous c) : CK n →ₗ[ℂ] CK n where
  toFun φ := ⟨fun k => ∫ t, c t * φ (io t * k) ∂hm (UnitaryDiagonalTorus n), L.continuous_integral_compact_subgroup (UnitaryDiagonalTorus n) (f := fun (k : MaximalCompactGL ℂ n) (t : UnitaryDiagonalTorus n) => c t * φ (io t * k))
    ((hc.comp continuous_snd).mul (φ.continuous.comp ((continuous_torusInclusion.comp continuous_snd).mul continuous_fst)))⟩
  map_add' φ ψ := by
    ext k
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, mul_add]
    exact integral_add
      ((hc.mul (φ.continuous.comp (continuous_torusInclusion.mul continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hc.mul (ψ.continuous.comp (continuous_torusInclusion.mul continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' a φ := by
    ext k
    simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul, RingHom.id_apply, mul_left_comm _ a]
    exact integral_const_mul _ _
theorem torusProjection_apply (c : UnitaryDiagonalTorus n →* ℂ) (hc) (φ : CK n) (k) : TorusCharacterAverage c hc φ k = ∫ t, c t * φ (io t * k) ∂hm (UnitaryDiagonalTorus n) := rfl
theorem Pc_io_mul (c : UnitaryDiagonalTorus n →* ℂ) (hc) (φ : CK n) (s : UnitaryDiagonalTorus n) (k) : TorusCharacterAverage c hc φ (io s * k) = c s⁻¹ * TorusCharacterAverage c hc φ k := by
  simp only [torusProjection_apply]
  have := integral_mul_right_eq_self (μ := hm (UnitaryDiagonalTorus n)) (fun t => c (t * s⁻¹) * φ (io t * k)) s
  calc _ = ∫ t, c (t * s * s⁻¹) * φ (io (t * s) * k) ∂hm (UnitaryDiagonalTorus n) := by simp [torusInclusion_mul, mul_assoc]
    _ = ∫ t, c (t * s⁻¹) * φ (io t * k) ∂hm (UnitaryDiagonalTorus n) := this
    _ = _ := by
      rw [← integral_const_mul]
      simp only [map_mul, mul_assoc, mul_left_comm]
theorem Pc_eq_self_of_equivariant (c c' : UnitaryDiagonalTorus n →* ℂ) (hc) (hcc : ∀ t, c t * c' t = 1) (φ : CK n) (h : ∀ t k, φ (io t * k) = c' t * φ k) :
    TorusCharacterAverage c hc φ = φ := by
  ext k
  rw [torusProjection_apply]
  simp only [h, ← mul_assoc, hcc, one_mul]
  simp
theorem Bf_Pc_eq_of_equivariant (c : UnitaryDiagonalTorus n →* ℂ) (hc) (φ ψ : CK n) (h : ∀ t k, φ (io t * k) = c t * φ k) : Bf n φ (TorusCharacterAverage c hc ψ) = Bf n φ ψ := by
  simp only [Bf_apply, torusProjection_apply, ← integral_const_mul]
  rw [swapI (F := fun (k : MaximalCompactGL ℂ n) (t : UnitaryDiagonalTorus n) => φ k * (c t * ψ (io t * k)))
    ((φ.continuous.comp continuous_fst).mul ((hc.comp continuous_snd).mul
      (ψ.continuous.comp ((continuous_torusInclusion.comp continuous_snd).mul continuous_fst))))]
  have : ∀ t : UnitaryDiagonalTorus n, ∫ k, φ k * (c t * ψ (io t * k)) ∂hm (MaximalCompactGL ℂ n) = ∫ k, φ k * ψ k ∂hm (MaximalCompactGL ℂ n) := fun t => by
    have e1 := int_lt (fun k => φ ((io t)⁻¹ * k) * (c t * ψ k)) (io t)
    simp only [inv_mul_cancel_left] at e1
    rw [e1]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    show φ ((io t)⁻¹ * k) * (c t * ψ k) = φ k * ψ k
    rw [← torusInclusion_inv, h]
    linear_combination (φ k * ψ k) * torusCharacter_inv_mul c t
  simp [this]
theorem torusProjection_mem_degreeSpace (c : UnitaryDiagonalTorus n →* ℂ) (hc) {d} {ψ : CK n} (h : ψ ∈ Vd n d) : TorusCharacterAverage c hc ψ ∈ Vd n d := by
  let E : MaximalCompactGL ℂ n → Module.Dual ℂ (Vd n d) := fun x =>
    { toFun := fun ψ => ψ.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Φ : UnitaryDiagonalTorus n → Vd n d := fun t => c t • ⟨ψ.comp (lt (io t)), parts_lemma56 _ h⟩
  obtain ⟨w, hw⟩ := int_mem (hm (UnitaryDiagonalTorus n)) E (fun w h => Subtype.ext (ContinuousMap.ext h)) Φ fun x => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    show Continuous fun t : UnitaryDiagonalTorus n => c t * ψ (io t * x)
    exact hc.mul (ψ.continuous.comp (continuous_torusInclusion.mul continuous_const))
  convert w.2
  ext k
  exact (hw k).symm
theorem ext_poly (l : ℕ → ℤ) (μ : ℕ → ℂ) {d} {φ : CK n} (hφ : φ ∈ Vd n d) (he : ∀ t k, φ (io t * k) = cT l μ t * φ k) :
    ∃ f, IsLowerBorelSection (chs l μ n) f ∧ PK d f ∧ ∀ k : MaximalCompactGL ℂ n, f k.1 = φ k := by
  obtain ⟨p, cp, hp, rfl⟩ := lift hφ
  obtain ⟨f, hf, e⟩ := exists_lowerSection_extension (χ := chs l μ n) (fun a => E.qc _ _) cp (fun t ht hd k hk => he ⟨t, ht, hd⟩ ⟨k, hk⟩)
  exact ⟨f, hf, pk_iff.2 ⟨res p cp, hφ, fun k => e k k.2⟩, fun k => e _ k.2⟩
end CyclicBaseChange.I.CompactPictureSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.CompactPictureSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {n : ℕ}
def SectionSubmodule₃ (χ : Fin n → ℂ → ℂ) : Submodule ℂ (Fn n) where
  carrier := {f | IsLowerBorelSection χ f}
  zero_mem' := ⟨continuous_const, fun b g => by simp⟩
  add_mem' {f h} hf hh := ⟨hf.1.add hh.1, fun b g hb => by
    simp only [Pi.add_apply, hf.2 b g hb, hh.2 b g hb, mul_add]⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun b g hb => by
    simp only [Pi.smul_apply, hf.2 b g hb, smul_eq_mul, mul_left_comm]⟩
theorem res_T {l : ℕ → ℤ} {μ : ℕ → ℂ} {f : Fn n} (h : IsLowerBorelSection (chs l μ n) f) (t k) :
    res f h.1 (io t * k) = cT l μ t * res f h.1 k := lsec_mul_left_eq_cT_mul h t k.1
theorem cT_identity (l : ℕ → ℤ) (μ : ℕ → ℂ) (t : UnitaryDiagonalTorus n) : cT (n := n) (-l) (-μ) t * cT l μ t = 1 := by
  rw [mul_comm]; exact torusCharacter_mul_neg l μ t
theorem sec_of (l : ℕ → ℤ) (μ : ℕ → ℂ) {d} {ψ : CK n} (h : ψ ∈ Vd n d) : ∃ f, E (-l) (-μ) f ∧ PK d f ∧ IsLowerBorelSection (chs (-l) (-μ) n) f ∧
    ∀ k : MaximalCompactGL ℂ n, f k.1 = TorusCharacterAverage (cT l μ) (continuous_cT l μ) ψ k := by
  have e : ∀ t k, TorusCharacterAverage (cT l μ) (continuous_cT l μ) ψ (io t * k) = cT (-l) (-μ) t * TorusCharacterAverage (cT l μ) (continuous_cT l μ) ψ k := fun t k => by
    rw [Pc_io_mul]
    congr 1
    have h1 := torusCharacter_inv_mul (cT l μ) t
    have h2 := cT_identity l μ t
    exact mul_right_cancel₀ (fun e => by simp [e] at h1) (h1.trans h2.symm)
  obtain ⟨f, a, b, c⟩ := ext_poly (-l) (-μ) (torusProjection_mem_degreeSpace _ _ h) e
  exact ⟨f, ⟨a, _, b⟩, b, a, c⟩
theorem compactPairing_eq_of_torusProjection {l : ℕ → ℤ} {μ : ℕ → ℂ} {f h : Fn n} {ψ : CK n} (hf : IsLowerBorelSection (chs l μ n) f) (e : ∀ k : MaximalCompactGL ℂ n, h k.1 = TorusCharacterAverage (cT l μ) (continuous_cT l μ) ψ k) :
    pr f h = Bf n (res f hf.1) ψ := by
  rw [← Bf_Pc_eq_of_equivariant (cT l μ) (continuous_cT l μ) _ ψ (res_T hf)]
  exact integral_congr_ae (Eventually.of_forall fun k => by simp only [res, ContinuousMap.coe_mk, e])
theorem lowerSection_eq_zero_of_compactPairing (l : ℕ → ℤ) (μ : ℕ → ℂ) (f : Fn n) (hf : IsLowerBorelSection (chs l μ n) f) (h : ∀ h, E (-l) (-μ) h → pr f h = 0) : f = 0 := by
  have : res f hf.1 = 0 := dens fun q => by
    obtain ⟨s, hs, -, -, e⟩ := sec_of (n := n) l μ (parts_lemma100.2 ⟨q, le_rfl, rfl⟩)
    rw [parts_lemma3, ← compactPairing_eq_of_torusProjection hf e]
    exact h s hs
  exact lowerSection_eq_zero_of_vanish_on_unitary hf fun k hk => congrArg (fun φ : CK n => φ ⟨k, hk⟩) this
theorem exists_dual_family_polynomial_sections (l : ℕ → ℤ) (μ : ℕ → ℂ) (d : ℕ) : ∃ (r : ℕ) (e h : Fin r → Fn n), (∀ i, E l μ (e i) ∧ PK d (e i) ∧ E (-l) (-μ) (h i) ∧ PK d (h i)) ∧
    ∀ f, IsLowerBorelSection (chs l μ n) f → PK d f → f = ∑ i, pr f (h i) • e i := by
  obtain ⟨r, e, e', m, x⟩ := dualB (n := n) d
  have hl : - -l = l := neg_neg l
  have hμ : - -μ = μ := neg_neg μ
  have s1 := fun i => sec_of (n := n) (-l) (-μ) (m i).1
  rw [hl, hμ] at s1
  have s2 := fun i => sec_of (n := n) l μ (m i).2
  choose E1 a1 b1 c1 d1 using s1
  choose H a2 b2 c2 d2 using s2
  refine ⟨r, E1, H, fun i => ⟨a1 i, b1 i, a2 i, b2 i⟩, fun f hf hd => ?_⟩
  have mem : f - ∑ i, pr f (H i) • E1 i ∈ SectionSubmodule₃ (chs l μ n) := Submodule.sub_mem _ hf
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (c1 i))
  have e1 : res f hf.1 = ∑ i, Bf n (res f hf.1) (e' i) • TorusCharacterAverage (cT (-l) (-μ)) (continuous_cT _ _) (e i) := by
    have h1 := Pc_eq_self_of_equivariant (cT (-l) (-μ)) (cT l μ) (continuous_cT _ _) (cT_identity l μ) (res f hf.1) (res_T hf)
    conv_lhs => rw [← h1, x _ (pk_res hf.1 hd)]
    simp only [map_sum, map_smul]
  have z := lowerSection_eq_zero_of_vanish_on_unitary mem fun k hk => by
    have e2 := congrArg (fun φ : CK n => φ ⟨k, hk⟩) e1
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] at e2
    have e3 : ∀ i, pr f (H i) = Bf n (res f hf.1) (e' i) := fun i => compactPairing_eq_of_torusProjection hf (d2 i)
    have e4 : ∀ i, E1 i k = TorusCharacterAverage (cT (-l) (-μ)) (continuous_cT _ _) (e i) ⟨k, hk⟩ := fun i => d1 i ⟨k, hk⟩
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e3, e4]
    exact sub_eq_zero.2 e2
  exact sub_eq_zero.1 z
def PolynomialFunctionsOnCompact (n d : ℕ) : Submodule ℂ (MaximalCompactGL ℂ n → ℂ) := (Vd n d).map (ContinuousMap.coeFnLinearMap ℂ)
instance (d : ℕ) : FiniteDimensional ℂ (PolynomialFunctionsOnCompact n d) := by unfold PolynomialFunctionsOnCompact; infer_instance
def RestrictionToMaximalCompact (n : ℕ) : Fn n →ₗ[ℂ] (MaximalCompactGL ℂ n → ℂ) where
  toFun f k := f k.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem compactAverage_mem_of_stable {l : ℕ → ℤ} {μ : ℕ → ℂ} {U : Submodule ℂ (Fn n)} (hU : ∀ f ∈ U, E l μ f ∧ ∀ k ∈ MaximalCompactGL ℂ n, rt k f ∈ U)
    {p : Fn n} (cp : Continuous p) {u : Fn n} (hu : u ∈ U) : av p u ∈ U := by
  obtain ⟨⟨hs, d, hd⟩, -⟩ := hU u hu
  obtain ⟨φ, hφ, eφ⟩ := pk_iff.1 hd
  let W : Submodule ℂ (Fn n) := Submodule.span ℂ (Set.range fun k : MaximalCompactGL ℂ n => rt k.1 u)
  have WU : W ≤ U := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (hU u hu).2 _ k.2)
  have WP : ∀ w ∈ W, RestrictionToMaximalCompact n w ∈ PolynomialFunctionsOnCompact n d := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x h =>
      obtain ⟨k, rfl⟩ := h
      exact ⟨φ.comp (rtm k), parts_lemma57 k hφ, funext fun x => (eφ (x * k)).symm⟩
    | zero => simp
    | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
    | smul c a _ ha => simpa using Submodule.smul_mem _ c ha
  let L : W →ₗ[ℂ] PolynomialFunctionsOnCompact n d := ((RestrictionToMaximalCompact n).domRestrict W).codRestrict (PolynomialFunctionsOnCompact n d) fun w => WP w.1 w.2
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w h => Subtype.ext <| by
    have h' : RestrictionToMaximalCompact n w.1 = 0 := congrArg Subtype.val h
    exact lowerSection_eq_zero_of_vanish_on_unitary (hU _ (WU w.2)).1.1 fun k hk => congrFun h' ⟨k, hk⟩
  have : FiniteDimensional ℂ W := Module.Finite.of_injective L inj
  let Ev : Gc n → Module.Dual ℂ W := fun x =>
    { toFun := fun w => w.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Φ : MaximalCompactGL ℂ n → W := fun k => p k.1 • ⟨rt k.1 u, Submodule.subset_span ⟨k, rfl⟩⟩
  obtain ⟨w, hw⟩ := int_mem (hm (MaximalCompactGL ℂ n)) Ev (fun w h => Subtype.ext (funext h)) Φ fun x => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    show Continuous fun k : MaximalCompactGL ℂ n => p k.1 * u (x * k.1)
    exact (cp.comp continuous_subtype_val).mul (hs.1.comp (continuous_const.mul continuous_subtype_val))
  have : av p u = w.1 := funext fun x => (hw x).symm
  rw [this]
  exact WU w.2
theorem mem_of_stable_of_annihilator_trivial (l : ℕ → ℤ) (μ : ℕ → ℂ) (U : Submodule ℂ (Fn n)) (hU : ∀ f ∈ U, E l μ f ∧ ∀ k ∈ MaximalCompactGL ℂ n, rt k f ∈ U)
    (hn : ∀ h, E (-l) (-μ) h → (∀ f ∈ U, pr f h = 0) → h = 0) (f : Fn n) (hf : E l μ f) : f ∈ U := by
  obtain ⟨hs, d, hd⟩ := hf
  obtain ⟨p, pd, cp, r1, r2⟩ := cl2 (n := n) d
  let Y : Submodule ℂ (CK n) := Submodule.span ℂ {φ | ∃ u ∈ U, ∀ k : MaximalCompactGL ℂ n, u k.1 = φ k}
  have Yu : ∀ y ∈ Y, ∃ u ∈ U, ∀ k : MaximalCompactGL ℂ n, u k.1 = y k := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨0, U.zero_mem, fun _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, e⟩ := ha
      obtain ⟨v, hv, e'⟩ := hb
      exact ⟨u + v, U.add_mem hu hv, fun k => by simp [e, e']⟩
    | smul c a _ ha =>
      obtain ⟨u, hu, e⟩ := ha
      exact ⟨c • u, U.smul_mem c hu, fun k => by simp [e]⟩
  by_cases hy : res f hs.1 ∈ Y
  · obtain ⟨u, hu, e⟩ := Yu _ hy
    have mem : f - u ∈ SectionSubmodule₃ (chs l μ n) := Submodule.sub_mem _ hs (hU u hu).1.1
    have z := lowerSection_eq_zero_of_vanish_on_unitary mem fun k hk => sub_eq_zero.2 (e ⟨k, hk⟩).symm
    rw [sub_eq_zero.1 z]
    exact hu
  · exfalso
    have hx : (⟨res f hs.1, pk_res hs.1 hd⟩ : Vd n d) ∉ Y.comap (Vd n d).subtype := hy
    obtain ⟨lam, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hx
    obtain ⟨ψ, hψ, e⟩ := repr d lam
    obtain ⟨h, hE, hPK, hLS, he⟩ := sec_of (n := n) l μ hψ
    have z : h = 0 := hn h hE fun u hu => by
      have cu := (hU u hu).1.1.1
      rw [← r2 u h cu hLS.1 hPK]
      have au := compactAverage_mem_of_stable hU cp hu
      have ae := (hU _ au).1.1
      have pa := pk_res ae.1 (cl3 d p u pd cu)
      rw [compactPairing_eq_of_torusProjection ae he, parts_lemma3, e _ pa]
      exact h2 (show (⟨res (av p u) ae.1, pa⟩ : Vd n d) ∈ Y.comap (Vd n d).subtype from
        Submodule.subset_span ⟨_, au, fun _ => rfl⟩)
    refine h1 ?_
    rw [← e _ (pk_res hs.1 hd), parts_lemma3, ← compactPairing_eq_of_torusProjection hs he, z]
    simp [pr]
end CyclicBaseChange.I.CompactPictureSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
theorem compactPolynomialStatement_holds : KP := fun n => ⟨CompactPictureSections.cl1, CompactPictureSections.cl2, CompactPictureSections.cl3, fun l μ =>
  ⟨fun f hf h => CompactPictureSections.lowerSection_eq_zero_of_vanish_on_unitary hf h, CompactPictureSections.compactPairing_rightTranslate l μ, CompactPictureSections.lowerSection_eq_zero_of_compactPairing l μ,
    fun F c h => CompactPictureSections.exists_lowerSection_extension (fun a => LocalHarmonicAnalysis.Lr.E.qc _ _) c h, CompactPictureSections.exists_dual_family_polynomial_sections l μ, CompactPictureSections.mem_of_stable_of_annihilator_trivial l μ⟩⟩
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set Complex
open scoped Classical ComplexConjugate ENNReal Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.PolynomialSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
def ComplexGaussian₂ (z : ℂ) : ℝ := Real.exp (-(2 * π * ‖z‖ ^ 2))
theorem continuous_Gz : Continuous ComplexGaussian₂ := by unfold ComplexGaussian₂; fun_prop
theorem zero_lt_Gz (z : ℂ) : 0 < ComplexGaussian₂ z := Real.exp_pos _
theorem complexCharacter_mul_complexCharacter (k k' : ℤ) (u u' : ℂ) {z : ℂ} (hz : z ≠ 0) : chC k u z * chC k' u' z = chC (k + k') (u + u') z := by
  have r0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h1 : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz r0
  simp only [chC]
  rw [zpow_add₀ h1, mul_add, cpow_add _ _ r0]
  ring
theorem gauss_int (k : ℤ) {w : ℂ} (hw : -1 < w.re) : Integrable fun z : ℂ => (ComplexGaussian₂ z : ℂ) * chC k w z := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * w.re + 2)
  have hI := BaseChangeAndInduction.Pc.wM_int M k hw (by linarith)
  set B : ℂ → ℝ := fun z => ComplexGaussian₂ z * (1 + ‖z‖) ^ M with hB
  have cB : Continuous B := by rw [hB]; exact continuous_Gz.mul (by fun_prop)
  have bd : ∀ z, ‖B z‖ ≤ M.factorial * Real.exp 2 := fun z => by
    have h := BaseChangeAndInduction.Pc.gdec M ‖z‖ (norm_nonneg z)
    rw [Real.norm_of_nonneg (mul_nonneg (zero_lt_Gz z).le (by positivity))]
    refine le_trans ?_ h
    rw [mul_comm]
    have : ComplexGaussian₂ z ≤ Real.exp (-π * ‖z‖ ^ 2) := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, sq_nonneg ‖z‖])
    gcongr
  have e : (fun z : ℂ => (ComplexGaussian₂ z : ℂ) * chC k w z) = fun z => ((B z : ℝ) : ℂ) * (BaseChangeAndInduction.Pc.wM M z * chC k w z) := by
    funext z
    have : (((1 + ‖z‖) ^ M : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : ((1 + ‖z‖) ^ M : ℝ) ≠ 0)
    simp only [hB, BaseChangeAndInduction.Pc.wM]
    push_cast at this ⊢
    field_simp
  rw [e]
  refine (hI.norm.const_mul (M.factorial * Real.exp 2)).mono' ?_ (.of_forall fun z => ?_)
  · exact (Complex.continuous_ofReal.comp cB).aestronglyMeasurable.mul hI.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (bd z) (norm_nonneg _)
theorem complexCharacter_sqrt_two (k : ℤ) (w : ℂ) : chC k w ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) ^ w := by
  have p : 0 < Real.sqrt 2 := by positivity
  have r0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 p.ne'
  have nn : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ = Real.sqrt 2 := by rw [Complex.norm_real, Real.norm_of_nonneg p.le]
  simp only [chC, nn]
  rw [div_self r0, _root_.one_zpow, one_mul, cpow_def_of_ne_zero r0, cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_log p.le, Real.log_sqrt (by norm_num)]
  congr 1
  have : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by rw [Complex.ofReal_log (by norm_num)]; simp
  rw [this]; push_cast; ring
theorem gauss_val (k : ℤ) {w : ℂ} (hw : -1 < w.re) :
    ∫ z : ℂ, (ComplexGaussian₂ z : ℂ) * chC k w z = if k = 0 then (2 : ℂ) ^ (-w) * (π / 2 * Gammaℝ (2 * w + 2)) else 0 := by
  have h0 := BaseChangeAndInduction.Pc.tateC' k hw
  have p : 0 < Real.sqrt 2 := by positivity
  have r0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 p.ne'
  have h1 := Measure.integral_comp_smul (volume : Measure ℂ) (fun z : ℂ => cexp (-π * (‖z‖ : ℂ) ^ 2) * chC k w z) (Real.sqrt 2)
  have c2 : (2 : ℂ) ^ w ≠ 0 := by rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
  have e (z : ℂ) (hz : z ≠ 0) : cexp (-π * (‖Real.sqrt 2 • z‖ : ℂ) ^ 2) * chC k w (Real.sqrt 2 • z) = (2 : ℂ) ^ w * ((ComplexGaussian₂ z : ℂ) * chC k w z) := by
    have n1 : ‖Real.sqrt 2 • z‖ = Real.sqrt 2 * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg p.le]
    have n2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
    rw [n1, Complex.real_smul, BaseChangeAndInduction.Pc.ch_mul, complexCharacter_sqrt_two, ComplexGaussian₂, ofReal_exp]
    have : -(π : ℂ) * (((Real.sqrt 2 * ‖z‖ : ℝ)) : ℂ) ^ 2 = ((-(2 * π * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, n2]; ring
    rw [this]; ring
  have e2 : ∫ z : ℂ, cexp (-π * (‖Real.sqrt 2 • z‖ : ℂ) ^ 2) * chC k w (Real.sqrt 2 • z) = (2 : ℂ) ^ w * ∫ z : ℂ, (ComplexGaussian₂ z : ℂ) * chC k w z := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [BaseChangeAndInduction.Pc.ae_ne0] with z hz using e z hz
  rw [e2, h0] at h1
  have f2 : (Module.finrank ℝ ℂ) = 2 := Complex.finrank_real_complex
  rw [f2, Real.sq_sqrt (by norm_num), abs_of_pos (by norm_num), Complex.real_smul] at h1
  have c3 : (2 : ℂ) ^ (-w) * (2 : ℂ) ^ w = 1 := by
    rw [← cpow_add _ _ two_ne_zero]; simp
  calc _ = (2 : ℂ) ^ (-w) * ((2 : ℂ) ^ w * ∫ z : ℂ, (ComplexGaussian₂ z : ℂ) * chC k w z) := by
        rw [← mul_assoc, c3, one_mul]
    _ = _ := by
      rw [h1]; split_ifs
      · push_cast; ring
      · simp
def dI1 (L : ℤ) (v : ℂ) (p q : ℕ) (z : ℂ) : ℂ := z ^ p * conj z ^ q * (ComplexGaussian₂ z : ℂ) * chC L (v - 1) z
def dG (L : ℤ) (v : ℂ) (p q : ℕ) : ℂ := ∫ z, dI1 L v p q z
theorem gaussianMomentIntegrand_eq (L : ℤ) (v : ℂ) (p q : ℕ) {z : ℂ} (hz : z ≠ 0) :
    dI1 L v p q z = (ComplexGaussian₂ z : ℂ) * chC (L + p - q) (v - 1 + ((p : ℂ) + q) / 2) z := by
  have h := LocalHarmonicAnalysis.Lr.Z.chC_pow p q hz
  have h2 := complexCharacter_mul_complexCharacter ((p : ℤ) - q) L (((p : ℂ) + q) / 2) (v - 1) hz
  rw [dI1, h, mul_comm _ (ComplexGaussian₂ z : ℂ), mul_assoc, h2]
  congr 2
  · ring
  · ring
theorem re_w {v : ℂ} (h : 0 < v.re) (p q : ℕ) : -1 < (v - 1 + ((p : ℂ) + q) / 2).re := by
  have : (v - 1 + ((p : ℂ) + q) / 2).re = v.re - 1 + ((p : ℝ) + q) / 2 := by simp
  rw [this]
  have : (0 : ℝ) ≤ ((p : ℝ) + q) / 2 := by positivity
  linarith
theorem integrable_gaussianMomentIntegrand (L : ℤ) {v : ℂ} (h : 0 < v.re) (p q : ℕ) : Integrable (dI1 L v p q) := by
  refine (gauss_int (L + p - q) (re_w h p q)).congr ?_
  filter_upwards [BaseChangeAndInduction.Pc.ae_ne0] with z hz using (gaussianMomentIntegrand_eq L v p q hz).symm
def ComplexGammaFactorScaled (y : ℂ) : ℂ := π * ((2 * π : ℂ) ^ (-y) * Gamma y)
theorem gaussianMoment_eq_complexGammaFactorScaled (L : ℤ) {v : ℂ} (h : 0 < v.re) (p q : ℕ) :
    dG L v p q = if L + p - q = 0 then ComplexGammaFactorScaled (v + ((p : ℂ) + q) / 2) else 0 := by
  rw [dG, integral_congr_ae (g := fun z => (ComplexGaussian₂ z : ℂ) * chC (L + p - q) (v - 1 + ((p : ℂ) + q) / 2) z), gauss_val _ (re_w h p q)]
  · split_ifs
    · set y := v + ((p : ℂ) + q) / 2 with hy
      have e1 : v - 1 + ((p : ℂ) + q) / 2 = y - 1 := by rw [hy]; ring
      rw [e1, show 2 * (y - 1) + 2 = 2 * y by ring, Gammaℝ_def, ComplexGammaFactorScaled]
      have e2 : -(2 * y) / 2 = -y := by ring
      have e3 : (2 * y) / 2 = y := by ring
      rw [e2, e3]
      have pp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have e4 : (2 * π : ℂ) ^ (-y) = (2 : ℂ) ^ (-y) * (π : ℂ) ^ (-y) := by
        have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := π) (by norm_num) Real.pi_pos.le (-y)
        simpa using this
      have e5 : (2 : ℂ) ^ (-(y - 1)) = (2 : ℂ) ^ (-y) * 2 := by
        rw [show -(y - 1) = -y + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one]
      rw [e4, e5]; ring
    · rfl
  · filter_upwards [BaseChangeAndInduction.Pc.ae_ne0] with z hz using gaussianMomentIntegrand_eq L v p q hz
def E1 (w : ℂ) (m : ℕ) : ℂ := π / 2 * ∏ i ∈ Finset.range m, ((w + i) / (2 * π))
theorem E1_poly (m : ℕ) : Differentiable ℂ fun w => E1 w m := by
  unfold E1
  refine (differentiable_const _).mul ?_
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul ((differentiable_id.add_const _).div_const _)
theorem E1_ne (w : ℂ) : E1 w 0 ≠ 0 := by
  have pp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp [E1, pp]
theorem Cs_succ {y : ℂ} (h : y ≠ 0) : ComplexGammaFactorScaled (y + 1) = ComplexGammaFactorScaled y * (y / (2 * π)) := by
  have pp : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [ComplexGammaFactorScaled, ComplexGammaFactorScaled, Complex.Gamma_add_one _ h, neg_add, cpow_add _ _ pp, cpow_neg_one]
  field_simp
theorem Cs_E1 {w : ℂ} (h : 0 < w.re) (m : ℕ) : (Gammaℂ w)⁻¹ * ComplexGammaFactorScaled (w + m) = E1 w m := by
  have pp : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  induction m with
  | zero =>
    have : Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h
    have c : (2 * π : ℂ) ^ (-w) ≠ 0 := by rw [cpow_def_of_ne_zero pp]; exact exp_ne_zero _
    simp only [Nat.cast_zero, add_zero, E1, Finset.range_zero, Finset.prod_empty, mul_one, ComplexGammaFactorScaled, Gammaℂ_def]
    field_simp
  | succ m ih =>
    have y0 : w + m ≠ 0 := fun e => by
      have := congrArg re e
      simp at this
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    rw [Nat.cast_succ, ← add_assoc, Cs_succ y0, ← mul_assoc, ih, E1, E1, Finset.prod_range_succ]
    ring
theorem iC_mul_dG_eq_E1 {L : ℤ} {v : ℂ} (h : 0 < v.re) {p q : ℕ} (hL : L + p - q = 0) :
    RankinSelbergTheory.iC L v * dG L v p q = E1 (v + (L.natAbs : ℂ) / 2) (min p q) := by
  have hw : 0 < (v + (L.natAbs : ℂ) / 2).re := by
    have : (v + (L.natAbs : ℂ) / 2).re = v.re + (L.natAbs : ℝ) / 2 := by simp
    rw [this]; positivity
  rw [gaussianMoment_eq_complexGammaFactorScaled L h, if_pos hL, ← Cs_E1 hw, RankinSelbergTheory.iC]
  congr 2
  have : (L.natAbs : ℂ) + 2 * (min p q : ℕ) = (p : ℂ) + q := by
    have e : L.natAbs + 2 * min p q = p + q := by omega
    exact_mod_cast e
  linear_combination -(1 / 2 : ℂ) * this
end CyclicBaseChange.I.PolynomialSections
end
end
section
open Matrix MeasureTheory Filter Topology Set MvPolynomial
open scoped Classical ComplexConjugate ENNReal Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.PolynomialSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
variable {n : ℕ}
def eU (w : UpperTriangularIndex n) : Fin n × Fin n := (w.1.1.rev, w.1.2.rev)
theorem eU_injective : Function.Injective (eU : UpperTriangularIndex n → _) := fun w w' h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [eU, Fin.rev_inj] at h1 h2
  exact Subtype.ext (Prod.ext h1 h2)
theorem lowerMatrix_apply_index (b : UpperTriangularIndex n → ℂ) (w : UpperTriangularIndex n) : lM b (eU w).1 (eU w).2 = b w := by
  simp [lM, eU, uM, Fin.rev_rev, w.2]
theorem lt_of_notMem_range_eU (u : Fin n × Fin n) (h : u ∉ range (eU : UpperTriangularIndex n → _)) : u.1 < u.2 := by
  by_contra c
  push Not at c
  exact h ⟨⟨(u.1.rev, u.2.rev), Fin.rev_le_rev.2 c⟩, by simp [eU, Fin.rev_rev]⟩
theorem lowerMatrix_apply_of_lt {i j : Fin n} (h : i < j) (b : UpperTriangularIndex n → ℂ) : lM b i j = 0 := by
  have : ¬ (i.rev ≤ j.rev) := by rw [Fin.rev_le_rev]; exact not_le.2 h
  simp [lM, uM, this]
def good (d : Sg n →₀ ℕ) : Prop := ∀ i j : Fin n, i < j → ∀ b, d ((i, j), b) = 0
def pw (d : Sg n →₀ ℕ) (w : UpperTriangularIndex n) : ℕ := d (eU w, false)
def qw (d : Sg n →₀ ℕ) (w : UpperTriangularIndex n) : ℕ := d (eU w, true)
theorem prod_pow_eq_prod_pairs (d : Sg n →₀ ℕ) (r : Sg n → ℂ) : ∏ t, r t ^ d t = ∏ u : Fin n × Fin n, r (u, false) ^ d (u, false) * r (u, true) ^ d (u, true) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Fintype.prod_bool, mul_comm]
theorem mono_eval (d : Sg n →₀ ℕ) (x : Mx n) : eval (vv x) (monomial d 1 : MatrixEntryPolynomial n) =
    ∏ u : Fin n × Fin n, x u.1 u.2 ^ d (u, false) * conj (x u.1 u.2) ^ d (u, true) := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp), prod_pow_eq_prod_pairs]
  rfl
def MatrixGaussian (x : Mx n) : ℝ := Real.exp (-(2 * π * ∑ i : Fin n × Fin n, ‖x i.1 i.2‖ ^ 2))
theorem Gs_lM_eq_prod_Gz (b : UpperTriangularIndex n → ℂ) : MatrixGaussian (lM b) = ∏ w, ComplexGaussian₂ (b w) := by
  have : ∑ i : Fin n × Fin n, ‖lM b i.1 i.2‖ ^ 2 = ∑ w, ‖b w‖ ^ 2 :=
    (Fintype.sum_of_injective eU eU_injective _ _ (fun u hu => by simp [lowerMatrix_apply_of_lt (lt_of_notMem_range_eU u hu)]) (fun w => by rw [lowerMatrix_apply_index])).symm
  rw [MatrixGaussian, this, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rfl
def wt (L : Fin n → ℤ) (v : Fin n → ℂ) (b : UpperTriangularIndex n → ℂ) : ℂ := ∏ a, chC (L a) (v a - 1) (dU b a.rev)
def dW (a : Fin n) : UpperTriangularIndex n := ⟨(a.rev, a.rev), le_rfl⟩
theorem dW_injective : Function.Injective (dW : Fin n → _) := fun a a' h => by
  have := congrArg (fun w : UpperTriangularIndex n => w.1.1) h
  simpa [dW] using this
theorem ne_of_notMem_range_dW (w : UpperTriangularIndex n) (h : w ∉ range (dW : Fin n → _)) : w.1.1 ≠ w.1.2 := fun e =>
  h ⟨w.1.1.rev, Subtype.ext (Prod.ext (by simp [dW]) (by simp [dW, e]))⟩
def dL (L : Fin n → ℤ) (w : UpperTriangularIndex n) : ℤ := if w.1.1 = w.1.2 then L w.1.1.rev else 0
def dV (v : Fin n → ℂ) (w : UpperTriangularIndex n) : ℂ := if w.1.1 = w.1.2 then v w.1.1.rev else 1
theorem dL_dW (L : Fin n → ℤ) (a : Fin n) : dL L (dW a) = L a := by simp [dL, dW]
theorem dV_dW (v : Fin n → ℂ) (a : Fin n) : dV v (dW a) = v a := by simp [dV, dW]
theorem wt_eq (L : Fin n → ℤ) (v : Fin n → ℂ) (b : UpperTriangularIndex n → ℂ) : wt L v b = ∏ w, chC (dL L w) (dV v w - 1) (b w) := by
  refine Fintype.prod_of_injective dW dW_injective _ _ (fun w hw => ?_) (fun a => ?_)
  · have := ne_of_notMem_range_dW w hw
    simp [dL, dV, this, chC]
  · rw [dL_dW, dV_dW]; rfl
def tI (L : Fin n → ℤ) (v : Fin n → ℂ) (Q : MatrixEntryPolynomial n) (b : UpperTriangularIndex n → ℂ) : ℂ := eval (vv (lM b)) Q * (MatrixGaussian (lM b) : ℂ) * wt L v b
theorem tI_monomial_of_good (L : Fin n → ℤ) (v : Fin n → ℂ) {d : Sg n →₀ ℕ} (hd : good d) (b : UpperTriangularIndex n → ℂ) :
    tI L v (monomial d 1) b = ∏ w, dI1 (dL L w) (dV v w) (pw d w) (qw d w) (b w) := by
  have h1 : eval (vv (lM b)) (monomial d 1 : MatrixEntryPolynomial n) = ∏ w, b w ^ pw d w * conj (b w) ^ qw d w := by
    rw [mono_eval]
    refine (Fintype.prod_of_injective eU eU_injective _ _ (fun u hu => ?_) (fun w => ?_)).symm
    · have := lt_of_notMem_range_eU u hu
      rw [hd _ _ this, hd _ _ this]; simp
    · rw [lowerMatrix_apply_index]; rfl
  simp only [tI, h1, Gs_lM_eq_prod_Gz, wt_eq, dI1]
  push_cast
  simp only [← Finset.prod_mul_distrib]
theorem tI_monomial_of_not_good (L : Fin n → ℤ) (v : Fin n → ℂ) {d : Sg n →₀ ℕ} (hd : ¬good d) (b : UpperTriangularIndex n → ℂ) :
    tI L v (monomial d 1) b = 0 := by
  simp only [good, not_forall] at hd
  obtain ⟨i, j, h, c, hc⟩ := hd
  have : eval (vv (lM b)) (monomial d 1 : MatrixEntryPolynomial n) = 0 := by
    rw [mono_eval]
    refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) ?_
    simp only [lowerMatrix_apply_of_lt h, map_zero]
    cases c
    · simp [hc]
    · simp [hc]
  simp [tI, this]
theorem dV_re_pos {v : Fin n → ℂ} (hv : ∀ a, 0 < (v a).re) (w : UpperTriangularIndex n) : 0 < (dV v w).re := by
  unfold dV; split_ifs
  · exact hv _
  · simp
theorem integrable_tI_monomial (L : Fin n → ℤ) {v : Fin n → ℂ} (hv : ∀ a, 0 < (v a).re) (d : Sg n →₀ ℕ) :
    Integrable (tI L v (monomial d 1)) := by
  by_cases hd : good d
  · have e : tI L v (monomial d 1) = fun b => ∏ w, dI1 (dL L w) (dV v w) (pw d w) (qw d w) (b w) := funext (tI_monomial_of_good L v hd)
    rw [e]
    exact Integrable.fintype_prod_dep (f := fun w => dI1 (dL L w) (dV v w) (pw d w) (qw d w)) fun w => integrable_gaussianMomentIntegrand _ (dV_re_pos hv w) _ _
  · have e : tI L v (monomial d 1) = fun _ => 0 := funext (tI_monomial_of_not_good L v hd)
    rw [e]; exact integrable_zero _ _ _
def EntryPolynomialFactor (L : Fin n → ℤ) (v : Fin n → ℂ) (d : Sg n →₀ ℕ) (w : UpperTriangularIndex n) : ℂ :=
  if w.1.1 = w.1.2 then (if dL L w + pw d w - qw d w = 0 then E1 (dV v w + ((dL L w).natAbs : ℂ) / 2) (min (pw d w) (qw d w)) else 0)
  else dG 0 1 (pw d w) (qw d w)
def EntryFactorProduct (L : Fin n → ℤ) (v : Fin n → ℂ) (d : Sg n →₀ ℕ) : ℂ := if good d then ∏ w, EntryPolynomialFactor L v d w else 0
theorem prod_iC_eq_prod_ite (L : Fin n → ℤ) (v : Fin n → ℂ) : ∏ a, RankinSelbergTheory.iC (L a) (v a) = ∏ w : UpperTriangularIndex n, if w.1.1 = w.1.2 then RankinSelbergTheory.iC (dL L w) (dV v w) else 1 := by
  refine Fintype.prod_of_injective dW dW_injective _ _ (fun w hw => ?_) (fun a => ?_)
  · simp [ne_of_notMem_range_dW w hw]
  · rw [dL_dW, dV_dW]; simp [dW]
theorem T_val (L : Fin n → ℤ) {v : Fin n → ℂ} (hv : ∀ a, 0 < (v a).re) (d : Sg n →₀ ℕ) :
    (∏ a, RankinSelbergTheory.iC (L a) (v a)) * ∫ b, tI L v (monomial d 1) b = EntryFactorProduct L v d := by
  by_cases hd : good d
  · simp only [tI_monomial_of_good L v hd]
    rw [integral_fintype_prod_volume_eq_prod (fun w => dI1 (dL L w) (dV v w) (pw d w) (qw d w)), prod_iC_eq_prod_ite, EntryFactorProduct, if_pos hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    show _ * dG _ _ _ _ = _
    rw [EntryPolynomialFactor]
    split_ifs with h1 h2
    · exact iC_mul_dG_eq_E1 (dV_re_pos hv w) h2
    · rw [gaussianMoment_eq_complexGammaFactorScaled _ (dV_re_pos hv w), if_neg h2, mul_zero]
    · simp [dL, dV, h1]
  · simp only [tI_monomial_of_not_good L v hd, integral_zero, mul_zero, EntryFactorProduct, if_neg hd]
theorem differentiable_Rr (L : Fin n → ℤ) (μ : Fin n → ℂ) (d : Sg n →₀ ℕ) : Differentiable ℂ fun s => EntryFactorProduct L (fun a => s + μ a) d := by
  unfold EntryFactorProduct
  split_ifs
  · refine Differentiable.fun_finsetProd fun w _ => ?_
    by_cases h1 : w.1.1 = w.1.2
    · by_cases h2 : dL L w + pw d w - qw d w = 0
      · simp only [EntryPolynomialFactor, if_pos h1, if_pos h2, dV]
        exact (E1_poly _).comp ((differentiable_id.add_const _).add_const _)
      · simp only [EntryPolynomialFactor, if_pos h1, if_neg h2]
        exact differentiable_const _
    · simp only [EntryPolynomialFactor, if_neg h1]
      exact differentiable_const _
  · exact differentiable_const _
def ContinuedFunctional (L : Fin n → ℤ) (v : Fin n → ℂ) : MatrixEntryPolynomial n →ₗ[ℂ] ℂ := (basisMonomials (Sg n) ℂ).constr ℂ (EntryFactorProduct L v)
theorem Lf_monomial (L : Fin n → ℤ) (v : Fin n → ℂ) (d : Sg n →₀ ℕ) : ContinuedFunctional L v (monomial d 1) = EntryFactorProduct L v d := by
  have := (basisMonomials (Sg n) ℂ).constr_basis ℂ (EntryFactorProduct L v) d
  rwa [coe_basisMonomials] at this
theorem gn_diagonal (τ τ' : Fin n → ℂ) (t : Sg n) : gn (diagonal τ) (diagonal τ') t = C (cj t.2 (τ t.1.1 * τ' t.1.2)) * X t := by
  obtain ⟨⟨i, j⟩, b⟩ := t
  unfold gn
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro c _ hc
    have : diagonal τ' c j = 0 := diagonal_apply_ne _ hc
    simp [this]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [diagonal_apply_ne _ ha.symm]
  · simp
theorem sb_diagonal_monomial (τ τ' : Fin n → ℂ) (d : Sg n →₀ ℕ) : sb (diagonal τ) (diagonal τ') (monomial d 1) =
    C (∏ t : Sg n, cj t.2 (τ t.1.1 * τ' t.1.2) ^ d t) * monomial d 1 := by
  have e : (monomial d 1 : MatrixEntryPolynomial n) = ∏ t, X t ^ d t := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rw [e, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_pow, twoSidedSubst_X, gn_diagonal, mul_pow, map_pow]
theorem exponent_eq_of_Rr_ne_zero {L : Fin n → ℤ} {v : Fin n → ℂ} {d : Sg n →₀ ℕ} (h : EntryFactorProduct L v d ≠ 0) :
    (∀ i j : Fin n, i ≠ j → d ((i, j), false) = d ((i, j), true)) ∧ ∀ i, L i + d ((i, i), false) - d ((i, i), true) = 0 := by
  have hg : good d := by
    by_contra c; exact h (by simp [EntryFactorProduct, c])
  have hw : ∀ w, EntryPolynomialFactor L v d w ≠ 0 := fun w => by
    have : ∏ w, EntryPolynomialFactor L v d w ≠ 0 := by simpa [EntryFactorProduct, hg] using h
    exact Finset.prod_ne_zero_iff.1 this w (Finset.mem_univ _)
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rcases lt_or_gt_of_ne hij with c | c
    · rw [hg _ _ c, hg _ _ c]
    · set w : UpperTriangularIndex n := ⟨(i.rev, j.rev), Fin.rev_le_rev.2 c.le⟩ with hwd
      have e : eU w = (i, j) := by simp [eU, hwd, Fin.rev_rev]
      have n1 : w.1.1 ≠ w.1.2 := by
        simpa [hwd] using hij
      have := hw w
      rw [EntryPolynomialFactor, if_neg n1, gaussianMoment_eq_complexGammaFactorScaled _ (by simp)] at this
      have h2 : (0 : ℤ) + pw d w - qw d w = 0 := by
        by_contra c2; exact this (if_neg c2)
      simp only [pw, qw, e] at h2
      omega
  · have := hw (dW i)
    rw [EntryPolynomialFactor, if_pos (show (dW i).1.1 = (dW i).1.2 from rfl), dL_dW] at this
    have h2 : L i + pw d (dW i) - qw d (dW i) = 0 := by
      by_contra c2; exact this (if_neg c2)
    have e : eU (dW i) = (i, i) := by simp [eU, dW, Fin.rev_rev]
    simpa [pw, qw, e] using h2
theorem fac {L : Fin n → ℤ} {v : Fin n → ℂ} {d : Sg n →₀ ℕ} (h : EntryFactorProduct L v d ≠ 0) {τ τ' : Fin n → ℂ} (hτ : ∀ a, ‖τ a‖ = 1)
    (hτ' : ∀ a, ‖τ' a‖ = 1) : ∏ t : Sg n, cj t.2 (τ t.1.1 * τ' t.1.2) ^ d t = ∏ a, (τ a * τ' a) ^ (-L a) := by
  obtain ⟨h1, h2⟩ := exponent_eq_of_Rr_ne_zero h
  have nr (u : Fin n × Fin n) : ‖τ u.1 * τ' u.2‖ = 1 := by rw [norm_mul, hτ, hτ', one_mul]
  have cr (u : Fin n × Fin n) : conj (τ u.1 * τ' u.2) * (τ u.1 * τ' u.2) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, nr]; simp
  have r0 (u : Fin n × Fin n) : τ u.1 * τ' u.2 ≠ 0 := fun e => by have := nr u; simp [e] at this
  rw [prod_pow_eq_prod_pairs]
  refine (Fintype.prod_of_injective (fun a : Fin n => (a, a)) (fun a a' e => congrArg Prod.fst e) _ _ (fun u hu => ?_) (fun a => ?_)).symm
  · have ne : u.1 ≠ u.2 := fun e => hu ⟨u.1, Prod.ext rfl e⟩
    have := h1 u.1 u.2 ne
    show cj false (τ u.1 * τ' u.2) ^ d (((u.1, u.2), false)) * cj true (τ u.1 * τ' u.2) ^ d (((u.1, u.2), true)) = 1
    rw [this, cj_false, cj_true, ← mul_pow, mul_comm, cr, one_pow]
  · show _ = cj false (τ a * τ' a) ^ d ((a, a), false) * cj true (τ a * τ' a) ^ d ((a, a), true)
    have e1 : conj (τ a * τ' a) = (τ a * τ' a)⁻¹ := eq_inv_of_mul_eq_one_left (cr (a, a))
    have e2 := r0 (a, a)
    rw [cj_false, cj_true, e1, inv_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ e2]
    congr 1
    linarith [h2 a]
theorem Lf_sb_diagonal (L : Fin n → ℤ) (v : Fin n → ℂ) {τ τ' : Fin n → ℂ} (hτ : ∀ a, ‖τ a‖ = 1) (hτ' : ∀ a, ‖τ' a‖ = 1) (Q : MatrixEntryPolynomial n) :
    ContinuedFunctional L v (sb (diagonal τ) (diagonal τ') Q) = (∏ a, (τ a * τ' a) ^ (-L a)) * ContinuedFunctional L v Q := by
  have mono (d : Sg n →₀ ℕ) : ContinuedFunctional L v (sb (diagonal τ) (diagonal τ') (monomial d 1)) = (∏ a, (τ a * τ' a) ^ (-L a)) * ContinuedFunctional L v (monomial d 1) := by
    rw [sb_diagonal_monomial, C_mul', map_smul, smul_eq_mul, Lf_monomial]
    by_cases h : EntryFactorProduct L v d = 0
    · simp [h]
    · rw [fac h hτ hτ']
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
    have e : (monomial d c : MatrixEntryPolynomial n) = c • monomial d 1 := by rw [smul_monomial]; simp
    rw [e, map_smul, map_smul, map_smul, mono]
    simp only [smul_eq_mul]; ring
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
end CyclicBaseChange.I.PolynomialSections
end
end
section
open Matrix MeasureTheory Filter Topology Set MvPolynomial
open scoped Classical ComplexConjugate ENNReal NNReal Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.PolynomialSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution)
variable {n : ℕ}
def PolynomialTimesGaussian (Q : MatrixEntryPolynomial n) (x : Mt ℂ n) : ℂ := eval (vv (of x)) Q * (MatrixGaussian (of x) : ℂ)
theorem Gs_eq_exp_neg_qq (x : Mt ℂ n) : MatrixGaussian (of x) = Real.exp (-(2 * π * qq x)) := rfl
theorem continuous_vv : Continuous fun x : Mt ℂ n => vv (of x) :=
  continuous_pi fun t => (continuous_cj₂ _).comp ((continuous_apply t.1.2).comp (continuous_apply t.1.1))
theorem continuous_FQ (Q : MatrixEntryPolynomial n) : Continuous (PolynomialTimesGaussian Q) := by
  unfold PolynomialTimesGaussian
  simp only [Gs_eq_exp_neg_qq]
  exact ((MvPolynomial.continuous_eval Q).comp continuous_vv).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_squareArrayFunction).neg))
theorem K_unit {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) : k.valᴴ * k.val = 1 := by
  rw [← LocalHarmonicAnalysis.Lr.B.K_inv hk, ← Units.val_mul]; simp
theorem FQ_sw_eq_eval_mul_Gs (Q : MatrixEntryPolynomial n) {κ : G ℂ n} (hκ : κ ∈ MaximalCompactGL ℂ n) (X : Mx n) :
    PolynomialTimesGaussian Q (sw 1 κ.val X) = eval (vv X) (sb 1 κ.val Q) * (MatrixGaussian X : ℂ) := by
  have e : (of (sw 1 κ.val X) : Mx n) = 1 * X * κ.val := rfl
  have g : MatrixGaussian (of (sw 1 κ.val X)) = MatrixGaussian X := by
    have q := qq_sw_of_unitary (𝕜 := ℂ) (A := 1) (B := κ.val) (by simp) (K_unit hκ) X
    exact congrArg (fun r => Real.exp (-(2 * π * r))) q
  rw [PolynomialTimesGaussian, g, eval_sb₂, e]
theorem mf (hI : IwasawaMeasureFormula) : ∃ Cc : ℂ, Cc ≠ 0 ∧ ∀ (C : CF ℂ) (i : Fin n → C.I) (μ : Fin n → ℂ) (j : C.I) (s : ℂ) {f : G ℂ n → ℂ}
    (hf : IsLowerBorelSection (fun a => C.ch (i a) (μ a)) f) (F : Mt ℂ n → ℂ) (cF : Continuous F),
    ∫ x, F x.val * f x * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG ℂ n =
      Cc * ∫ p : MaximalCompactGL ℂ n × (UpperTriangularIndex n → ℂ), DetCharacterTwist C j s f p.1 * (F (sw 1 (tr p.1.1).val (lM p.2)) * w2 C i μ j s p.2) ∂(hm _).prod volume := by
  obtain ⟨-, -, ⟨c, c0, c1, hc⟩, hR, -⟩ := hI ℂ n
  have h : LebesgueHaarComparison ℂ n := ⟨c, c0, c1, hc⟩
  obtain ⟨Cc, c0', mp⟩ := measurePreserving_iwasawaCoordinateMap h
  obtain ⟨e, he, hek⟩ := exists_measurePreserving_Jn_mul_tr (𝕜 := ℂ) (n := n)
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  refine ⟨Cc, by exact_mod_cast c0', fun C i μ j s f hf F cF => ?_⟩
  have cf : Continuous f := hf.1
  have ae2 : ∀ᵐ p : MaximalCompactGL ℂ n × (UpperTriangularIndex n → ℂ) ∂(hm _).prod volume, ∀ a : Fin n, p.2 ⟨(a, a), le_rfl⟩ ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae ae_diagonal_ne_zero
  have cdt : Measurable fun x : G ℂ n => dt x := continuous_determinant.measurable
  have mh2 : Measurable fun x : G ℂ n => F x.val * f x * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) :=
    ((cF.measurable.comp measurable_matrix_entries).mul cf.measurable).mul
      (((C.ms j s).comp cdt).mul ((measurable_absPow₂ _).comp cdt))
  refine (integral_mul_left_eq_self _ (SymplecticTransfer.Jn n ℂ)).symm.trans ((integral_iwasawa_coords mp (mh2.comp (measurable_const_mul (SymplecticTransfer.Jn n ℂ)))).trans ?_)
  congr 1
  have mpe : MeasurePreserving (Prod.map e id) ((hm _).prod (volume : Measure (UpperTriangularIndex n → ℂ))) ((hm _).prod volume) :=
    he.prod (.id _)
  refine (mpe.integral_comp (e.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding _).symm.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ae2] with p hp
  exact dir_pt C i μ j s hf p.1 (e p.1) (hek _) hp F
section
variable (l : ℕ → ℤ) (μ : ℕ → ℂ) (j : ℤ) (f : Fn n) (s : ℂ)
def ShiftedWeight : Fin n → ℤ := fun a => l a + j
def ShiftedSpectralParameter : Fin n → ℂ := fun a => s + μ a
def B0 (k : MaximalCompactGL ℂ n) : ℂ := f (tr k.1) * dt k.1 ^ (-j)
theorem complexCharacter_of_norm_eq_one (j : ℤ) (s : ℂ) {z : ℂ} (h : ‖z‖ = 1) : chC j s z = z ^ j := by simp [chC, h]
theorem section_eq_on_compact (C : CF ℂ) (e : ℤ ≃+ C.I) (hC : ∀ i u x, C.ch (e i) u x = chC i u x) (k : MaximalCompactGL ℂ n) :
    DetCharacterTwist C (e j) s f k = B0 j f k := by
  rw [DetCharacterTwist, B0, hC, complexCharacter_of_norm_eq_one j s (nk k), _root_.zpow_neg]
theorem w2_eq (C : CF ℂ) (e : ℤ ≃+ C.I) (hC : ∀ i u x, C.ch (e i) u x = chC i u x) (b : UpperTriangularIndex n → ℂ) :
    w2 C (fun a => e (l a)) (fun a => μ a) (e j) s b = wt (ShiftedWeight l j) (ShiftedSpectralParameter μ s) b := by
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← map_add, hC, ShiftedSpectralParameter, ShiftedWeight, add_comm s]
def GaussianPolynomialIntegrand (Q : MatrixEntryPolynomial n) (p : MaximalCompactGL ℂ n × (UpperTriangularIndex n → ℂ)) : ℂ :=
  B0 j f p.1 * (PolynomialTimesGaussian Q (sw 1 (tr p.1.1).val (lM p.2)) * wt (ShiftedWeight l j) (ShiftedSpectralParameter μ s) p.2)
def Zs (Q : MatrixEntryPolynomial n) : ℂ := ∫ x, PolynomialTimesGaussian Q x.val * f x * lam n j s (dt x) ∂μG ℂ n
variable {Q : MatrixEntryPolynomial n} {S : Finset (Sg n →₀ ℕ)} {c : (Sg n →₀ ℕ) → R2 n}
theorem GQ_eq_sum_tI_monomial (hS : ∀ A B : Mx n, sb A B Q = ∑ d ∈ S, ph A B (c d) • (monomial d 1 : MatrixEntryPolynomial n)) (p : MaximalCompactGL ℂ n × (UpperTriangularIndex n → ℂ)) :
    GaussianPolynomialIntegrand l μ j f s Q p = ∑ d ∈ S, (B0 j f p.1 * ph 1 (tr p.1.1).val (c d)) * tI (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (monomial d 1) p.2 := by
  rw [GaussianPolynomialIntegrand, FQ_sw_eq_eval_mul_Gs Q (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_K p.1.2), hS, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_eval, tI]
  ring
theorem cont_int {u : MaximalCompactGL ℂ n → ℂ} (hu : Continuous u) : Integrable u (hm (MaximalCompactGL ℂ n)) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  exact hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem det_ne_zero_of_unitary (k : MaximalCompactGL ℂ n) : dt k.1 ≠ 0 := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ _
theorem B0_c {f : Fn n} (hf : Continuous f) : Continuous (B0 j f) := by
  unfold B0
  refine (hf.comp (G1.tr_cont.comp continuous_subtype_val)).mul ?_
  exact (continuous_determinant.comp continuous_subtype_val).zpow₀ _ fun k => Or.inl (det_ne_zero_of_unitary k)
theorem continuous_ph_tr (c : R2 n) : Continuous fun k : MaximalCompactGL ℂ n => ph 1 (tr k.1).val c :=
  auxiliary_map_property continuous_const (Units.continuous_val.comp (G1.tr_cont.comp continuous_subtype_val)) c
def CompactCoefficientIntegral (c : R2 n) : ℂ := ∫ k, B0 j f k * ph 1 (tr k.1).val c ∂hm _
theorem integrable_GQ {f : Fn n} (hf : Continuous f) {s : ℂ} (hv : ∀ a : Fin n, 0 < (ShiftedSpectralParameter μ s a).re) (Q : MatrixEntryPolynomial n) :
    Integrable (GaussianPolynomialIntegrand l μ j f s Q) ((hm _).prod volume) := by
  obtain ⟨S, c, hS⟩ := twoSidedSubst_eq_sum_monomial Q
  have e : GaussianPolynomialIntegrand l μ j f s Q = _ := funext (GQ_eq_sum_tI_monomial l μ j f s hS)
  rw [e]
  exact integrable_finsetSum _ fun d _ => (cont_int ((B0_c j hf).mul (continuous_ph_tr _))).mul_prod (integrable_tI_monomial _ hv d)
theorem integral_GQ_eq_sum {f : Fn n} (hf : Continuous f) {s : ℂ} (hv : ∀ a : Fin n, 0 < (ShiftedSpectralParameter μ s a).re)
    (hS : ∀ A B : Mx n, sb A B Q = ∑ d ∈ S, ph A B (c d) • (monomial d 1 : MatrixEntryPolynomial n)) :
    ∫ p, GaussianPolynomialIntegrand l μ j f s Q p ∂(hm _).prod volume = ∑ d ∈ S, CompactCoefficientIntegral j f (c d) * ∫ b, tI (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (monomial d 1) b := by
  simp only [GQ_eq_sum_tI_monomial l μ j f s hS]
  have hi (d : Sg n →₀ ℕ) : Integrable (fun p : MaximalCompactGL ℂ n × (UpperTriangularIndex n → ℂ) => B0 j f p.1 * ph 1 (tr p.1.1).val (c d) * tI (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (monomial d 1) p.2) ((hm _).prod volume) :=
    (cont_int ((B0_c j hf).mul (continuous_ph_tr (c d)))).mul_prod (integrable_tI_monomial _ hv d)
  rw [integral_finsetSum _ fun d _ => hi d]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact integral_prod_mul (fun k : MaximalCompactGL ℂ n => B0 j f k * ph 1 (tr k.1).val (c d)) (tI (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (monomial d 1))
theorem Lf_sb_eq_sum_Rr (hS : ∀ A B : Mx n, sb A B Q = ∑ d ∈ S, ph A B (c d) • (monomial d 1 : MatrixEntryPolynomial n)) (L : Fin n → ℤ) (v : Fin n → ℂ) (A B : Mx n) :
    ContinuedFunctional L v (sb A B Q) = ∑ d ∈ S, ph A B (c d) * EntryFactorProduct L v d := by
  rw [hS, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, Lf_monomial, smul_eq_mul]
theorem continuous_Lf_sb (L : Fin n → ℤ) (v : Fin n → ℂ) (Q : MatrixEntryPolynomial n) {Y : Type} [TopologicalSpace Y] {A B : Y → Mx n} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun y => ContinuedFunctional L v (sb (A y) (B y) Q) := by
  obtain ⟨S, c, hS⟩ := twoSidedSubst_eq_sum_monomial Q
  simp only [Lf_sb_eq_sum_Rr hS]
  exact continuous_finsetSum _ fun d _ => (auxiliary_map_property hA hB _).mul continuous_const
def ContinuedIntegralValue (Q : MatrixEntryPolynomial n) : ℂ := ∫ k, B0 j f k * ContinuedFunctional (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (sb 1 (tr k.1).val Q) ∂hm _
theorem Yv_eq_sum_Ic_mul_Rr {f : Fn n} (hf : Continuous f) (hS : ∀ A B : Mx n, sb A B Q = ∑ d ∈ S, ph A B (c d) • (monomial d 1 : MatrixEntryPolynomial n)) (s : ℂ) :
    ContinuedIntegralValue l μ j f s Q = ∑ d ∈ S, CompactCoefficientIntegral j f (c d) * EntryFactorProduct (ShiftedWeight l j) (ShiftedSpectralParameter μ s) d := by
  simp only [ContinuedIntegralValue, Lf_sb_eq_sum_Rr hS, Finset.mul_sum, ← mul_assoc]
  have hi (d : Sg n →₀ ℕ) : Integrable (fun k : MaximalCompactGL ℂ n => B0 j f k * ph 1 (tr k.1).val (c d) * EntryFactorProduct (ShiftedWeight l j) (ShiftedSpectralParameter μ s) d) (hm _) :=
    (cont_int ((B0_c j hf).mul (continuous_ph_tr (c d)))).mul_const _
  rw [integral_finsetSum _ fun d _ => hi d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_mul_const]; rfl
theorem inv_zetaFactor_eq_prod (s : ℂ) : iZ l μ n j s = ∏ a : Fin n, RankinSelbergTheory.iC (ShiftedWeight l j a) (ShiftedSpectralParameter μ s a) := Finset.prod_range _
theorem differentiable_Yv {f : Fn n} (hf : Continuous f) (Q : MatrixEntryPolynomial n) : Differentiable ℂ fun s => ContinuedIntegralValue l μ j f s Q := by
  obtain ⟨S, c, hS⟩ := twoSidedSubst_eq_sum_monomial Q
  simp only [Yv_eq_sum_Ic_mul_Rr l μ j hf hS]
  exact Differentiable.fun_sum fun d _ => (differentiable_const _).mul (differentiable_Rr _ (fun a : Fin n => μ a) d)
theorem FQ_sum_smul {ι : Type} (T : Finset ι) (a : ι → ℂ) (q : ι → MatrixEntryPolynomial n) (x : Mt ℂ n) :
    PolynomialTimesGaussian (∑ d ∈ T, a d • q d) x = ∑ d ∈ T, a d * PolynomialTimesGaussian (q d) x := by
  simp only [PolynomialTimesGaussian, map_sum, smul_eval, Finset.sum_mul, mul_assoc]
theorem GQ_sum_smul {ι : Type} (T : Finset ι) (a : ι → ℂ) (q : ι → MatrixEntryPolynomial n) (p) :
    GaussianPolynomialIntegrand l μ j f s (∑ d ∈ T, a d • q d) p = ∑ d ∈ T, a d * GaussianPolynomialIntegrand l μ j f s (q d) p := by
  simp only [GaussianPolynomialIntegrand, FQ_sum_smul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem Yv_sum_smul {f : Fn n} (hf : Continuous f) {ι : Type} (T : Finset ι) (a : ι → ℂ) (q : ι → MatrixEntryPolynomial n) :
    ContinuedIntegralValue l μ j f s (∑ d ∈ T, a d • q d) = ∑ d ∈ T, a d * ContinuedIntegralValue l μ j f s (q d) := by
  have ci (Q : MatrixEntryPolynomial n) : Integrable (fun k : MaximalCompactGL ℂ n => B0 j f k * ContinuedFunctional (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (sb 1 (tr k.1).val Q)) (hm _) :=
    cont_int ((B0_c j hf).mul (continuous_Lf_sb _ _ Q continuous_const (Units.continuous_val.comp (G1.tr_cont.comp continuous_subtype_val))))
  simp only [ContinuedIntegralValue, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun d _ => by simpa only [mul_left_comm] using (ci (q d)).const_mul (a d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun k => by ring)
end
def IsIwasawaMeasureConstant (Cc : ℂ) : Prop := ∀ (l : ℕ → ℤ) (μ : ℕ → ℂ) (j : ℤ) (s : ℂ) (f : Fn n), IsLowerBorelSection (chs l μ n) f → ∀ Q : MatrixEntryPolynomial n,
  Zs j f s Q = Cc * ∫ p, GaussianPolynomialIntegrand l μ j f s Q p ∂(hm _).prod volume
theorem ms (hI : IwasawaMeasureFormula) : ∃ Cc : ℂ, Cc ≠ 0 ∧ IsIwasawaMeasureConstant (n := n) Cc := by
  obtain ⟨-, C, e, hC, -⟩ := ArchimedeanWhittakerTheory.GodementSections.exC
  obtain ⟨Cc, c0, hm'⟩ := mf (n := n) hI
  refine ⟨Cc, c0, fun l μ j s f hf Q => ?_⟩
  have h2 : IsLowerBorelSection (fun a : Fin n => C.ch (e (l a)) (μ a)) f := by
    have : (fun a : Fin n => C.ch (e (l a)) (μ a)) = chs l μ n := funext fun a => funext fun x => hC _ _ _
    rw [this]; exact hf
  have := hm' C (fun a => e (l a)) (fun a => μ a) (e j) s h2 (PolynomialTimesGaussian Q) (continuous_FQ Q)
  simp only [section_eq_on_compact j f s C e hC, w2_eq l μ j s C e hC, hC] at this
  exact this
section
variable {Cc : ℂ} (hM : IsIwasawaMeasureConstant (n := n) Cc) {l : ℕ → ℤ} {μ : ℕ → ℂ} {j : ℤ} {f : Fn n} {s : ℂ} (hf : IsLowerBorelSection (chs l μ n) f)
  (hv : ∀ a : Fin n, 0 < (ShiftedSpectralParameter μ s a).re)
include hM hf hv
theorem iZ_mul_Zs_eq_mul_Yv (Q : MatrixEntryPolynomial n) : iZ l μ n j s * Zs j f s Q = Cc * ContinuedIntegralValue l μ j f s Q := by
  obtain ⟨S, c, hS⟩ := twoSidedSubst_eq_sum_monomial Q
  rw [hM l μ j s f hf, integral_GQ_eq_sum l μ j hf.1 hv hS, Yv_eq_sum_Ic_mul_Rr l μ j hf.1 hS, inv_zetaFactor_eq_prod, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_left_comm, T_val _ hv]
theorem Zs_sum_smul {ι : Type} (T : Finset ι) (a : ι → ℂ) (q : ι → MatrixEntryPolynomial n) :
    Zs j f s (∑ d ∈ T, a d • q d) = ∑ d ∈ T, a d * Zs j f s (q d) := by
  rw [hM l μ j s f hf]
  simp only [GQ_sum_smul, hM l μ j s f hf]
  rw [integral_finsetSum _ fun d _ => (integrable_GQ l μ j hf.1 hv _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul]; ring
end
end CyclicBaseChange.I.PolynomialSections
end
end
section
open Matrix MeasureTheory Filter Topology Set MvPolynomial
open scoped Classical ComplexConjugate ENNReal NNReal Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.PolynomialSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution)
open SymplecticTransfer (rt)
variable {n : ℕ}
theorem exists_eq_FQ_of_pg {Ψ : (Fin n → Fin n → ℂ) → ℂ} (h : PG Ψ) : ∃ P : MatrixEntryPolynomial n, Ψ = PolynomialTimesGaussian P := by
  obtain ⟨Θ, ⟨p, hp⟩, hΨ⟩ := h
  refine ⟨p, funext fun x => ?_⟩
  rw [hΨ, hp, PolynomialTimesGaussian, ← ev_eq]; rfl
theorem pg_FQ_polynomial (P : MatrixEntryPolynomial n) : PG (PolynomialTimesGaussian P) :=
  ⟨fun y => ev P y * (Real.exp (-(2 * π * ∑ i, ‖y i‖ ^ 2)) : ℝ), ⟨P, fun _ => rfl⟩, fun x => by rw [PolynomialTimesGaussian, ← ev_eq]; rfl⟩
theorem FQ_mv_mul_left (P : MatrixEntryPolynomial n) {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) (x : G ℂ n) : PolynomialTimesGaussian P (EuclideanFourierIntegrals.mv (k * x)) = PolynomialTimesGaussian (sb k.val 1 P) x.val := by
  have e : (of (EuclideanFourierIntegrals.mv (k * x)) : Mx n) = k.val * x.val * 1 := by rw [Matrix.mul_one]; rfl
  have m : (EuclideanFourierIntegrals.mv (k * x) : Mt ℂ n) = sw k.val 1 x.val := by unfold sw; rw [Matrix.mul_one]; rfl
  have g : MatrixGaussian (of (EuclideanFourierIntegrals.mv (k * x))) = MatrixGaussian (of x.val) := by
    have q := qq_sw_of_unitary (𝕜 := ℂ) (A := k.val) (B := 1) (K_unit hk) (by simp) x.val
    have a1 : MatrixGaussian (of (EuclideanFourierIntegrals.mv (k * x))) = Real.exp (-(2 * π * qq (EuclideanFourierIntegrals.mv (k * x)))) := rfl
    have a2 : MatrixGaussian (of x.val) = Real.exp (-(2 * π * qq (x.val : Mt ℂ n))) := rfl
    rw [a1, a2, m, q]
  unfold PolynomialTimesGaussian
  rw [g, e, ← eval_sb₂]; rfl
theorem lam_K (j : ℤ) (s : ℂ) {z : ℂ} (h : ‖z‖ = 1) (y : ℂ) : lam n j s (z * y) = z ^ j * lam n j s y := by
  simp only [lam]
  rw [BaseChangeAndInduction.Pc.ch_mul, complexCharacter_of_norm_eq_one j s h, ArchimedeanLocalAssembly.ab_mul, absPow_eq_one_of_norm_eq_one _ h]
  ring
theorem Wp_K (j : ℤ) (P : MatrixEntryPolynomial n) (f : Fn n) (s : ℂ) (k : MaximalCompactGL ℂ n) :
    TwistedMatrixConvolution (PolynomialTimesGaussian P) f (lam n j s) k.1 = dt k.1 ^ (-j) * Zs j f s (sb (k.1⁻¹).val 1 P) := by
  rw [TwistedMatrixConvolution, Zs, ← integral_const_mul]
  refine (integral_mul_left_eq_self _ (k.1⁻¹)).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  have hk := nk k
  have n1 : ‖dt k.1⁻¹‖ = 1 := by rw [determinant_inv, norm_inv, hk, inv_one]
  show PolynomialTimesGaussian P (EuclideanFourierIntegrals.mv (k.1⁻¹ * x)) * f (k.1 * (k.1⁻¹ * x)) * lam n j s (dt (k.1⁻¹ * x)) =
    dt k.1 ^ (-j) * (PolynomialTimesGaussian (sb (k.1⁻¹).val 1 P) x.val * f x * lam n j s (dt x))
  rw [FQ_mv_mul_left P (inv_mem k.2), mul_inv_cancel_left, ArchimedeanLocalAssembly.determinant_mul_eq, lam_K j s n1, determinant_inv, _root_.inv_zpow']
  ring
theorem Wp_eqv {Ψ : (Fin n → Fin n → ℂ) → ℂ} {f : Fn n} {χ : Fin n → ℂ → ℂ} (hf : IsLowerBorelSection χ f) (lm : ℂ → ℂ) {b : G ℂ n}
    (hb : b.valᵀ.BlockTriangular id) (g : G ℂ n) :
    TwistedMatrixConvolution Ψ f lm (b * g) = (∏ a, χ a (b.val a a) * ab (b.val a a) (-rhoB n a)) * TwistedMatrixConvolution Ψ f lm g := by
  simp only [TwistedMatrixConvolution]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [mul_assoc b g x, hf.2 b _ hb]
  ring
theorem exists_lower_iwasawa_decomposition (g : G ℂ n) : ∃ b k : G ℂ n, b.valᵀ.BlockTriangular id ∧ k ∈ MaximalCompactGL ℂ n ∧ g = b * k := by
  obtain ⟨k', hk', b', e, hb, -⟩ := LocalHarmonicAnalysis.NumberFieldFlath.iwasawa_archimedeanGL (tr g)⁻¹
  refine ⟨tr b'⁻¹, tr k'⁻¹, ?_, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_K (inv_mem hk'), ?_⟩
  · have : (tr b'⁻¹).valᵀ = b'.val := by
      ext a c
      rw [transpose_apply, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_val, inv_inv]
    rw [this]; exact hb
  · rw [← ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_mul, ← _root_.mul_inv_rev, ← e, inv_inv, G1.tr_tr]
def uD (j : ℤ) (c : R2 n) (g : G ℂ n) : ℂ := dt g ^ (-j) * ph (g⁻¹).val 1 c
theorem continuous_det_zpow (j : ℤ) : Continuous fun g : G ℂ n => dt g ^ j := continuous_determinant.zpow₀ _ fun g => Or.inl (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ g)
theorem inv_c : Continuous fun g : G ℂ n => ((g⁻¹).val : Mx n) := Units.continuous_val.comp continuous_inv
theorem continuous_uD (j : ℤ) (c : R2 n) : Continuous (uD j c) := (continuous_det_zpow (-j)).mul (auxiliary_map_property inv_c continuous_const c)
theorem det_poly (b : Bool) : ∃ q : MatrixEntryPolynomial n, ∀ x : Mx n, eval (vv x) q = cj b x.det := by
  refine ⟨det (of fun i j => X ((i, j), b)), fun x => ?_⟩
  rw [RingHom.map_det, RingHom.map_det (cj b) x]
  congr 1
  ext i c
  simp [vv]
theorem exists_polynomial_det_zpow_neg (j : ℤ) : ∃ q : MatrixEntryPolynomial n, ∀ k ∈ MaximalCompactGL ℂ n, dt k ^ (-j) = eval (vv k.val) q := by
  obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
  · obtain ⟨q, hq⟩ := det_poly (n := n) true
    refine ⟨q ^ m, fun k hk => ?_⟩
    rw [map_pow, hq, cj_true]
    have n1 : ‖dt k‖ = 1 := nk ⟨k, hk⟩
    have e : conj (dt k) = (dt k)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n1]; simp
    show dt k ^ (-(m : ℤ)) = conj (dt k) ^ m
    rw [e, inv_pow, _root_.zpow_neg, zpow_natCast]
  · obtain ⟨q, hq⟩ := det_poly (n := n) false
    refine ⟨q ^ m, fun k hk => ?_⟩
    rw [map_pow, hq, cj_false, neg_neg, zpow_natCast]; rfl
theorem exists_uD_eq_eval (j : ℤ) (c : R2 n) : ∃ q : MatrixEntryPolynomial n, ∀ k ∈ MaximalCompactGL ℂ n, uD j c k = eval (vv k.val) q := by
  obtain ⟨q, hq⟩ := exists_polynomial_det_zpow_neg (n := n) j
  obtain ⟨q', hq'⟩ := exists_polynomial_eq_inv_on_unitary (n := n) 1 c
  exact ⟨q * q', fun k hk => by rw [uD, hq k hk, hq' k hk, map_mul]⟩
theorem polynomialOnCompact_congr {f g : Fn n} {d : ℕ} (h : ∀ k ∈ MaximalCompactGL ℂ n, f k = g k) (hg : PK d g) : PK d f := by
  obtain ⟨p, h1, h2⟩ := hg
  exact ⟨p, h1, fun k hk => by rw [h k hk, h2 k hk]⟩
theorem diag_n1 {t : G ℂ n} (ht : t ∈ MaximalCompactGL ℂ n) (hd : t.val.IsDiag) (a : Fin n) : ‖t.val a a‖ = 1 := by
  have h := congrFun (congrFun (K_unit ht) a) a
  rw [mul_apply, Finset.sum_eq_single a (fun c _ hc => by rw [hd hc]; simp) (by simp), one_apply_eq, conjTranspose_apply] at h
  have h2 : ((‖t.val a a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; simp only [RCLike.star_def]; rw [Complex.conj_mul']; push_cast; rfl
  have h3 : ‖t.val a a‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
theorem re_shiftedSpectralParameter_pos {α : ℝ} {μ : ℕ → ℂ} (hS : Sm α μ n) {s : ℂ} (hs : α < s.re) (a : Fin n) : 0 < (ShiftedSpectralParameter μ s a).re := by
  have := abs_le.1 (hS.2.2 a a.2)
  simp only [ShiftedSpectralParameter, Complex.add_re]
  linarith [this.1]
section
variable {Cc : ℂ} (hM : IsIwasawaMeasureConstant (n := n) Cc) {l : ℕ → ℤ} {μ : ℕ → ℂ} {j : ℤ} {f : Fn n} {s : ℂ} (hf : IsLowerBorelSection (chs l μ n) f)
  (hv : ∀ a : Fin n, 0 < (ShiftedSpectralParameter μ s a).re) {P : MatrixEntryPolynomial n} {S : Finset (Sg n →₀ ℕ)} {c : (Sg n →₀ ℕ) → R2 n}
  (hS : ∀ A B : Mx n, sb A B P = ∑ d ∈ S, ph A B (c d) • (monomial d 1 : MatrixEntryPolynomial n))
include hM hf hv hS
theorem Wp_eq (k : MaximalCompactGL ℂ n) : TwistedMatrixConvolution (PolynomialTimesGaussian P) f (lam n j s) k.1 = ∑ d ∈ S, Zs j f s (monomial d 1) * uD j (c d) k.1 := by
  rw [Wp_K, hS, Zs_sum_smul hM hf hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [uD]; ring
theorem Wp_sec (hK : ∀ F : Fn n, Continuous F → (∀ t ∈ MaximalCompactGL ℂ n, t.val.IsDiag → ∀ k ∈ MaximalCompactGL ℂ n, F (t * k) = (∏ a, chs l μ n a (t.val a a)) * F k) →
      ∃ f, IsLowerBorelSection (chs l μ n) f ∧ ∀ k ∈ MaximalCompactGL ℂ n, f k = F k) : IsLowerBorelSection (chs l μ n) (TwistedMatrixConvolution (PolynomialTimesGaussian P) f (lam n j s)) := by
  set W := TwistedMatrixConvolution (PolynomialTimesGaussian P) f (lam n j s) with hW
  set F : Fn n := fun g => ∑ d ∈ S, Zs j f s (monomial d 1) * uD j (c d) g with hF
  have cF : Continuous F := continuous_finsetSum _ fun d _ => continuous_const.mul (continuous_uD j _)
  have eK (k : G ℂ n) (hk : k ∈ MaximalCompactGL ℂ n) : W k = F k := Wp_eq hM hf hv hS ⟨k, hk⟩
  have he (b g : G ℂ n) (hb : b.valᵀ.BlockTriangular id) :
      W (b * g) = (∏ a, chs l μ n a (b.val a a) * ab (b.val a a) (-rhoB n a)) * W g := Wp_eqv (Ψ := PolynomialTimesGaussian P) hf (lam n j s) hb g
  obtain ⟨f', h1, h2⟩ := hK F cF fun t ht hd k hk => by
    have hb : t.valᵀ.BlockTriangular id := fun a c hac => hd (ne_of_lt hac)
    have n1 (a : Fin n) : ‖t.val a a‖ = 1 := diag_n1 ht hd a
    rw [← eK _ (mul_mem ht hk), ← eK _ hk, he t k hb]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [absPow_eq_one_of_norm_eq_one _ (n1 a), mul_one]
  have : W = f' := funext fun g => by
    obtain ⟨b, k, hb, hk, rfl⟩ := exists_lower_iwasawa_decomposition g
    rw [he b k hb, h1.2 b k hb, eK k hk, h2 k hk]
  rw [this]; exact h1
end
def ContinuedSection (l : ℕ → ℤ) (μ : ℕ → ℂ) (j : ℤ) (f : Fn n) (P : MatrixEntryPolynomial n) (s : ℂ) (g : G ℂ n) : ℂ := dt g ^ (-j) * ContinuedIntegralValue l μ j f s (sb (g⁻¹).val 1 P)
theorem Yf_eq_sum_Yv_mul_uD {l : ℕ → ℤ} {μ : ℕ → ℂ} {j : ℤ} {f : Fn n} (hf : Continuous f) {s : ℂ} {P : MatrixEntryPolynomial n} {S : Finset (Sg n →₀ ℕ)} {c : (Sg n →₀ ℕ) → R2 n}
    (hS : ∀ A B : Mx n, sb A B P = ∑ d ∈ S, ph A B (c d) • (monomial d 1 : MatrixEntryPolynomial n)) (g : G ℂ n) :
    ContinuedSection l μ j f P s g = ∑ d ∈ S, ContinuedIntegralValue l μ j f s (monomial d 1) * uD j (c d) g := by
  rw [ContinuedSection, hS, Yv_sum_smul l μ j s hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [uD]; ring
theorem continuous_Yf {l : ℕ → ℤ} {μ : ℕ → ℂ} {j : ℤ} {f : Fn n} (hf : Continuous f) (s : ℂ) (P : MatrixEntryPolynomial n) : Continuous (ContinuedSection l μ j f P s) := by
  obtain ⟨S, c, hS⟩ := twoSidedSubst_eq_sum_monomial P
  have : ContinuedSection l μ j f P s = _ := funext (Yf_eq_sum_Yv_mul_uD hf hS)
  rw [this]
  exact continuous_finsetSum _ fun d _ => continuous_const.mul (continuous_uD j _)
theorem differentiable_pr_Yf {l : ℕ → ℤ} {μ : ℕ → ℂ} {j : ℤ} {f : Fn n} (hf : Continuous f) (P : MatrixEntryPolynomial n) {h : Fn n} (ch : Continuous h) :
    Differentiable ℂ fun s => pr (ContinuedSection l μ j f P s) h := by
  obtain ⟨S, c, hS⟩ := twoSidedSubst_eq_sum_monomial P
  have ck : Continuous fun k : MaximalCompactGL ℂ n => h k.1 := ch.comp continuous_subtype_val
  have ci (d : Sg n →₀ ℕ) (s : ℂ) : Integrable (fun k : MaximalCompactGL ℂ n => ContinuedIntegralValue l μ j f s (monomial d 1) * uD j (c d) k.1 * h k.1) (hm _) :=
    cont_int ((continuous_const.mul ((continuous_uD j _).comp continuous_subtype_val)).mul ck)
  have e (s : ℂ) : pr (ContinuedSection l μ j f P s) h = ∑ d ∈ S, ContinuedIntegralValue l μ j f s (monomial d 1) * ∫ k : MaximalCompactGL ℂ n, uD j (c d) k.1 * h k.1 ∂hm _ := by
    simp only [pr, Yf_eq_sum_Yv_mul_uD hf hS, Finset.sum_mul]
    rw [integral_finsetSum _ fun d _ => ci d s]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun k => by ring)
  simp only [e]
  exact Differentiable.fun_sum fun d _ => (differentiable_Yv l μ j hf _).mul_const _
theorem pr_Wp_of_Ms {Cc : ℂ} (hM : IsIwasawaMeasureConstant (n := n) Cc) {l : ℕ → ℤ} {μ : ℕ → ℂ} {j : ℤ} {f : Fn n} {s : ℂ} (hf : IsLowerBorelSection (chs l μ n) f)
    (hv : ∀ a : Fin n, 0 < (ShiftedSpectralParameter μ s a).re) (P : MatrixEntryPolynomial n) (h : Fn n) :
    iZ l μ n j s * pr (TwistedMatrixConvolution (PolynomialTimesGaussian P) f (lam n j s)) h = Cc * pr (ContinuedSection l μ j f P s) h := by
  simp only [pr]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k => ?_)
  show iZ l μ n j s * (TwistedMatrixConvolution (PolynomialTimesGaussian P) f (lam n j s) k.1 * h k.1) = Cc * (dt k.1 ^ (-j) * ContinuedIntegralValue l μ j f s (sb (k.1⁻¹).val 1 P) * h k.1)
  rw [Wp_K, ← mul_assoc, mul_left_comm (iZ l μ n j s), iZ_mul_Zs_eq_mul_Yv hM hf hv]
  ring
theorem cl1 {Cc : ℂ} (hM : IsIwasawaMeasureConstant (n := n) Cc) {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ} {j : ℤ} (hSm : Sm α μ n)
    (hK : ∀ F : Fn n, Continuous F → (∀ t ∈ MaximalCompactGL ℂ n, t.val.IsDiag → ∀ k ∈ MaximalCompactGL ℂ n, F (t * k) = (∏ a, chs l μ n a (t.val a a)) * F k) →
      ∃ f, IsLowerBorelSection (chs l μ n) f ∧ ∀ k ∈ MaximalCompactGL ℂ n, f k = F k)
    (Ψ : (Fin n → Fin n → ℂ) → ℂ) (f : Fn n) (hΨ : PG Ψ) (hf : IsLowerBorelSection (chs l μ n) f) : ∃ d, ∀ s : ℂ, α < s.re →
      IsLowerBorelSection (chs l μ n) (TwistedMatrixConvolution Ψ f (lam n j s)) ∧ PK d (TwistedMatrixConvolution Ψ f (lam n j s)) := by
  obtain ⟨P, rfl⟩ := exists_eq_FQ_of_pg hΨ
  obtain ⟨S, c, hS⟩ := twoSidedSubst_eq_sum_monomial P
  obtain ⟨D, hD⟩ := exists_degree_polynomialOnCompact_sum S (fun d => uD j (c d)) fun d _ => exists_uD_eq_eval j (c d)
  refine ⟨D, fun s hs => ?_⟩
  have hv := re_shiftedSpectralParameter_pos hSm hs
  refine ⟨Wp_sec hM hf hv hS hK, polynomialOnCompact_congr (fun k hk => ?_) (hD fun d => Zs j f s (monomial d 1))⟩
  exact Wp_eq hM hf hv hS ⟨k, hk⟩
theorem cl2 {Cc : ℂ} (hM : IsIwasawaMeasureConstant (n := n) Cc) {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ} {j : ℤ} (hSm : Sm α μ n)
    (P : MatrixEntryPolynomial n) {f h : Fn n} (hf : IsLowerBorelSection (chs l μ n) f) (ch : Continuous h) :
    Ct α (fun s => iZ l μ n j s * pr (TwistedMatrixConvolution (PolynomialTimesGaussian P) f (lam n j s)) h) fun s => Cc * pr (ContinuedSection l μ j f P s) h :=
  ⟨(differentiable_const _).mul (differentiable_pr_Yf hf.1 P ch), fun s hs => (pr_Wp_of_Ms hM hf (re_shiftedSpectralParameter_pos hSm hs) P h).symm⟩
end CyclicBaseChange.I.PolynomialSections
end
end
section
open Matrix MeasureTheory Filter Topology Set MvPolynomial
open scoped Classical ComplexConjugate ENNReal NNReal Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.PolynomialSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution)
open SymplecticTransfer (rt)
variable {n : ℕ}
def d0 (L : Fin n → ℤ) : Sg n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t =>
  if t.1.1 = t.1.2 then (if t.2 then (L t.1.1).toNat else (-L t.1.1).toNat) else 0
theorem Cs_one : ComplexGammaFactorScaled 1 ≠ 0 := by
  have pp : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp [ComplexGammaFactorScaled, this]
theorem Rr_d0_ne_zero (L : Fin n → ℤ) (v : Fin n → ℂ) : EntryFactorProduct L v (d0 L) ≠ 0 := by
  have hg : good (d0 L) := fun i j h b => by simp [d0, h.ne]
  rw [EntryFactorProduct, if_pos hg]
  refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
  by_cases h1 : w.1.1 = w.1.2
  · have e1 : pw (d0 L) w = (-L w.1.1.rev).toNat := by simp [pw, d0, eU, h1]
    have e2 : qw (d0 L) w = (L w.1.1.rev).toNat := by simp [qw, d0, eU, h1]
    have e3 : dL L w = L w.1.1.rev := by simp [dL, h1]
    have e4 : dL L w + pw (d0 L) w - qw (d0 L) w = 0 := by rw [e1, e2, e3]; omega
    have e5 : min (pw (d0 L) w) (qw (d0 L) w) = 0 := by rw [e1, e2]; omega
    rw [EntryPolynomialFactor, if_pos h1, if_pos e4, e5]
    exact E1_ne _
  · have e1 : pw (d0 L) w = 0 := by
      have : w.1.1.rev ≠ w.1.2.rev := fun e => h1 (Fin.rev_inj.1 e)
      simp [pw, d0, eU, this]
    have e2 : qw (d0 L) w = 0 := by
      have : w.1.1.rev ≠ w.1.2.rev := fun e => h1 (Fin.rev_inj.1 e)
      simp [qw, d0, eU, this]
    rw [EntryPolynomialFactor, if_neg h1, e1, e2, gaussianMoment_eq_complexGammaFactorScaled _ (by simp)]
    simpa using Cs_one
theorem twoSidedSubst_one (P : MatrixEntryPolynomial n) : sb 1 1 P = P := by
  have : sb (1 : Mx n) 1 = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun t => ?_
    have := gn_diagonal (n := n) (fun _ => 1) (fun _ => 1) t
    rw [diagonal_one] at this
    rw [twoSidedSubst_X, this]; simp
  rw [this]; rfl
theorem Lf_sb_one_of_isDiag {t : G ℂ n} (ht : t ∈ MaximalCompactGL ℂ n) (hd : t.val.IsDiag) (L : Fin n → ℤ) (v : Fin n → ℂ) (Q : MatrixEntryPolynomial n) :
    ContinuedFunctional L v (sb 1 t.val Q) = (∏ a, t.val a a ^ (-L a)) * ContinuedFunctional L v Q := by
  have h := Lf_sb_diagonal L v (τ := fun _ => 1) (τ' := fun a => t.val a a) (by simp) (diag_n1 ht hd) Q
  have e : diagonal (fun a => t.val a a) = t.val := hd.diagonal_diag
  rw [e, diagonal_one] at h
  simpa using h
theorem Lf_sb_inv_one_of_isDiag {t : G ℂ n} (ht : t ∈ MaximalCompactGL ℂ n) (hd : t.val.IsDiag) (L : Fin n → ℤ) (v : Fin n → ℂ) (Q : MatrixEntryPolynomial n) :
    ContinuedFunctional L v (sb (t⁻¹).val 1 Q) = (∏ a, t.val a a ^ (L a)) * ContinuedFunctional L v Q := by
  have n1 := diag_n1 ht hd
  have h := Lf_sb_diagonal L v (τ := fun a => conj (t.val a a)) (τ' := fun _ => 1) (by simpa using n1) (by simp) Q
  have e : diagonal (fun a => conj (t.val a a)) = (t⁻¹).val := by
    rw [LocalHarmonicAnalysis.Lr.B.K_inv ht]
    conv_rhs => rw [← hd.diagonal_diag]
    rw [diagonal_conjTranspose]
    rfl
  rw [e, diagonal_one] at h
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have e1 : conj (t.val a a) = (t.val a a)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n1]; simp
  rw [mul_one, e1, _root_.inv_zpow', neg_neg]
theorem dt_eq_prod_of_isDiag {t : G ℂ n} (hd : t.val.IsDiag) : dt t = ∏ a, t.val a a := by
  have e : diagonal (fun a => t.val a a) = t.val := hd.diagonal_diag
  rw [dt, ← e, det_diagonal]
  simp
def F1 (L : Fin n → ℤ) (v : Fin n → ℂ) (j : ℤ) (P : MatrixEntryPolynomial n) (g : G ℂ n) : ℂ := dt g ^ j * ContinuedFunctional L v (sb 1 g.val P)
theorem F1_c (L : Fin n → ℤ) (v : Fin n → ℂ) (j : ℤ) (P : MatrixEntryPolynomial n) : Continuous (F1 L v j P) :=
  (continuous_det_zpow j).mul (continuous_Lf_sb L v P continuous_const Units.continuous_val)
theorem chs_eq_zpow_of_norm_eq_one (l : ℕ → ℤ) (μ : ℕ → ℂ) (a : Fin n) {z : ℂ} (h : ‖z‖ = 1) : chs l μ n a z = z ^ l a := complexCharacter_of_norm_eq_one _ _ h
theorem F1_eqv (l : ℕ → ℤ) (μ : ℕ → ℂ) (j : ℤ) (v : Fin n → ℂ) (P : MatrixEntryPolynomial n) {t k : G ℂ n} (ht : t ∈ MaximalCompactGL ℂ n) (hd : t.val.IsDiag) :
    F1 (ShiftedWeight l j) v j P (t * k) = (∏ a, chs (-l) (-μ) n a (t.val a a)) * F1 (ShiftedWeight l j) v j P k := by
  have e : sb 1 (t * k).val P = sb 1 t.val (sb 1 k.val P) := by
    rw [twoSidedSubst_twoSidedSubst, Matrix.mul_one]; rfl
  have n1 := diag_n1 ht hd
  have key : (∏ a, t.val a a ^ j) * ∏ a, t.val a a ^ (-ShiftedWeight l j a) = ∏ a, chs (-l) (-μ) n a (t.val a a) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have z0 : t.val a a ≠ 0 := fun e => by have := n1 a; simp [e] at this
    rw [chs_eq_zpow_of_norm_eq_one _ _ _ (n1 a), ← zpow_add₀ z0]
    congr 1
    simp only [ShiftedWeight, Pi.neg_apply]; ring
  simp only [F1]
  rw [e, Lf_sb_one_of_isDiag ht hd, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.determinant_mul_eq_mul, mul_zpow, dt_eq_prod_of_isDiag hd, ← Finset.prod_zpow, ← key]
  ring
theorem Yf_mul_left_of_isDiag (l : ℕ → ℤ) (μ : ℕ → ℂ) (j : ℤ) (f : Fn n) (s : ℂ) (P : MatrixEntryPolynomial n) {t k : G ℂ n} (ht : t ∈ MaximalCompactGL ℂ n) (hd : t.val.IsDiag) :
    ContinuedSection l μ j f P s (t * k) = (∏ a, chs l μ n a (t.val a a)) * ContinuedSection l μ j f P s k := by
  have n1 := diag_n1 ht hd
  have e (κ : Mx n) : ContinuedFunctional (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (sb 1 κ (sb ((t * k)⁻¹).val 1 P)) =
      (∏ a, t.val a a ^ ShiftedWeight l j a) * ContinuedFunctional (ShiftedWeight l j) (ShiftedSpectralParameter μ s) (sb 1 κ (sb (k⁻¹).val 1 P)) := by
    rw [← Lf_sb_inv_one_of_isDiag ht hd, twoSidedSubst_twoSidedSubst, twoSidedSubst_twoSidedSubst, twoSidedSubst_twoSidedSubst]
    simp only [Matrix.one_mul, Matrix.mul_one, _root_.mul_inv_rev, Units.val_mul]
  have y : ContinuedIntegralValue l μ j f s (sb ((t * k)⁻¹).val 1 P) = (∏ a, t.val a a ^ ShiftedWeight l j a) * ContinuedIntegralValue l μ j f s (sb (k⁻¹).val 1 P) := by
    simp only [ContinuedIntegralValue, e]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have key : (∏ a, t.val a a ^ (-j)) * ∏ a, t.val a a ^ ShiftedWeight l j a = ∏ a, chs l μ n a (t.val a a) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have z0 : t.val a a ≠ 0 := fun e => by have := n1 a; simp [e] at this
    rw [chs_eq_zpow_of_norm_eq_one _ _ _ (n1 a), ← zpow_add₀ z0]
    congr 1
    simp only [ShiftedWeight]; ring
  simp only [ContinuedSection]
  rw [y, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.determinant_mul_eq_mul, mul_zpow, dt_eq_prod_of_isDiag hd, ← Finset.prod_zpow, ← key]
  ring
theorem integral_comp_tr_hm (u : MaximalCompactGL ℂ n → ℂ) : ∫ k, u ⟨tr k.1, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_K k.2⟩ ∂hm (MaximalCompactGL ℂ n) = ∫ k, u k ∂hm (MaximalCompactGL ℂ n) := by
  obtain ⟨e, he, hek⟩ := exists_measurePreserving_Jn_mul_tr (𝕜 := ℂ) (n := n)
  let J : MaximalCompactGL ℂ n := ⟨_, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.J_K⟩
  have := hm_isHaarMeasure (MaximalCompactGL ℂ n)
  have h1 : ∫ k, u (J * e k) ∂hm (MaximalCompactGL ℂ n) = ∫ k, u (J * k) ∂hm (MaximalCompactGL ℂ n) := he.integral_comp e.measurableEmbedding (fun k => u (J * k))
  have h2 : ∫ k, u (J * k) ∂hm (MaximalCompactGL ℂ n) = ∫ k, u k ∂hm (MaximalCompactGL ℂ n) := integral_mul_left_eq_self u J
  rw [← h2, ← h1]
  refine integral_congr_ae (.of_forall fun k => ?_)
  have : (⟨tr k.1, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_K k.2⟩ : MaximalCompactGL ℂ n) = J * e k := Subtype.ext (by
    show tr k.1 = SymplecticTransfer.Jn n ℂ * (e k).1
    rw [hek, ← mul_assoc, SymplecticTransfer.Jn_mul_self_eq_one, one_mul])
  show u _ = u _
  rw [this]
theorem Yv_eq_pr_F1 (l : ℕ → ℤ) (μ : ℕ → ℂ) (j : ℤ) (f : Fn n) (s : ℂ) (P : MatrixEntryPolynomial n) :
    ContinuedIntegralValue l μ j f s P = pr f (F1 (ShiftedWeight l j) (ShiftedSpectralParameter μ s) j P) := by
  rw [ContinuedIntegralValue, pr, ← integral_comp_tr_hm (fun k => f k.1 * F1 (ShiftedWeight l j) (ShiftedSpectralParameter μ s) j P k.1)]
  refine integral_congr_ae (.of_forall fun k => ?_)
  show B0 j f k * _ = f (tr k.1) * (dt (tr k.1) ^ j * _)
  rw [B0, ArchimedeanLocalAssembly.glDet_invTranspose, _root_.inv_zpow']
  ring
theorem compactPairing_congr {f f' h h' : Fn n} (e : ∀ k ∈ MaximalCompactGL ℂ n, f k = f' k) (e' : ∀ k ∈ MaximalCompactGL ℂ n, h k = h' k) : pr f h = pr f' h' :=
  integral_congr_ae (.of_forall fun k => by
    show f k.1 * h k.1 = f' k.1 * h' k.1
    rw [e _ k.2, e' _ k.2])
theorem compactPairing_comm (f h : Fn n) : pr f h = pr h f := integral_congr_ae (.of_forall fun k => mul_comm _ _)
theorem cl3 (hK : KP) {Cc : ℂ} (c0 : Cc ≠ 0) (hM : IsIwasawaMeasureConstant (n := n) Cc) {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ} {j : ℤ} (hSm : Sm α μ n) (s₀ : ℂ) :
    ∃ Ψ f h z, PG Ψ ∧ E l μ f ∧ E (-l) (-μ) (h : Fn n) ∧ Ct α (fun s => iZ l μ n j s * pr (TwistedMatrixConvolution Ψ f (lam n j s)) h) z ∧ z s₀ ≠ 0 := by
  obtain ⟨-, -, -, hk⟩ := hK n
  obtain ⟨-, -, nd, ex, -⟩ := hk l μ
  obtain ⟨-, -, nd', ex', -⟩ := hk (-l) (-μ)
  set P : MatrixEntryPolynomial n := monomial (d0 (ShiftedWeight l j)) 1 with hP
  obtain ⟨f₁, h1, h2⟩ := ex' (F1 (ShiftedWeight l j) (ShiftedSpectralParameter μ s₀) j P) (F1_c _ _ _ _) fun t ht hd k hk' => F1_eqv l μ j _ P ht hd
  have hfOneAtOneNe : f₁ 1 ≠ 0 := by
    rw [h2 1 (one_mem _), F1]
    have d1 : dt (1 : G ℂ n) = 1 := by simp [dt]
    rw [d1, _root_.one_zpow, one_mul]
    have : sb 1 (1 : G ℂ n).val P = P := twoSidedSubst_one P
    rw [this, hP, Lf_monomial]
    exact Rr_d0_ne_zero _ _
  have ef : ∃ f, E l μ f ∧ pr f₁ f ≠ 0 := by
    by_contra c
    push Not at c
    have z := nd' f₁ h1 fun h hh => c h (by simpa using hh)
    exact hfOneAtOneNe (by rw [z]; rfl)
  obtain ⟨f, hE, hp⟩ := ef
  have Y1 : ContinuedSection l μ j f P s₀ 1 ≠ 0 := by
    have d1 : dt (1 : G ℂ n) = 1 := by simp [dt]
    have e0 : sb (((1 : G ℂ n)⁻¹).val) 1 P = P := by
      rw [inv_one]; exact twoSidedSubst_one P
    rw [ContinuedSection, d1, _root_.one_zpow, one_mul, e0, Yv_eq_pr_F1, compactPairing_comm, compactPairing_congr (fun k hk => (h2 k hk).symm) (fun _ _ => rfl)]
    exact hp
  obtain ⟨f₂, g1, g2⟩ := ex (ContinuedSection l μ j f P s₀) (continuous_Yf hE.1.1 s₀ P) fun t ht hd k hk' => Yf_mul_left_of_isDiag l μ j f s₀ P ht hd
  have eh : ∃ h, E (-l) (-μ) h ∧ pr f₂ h ≠ 0 := by
    by_contra c
    push Not at c
    have z := nd f₂ g1 c
    refine Y1 ?_
    rw [← g2 1 (one_mem _), z]; rfl
  obtain ⟨h, hh, hq⟩ := eh
  refine ⟨PolynomialTimesGaussian P, f, h, fun s => Cc * pr (ContinuedSection l μ j f P s) h, pg_FQ_polynomial P, hE, hh, cl2 hM hSm P hE.1 hh.1.1, mul_ne_zero c0 ?_⟩
  rw [compactPairing_congr (fun k hk => (g2 k hk).symm) (fun _ _ => rfl)]
  exact hq
end CyclicBaseChange.I.PolynomialSections
end
end
section
noncomputable section
namespace CyclicBaseChange
theorem I.tate (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hG : I.PGF) (hK : I.KP) : I.Tate := by
  intro n l μ α j hSm
  obtain ⟨Cc, c0, hM⟩ := I.PolynomialSections.ms (n := n) hI
  obtain ⟨-, -, -, hk⟩ := hK n
  obtain ⟨-, -, -, ex, -⟩ := hk l μ
  refine ⟨fun Ψ f hΨ hf => I.PolynomialSections.cl1 hM hSm ex Ψ f hΨ hf, fun Ψ f h hΨ hf hh => ?_, I.PolynomialSections.cl3 hK c0 hM hSm⟩
  obtain ⟨P, rfl⟩ := I.PolynomialSections.exists_eq_FQ_of_pg hΨ
  exact ⟨_, I.PolynomialSections.cl2 hM hSm P hf.1 hh.1.1⟩
end CyclicBaseChange
end
end
