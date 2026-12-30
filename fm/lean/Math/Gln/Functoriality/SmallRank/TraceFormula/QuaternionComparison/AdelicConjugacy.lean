import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.DefiniteGroupStatements
section
open scoped NumberField Matrix Classical
open NumberField IsDedekindDomain Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PairConjugacyRelation
section
variable {L : Type} [Field L]
def CyclicVectorMatrix (X : Matrix (Fin 2) (Fin 2) L) (x y : L) : Matrix (Fin 2) (Fin 2) L :=
  !![x, X 0 0 * x + X 0 1 * y; y, X 1 0 * x + X 1 1 * y]
theorem mul_Pm_eq_Pm_mul_companion (X : Matrix (Fin 2) (Fin 2) L) (x y t n : L) (ht : X.trace = t) (hn : X.det = n) :
    X * CyclicVectorMatrix X x y = CyclicVectorMatrix X x y * !![0, -n; 1, t] := by
  subst ht hn
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CyclicVectorMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem det_Pm (X : Matrix (Fin 2) (Fin 2) L) (x y : L) :
    (CyclicVectorMatrix X x y).det = x * (X 1 0 * x + X 1 1 * y) - y * (X 0 0 * x + X 0 1 * y) := by
  simp [CyclicVectorMatrix, Matrix.det_fin_two]; ring
def ex (i : Fin 3) : L × L := ![(1, 0), (0, 1), (1, 1)] i
theorem disc_eq (X : Matrix (Fin 2) (Fin 2) L) : X.trace ^ 2 - 4 * X.det =
    (X 0 0 - X 1 1) ^ 2 + (X 0 1 * X 1 0 + X 0 1 * X 1 0 + X 0 1 * X 1 0 + X 0 1 * X 1 0) := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
theorem pick_ne (X : Matrix (Fin 2) (Fin 2) L) (h : X.trace ^ 2 - 4 * X.det ≠ 0) :
    ∃ i, (CyclicVectorMatrix X (ex i).1 (ex i).2).det ≠ 0 := by
  by_contra! hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [det_Pm, ex] at h0 h1 h2
  apply h
  rw [disc_eq, h0, h1]
  have : X 0 0 = X 1 1 := by rw [h0, h1] at h2; linear_combination -h2
  rw [this]; simp
theorem pick_one {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)
    (X : Matrix (Fin 2) (Fin 2) L) (hX : ∀ i j, w (X i j) ≤ 1) (h : w (X.trace ^ 2 - 4 * X.det) = 1) :
    ∃ i, w (CyclicVectorMatrix X (ex i).1 (ex i).2).det = 1 := by
  have hle : ∀ i, w (CyclicVectorMatrix X (ex i).1 (ex i).2).det ≤ 1 := fun i => by
    fin_cases i <;> simp [det_Pm, ex]
    · exact hX _ _
    · exact hX _ _
    · exact w.map_sub_le (w.map_add_le (hX _ _) (hX _ _)) (w.map_add_le (hX _ _) (hX _ _))
  by_contra! hc
  have hlt : ∀ i, w (CyclicVectorMatrix X (ex i).1 (ex i).2).det < 1 := fun i => lt_of_le_of_ne (hle i) (hc i)
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  simp [det_Pm, ex] at h0 h1 h2
  have h3 : w (X 0 0 - X 1 1) < 1 := by
    have e : X 0 0 - X 1 1 = (X 1 0 - X 0 1) - (X 1 0 + X 1 1 - (X 0 0 + X 0 1)) := by ring
    rw [e]
    exact w.map_sub_lt (w.map_sub_lt h0 h1) h2
  have h4 : w (X 0 1 * X 1 0) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h0.le) h1
  rw [disc_eq] at h
  refine absurd h (ne_of_lt (w.map_add_lt ?_ (w.map_add_lt (w.map_add_lt (w.map_add_lt h4 h4) h4) h4)))
  rw [map_pow]
  exact pow_lt_one₀ zero_le h3 two_ne_zero
end
section
variable {E : Type} [Field E] [NumberField E]
theorem v_cof {a : E} (ha : a ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
    Valued.v (algebraMap E (v.adicCompletion E) a) = 1 := by
  have : IsUnit (algebraMap E (FiniteAdeles₄ E) a) := (IsUnit.mk0 a ha).map _
  exact (FiniteAdeleRing.isUnit_iff.1 this).2
theorem asm (p : ∀ v : HeightOneSpectrum (𝓞 E), Matrix (Fin 2) (Fin 2) (v.adicCompletion E))
    (h1 : ∀ᶠ v in Filter.cofinite, ∀ i j, Valued.v (p v i j) ≤ 1) (h2 : ∀ v, (p v).det ≠ 0)
    (h3 : ∀ᶠ v in Filter.cofinite, Valued.v (p v).det = 1) :
    ∃ P : GL (Fin 2) (FiniteAdeles₄ E), ∀ v, P.val.map (AutomorphicRepresentationsGL.ev v) = p v := by
  let M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ E) := Matrix.of fun i j =>
    ⟨fun v => p v i j, h1.mono fun v hv => hv i j⟩
  have hM : ∀ v, M.map (AutomorphicRepresentationsGL.ev v) = p v := fun v => by ext i j; rfl
  have hd : IsUnit M.det := by
    refine FiniteAdeleRing.isUnit_iff.2 ⟨fun v => ?_, ?_⟩
    · have : (AutomorphicRepresentationsGL.ev v) M.det = (p v).det := by rw [RingHom.map_det]; exact congrArg _ (hM v)
      exact this ▸ h2 v
    · refine h3.mono fun v hv => ?_
      have : (AutomorphicRepresentationsGL.ev v) M.det = (p v).det := by rw [RingHom.map_det]; exact congrArg _ (hM v)
      exact this ▸ hv
  exact ⟨Matrix.nonsingInvUnit M hd, hM⟩
theorem Pex (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ E)) (G : Set (HeightOneSpectrum (𝓞 E))) (t n : E)
    (hd : t ^ 2 - 4 * n ≠ 0) (h : ∀ v ∈ G, (X.map (AutomorphicRepresentationsGL.ev v)).trace = algebraMap E (v.adicCompletion E) t ∧
      (X.map (AutomorphicRepresentationsGL.ev v)).det = algebraMap E (v.adicCompletion E) n) :
    ∃ P : GL (Fin 2) (FiniteAdeles₄ E), ∀ v ∈ G, X.map (AutomorphicRepresentationsGL.ev v) * P.val.map (AutomorphicRepresentationsGL.ev v) = P.val.map (AutomorphicRepresentationsGL.ev v) *
      !![0, -algebraMap E (v.adicCompletion E) n; 1, algebraMap E (v.adicCompletion E) t] := by
  have hdv : ∀ v ∈ G, (X.map (AutomorphicRepresentationsGL.ev v)).trace ^ 2 - 4 * (X.map (AutomorphicRepresentationsGL.ev v)).det =
      algebraMap E (v.adicCompletion E) (t ^ 2 - 4 * n) := fun v hv => by
    rw [(h v hv).1, (h v hv).2]; simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hch : ∀ v ∈ G, ∃ i, (CyclicVectorMatrix (X.map (AutomorphicRepresentationsGL.ev v)) (ex i).1 (ex i).2).det ≠ 0 ∧
      ((∀ a b, Valued.v (X a b v) ≤ 1) → Valued.v (algebraMap E (v.adicCompletion E) (t ^ 2 - 4 * n)) = 1 →
        Valued.v (CyclicVectorMatrix (X.map (AutomorphicRepresentationsGL.ev v)) (ex i).1 (ex i).2).det = 1) := fun v hv => by
    by_cases hc : (∀ a b, Valued.v (X a b v) ≤ 1) ∧
        Valued.v (algebraMap E (v.adicCompletion E) (t ^ 2 - 4 * n)) = 1
    · obtain ⟨i, hi⟩ := pick_one Valued.v (X.map (AutomorphicRepresentationsGL.ev v)) hc.1 (by rw [hdv v hv]; exact hc.2)
      exact ⟨i, (Valuation.ne_zero_iff _).1 (by rw [hi]; exact one_ne_zero), fun _ _ => hi⟩
    · obtain ⟨i, hi⟩ := pick_ne (X.map (AutomorphicRepresentationsGL.ev v)) (by
        rw [hdv v hv]; exact (map_ne_zero _).2 hd)
      exact ⟨i, hi, fun a b => absurd ⟨a, b⟩ hc⟩
  choose! c hc using hch
  have hint : ∀ᶠ v in Filter.cofinite, ∀ a b, Valued.v (X a b v) ≤ 1 := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (X a b).2
  obtain ⟨P, hP⟩ := asm (fun v => if v ∈ G then CyclicVectorMatrix (X.map (AutomorphicRepresentationsGL.ev v)) (ex (c v)).1 (ex (c v)).2 else 1)
    ((hint).mono fun v hv a b => by
      by_cases hG : v ∈ G
      · have e : ∀ i, Valued.v ((ex i : v.adicCompletion E × v.adicCompletion E).1) ≤ 1 ∧
            Valued.v ((ex i : v.adicCompletion E × v.adicCompletion E).2) ≤ 1 := fun i => by
          fin_cases i <;> simp [ex]
        obtain ⟨e1, e2⟩ := e (c v)
        have hm : ∀ p q, Valued.v (X p q v * (ex (c v) : v.adicCompletion E × v.adicCompletion E).1) ≤ 1 ∧
            Valued.v (X p q v * (ex (c v) : v.adicCompletion E × v.adicCompletion E).2) ≤ 1 := fun p q => by
          rw [map_mul, map_mul]
          exact ⟨mul_le_one' (hv p q) e1, mul_le_one' (hv p q) e2⟩
        simp only [if_pos hG, CyclicVectorMatrix]
        fin_cases a <;> fin_cases b
        · exact e1
        · exact Valuation.map_add_le _ (hm 0 0).1 (hm 0 1).2
        · exact e2
        · exact Valuation.map_add_le _ (hm 1 0).1 (hm 1 1).2
      · simp only [if_neg hG, Matrix.one_apply]
        split_ifs <;> simp)
    (fun v => by
      by_cases hG : v ∈ G
      · simpa [hG] using (hc v hG).1
      · simp [hG])
    ((hint.and (v_cof hd)).mono fun v hv => by
      by_cases hG : v ∈ G
      · simpa [hG] using (hc v hG).2 hv.1 hv.2
      · simp [hG])
  refine ⟨P, fun v hv => ?_⟩
  rw [hP v, if_pos hv]
  exact mul_Pm_eq_Pm_mul_companion _ _ _ _ _ (h v hv).1 (h v hv).2
end
theorem mul_comm_intertwine_of_common_form {R : Type} [Ring R] {a b c x y e : R} (h1 : b * c = 1) (h2 : c * b = 1) (hx : x * b = b * e)
    (hy : y * a = a * e) : a * c * x = y * (a * c) := by
  calc a * c * x = a * c * (x * b) * c := by simp only [mul_assoc, h1, mul_one]
    _ = a * (c * b) * e * c := by rw [hx]; simp only [mul_assoc]
    _ = y * a * c := by rw [h2, mul_one, hy]
    _ = _ := mul_assoc _ _ _
variable (d : A.CMQuaternionData)
theorem cF_eq_map_ev_under (u : Pl d.K) (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) :
    cF d u X = (X.map (AutomorphicRepresentationsGL.ev (WeilDeligneTheory.A.und (algebraMap d.F d.K) u))).map (UnitaryTraceComparison.CMClassFieldTheory.fu u) := by
  ext i j; rfl
theorem trace_and_det_map_ev_under {u : Pl d.K} {X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {t n : d.F}
    (h : (cF d u X).trace = fu d u t ∧ (cF d u X).det = fu d u n) :
    (X.map (AutomorphicRepresentationsGL.ev (WeilDeligneTheory.A.und (algebraMap d.F d.K) u))).trace = algebraMap d.F _ t ∧
    (X.map (AutomorphicRepresentationsGL.ev (WeilDeligneTheory.A.und (algebraMap d.F d.K) u))).det = algebraMap d.F _ n := by
  have hf : ∀ a : d.F, UnitaryTraceComparison.CMClassFieldTheory.fu (E := d.F) u (algebraMap d.F _ a) = fu d u a := fun a => (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2 a
  refine ⟨(UnitaryTraceComparison.CMClassFieldTheory.fu (E := d.F) u).injective ?_, (UnitaryTraceComparison.CMClassFieldTheory.fu (E := d.F) u).injective ?_⟩
  · rw [hf, ← h.1, cF_eq_map_ev_under, Matrix.trace, Matrix.trace, map_sum]; rfl
  · rw [hf, ← h.2, cF_eq_map_ev_under, RingHom.map_det]; rfl
theorem _root_.HilbertGaloisRepresentation.adc : AdelicConjugacy := by
  intro d s X Y t n hd hX hY
  let G : Set (Pl d.F) := {v | ∃ u, u ≠ s ∧ u ≠ conjPlace d.K s ∧ WeilDeligneTheory.A.und (algebraMap d.F d.K) u = v}
  have hG : ∀ Z : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F), HasTraceDetAway d s Z t n → ∀ v ∈ G,
      (Z.map (AutomorphicRepresentationsGL.ev v)).trace = algebraMap d.F (v.adicCompletion d.F) t ∧
      (Z.map (AutomorphicRepresentationsGL.ev v)).det = algebraMap d.F (v.adicCompletion d.F) n := by
    rintro Z hZ v ⟨u, h1, h2, rfl⟩
    exact trace_and_det_map_ev_under d (hZ u h1 h2)
  obtain ⟨P, hP⟩ := Pex X G t n hd (hG X hX)
  obtain ⟨Q, hQ⟩ := Pex Y G t n hd (hG Y hY)
  refine ⟨Q * P⁻¹, fun u h1 h2 => ?_⟩
  have hv : WeilDeligneTheory.A.und (algebraMap d.F d.K) u ∈ G := ⟨u, h1, h2, rfl⟩
  set v := WeilDeligneTheory.A.und (algebraMap d.F d.K) u
  let R := (AutomorphicRepresentationsGL.ev v).mapMatrix (m := Fin 2)
  have e1 := hP v hv
  have e2 := hQ v hv
  have key : R (Q * P⁻¹).val * R X = R Y * R (Q * P⁻¹).val := by
    have b1 : R P.val * R (P⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul]; simp
    have b2 : R (P⁻¹).val * R P.val = 1 := by rw [← map_mul, ← Units.val_mul]; simp
    have e1' : R X * R P.val = R P.val * _ := e1
    have e2' : R Y * R Q.val = R Q.val * _ := e2
    rw [Units.val_mul, map_mul]
    exact mul_comm_intertwine_of_common_form b1 b2 e1' e2'
  have := congrArg (UnitaryTraceComparison.CMClassFieldTheory.fu (E := d.F) u).mapMatrix key
  rw [map_mul, map_mul] at this
  exact this
end HilbertGaloisRepresentation.PairConjugacyRelation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace HermitianFormLemmas
section
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} {T : TwistedShimuraCohomology.Tower A.C A.I} {K : Subgroup A.G} {w : Pl d.K}
  {ψ : Spl A.B 2 w} (M : TwistedShimuraCohomology.Model T d.E₀ K ψ) (v : Over d.K w)

theorem lam_eq (hEig : TwistedShimuraCohomology.LocalRootEigenvalues.Eig) (hRt : TwistedShimuraCohomology.LocalRootEigenvalues.Root) {δ : A.G} (hsl : TwistedShimuraCohomology.Slope ψ δ)
    {p p' : T.Pt} {τ τ' : TwistedShimuraCohomology.Tri A.C A.I} {γ γ' : A.Bˣ} {lam lam' : Qb} (hp : M.Ig v p p) (hp' : M.Ig v p' p')
    (hU : T.Un p τ) (hU' : T.Un p' τ') (hh : τ.Hom τ γ (A.I.φ lam) δ.1) (hh' : τ'.Hom τ' γ' (A.I.φ lam') δ.1)
    {g : A.Bˣ} (hg : γ' = g * γ * g⁻¹) : lam' = lam := by
  obtain ⟨hdeg', hex⟩ := root_of v hRt hh'.2.2 hsl
  have ok := (M.lie v p τ γ lam δ hU hh hsl).1 (M.igusa_standard_line v p p hp).1
  have ok' := (M.lie v p' τ' γ' lam' δ hU' hh' hsl).1 (M.igusa_standard_line v p' p' hp').1
  have hm : minpoly d.K (γ' : A.B) = minpoly d.K (γ : A.B) := by
    rw [hg]; simpa using _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.minpoly_conj (k := d.K) g (γ : A.B)
  have hv0 : τ'.v ≠ 0 := fun e => by have := τ'.line; rw [e] at this; simp at this
  have hv1 : τ.v ≠ 0 := fun e => by have := τ.line; rw [e] at this; simp at this
  obtain ⟨l1, r1, e1⟩ := (hEig d.K d.E₀ A.B 2 A.C _ (hyp A) A.I γ' hdeg').1 _ τ'.v hv0 hh'.2.1
  obtain ⟨l2, r2, e2⟩ := (hEig d.K d.E₀ A.B 2 A.C _ (hyp A) A.I γ (hm ▸ hdeg')).1 _ τ.v hv1 hh.2.1
  obtain rfl := A.I.φ.injective e1
  obtain rfl := A.I.φ.injective e2
  exact hex.unique ⟨r1, ok'⟩ ⟨hm ▸ r2, ok⟩

variable {M v}
theorem rel_same {δ δ' : A.G} {p : T.Pt} {x y : A.G} (h : Rel M v δ p x) (h' : Rel M v δ' p y) :
    ∃ t ∈ TwistedShimuraCohomology.Del A.B A.C, t * x = y := by
  obtain ⟨-, τ, -, -, hU, -, hx, -⟩ := h
  obtain ⟨-, τ', -, -, hU', -, hx', -⟩ := h'
  obtain ⟨γ, μ, hh⟩ := (T.un_iff p τ p τ' 1 hU hU').1 (T.act_one p).symm
  have e : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x.1 = y.1 := by
    have := hh.2.2; rw [hx, hx'] at this; simpa using this
  refine ⟨y * x⁻¹, del_of A (γ := γ) ?_, by group⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [← e]; group

theorem rel_pt (hU : A.Uni) (hEig : TwistedShimuraCohomology.LocalRootEigenvalues.Eig) (hRt : TwistedShimuraCohomology.LocalRootEigenvalues.Root) {δ : A.G} (hsl : TwistedShimuraCohomology.Slope ψ δ)
    {p q : T.Pt} {x y t : A.G} (h : Rel M v δ p x) (h' : Rel M v δ q y) (ht : t ∈ TwistedShimuraCohomology.Del A.B A.C)
    (e : y = t * x) : p = q := by
  obtain ⟨hp, τ, γ, lam, hUp, hβ, hx, hh⟩ := h
  obtain ⟨hq, τ', γ', lam', hUq, hβ', hx', hh'⟩ := h'
  obtain ⟨g, hg, c, hc, hb⟩ := del_form hU ht
  have e1 : UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x = τ'.x := by rw [hg, hx, hx', e]; rfl
  have hconj : γ' * g = g * γ := by
    apply ratF_injective₂
    have : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ' * UnitaryTraceComparison.rationalToFiniteAdelicUnits g * τ.x = UnitaryTraceComparison.rationalToFiniteAdelicUnits g * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x := by
      rw [mul_assoc, e1, hh'.2.2, ← e1, mul_assoc, mul_assoc, hh.2.2]
    rw [map_mul, map_mul]; exact mul_right_cancel this
  have hl : lam' = lam := lam_eq M v hEig hRt hsl hp hq hUp hUq hh hh' (g := g) (by
    rw [← hconj]; group)
  subst hl
  have hv0 : τ'.v ≠ 0 := fun e => by have := τ'.line; rw [e] at this; simp at this
  have hdeg := (root_of v hRt hh'.2.2 hsl).1
  have hψ : A.I.ψ γ' *ᵥ (A.I.ψ g *ᵥ τ.v) = A.I.φ lam' • (A.I.ψ g *ᵥ τ.v) := by
    have h2 : (γ' : A.B) * g = g * γ := congrArg Units.val hconj
    rw [mulVec_mulVec, ← map_mul, h2, map_mul, ← mulVec_mulVec, hh.2.1, mulVec_smul]
  obtain ⟨a, ha⟩ := (hEig d.K d.E₀ A.B 2 A.C _ (hyp A) A.I γ' hdeg).2.2 _ τ'.v _ hv0 hh'.2.1 hψ
  have hom : τ.Hom τ' g a (1 : A.G).1 := ⟨⟨c, hc, by rw [hβ, hβ']; exact hb⟩, ha, by rw [e1]; simp⟩
  have := (T.un_iff p τ q τ' 1 hUp hUq).2 ⟨g, a, hom⟩
  rwa [T.act_one] at this

theorem free (hU : A.Uni) (hEig : TwistedShimuraCohomology.LocalRootEigenvalues.Eig) (hs : T.sm K) {γ : A.G} (hγ : γ ∈ DominantEigenlineElements A.C A.I v) (x : A.G)
    {t : A.G} (ht : t ∈ TwistedShimuraCohomology.Del A.B A.C) (hc : t * γ = γ * t) (hk : x⁻¹ * t * x ∈ K) : t = 1 := by
  obtain ⟨g, t0, n, lam, u, y, hg, hq, -, -, -, hey, hpos⟩ := hγ
  obtain ⟨h, hh, c, hc0, hb⟩ := del_form hU (del_of A hg)
  obtain rfl := ratF_injective₂ (hh.trans hg.symm)
  obtain ⟨h', hh', c', hc', hb'⟩ := del_form hU ht
  have hdeg : (minpoly d.K (h : A.B)).natDegree = 2 := by rw [hq]; compute_degree!
  let τ := tri0 A y hpos x
  have hom : τ.Hom τ h (A.I.φ lam) (x⁻¹ * γ * x).1 := ⟨⟨c, hc0, hb⟩, hey, by
    show UnitaryTraceComparison.rationalToFiniteAdelicUnits h * x.1 = x.1 * (x⁻¹ * γ * x).1
    rw [hg]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group⟩
  obtain ⟨p, hUp⟩ := T.cmPoint_algebraic τ h _ _ hom hdeg
  have hcomm : h' * h = h * h' := ratF_injective₂ (by
    rw [map_mul, map_mul, hh', hg]; exact congrArg Subtype.val hc)
  have hy0 : y ≠ 0 := fun e => by rw [e] at hpos; simp at hpos
  have hψ : A.I.ψ h *ᵥ (A.I.ψ h' *ᵥ y) = A.I.φ lam • (A.I.ψ h' *ᵥ y) := by
    have h2 : (h : A.B) * h' = h' * h := (congrArg Units.val hcomm).symm
    rw [mulVec_mulVec, ← map_mul, h2, map_mul, ← mulVec_mulVec, hey, mulVec_smul]
  obtain ⟨a, ha⟩ := (hEig d.K d.E₀ A.B 2 A.C _ (hyp A) A.I h hdeg).2.2 _ y _ hy0 hey hψ
  have hom2 : τ.Hom τ h' a (x⁻¹ * t * x).1 := ⟨⟨c', hc', hb'⟩, ha, by
    show UnitaryTraceComparison.rationalToFiniteAdelicUnits h' * x.1 = x.1 * (x⁻¹ * t * x).1
    rw [hh']; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group⟩
  have hfix := (T.un_iff p τ p τ (x⁻¹ * t * x) hUp hUp).2 ⟨h', a, hom2⟩
  have h1 := T.pt_free K p _ hs hk hfix.symm
  calc t = x * (x⁻¹ * t * x) * x⁻¹ := by group
    _ = 1 := by rw [h1]; group

theorem dom_conj {c m : A.G} (h : Dom (TwistedShimuraCohomology.cw ψ m)) : Dom (TwistedShimuraCohomology.cw ψ (c * m * c⁻¹)) := by
  have e : TwistedShimuraCohomology.cw ψ (c * m * c⁻¹) = (TwistedShimuraCohomology.cwG ψ c).val * TwistedShimuraCohomology.cw ψ m * ((TwistedShimuraCohomology.cwG ψ c)⁻¹).val := by
    show (TwistedShimuraCohomology.cwG ψ (c * m * c⁻¹)).val = _
    rw [map_mul, map_mul, map_inv]; rfl
  unfold Dom
  rw [e, Matrix.det_units_conj, Matrix.trace_units_conj]
  exact h

theorem levelSubgroup_le₃ : TwistedShimuraCohomology.TwistedLineStabiliser K ψ ≤ K := (Subgroup.closure_le _).2 fun _ h => h.1
theorem mem_levelSubgroup_of_mem (L : TwistedShimuraCohomology.LocalRootEigenvalues.LL A.C d.E₀ K ψ) {a : A.G} (ha : a ∈ K) (hm : a ∈ TwistedShimuraCohomology.MM (C := A.C) ψ) :
    a ∈ TwistedShimuraCohomology.TwistedLineStabiliser K ψ :=
  Subgroup.subset_closure ⟨ha, fun i hi => by rw [L.inP a hm i hi, map_zero]; exact zero_lt_one⟩
end
end HermitianFormLemmas

theorem b2r (hEig : TwistedShimuraCohomology.LocalRootEigenvalues.Eig) (hRt : TwistedShimuraCohomology.LocalRootEigenvalues.Root) (hLoc : TwistedShimuraCohomology.LocalRootEigenvalues.Loc) : B2R := by
  intro d s A T K w ψ M v hU hsm hsplit hgood
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ :=
    hLoc d.K d.E₀ A.B 2 A.C _ K w ψ (HermitianFormLemmas.hyp A) (T.small_isOpen_isCompact K hsm).1 (T.small_isOpen_isCompact K hsm).2 hsplit hgood
  have L : TwistedShimuraCohomology.LocalRootEigenvalues.LL A.C d.E₀ K ψ := ⟨fun m hm => ((l1 m).1 hm).1, l4, fun a b ha hb => (l5 a b ha hb).1,
    fun a ha => (l5 a a ha ha).2, l6, l7, l8, l9, l10, l11⟩
  refine ⟨fun γ hγ x t ht hc hk => HermitianFormLemmas.free hU hEig hsm hγ x ht hc hk, fun f F hE => ⟨?_, ?_⟩⟩
  · intro g hg
    obtain ⟨a, ha, b, hb, m, hm, rfl⟩ := hE.supp g hg
    obtain ⟨c, hc, m', hm', hsm', e⟩ := l12 a ha b hb m m.2 hm
    rw [e]; exact HermitianFormLemmas.dom_conj (HermitianFormLemmas.dom_slope hsm')
  have hf : UnitarySimilitudeShimura.HFn (TwistedShimuraCohomology.LocalRootEigenvalues.TwistedLeviLevel K ψ) f := hE.hf
  have hsl : ∀ m, f m ≠ 0 → TwistedShimuraCohomology.Slope ψ m.1 := hE.sl
  choose P D hPD using fun α : ↥(TwistedShimuraCohomology.LocalRootEigenvalues.TwistedIgusaFixedIndexSet M v f) => TwistedShimuraCohomology.LocalRootEigenvalues.ex1 M v L hf hsl α.2
  have hfD : ∀ α, f (D α) = f α.1.2.out := fun α => TwistedShimuraCohomology.LocalRootEigenvalues.rep_f M v L hf hsl (hPD α)
  have hfD0 : ∀ α, f (D α) ≠ 0 := fun α => by rw [hfD]; exact α.2.choose_spec.2
  have hIg : ∀ α, M.Ig v (P α) (P α) := fun α => by
    obtain ⟨hz, h1, -, -⟩ := hPD α; exact TwistedShimuraCohomology.LocalRootEigenvalues.igusa_refl_right M v h1
  have hfix : ∀ α, T.act (P α) (D α) = P α := fun α => (hPD α).choose_spec.2.1
  choose X hX using fun α => HermitianFormLemmas.rel_ex M v hU hEig hRt (hIg α) (hfix α) (hsl _ (hfD0 α))
  have hFD : ∀ α, F (D α) = f (D α) := fun α => hE.res (D α) (hsl _ (hfD0 α))
  refine ⟨↥(TwistedShimuraCohomology.LocalRootEigenvalues.TwistedIgusaFixedIndexSet M v f), fun α => (X α, (D α : A.G)), ⟨fun α => ⟨HermitianFormLemmas.conj_mem_Eset_of_rel M v hEig hRt (hX α)
    (hsl _ (hfD0 α)), by show F _ ≠ 0; rw [hFD]; exact hfD0 α⟩, ?_, ?_⟩, ?_⟩
  · intro x g hx hg
    obtain ⟨a, ha, b, hb, m, hm, rfl⟩ := hE.supp g hg
    obtain ⟨c, hc, m', hm', hsm', e⟩ := l12 a ha b hb m m.2 hm
    have hFm : F m' = f ⟨m', hm'⟩ := hE.res ⟨m', hm'⟩ hsm'
    have hFc : F (c * m' * c⁻¹) = F m' := by
      rw [(hE.hF.1 _ (Subgroup.inv_mem _ hc) _).2, (hE.hF.1 _ hc _).1]
    have hF0 : f ⟨m', hm'⟩ ≠ 0 := by
      rw [← hFm, ← hFc, ← e]; exact hg
    rw [e] at hx ⊢
    have hx' : (x * c) * m' * (x * c)⁻¹ ∈ DominantEigenlineElements A.C A.I v := by
      convert hx using 1; group
    obtain ⟨p, hp, hR⟩ := HermitianFormLemmas.rel_back M v hU hRt L.one hx' hsm'
    obtain ⟨α, hα, hrep⟩ := TwistedShimuraCohomology.LocalRootEigenvalues.surj1 M v L hsm hf hsl hR.1 (d := ⟨m', hm'⟩) hp hF0
    obtain ⟨b', hbK, hbM, e1, e2⟩ := hrep (P ⟨α, hα⟩) (D ⟨α, hα⟩) (hPD ⟨α, hα⟩)
    have hR2 := HermitianFormLemmas.rel_act L.inP (hX ⟨α, hα⟩) hbM
    rw [← e1, show b'⁻¹ * ((D ⟨α, hα⟩ : TwistedShimuraCohomology.MM (C := A.C) ψ) : A.G) * b' = m' from e2.symm] at hR2
    obtain ⟨t, ht, ht'⟩ := HermitianFormLemmas.rel_same hR hR2
    refine ⟨⟨α, hα⟩, t⁻¹, Subgroup.inv_mem _ ht, b' * c⁻¹,
      Subgroup.mul_mem _ (HermitianFormLemmas.mem_levelSubgroup_of_mem L hbK hbM) (Subgroup.inv_mem _ hc), ?_, ?_⟩
    · show x = t⁻¹ * X ⟨α, hα⟩ * (b' * c⁻¹)
      calc x = t⁻¹ * (t * (x * c)) * c⁻¹ := by group
        _ = _ := by rw [ht']; group
    · show c * m' * c⁻¹ = (b' * c⁻¹)⁻¹ * (D ⟨α, hα⟩ : A.G) * (b' * c⁻¹)
      rw [show m' = b'⁻¹ * ((D ⟨α, hα⟩ : TwistedShimuraCohomology.MM (C := A.C) ψ) : A.G) * b' from e2]; group
  · intro α α' γ hγ c hc e1 e2
    simp only at e1 e2
    have e2' : c * (D α' : A.G) = (D α : A.G) * c := by rw [e2]; group
    have hcM := l13 c hc (D α') (D α) (D α').2 (D α).2 (hsl _ (hfD0 α')) (hsl _ (hfD0 α)) e2'
    have hcK := HermitianFormLemmas.levelSubgroup_le₃ hc
    have hR1 := HermitianFormLemmas.rel_act L.inP (hX α) hcM
    rw [← e2] at hR1
    have e3 : T.act (P α) c = P α' :=
      HermitianFormLemmas.rel_pt hU hEig hRt (hsl _ (hfD0 α')) hR1 (hX α') hγ (by rw [e1]; group)
    exact Subtype.ext (TwistedShimuraCohomology.LocalRootEigenvalues.uniq1 M v L (hPD α) (hPD α') hcK hcM e3.symm e2)
  · intro hfin
    rw [TwistedShimuraCohomology.LocalRootEigenvalues.igusaCount_eq_finsum M v (Set.finite_coe_iff.1 hfin), ← finsum_set_coe_eq_finsum_mem]
    congr 1; ext α
    show f α.1.2.out = F (D α)
    rw [hFD, hfD]
end HilbertGaloisRepresentation
end
end
