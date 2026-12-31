import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TwistingFormula
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FirstReduction
open HE HR
open InductionInGroup BrauerInductionTensorProduct InductiveInvariant FiniteQuotientRepresentations LocalFrobenius ProductOverDivisor EulerProducts₂ DivisorPushforward₃ TwistingFormula
theorem link {K R A : Type} [Field K] [CommRing R] [Nontrivial R] [CommGroup A] {p e : ℕ} {H : Subgroup (GK K)} {S : ValuationSubringSet K} {c : ClosureValuationSubring K → ℤ}
    (j : Rˣ →* A) (h : IsOpenGaloisSubgroup₂ H) (hc : IsInvariantDivisorOff H S c) {V : MatrixValuedFunction (GK K) R e} (hV : IsMultiplicativeOn₄ H V) (z : ∀ g ∈ H, g ∈ InertiaOff₂ S → V g = 1) {δ : GK K → Rˣ}
    (hδ : ∀ g ∈ H, (δ g : R) = (V g).det) : TopCoefficientProductOverDivisor p S c j H (k2 V (o1 1)) (j (FrobeniusProductOverDivisor p H c (-1)) ^ e * j (FrobeniusProductOverDivisor p H c δ)) := by
  have pw : ∀ n : ℕ, FrobeniusProductOverDivisor p H c ((-1 : GK K → Rˣ) ^ n) = FrobeniusProductOverDivisor p H c (-1) ^ n := fun n => by
    induction n with
    | zero => simp [FrobeniusProductOverDivisor]
    | succ n ih => rw [pow_succ, pow_succ, prodOverDivisor_mul hc, ih]
  refine ⟨h, cf_k2_of_trivial_on_iz hV (hm_o1_one H) z fun _ _ _ => o1_one.2 rfl, hc, (-1) ^ e * δ, fun g hg => ?_, by rw [prodOverDivisor_mul hc, pw, map_mul, map_pow]⟩
  rw [k2_o1, k1, sc, Pi.one_apply, one_smul, (leadingCoeff_natDegree_charpolyRev _ (hδ g hg ▸ (δ g).isUnit)).1, ← hδ g hg]
  simp
theorem rw (hB : B1) (hM : Monomiality) (h1 : E1) (h2 : E2) : CoefficientRingFirstCondition := by
  intro l p _ ka K _ _ _ hb R _ _ _ hR Rr S J c₀ D a hF hT hFB H χ χ' d d' M W hA rχ rM rχ' rW hBa _
  have E : LocalFrobeniusFacts p K := fun H h => (h1 l p ka K hb H h).2
  have L : EulerProductFacts p K R := h2 l p ka K hb R
  have rW' := rf_sc_up_of_rf rχ' rW
  generalize sc (up R χ') W = W' at rW'
  obtain ⟨N, hN, hl, _, hW, hk⟩ := ker rW'
  have := fi hN
  have h := hA.1
  have zS : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ S := iz_antitone Set.subset_union_right
  have zR : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ Rr := iz_antitone Set.subset_union_left
  have n1 : ∀ g ∈ H, g ∈ InertiaOff₂ S ∪ J → g ∈ N := fun g a b => hk g a (rW'.2.2 g a b)
  have n2 : H.carrier ∩ InertiaOff₂ S ⊆ N := fun g a => n1 g a.1 (Or.inl a.2)
  have rσ := rf_sc_up_of_rf (isOpenKernelRepresentation_mul (isOpenKernelRepresentation_mono hF.wi.2.2.1 h le_top zS) (isOpenKernelRepresentation_mono rχ h le_rfl zR)) (isOpenKernelRepresentation_mono rM h le_rfl zR)
  have r0 := isOpenKernelRepresentation_mono rχ h le_rfl (Set.empty_subset _)
  have hc := divisorCondition E hF hT h r0 d
  have ha := hT H χ h r0
  have fb : ∀ H', N ≤ H' → H' ≤ H → ∀ (μ : GK K → PadicAlgClosureIntegers₅ l) e (V : MatrixValuedFunction (GK K) R e), Ba H' μ V → (∀ g ∈ N, μ g = 1 ∧ V g = 1) →
      TopTermTwistingFormula p H' (Rr ∪ S) (sc (up R (c₀ * χ)) M) (sc (up R μ) V) fun s => d * (ee H s * D s + a H χ s) := by
    intro H' a1 a2 μ e V b1 b2
    have h' := op_le hN a1
    have r1 := isOpenKernelRepresentation_mono r0 h' a2 le_rfl
    obtain ⟨u1, u2, u, v, u3, u4, u5, u6⟩ := hBa
    convert hFB H' χ μ d e M V ⟨h', fun g hg => a1 (n1 g (hA.2 hg) (hg.imp (zS ·) id))⟩ (isOpenKernelRepresentation_mono rχ h' a2 le_rfl) (isOpenKernelRepresentation_mono rM h' a2 le_rfl)
      (isOpenKernelRepresentation_of_trivial_on ⟨b1.1, fun g hg => o1_one.2 (b2 g hg).1⟩ a1 hN fun g x => n1 g (a2 x))
      (isOpenKernelRepresentation_of_trivial_on ⟨b1.2.1, fun g hg => (b2 g hg).2⟩ a1 hN fun g x => n1 g (a2 x))
      ⟨isMultiplicativeOn_of_le u1 a2, isMultiplicativeOn_of_le u2 a2, u, v, u3, u4, u5, fun g hg => u6 g (a2 hg)⟩ b1 using 4 with s s
    · by_cases h0 : D s = 0
      · simp [h0]
      · rw [ramificationIdx_eq_of_isPlaceOff E h a2 (fun g hg => a1 (n2 hg)) (hF.fin.2.2.2.2.2.2.2 s h0)]
    · by_cases h0 : s ≠ ⊤ ∧ below s ∈ Rr
      · have := ha.2.2 H' a2 χ h' r1 (fun g x y => ⟨a1 (n2 ⟨x, wildInertiaOver_subset_inertiaOff hF.fin.2.2.1 y⟩), rfl⟩) s
        rw [ramificationIdx_eq_of_isPlaceOff E h a2 (fun g hg => a1 (n2 hg)) ⟨h0.1, Set.disjoint_left.1 hF.fin.2.2.1 h0.2⟩] at this
        exact (mul_right_cancel₀ (Nat.cast_ne_zero.2 (E H h s h0.1).2.2.1) this).symm
      · rw [by_contra (mt (ha.2.1 s) h0), by_contra (mt ((hT H' χ h' r1).2.1 s) h0)]
  generalize (fun s => d * (ee H s * D s + a H χ s)) = c at hc fb
  generalize sc (up R (c₀ * χ)) M = σ at rσ fb
  have c0 : c ⊤ = 0 := by_contra fun o => (hc.2.2 _ o).1 rfl
  have dc := fun H' (a1 : N ≤ H') (a2 : H' ≤ H) => isInvariantDivisorOff_of_le E h (op_le hN a1) a2 hc
  have fm := fun H' (a1 : N ≤ H') (a2 : H' ≤ H) e (V : MatrixValuedFunction (GK K) R e) (hV : IsRepresentationTrivialOn N H' V) δ hδ =>
    topTermTwistingFormula_iff E L (op_le hN a1) (dc H' a1 a2).2.1 c0 (isMultiplicativeOn_of_le rσ.1 a2) hV.1 (fun g x => rσ.2.2 g (a2 x))
      (fun g x y => hV.2 g (n2 ⟨a2 x, zS y⟩)) (δ := δ) hδ
  let j := MonoidHom.inr (Multiplicative ℤ) Rˣ
  have lk := fun H' (a1 : N ≤ H') (a2 : H' ≤ H) e (V : MatrixValuedFunction (GK K) R e) (hV : IsRepresentationTrivialOn N H' V) δ hδ =>
    link (p := p) j (op_le hN a1) (dc H' a1 a2) hV.1 (fun g x y => hV.2 g (n2 ⟨a2 x, y⟩)) (δ := δ) hδ
  have T := topTerm_inductive E L hN (H₀ := H) fun g hg => n2 ⟨hg.1, zS hg.2⟩
  have T' := ty_cf_lr_of_inter_iz_subset E L hN n2 hc j
  have : ∀ H', ∃ x, N ≤ H' → H' ≤ H → Tr p (Rr ∪ S) H' (k1 σ) x := fun H' => by
    by_cases a1 : N ≤ H' ∧ H' ≤ H
    · have b := ba_pow_o1_one (R := R) (hm_o1_one (R := PadicAlgClosureIntegers₅ l) H') (q := 1) (by simp) (by simp) 0
      have b' : ∀ g ∈ N, ((1 : GK K → PadicAlgClosureIntegers₅ l) ^ 0) g = 1 ∧ o1 (1 : GK K → R) g = 1 := fun g _ => ⟨by simp, o1_one.2 rfl⟩
      have hr := rn_sc b.1 b.2.1 b'
      obtain ⟨δ, hδ⟩ := exists_units_eq_det hr.1
      obtain ⟨x, hx, -⟩ := (fm H' a1.1 a1.2 _ _ hr δ hδ).1 (fb H' a1.1 a1.2 _ _ _ b b')
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨1, fun a b => absurd ⟨a, b⟩ a1⟩
  choose x hx using this
  have al : ∀ (u v w : Multiplicative ℤ × Rˣ) (e : ℕ), (u / v) ^ e * (v ^ e * w) = u ^ e * w := fun u v w e => by
    rw [← mul_assoc, ← mul_pow, div_mul_cancel]
  obtain ⟨y, y1, y2⟩ := rwa (τ := fun H' => x H' / j (FrobeniusProductOverDivisor p H' c (-1))) T T' rσ.1 (fun H' a1 a2 μ e V b b' y hy => by
      have hr := rn_sc b.1 b.2.1 b'
      obtain ⟨δ, hδ⟩ := exists_units_eq_det hr.1
      obtain ⟨z, z1, z2⟩ := (fm H' a1 a2 _ _ hr δ hδ).1 (fb H' a1 a2 _ _ _ b b')
      rw [T'.uniq hy (lk H' a1 a2 _ _ hr δ hδ), al, T.uniq (hx H' a1 a2) z1, k2_comm]
      exact z2)
    (fun H' a1 a2 e V hV => by
      obtain ⟨δ, hδ⟩ := exists_units_eq_det hV.1
      exact ⟨_, lk H' a1 a2 _ _ hV δ hδ⟩) hB hM hR hl
    (fun e V hV => ⟨cf_k2_of_trivial_on_iz hV.1 rσ.1 (fun g a b => hV.2 g (n2 ⟨a, zS b⟩)) rσ.2.2,
      cf_k2_of_trivial_on_iz hV.1 (hm_o1_one H) (fun g a b => hV.2 g (n2 ⟨a, b⟩)) fun _ _ _ => o1_one.2 rfl⟩) hW
  obtain ⟨δ, hδ⟩ := exists_units_eq_det hW.1
  rw [T'.uniq y1 (lk H hl le_rfl _ _ hW δ hδ), al, k2_comm] at y2
  exact (fm H hl le_rfl _ _ hW δ hδ).2 ⟨_, hx H hl le_rfl, y2⟩

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FirstReduction
