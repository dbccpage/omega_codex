import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.GaussSumTwisting
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConductorBound₂
open HE HR LocalFrobenius BrauerInductionTensorProduct TwistingFormula RankOneTwistsPart01 DifferentAndSwanConductor CoverConductors GaussSumTwisting FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {s : ClosureValuationSubring K} {Rr S : ValuationSubringSet K} {m n : ℕ}
theorem ba1 {H : Subgroup (GK K)} {χ : GK K → PadicAlgClosureIntegers₅ l} {d} {M : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} (h : Ba H χ M) : ∀ g ∈ H, M g = 1 := by
  obtain ⟨-, -, a, b, -, -, c, e⟩ := h
  have : b = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun q hq h => c q hq h (IsUnit.mk0 _ (by exact_mod_cast hq.ne_zero))
  exact fun g hg => by simpa [this] using (e g hg).2
theorem cp {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (a : R) : (a • (1 : Matrix ι ι R)).charpolyRev = (1 - C a * X) ^ Fintype.card ι := by
  rw [← mul_one (_ ^ _), ← Matrix.det_one (n := ι), ← Matrix.det_smul, Matrix.charpolyRev]
  congr 1; ext1 i j
  by_cases e : i = j <;> simp [e, Matrix.one_apply, X_mul_C]
theorem pn (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) (d : ℕ) : piE pi (d • E) = piE pi E ^ d := by
  induction d with
  | zero => simp [piE_zero_eq_one]
  | succ d ih => rw [succ_nsmul, piE_add_eq_mul, ih, pow_succ]
theorem pf (pi : B.HPlace ka K → Kˣ) (U : Finset (B.HPlace ka K)) : piE pi (fD U) = ∏ x ∈ U, piE pi (Finsupp.single x 1) := by
  unfold fD
  induction U using Finset.induction_on with
  | empty => simp [piE_zero_eq_one]
  | insert x U h ih => rw [Finset.sum_insert h, Finset.prod_insert h, piE_add_eq_mul, ih]
theorem p0 : PrD (0 : B.HDiv ka K) (1 : Ide ka K →* (PadicAlgClosure₃ l)ˣ) := ⟨⟨le_rfl, ⟨1, one_pos, by simp⟩, by simp, by simp⟩, fun _ h => h.1⟩
def Bd (l p : ℕ) [Fact l.Prime] (S : ValuationSubringSet K) (N : OpenNormalSubgroup (GK K)) (n : ℕ) : Prop := ∀ (H : Subgroup (GK K)) (μ : GK K → PadicAlgClosureIntegers₅ l) (s : ClosureValuationSubring K), IsOpenGaloisSubgroup₂ H → s ≠ ⊤ → below s ∈ S →
  WildInertiaOver p {below s} ∩ N ⊆ H → IsOpenKernelRepresentation H (WildInertiaOver p {below s} ∩ N) (o1 μ) → kk H s ≤ n * ee H s ∧ HasConductorAtMost p H μ s (n * ee H s)
theorem fb (hR : Rec) (hK : HeckeReciprocalRoots) (hE : E1) (hI : FieldOfCoverExists) (hD : DD) (hF : DifferentInCovers) (hA : A0) (hG : G5) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (hs' : below s ∈ S) {φ : K} {D' : ClosureValuationSubring K → ℤ}
    (L : HasLocalShapeWithDifferential S m (algebraMap K _ φ) D') {y : Cl K} {ψ₀ : AddChar (Cl K) (PadicAlgClosure₃ l)} (h1 : ψ₀ 1 ≠ 1) (hy : y ^ p - y = algebraMap K _ φ) {c₀ : GK K → PadicAlgClosureIntegers₅ l} {J} (hc : IsOpenKernelRepresentation ⊤ J (o1 c₀))
    (h2 : ∀ g, up _ c₀ g = ψ₀ (g y - y)) (hn : 2 * n + 1 ≤ m) {N : OpenNormalSubgroup (GK K)} (hb : Bd l p S N n) (fR : Rr.Finite) (fS : S.Finite) (dj : Disjoint Rr S)
    (hD' : ∀ s, D' s ≠ 0 → IsPlaceOff S s) : TwistingFormulaBasicPairs p (PadicAlgClosure₃ l) Rr S (WildInertiaOver p S ∩ N) c₀ D' (aa l p Rr) := by
  intro H χ χ' d d' M W ad r1 _ r3 r4 q1 q2
  obtain ⟨ka', K', _, _, _, j, i, r, b, pi, D⟩ := ex hE hI hB ad.1
  obtain ⟨A, hA'⟩ := fs D fS
  obtain ⟨U, hU⟩ := fs D fR
  have hT : ∀ x, x ∈ U ∪ A ↔ below (b x).1.out ∈ Rr ∪ S := fun x => by simp [hU, hA']
  have dU : ∀ x ∈ U, x ∉ A := fun x h h' => Set.disjoint_left.1 dj ((hU x).1 h) ((hA' x).1 h')
  obtain ⟨f₁, χ₁, a1, a2, a3⟩ := rc D hR r1 hU
  obtain ⟨f₂, μ, b1, b2, b3⟩ := rc D hR (isOpenKernelRepresentation_mono r3 ad.1 le_rfl Set.subset_union_left) hA'
  have bd := fun v (hv : v ∈ A) => have w : WildInertiaOver p {below (b v).1.out} ∩ N ⊆ WildInertiaOver p S ∩ N := Set.inter_subset_inter_left _ (wildInertiaOver_mono (by simpa using (hA' v).1 hv))
    hb H χ' _ ad.1 (b v).2 ((hA' v).1 hv) (w.trans (Set.subset_union_right.trans ad.2)) (isOpenKernelRepresentation_mono r3 ad.1 le_rfl (w.trans Set.subset_union_right))
  obtain ⟨g, K0, om, ψ, c, c1, c2, c3, c4, c5⟩ := st D hD hF hA hG hB hs L h1 hy hc h2 hA' hn fun v hv => (bd v hv).1
  have z1 : ∀ x ∉ U, f₁ x = 0 := fun x hx => Finsupp.notMem_support_iff.1 fun e => hx (a2 e)
  have dj' : Disjoint f₁.support A := Finset.disjoint_left.2 fun x h => dU x (a2 h)
  have d1 := (c5 f₁ 0 χ₁ 1 a1 dj' p0.1 (by simp) fun v _ => by simpa using by positivity).1
  obtain ⟨d2, d3⟩ := c5 f₁ f₂ χ₁ μ a1 dj' b1.1 b2 fun v hv => by exact_mod_cast conductor_le_of_conductorBound D b1 b3 (bd v hv).2
  rw [mul_one] at d1
  have fv : ∀ x, (f₁ - K0.filter (· ∈ A)) x = f₁ x - if x ∈ A then K0 x else 0 := fun x => by rw [Finsupp.sub_apply, Finsupp.filter_apply]
  generalize f₁ - K0.filter (· ∈ A) = f at d1 d2 d3 fv
  have fA : ∀ x ∈ A, f x ≠ 0 := fun x hx => by
    have := c4 x hx
    have : (0 : ℤ) ≤ n * ee H (b x).1.out := by positivity
    rw [fv, if_pos hx, z1 x fun e => dU x e hx]; omega
  have f0 : f ≠ 0 := fun e => fA _ ((hA' _).2 (bel D hs (pl D hs) ▸ hs')) (by simp [e])
  have fT : f.support ⊆ U ∪ A := fun x hx => by_contra fun e => by
    rw [Finset.mem_union, not_or] at e
    exact Finsupp.mem_support_iff.1 hx (by rw [fv, if_neg e.2, z1 x e.1, sub_zero])
  have b4 : MatchesFrobeniusOffPlaces p b pi A μ (up _ χ') := fun x hx => b3 x fun e => hx (b2 e)
  have e1 : MatchesFrobeniusOffPlaces p b pi (U ∪ A) (c * χ₁) (up _ (c₀ * χ)) := fun x hx => by
    rw [Finset.mem_union, not_or] at hx
    rw [MonoidHom.mul_apply, Units.val_mul, c2 x hx.2, a3 x fun e => hx.1 (a2 e)]; simp [up]
  have e2 : MatchesFrobeniusOffPlaces p b pi (U ∪ A) (c * χ₁ * μ) (up _ (c₀ * χ) * up _ χ') := fun x hx => by
    rw [MonoidHom.mul_apply, Units.val_mul, e1 x hx, b4 x fun e => hx (by simp [e])]; rfl
  have hW := (rf_sc_up_of_rf (R := PadicAlgClosure₃ l) r3 r4).1
  have e3 := finprod_frobenius_zpow_eq_character_divisor D (F := fun g => (sc (up _ χ') W g).det) (ch := μ ^ d') (M := A) (isMultiplicativeOn_rankOne_iff.2 ⟨by simp [hW.1], fun x a y b => by simp [hW.2 x a y b]⟩)
    (fun x hx => by simp [sc, ba1 q2 _ (H.inv_mem (fm D x)), b4 x hx]) (E := d • (f₁ + K0.filter (· ∉ A) + fD ((U ∪ A) \ f.support)))
    (c := fun s => d * (ee H s * D' s + aa l p Rr H χ s)) (fun x hx => ?_) (by simp [aa, show D' ⊤ = 0 from by_contra fun e => (hD' _ e).1 rfl]) fun x => ?_
  · refine ⟨_, _, tp D hK c1 d1 f0 fT hT e1 d fun g hg => by simp [k1, sc, ba1 q1 g hg, cp], ?_⟩
    convert tp D hK c1 d2 f0 fT hT e2 (d * d') (κ := k2 (sc (up _ (c₀ * χ)) M) (sc (up _ χ') W)) fun g hg => ?_ using 1
    · push_cast; ring
    · rw [dv, e3, d3, pn, piE_add_eq_mul _ _ (fD _), pf]
      simp only [MonoidHom.mul_apply _ μ, Units.val_mul, ← neg_mul, Finset.prod_mul_distrib, MonoidHom.pow_apply, map_pow, map_mul, map_prod,
        Units.val_pow_eq_pow_val, Units.coe_prod, Finset.prod_pow]
      ring
    · simp only [k2, sc, ba1 q1 g hg, ba1 q2 g hg, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, cp]
      simp [mul_comm]
  · simp [fD, Finsupp.finset_sum_apply, Finsupp.single_apply, hx, fA x hx, z1 x fun e => dU x e hx]
  have fd : fD ((U ∪ A) \ f.support) x = if x ∈ U ∪ A ∧ f x = 0 then 1 else 0 := by simp [fD, Finsupp.finset_sum_apply, Finsupp.single_apply]
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.filter_apply, fd, nsmul_eq_mul, aa, ← hU, eq_true (b x).2, true_and]
  congr 1
  by_cases xA : x ∈ A
  · have : x ∉ U := fun e => dU x e xA
    simp [xA, this, z1 x this, fA x xA, show D' (b x).1.out = 0 from by_contra fun e => (hD' _ e).2 ((hA' x).1 xA)]
  by_cases xU : x ∈ U
  · have u0 : 0 ≤ f₁ x := a1.1.1 x
    have u1 : HasConductorAtMost p H χ (b x).1.out ((f₁ x).toNat - 1 + 1) := cd_of_le D a1.1 a3 fR r1 (fun x hx => (hU x).1 (a2 hx)) ((hU x).1 xU) (by omega) (by omega)
    have u2 : swanConductorAt p H χ (b x).1.out ≤ _ := Nat.sInf_le u1
    have u3 := conductor_le_of_conductorBound D a1 a3 (show HasConductorAtMost p H χ _ (swanConductorAt p H χ (b x).1.out + 1) from Nat.sInf_mem (s := {n | HasConductorAtMost p H χ (b x).1.out (n + 1)}) ⟨_, u1⟩)
    simp only [xA, xU, fv, c3 x xA, Finset.mem_union, true_or, true_and, if_true, if_false, not_false_iff, sub_zero]
    split_ifs <;> omega
  · have o : IsPlaceOff (Rr ∪ S) (b x).1.out := ⟨(b x).2, mt (hT x).2 (by simp [xA, xU])⟩
    have iz : InertiaOff₂ (Rr ∪ S) ⊆ H := Set.subset_union_left.trans ad.2
    have u1 := (kk_spec₂ hD hF hB ad.1 o.1).2.2.1 ((wildInertiaOver_subset_inertiaOff (by simpa using o.2)).trans iz)
    have u2 : ee H (b x).1.out = 1 := (ramificationIdx_eq_of_isPlaceOff D.ek (H := ⊤) isOpen_univ le_top (Set.inter_subset_right.trans iz) o).trans (by simp [ee])
    simp only [xA, xU, c3 x xA, z1 x xU, Finset.mem_union, or_self, false_and, if_true, if_false, not_false_iff]
    omega
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConductorBound₂
