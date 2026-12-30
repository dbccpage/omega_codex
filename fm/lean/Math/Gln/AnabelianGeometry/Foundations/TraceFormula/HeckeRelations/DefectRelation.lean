import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClasses
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TraceIdentity
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
variable {X : Ce ka K} {D : WeightData ka K Om k} {Φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}

theorem trivialExtension_ok [Finite ka] (fK : B.IsFunField ka K) : (one ka K).IsValidConstantExtension := ⟨‹_›, fK, fK, by simp, fun _ => rfl, fun c => by
    have := Fintype.ofFinite ka
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]; rfl, Subsingleton.elim _ _⟩

theorem defect_relation_of_hecke_relation [CharZero Om] [IsAlgClosed Om] (h : E0) (hF : SupportedCharpolySet) (kb : BaseChangeAuxiliaryClaim) (ro : LegRotationProperties) (s0 : S0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') {r} (hΦ : IsShiftedBaseKernel X D r Φ)
    {I : Type} [Fintype I] (la : I → Om) (l : I → List (P X.kb X.L × ℤ)) (a : I → P X.kb X.L × ℤ) (a₀ : P X.kb X.L × ℤ) (h0 : a₀.2 ≠ 0 ∧ N' a₀.1 = 0) (ha : ∀ i, N' (a i).1 = 0) (pm : ∀ i, (l i).Perm [a i, a₀])
    (hl : ∀ i, IsLegListOffPlaces X D r (l i)) (el : ∀ i, IsEllipticSupported X (kr (l i) Φ)) (H : ∀ φ : ExtendedMatrixFamily X k → Om, Inv N' φ → IsCuspFormWithoutCentralCharacter N' (∑ i, la i • ConstantExtensionBaseChange.hk (a i).1 (a i).2 φ)) :
    ∑ i, la i * (∑ d ∈ Finset.range D.b, Tr X N' d (kr (l i) Φ) - trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' (kr (l i) Φ))) = 0 := by
  have := hX.1
  obtain ⟨t1, t2⟩ := s0 ka K X Om k hX hk ‹_› D N' hD hP I la r l Φ hl hΦ
  have ro := fun i => ro ka K X Om k hX hk ‹_› D N' hD hP r (l i) Φ (hl i) hΦ
  have s := fun i => kr_biinvariant_and_finite_support kb h hX hk hD hP (hl i) hΦ
  have e : ∀ u, (∑ i, la i • kr (l i) Φ) u = ∑ i, la i * kr (l i) Φ u := fun u => by simp
  generalize ∑ i, la i • kr (l i) Φ = Ψ at *
  have b : IsBiinvariant₂ N' Ψ := fun u c hu hc => by simp only [e, fun i => (s i).1 u c hu hc, and_self]
  have f : HasFiniteSupportInDegree N' 0 Ψ := by
    choose R hR using fun i => (s i).2
    refine ⟨Finset.univ.biUnion R, fun u hu z => ?_⟩
    obtain ⟨i, p, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e u ▸ z)
    obtain ⟨a, t, c, d⟩ := hR i u hu (right_ne_zero_of_mul q)
    exact ⟨a, t, Finset.mem_biUnion.2 ⟨i, p, c⟩, d⟩
  have li : ∀ φ g, Rop X N' Ψ φ g = ∑ i, la i * Rop X N' (kr (l i) Φ) φ g := fun φ g => by
    simp only [convolution_eq_finsum_quotient, mul_finsum]
    rw [← finsum_sum_comm _ _ fun i _ => (finite_levelCoset_support_of_hasFiniteSupportInDegree (s i).2).subset fun c hc => ite_ne_right_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul hc))]
    refine finsum_congr fun c => ?_
    split_ifs <;> simp [e, Finset.sum_mul, mul_assoc]
  have k4 := (kb ka K X Om k hX hk ‹_› D N' hD hP r [a₀] Φ hΦ (by simpa using h0)).2.2.2
  have t3 := (t2 fun φ hφ => affineSimpleCoord_congr (FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1) (H _ (k4 φ a₀.1 0 1 hφ h0.2 (by simp [IsAdelicFamily])).1) fun g hg => by
    rw [li, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Eq.trans ?_ (k4 φ _ _ g hφ (ha i) hg).2)
    exact finsum_congr fun c => finsum_congr fun hc => by rw [(ro i).2.1 _ _ (pm i) hc]).2
  have tl : ∀ d, Tr X N' d Ψ = ∑ i, la i * Tr X N' d (kr (l i) Φ) := fun d => by
    simp only [TwistedKernelTrace, DegreeClassIntegral, finsum_mem_univ]
    simp only [finsum_eq_if]
    rw [Finset.sum_congr rfl fun i _ => mul_finsum _ _, ← finsum_sum_comm _ _ fun i _ => ((ro i).1 (el i) d).subset fun c hc => ?_]
    · refine finsum_congr fun c => ?_
      split_ifs with p
      · simp only [finsum_twisted_conj_eq_card_mul_Rop h hF hX hk hP b f p.1 fun _ _ _ => rfl, fun i => finsum_twisted_conj_eq_card_mul_Rop h hF hX hk hP (s i).1 (s i).2 p.1 fun _ _ _ => rfl, li,
          Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp
    · obtain ⟨p, q⟩ := ite_ne_right_iff.1 (right_ne_zero_of_mul hc)
      refine ⟨p.1, p.2, by_contra fun z => q ?_⟩
      rw [finsum_eq_zero_of_forall_eq_zero (by simpa using z), zero_div]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [← t1, ← t3, Finset.sum_comm]
  simp only [tl, sub_self]

theorem untwistedSideTraceAsSum_of_premises : E0 → CuspFormsFiniteSupport → RelationKillingKernelSpan → SupportedCharpolySet → BaseChangeAuxiliaryClaim → LegRotationProperties → IR → S0 → CuspidalLegRelation → UntwistedSideTraceAsSum := by
  intro h _ spn hF kb ro ir s0 re ka K Om _ _ _ _ gen K0 om ψ k F pi T un hK sq m D Φ hs hD hT ty hΦ
  subst hT
  obtain ⟨i1, fK, i2, i3, -⟩ := id F
  have hX := trivialExtension_ok fK
  have hP := pb_one_self D.N
  have dp : ∀ x : P ka K, 1 ≤ x.deg := fun x => ((FunctionFieldLFunctionRoots.base_holds ka K fK).2.2.2.2.2.2.1 x).1
  obtain ⟨M, A, hA, hR⟩ := re ka K Om gen K0 om ψ (k + 1) F sq D.N hs (pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP).1
  obtain ⟨-, -, C, hC⟩ := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K fK
  have key : ∀ n : ℕ, ∃ c : Fin M → Fin M → Om, ∀ (a : {a : P ka K × ℤ // a.1 ∉ D.T ∧ a.1.deg * a.2 = n ∧ 1 ≤ n}) (y : {y : P ka K // y ∉ D.T ∧ y.deg = n}),
      ∑ d ∈ Finset.range D.b, Tr (one ka K) D.N d (kr [a.1, (y.1, -1)] Φ) - trc (one ka K) (CuspFormSpan (one ka K) D D.N fun _ => True) (Rop (one ka K) D.N (kr [a.1, (y.1, -1)] Φ)) =
      ∑ i, ∑ i', c i i' * ev 1 sq (A i) a.1 * ev 1 sq (A i') (y.1, -1) := fun n => by
    have ps : ∀ a : P ka K × ℤ, a.1.deg * a.2 = n → 1 ≤ n → 0 < a.2 := fun a e hn => by
      have : (1 : ℤ) ≤ a.1.deg := by exact_mod_cast dp a.1
      have : (1 : ℤ) ≤ n := by omega
      nlinarith
    have : Finite {a : P ka K × ℤ // a.1 ∉ D.T ∧ a.1.deg * a.2 = n ∧ 1 ≤ n} :=
      (((Set.finite_Iic n).biUnion fun i _ => (hC i).1).prod (Set.finite_Icc (0 : ℤ) n)).subset fun a ⟨_, e, hn⟩ => by
        have := ps a e hn
        have : (1 : ℤ) ≤ a.1.deg := by exact_mod_cast dp a.1
        exact ⟨Set.mem_biUnion (x := a.1.deg) (show a.1.deg ≤ n by zify; nlinarith) rfl, by omega, by nlinarith⟩
    have : Finite {y : P ka K // y ∉ D.T ∧ y.deg = n} := (hC n).1.subset fun y hy => hy.2
    have := Fintype.ofFinite {a : P ka K × ℤ // a.1 ∉ D.T ∧ a.1.deg * a.2 = n ∧ 1 ≤ n}
    have := Fintype.ofFinite {y : P ka K // y ∉ D.T ∧ y.deg = n}
    have lg : ∀ (a : {a : P ka K × ℤ // a.1 ∉ D.T ∧ a.1.deg * a.2 = n ∧ 1 ≤ n}) (y : {y : P ka K // y ∉ D.T ∧ y.deg = n}), IsLegListOffPlaces (one ka K) D 0 [a.1, (y.1, -1)] := fun a y =>
      ⟨by simp [dl, a.2.2.1, y.2.2], fun u hu => by
        rcases List.mem_pair.1 hu with rfl | rfl
        · exact ⟨(ps _ a.2.2.1 a.2.2.2).ne', fun x hx e => a.2.1 ((show a.1.1 = x from Subtype.ext e) ▸ hx)⟩
        · exact ⟨by simp, fun x hx e => y.2.1 ((show y.1 = x from Subtype.ext e) ▸ hx)⟩⟩
    have el := fun a y => (ir ka K Om gen K0 om ψ k F pi D.T un hK _ m D 0 _ Φ hX hD rfl (lg a y) hΦ (Or.inl ⟨ty, rfl, _, _, _, ps _ a.2.2.1 a.2.2.2, rfl⟩)).2
    refine spn _ _ _ Om _ _ _ (fun la y H => ?_) fun la a H => ?_
    · have := dp y.1
      have := y.2.2
      exact defect_relation_of_hecke_relation h hF kb ro s0 hX (by omega) hD hP hΦ la _ (·.1) (y.1, -1) ⟨by simp, hD.2.2.2.1 _ y.2.1⟩ (fun a => hD.2.2.2.1 _ a.2.1) (fun _ => .refl _)
        (lg · y) (el · y) fun φ => hR _ la _ n φ (by omega) (fun a => ⟨hD.2.2.2.1 _ a.2.1, a.2.2.1⟩) H
    · have := a.2.2.2
      exact defect_relation_of_hecke_relation h hF kb ro s0 hX (by omega) hD hP hΦ la _ (fun y => (y.1, -1)) a.1 ⟨(ps _ a.2.2.1 this).ne', hD.2.2.2.1 _ a.2.1⟩ (fun a => hD.2.2.2.1 _ a.2.1) (fun _ => .swap _ _ _)
        (lg a) (el a) fun φ => hR _ la _ (-n) φ (by omega) (fun y => ⟨hD.2.2.2.1 _ y.2.1, by simp [y.2.2]⟩) H
  choose c hc using key
  refine ⟨M, A, c, fun i => ?_, fun x hx y hy j _ e => eq_add_of_sub_eq' (hc y.deg ⟨(x, j), hx, e, dp y⟩ ⟨y, hy, rfl⟩)⟩
  obtain ⟨j, a, b⟩ := hA i
  exact ⟨j, by omega, cusp_mono₂ (S := Pl' D.N.support) (fun V ⟨z, hz, e⟩ => ⟨z, by_contra fun q => Finsupp.mem_support_iff.1 hz (hD.2.2.2.1 z q), e⟩) b⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
