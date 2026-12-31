import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem unfolding_eisenstein_of_parts : PoincareSeriesUnfolding → Four → UnipotentGroupFacts → G0 → RiemannRochForAdelicFamily → ThetaSeriesUnfolding := by
  intro hU hF hN hG hR ka K Om _ _ _ _ gen K0 om ψ k hfr
  obtain ⟨c, hc, hU'⟩ := hU ka K Om gen K0 om ψ k hfr
  refine ⟨c, hc, ?_⟩
  intro pi N d φ W φ' W' Φ Φ' hpi hφ hφ' hW hW' hFT hΦ
  have hfr' : IsGlobalCharacterFrame ka K Om gen K0 om ψ⁻¹ :=
    ⟨hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, inv_ne_one.mpr hfr.2.2.2.2.2⟩
  have hG' := hG ka K Om gen K0 om ψ (k + 1) hfr
  have hAdmul : ∀ g h : Fam ka K (k + 1), IsAdelicFamily g → IsAdelicFamily h → IsAdelicFamily (g * h⁻¹) :=
    fun g h hg hh => (hG'.1 g h hg hh).1
  have hAdc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K (k + 1)) := fun γ => (hG'.2.1 γ).1
  have hAdcg : ∀ (γ : GL (Fin (k + 1)) K) (g : Fam ka K (k + 1)), IsAdelicFamily g → IsAdelicFamily (cst γ * g) := by
    intro γ g hg
    simpa using hAdmul (cst γ) g⁻¹ (hAdc γ) (isAdelicFamily_inv hg)
  have hAdgh : ∀ g h : Fam ka K (k + 1), IsAdelicFamily g → IsAdelicFamily h → IsAdelicFamily (g * h) := by
    intro g h hg hh
    simpa using hAdmul g h⁻¹ hg (isAdelicFamily_inv hh)
  have hNA := hN ka K Om gen K0 om ψ⁻¹ k hfr'
  have hWr : ∀ h : Fam ka K (k + 1), IsInPrincipalCongruenceLevel N h → ∀ g, W' (g * h) = W' g := by
    intro h hh
    have hAh := ad_of_kn hh
    obtain ⟨W0, -, huniq⟩ := hF ka K Om gen K0 om ψ⁻¹ k hfr' N φ' hφ'
    have hWh : IsWhittakerFunction₂ om ψ⁻¹ φ' (fun g => W' (g * h)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro n g hn hg
        show W' (n * g * h) = psN om ψ⁻¹ n * W' (g * h)
        rw [mul_assoc]
        exact hW'.1 n (g * h) hn (hAdgh g h hg hAh)
      · intro g hg
        apply hW'.2.1
        intro hgh
        apply hg
        simpa using hAdmul (g * h) h hgh hAh
      · intro g hg
        obtain ⟨hf, he⟩ := hW'.2.2 (g * h) (hAdgh g h hg hAh)
        refine ⟨?_, ?_⟩
        · simpa only [mul_assoc] using hf
        · rw [← hφ'.2.2.1 g h hg hh]
          simpa only [mul_assoc] using he
    have e1 := huniq _ hWh
    have e2 := huniq _ hW'
    intro g
    exact congrFun (e1.trans e2.symm) g
  let F : Fam ka K (k + 1) → Om := fun g => Φ (rv (LastRowVector k K) g)
  let κ : Fam ka K (k + 1) → Om := W' * F
  have hrow : ∀ n : Fam ka K (k + 1), Up n → ∀ V,
      Matrix.vecMul (LastRowVector k K) (n V).val = LastRowVector k K := by
    intro n hn V
    rw [← mir_iff_vecMul_lastRowVector]
    intro b
    rw [hn.2 V _ _ (Fin.le_last b)]
    simp only [eq_comm (a := Fin.last k)]
  have hFup : ∀ n g : Fam ka K (k + 1), Up n → F (n * g) = F g := by
    intro n g hn
    show Φ (rv _ (n * g)) = Φ (rv _ g)
    congr 1
    funext i V
    simp only [rv, Pi.mul_apply, Units.val_mul, ← Matrix.vecMul_vecMul, hrow n hn V]
  have hpsi : ∀ n : Fam ka K (k + 1), psN om ψ n * psN om ψ⁻¹ n = 1 := by
    intro n
    simp only [psN, AddChar.inv_apply]
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hΦe : IsLeftRightInvariantOfLevel ⊥ N F := hΦ _
  have key1 : IsDualWhittakerEquivariant om ψ N κ := by
    refine ⟨⟨hφ.1, ?_⟩, ?_⟩
    · intro g hg γ hγ h hh
      rw [Subgroup.mem_bot] at hγ
      subst hγ
      show W' (cst 1 * g * h) * F (cst 1 * g * h) = W' g * F g
      rw [hΦe.2 g hg 1 (Subgroup.one_mem _) h hh]
      have : cst (1 : GL (Fin (k + 1)) K) * g * h = g * h := by funext V; simp [cst]
      rw [this, hWr h hh g]
    · intro n g hn hg
      show psN om ψ n * (W' (n * g) * F (n * g)) = W' g * F g
      rw [hW'.1 n g hn hg, hFup n g hn, ← mul_assoc, ← mul_assoc, hpsi, one_mul]
  have hκc : ∀ (c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K) (g : Fam ka K (k + 1)),
      κ (cst (Quotient.out c)⁻¹ * g) = W' (cst (Quotient.out c)⁻¹ * g) * Φ (rv (LastRowOfInvOut c) g) := by
    intro c g
    show W' _ * Φ (rv _ (cst _ * g)) = _
    rw [rv_cst_mul]
    rfl
  obtain ⟨D₁, D₂, R, -, hsupp, -⟩ := hFT
  have hY : ∀ g : Fam ka K (k + 1), IsAdelicFamily g → {y : Fin (k + 1) → K | Φ (rv y g) ≠ 0}.Finite := by
    intro g hg
    obtain ⟨d', hd', -⟩ := (hG'.1 (dv g) (dv g) (ad_dv_of_ad hg) (ad_dv_of_ad hg)).2.1
    have h0ne := (hR ka K Om gen K0 om ψ (k + 1) hfr (dv g) d' D₁ (ad_dv_of_ad hg) hd').1
    exact finite_rational_vectors_ne_zero g D₁ (Nat.finite_of_card_ne_zero h0ne) Φ hsupp
  have hWhittaker_value_on_shell : ∀ (δ : GL (Fin (k + 1)) K) (c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K)
      (g : Fam ka K (k + 1)), IsAdelicFamily g →
      W' (cst (Quotient.out (δ • c))⁻¹ * (cst δ * g)) = W' (cst (Quotient.out c)⁻¹ * g) := by
    intro δ c g hg
    obtain ⟨n, hn, hout⟩ := exists_unipotent_out_smul_eq δ c
    have e1 : cst (Quotient.out (δ • c))⁻¹ * (cst δ * g) = cst n⁻¹ * (cst (Quotient.out c)⁻¹ * g) := by
      rw [hout]; funext V; simp [cst, mul_assoc]
    rw [e1, hW'.1 _ _ (hNA.2.1 _ (inv_mem hn)).1 (hAdcg _ g hg), (hNA.2.1 _ (inv_mem hn)).2, one_mul]
  have hMval : ∀ (δ : GL (Fin (k + 1)) K) (c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K),
      IsMirabolicMatrix (Quotient.out (δ • c)) ↔ LastRowOfInvOut c = Matrix.vecMul (LastRowVector k K) δ.val := by
    intro δ c
    obtain ⟨n, hn, hout⟩ := exists_unipotent_out_smul_eq δ c
    rw [hout]
    exact mir_mul_out_mul_iff_lastRowOfInvOut_eq δ c n hn
  have exists_place_above₆ : ∀ g : Fam ka K (k + 1), IsAdelicFamily g → ∀ y : Fin (k + 1) → K,
      {c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K | LastRowOfInvOut c = y ∧ W' (cst (Quotient.out c)⁻¹ * g) ≠ 0}.Finite := by
    intro g hg y
    by_cases hy0 : y = 0
    · refine Set.finite_empty.subset ?_
      rintro c ⟨hcy, -⟩
      exact (vecMul_lastRowVector_ne_zero _ (hcy.trans hy0)).elim
    obtain ⟨δ, hδy⟩ := exists_vecMul_lastRowVector_eq y hy0
    have hfin := (hW'.2.2 (cst δ * g) (hAdcg δ g hg)).1
    refine (Set.Finite.preimage (MulAction.injective δ).injOn hfin).subset ?_
    rintro c ⟨hcy, hcW⟩
    refine ⟨(hMval δ c).mpr (hcy.trans hδy.symm), ?_⟩
    show W' (cst (Quotient.out (δ • c))⁻¹ * (cst δ * g)) ≠ 0
    rw [hWhittaker_value_on_shell δ c g hg]
    exact hcW
  have key2 : ∀ g : Fam ka K (k + 1), IsAdelicFamily g →
      {c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K | κ (cst (Quotient.out c)⁻¹ * g) ≠ 0}.Finite := by
    intro g hg
    refine ((hY g hg).biUnion fun y _ => exists_place_above₆ g hg y).subset ?_
    intro c hc
    have hc' : W' (cst (Quotient.out c)⁻¹ * g) * Φ (rv (LastRowOfInvOut c) g) ≠ 0 := by
      rw [← hκc]; exact hc
    rw [Set.mem_iUnion₂]
    exact ⟨LastRowOfInvOut c, right_ne_zero_of_mul hc', rfl, left_ne_zero_of_mul hc'⟩
  obtain ⟨h1, h2⟩ := hU' pi N d φ W κ hpi hφ hW key1 key2
  have eqf : κ * W = W * W' * F := by
    funext g
    show W' g * F g * W g = W g * W' g * F g
    ring
  rw [eqf] at h1 h2
  refine ⟨h1, Eq.trans ?_ h2⟩
  have hPo : ∀ g : Fam ka K (k + 1), IsAdelicFamily g → PoincareSeries₄ κ g = φ' g * Θ Φ g := by
    intro g hg
    let T : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K → Om :=
      fun c => W' (cst (Quotient.out c)⁻¹ * g) * Φ (rv (LastRowOfInvOut c) g)
    have hS := key2 g hg
    have hTs : Function.support T ⊆ hS.toFinset := by
      intro c hc
      rw [Set.Finite.coe_toFinset]
      show κ _ ≠ 0
      rw [hκc]
      exact hc
    have hL : PoincareSeries₄ κ g = ∑ c ∈ hS.toFinset, T c := by
      unfold PoincareSeries₄
      rw [← finsum_eq_sum_of_support_subset T hTs]
      exact finsum_congr fun c => hκc c g
    have hfibsum : ∀ y : Fin (k + 1) → K, y ≠ 0 →
        φ' g = ∑ᶠ c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K,
          if LastRowOfInvOut c = y then W' (cst (Quotient.out c)⁻¹ * g) else 0 := by
      intro y hy
      obtain ⟨δ, hδy⟩ := exists_vecMul_lastRowVector_eq y hy
      rw [← hφ'.2.1 g hg δ, (hW'.2.2 (cst δ * g) (hAdcg δ g hg)).2]
      simp only [finsum_eq_if]
      rw [← finsum_comp_equiv (MulAction.toPerm δ)]
      refine finsum_congr fun c => ?_
      simp only [MulAction.toPerm_apply]
      rw [hWhittaker_value_on_shell δ c g hg]
      by_cases hcy : LastRowOfInvOut c = y
      · rw [if_pos ((hMval δ c).mpr (hcy.trans hδy.symm)), if_pos hcy]
      · rw [if_neg (fun h => hcy (((hMval δ c).mp h).trans hδy)), if_neg hcy]
    have hR1 : φ' g * Θ Φ g = ∑ᶠ y : Fin (k + 1) → K,
        ∑ᶠ c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K, if LastRowOfInvOut c = y then T c else 0 := by
      unfold Θ
      rw [mul_finsum]
      refine finsum_congr fun y => ?_
      simp only [finsum_eq_if]
      by_cases hy : y = 0
      · rw [if_neg (not_not.mpr hy), mul_zero]
        have : (fun c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K => if LastRowOfInvOut c = y then T c else 0) =
            fun _ => 0 := by
          funext c
          rw [if_neg]
          rw [hy]
          exact vecMul_lastRowVector_ne_zero _
        rw [this, finsum_zero]
      · rw [if_pos hy, hfibsum y hy, finsum_mul]
        refine finsum_congr fun c => ?_
        by_cases hcy : LastRowOfInvOut c = y
        · rw [if_pos hcy, if_pos hcy]
          show W' _ * Φ (rv y g) = W' _ * Φ (rv (LastRowOfInvOut c) g)
          rw [hcy]
        · rw [if_neg hcy, if_neg hcy, zero_mul]
    have hin : ∀ y : Fin (k + 1) → K, (∑ᶠ c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K,
        if LastRowOfInvOut c = y then T c else 0) = ∑ c ∈ hS.toFinset, if LastRowOfInvOut c = y then T c else 0 := by
      intro y
      apply finsum_eq_sum_of_support_subset
      intro c hc
      apply hTs
      simp only [Function.mem_support, ne_eq] at hc ⊢
      intro hT0
      apply hc
      rw [hT0, ite_self]
    rw [hL, hR1]
    simp only [hin]
    rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset.image LastRowOfInvOut) ?_]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hc)]
    · intro y hy
      rw [Function.mem_support] at hy
      obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      rw [Finset.coe_image]
      refine ⟨c, hc, ?_⟩
      by_contra h
      exact hne (if_neg h)
  unfold DegreeClassIntegral
  refine finsum_congr fun cl => finsum_congr fun hcl => ?_
  show φ (Quot.out cl) * φ' (Quot.out cl) * Θ Φ (Quot.out cl) / _ = PoincareSeries₄ κ (Quot.out cl) * φ (Quot.out cl) / _
  rw [hPo _ hcl.1]
  ring
end PadicSections.G.FunctionFieldLanglands.B2
