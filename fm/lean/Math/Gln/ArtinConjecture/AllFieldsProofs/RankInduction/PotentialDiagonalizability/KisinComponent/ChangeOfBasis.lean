import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Globalisation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.FamilyStep
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Transitivity
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ConjugateFamilies.CrystallineConjugation
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem conj (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (hR : Realises 𝒦' k P j)
    (ρ ρ' : PadicHodge.LRep p n) (σ σ' : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (hC : Carries j 𝒦'.fixingSubgroup ρ σ)
    (hC' : Carries j 𝒦'.fixingSubgroup ρ' σ') (hS : ConjStepOn 𝒦'.fixingSubgroup ρ ρ')
    (hdR : PadicHodge.DeR 𝒦'.fixingSubgroup ρ)
    (hreg : ∀ γ M, PadicHodge.HasHT 𝒦'.fixingSubgroup ρ γ M → M.Nodup) : ArtinGalois.Loc.Connect k P σ σ' := by
  classical
  have hL := PadicHodge.local_admissibility_laws p
  obtain ⟨X, hcr, hres, hres', hX⟩ := hS
  have hH : IsOpen ((𝒦'.fixingSubgroup : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := hcr.1.1
  have hAt : ArtinGalois.Loc.IsPadicPlace p k P := hR.at'
  have base : ∀ (d : Fin n → (PadicAlgCl p)ˣ), (∀ i, ‖(d i : PadicAlgCl p)‖ = 1) →
      ∀ (ρ₀ : PadicHodge.LRep p n), PadicHodge.Crys 𝒦'.fixingSubgroup ρ₀ →
      (∀ γ M, PadicHodge.HasHT 𝒦'.fixingSubgroup ρ₀ γ M → M.Nodup) → ∀ c₀ : ℝ, c₀ < 1 →
      (∀ g ∈ 𝒦'.fixingSubgroup, ∀ i j, ‖(((ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ :
        GL (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c₀) →
      ∀ τ τ' : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p), Carries j 𝒦'.fixingSubgroup ρ₀ τ →
      Carries j 𝒦'.fixingSubgroup (fun g => ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹) τ' →
      ArtinGalois.Loc.Connect k P τ τ' := by
    intro d hd ρ₀ hc hreg c₀ hc₀ b2 τ τ' hτ hτ'
    have hDint : ArtinAllFieldsProofs.DiagonalConjugationBounds.IsIntegralMatrix₉ ((ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d : GL (Fin n) (PadicAlgCl p)) :
        Matrix (Fin n) (Fin n) (PadicAlgCl p)) := fun i i' => by
      show ‖Matrix.diagonal (fun i => (d i : PadicAlgCl p)) i i'‖ ≤ 1
      by_cases h : i = i'
      · subst h; rw [Matrix.diagonal_apply_eq, hd]
      · rw [Matrix.diagonal_apply_ne _ h, norm_zero]; exact zero_le_one
    have hDint' : ArtinAllFieldsProofs.DiagonalConjugationBounds.IsIntegralMatrix₉ (((ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ : GL (Fin n) (PadicAlgCl p)) :
        Matrix (Fin n) (Fin n) (PadicAlgCl p)) := fun i i' => by
      show ‖Matrix.diagonal (fun i => (((d i)⁻¹ : (PadicAlgCl p)ˣ) : PadicAlgCl p)) i i'‖ ≤ 1
      by_cases h : i = i'
      · subst h; rw [Matrix.diagonal_apply_eq, Units.val_inv_eq_inv_val, norm_inv, hd, inv_one]
      · rw [Matrix.diagonal_apply_ne _ h, norm_zero]; exact zero_le_one
    obtain ⟨D, hD⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.liftGL _ hDint hDint'
    set ρ₁ : PadicHodge.LRep p n := fun g => ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ with hρ₁
    obtain ⟨hc₁, hreg₁⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.transport _ ρ₀ (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d) hc hreg
    have hcar : Carries j 𝒦'.fixingSubgroup ρ₁ (LocalLiftingRing.cj D τ) := fun s hs => by
      rw [ArtinAllFieldsProofs.DiagonalConjugationBounds.genericFibre_conj, hD, hτ s hs]
    have hfam : FamStepOn 𝒦'.fixingSubgroup ρ₁ ρ₁ := by
      obtain ⟨Y, 𝒜, r, Mw, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.step 𝒦'.fixingSubgroup ρ₁ hL hc₁
        (fun _ => 0) 1 (by simp) c₀ hc₀ b2 (by
          intro g hg i i'
          have e : ArtinAllFieldsProofs.DiagonalConjugationBounds.dT (p := p) (fun _ : Fin n => 0) 1 = 1 := ArtinAllFieldsProofs.DiagonalConjugationBounds.diagPow_one _
          rw [e, one_mul, inv_one, mul_one]
          exact b2 g hg i i')
      refine ⟨Y, 𝒜, r, Mw, x, y, h1, h2, h3, h4, h5, h6, h7, ?_⟩
      rw [h8]
      funext g
      rw [ArtinAllFieldsProofs.DiagonalConjugationBounds.diagPow_one, one_mul, inv_one, mul_one]
    have h := KisinComponentConnection.fam 𝒦' k P j hR ρ₁ ρ₁ (LocalLiftingRing.cj D τ) τ' hcar hτ' hfam hreg₁
    have h' := ArtinAllFieldsProofs.DiagonalConjugationBounds.connect_conj hAt D⁻¹ 1 h
    rw [ArtinAllFieldsProofs.DiagonalConjugationBounds.conj_inv_conj₂] at h'
    have e1 : LocalLiftingRing.cj (1 : GL (Fin n) (AutomorphyLiftingStatement.Ol p)) τ' = τ' := by funext g; simp [LocalLiftingRing.cj]
    rwa [e1] at h'
  have chain : ∀ m : ℕ, ∀ (d : Fin n → (PadicAlgCl p)ˣ), (∀ i, ‖(d i : PadicAlgCl p)‖ ≤ 1) →
      (Finset.univ.filter fun i => ‖(d i : PadicAlgCl p)‖ < 1).card ≤ m →
      ∀ (ρ₀ : PadicHodge.LRep p n), PadicHodge.Crys 𝒦'.fixingSubgroup ρ₀ →
      (∀ γ M, PadicHodge.HasHT 𝒦'.fixingSubgroup ρ₀ γ M → M.Nodup) → ∀ c₀ : ℝ, c₀ < 1 → 0 ≤ c₀ →
      (∀ g ∈ 𝒦'.fixingSubgroup, ∀ i i', ‖((ρ₀ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i'‖ ≤ c₀) →
      (∀ g ∈ 𝒦'.fixingSubgroup, ∀ i i', ‖(((ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ :
        GL (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i'‖ ≤ c₀) →
      ∀ τ τ' : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p), Carries j 𝒦'.fixingSubgroup ρ₀ τ →
      Carries j 𝒦'.fixingSubgroup (fun g => ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹) τ' →
      ArtinGalois.Loc.Connect k P τ τ' := by
    intro m
    induction m with
    | zero =>
      intro d hd1 hm ρ₀ hc hreg0 c₀ hc₀ _ _ b2 τ τ' hτ hτ'
      refine base d (fun i => ?_) ρ₀ hc hreg0 c₀ hc₀ b2 τ τ' hτ hτ'
      have : ¬ ‖(d i : PadicAlgCl p)‖ < 1 := fun hi => by
        have := Finset.card_pos.2
          (⟨i, by simp [hi]⟩ : (Finset.univ.filter fun i => ‖(d i : PadicAlgCl p)‖ < 1).Nonempty)
        omega
      exact le_antisymm (hd1 i) (not_lt.1 this)
    | succ m ih =>
      intro d hd1 hm ρ₀ hc hreg0 c₀ hc₀ hc₀' b1 b2 τ τ' hτ hτ'
      by_cases hex : ∃ i, ‖(d i : PadicAlgCl p)‖ < 1
      swap
      · push Not at hex
        exact base d (fun i => le_antisymm (hd1 i) (hex i)) ρ₀ hc hreg0 c₀ hc₀ b2 τ τ' hτ hτ'
      obtain ⟨i₁, hi₁⟩ := hex
      set S := Finset.univ.filter fun i => ‖(d i : PadicAlgCl p)‖ < 1 with hSdef
      obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i => ‖(d i : PadicAlgCl p)‖)
        ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁⟩⟩
      have hi₀' : ‖(d i₀ : PadicAlgCl p)‖ < 1 := (Finset.mem_filter.1 hi₀).2
      set c := d i₀ with hcdef
      have hc1 : ‖(c : PadicAlgCl p)‖ ≤ 1 := hi₀'.le
      have hcp : 0 < ‖(c : PadicAlgCl p)‖ := norm_pos_iff.2 c.ne_zero
      set a : Fin n → ℕ := fun i => if ‖(d i : PadicAlgCl p)‖ < 1 then 1 else 0 with hadef
      have ha1 : ∀ i, ‖(d i : PadicAlgCl p)‖ < 1 → a i = 1 := fun i h => by simp [hadef, h]
      have ha0 : ∀ i, ¬ ‖(d i : PadicAlgCl p)‖ < 1 → a i = 0 := fun i h => by simp [hadef, h]
      set T := ArtinAllFieldsProofs.DiagonalConjugationBounds.dT a c with hT
      set ρ₁ : PadicHodge.LRep p n := fun g => T * ρ₀ g * T⁻¹ with hρ₁
      set d'' : Fin n → (PadicAlgCl p)ˣ := fun i => d i * (c ^ a i)⁻¹ with hd''
      have hDd : ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d = ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d'' * T := by
        rw [hT, ArtinAllFieldsProofs.DiagonalConjugationBounds.diagPow_eq_diagUnit, ArtinAllFieldsProofs.DiagonalConjugationBounds.diagUnit_mul]
        congr 1
        funext i
        simp [hd'']
      have hconj : ∀ g, ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ =
          ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d'' * ρ₁ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d'')⁻¹ := fun g => by
        rw [hDd, ArtinAllFieldsProofs.DiagonalConjugationBounds.conj_mul]
      have hnd'' : ∀ i, ‖(d'' i : PadicAlgCl p)‖ = ‖(d i : PadicAlgCl p)‖ / ‖(c : PadicAlgCl p)‖ ^ a i := fun i => by
        simp [hd'', norm_mul, norm_inv, norm_pow, div_eq_mul_inv]
      have hd''1 : ∀ i, ‖(d'' i : PadicAlgCl p)‖ ≤ 1 := fun i => by
        rw [hnd'']
        by_cases h : ‖(d i : PadicAlgCl p)‖ < 1
        · rw [ha1 i h, pow_one, div_le_one hcp]
          exact hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        · rw [ha0 i h, pow_zero, div_one]; exact hd1 i
      have hcard : (Finset.univ.filter fun i => ‖(d'' i : PadicAlgCl p)‖ < 1).card ≤ m := by
        have hsub : (Finset.univ.filter fun i => ‖(d'' i : PadicAlgCl p)‖ < 1) ⊆ S := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨hi.1, ?_⟩
          by_contra h
          have h2 := hi.2
          rw [hnd'', ha0 i h, pow_zero, div_one] at h2
          exact h h2
        have hnot : i₀ ∉ (Finset.univ.filter fun i => ‖(d'' i : PadicAlgCl p)‖ < 1) := by
          rw [Finset.mem_filter]
          rintro ⟨-, h⟩
          rw [hnd'', ha1 i₀ hi₀', pow_one, div_self hcp.ne'] at h
          exact lt_irrefl _ h
        have hss := (Finset.ssubset_iff_of_subset hsub).2 ⟨i₀, hi₀, hnot⟩
        have := Finset.card_lt_card hss
        omega
      have b1' : ∀ g ∈ 𝒦'.fixingSubgroup, ∀ i i', ‖(((T * ρ₀ g * T⁻¹ : GL (Fin n) (PadicHodge.Qp p)) :
          Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i'‖ ≤ c₀ := by
        intro g hg i i'
        rw [hT, ArtinAllFieldsProofs.DiagonalConjugationBounds.norm_diagonalPow_conj_sub_one_entry]
        have hb1 := b1 g hg i i'
        have hb2 := b2 g hg i i'
        rw [ArtinAllFieldsProofs.DiagonalConjugationBounds.norm_diagonal_conj_sub_one_entry] at hb2
        have hx : 0 ≤ ‖((ρ₀ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i'‖ := norm_nonneg _
        by_cases h' : ‖(d i' : PadicAlgCl p)‖ < 1
        · by_cases h : ‖(d i : PadicAlgCl p)‖ < 1
          · rw [ha1 i h, ha1 i' h', pow_one, pow_one, mul_comm (‖(c : PadicAlgCl p)‖), mul_assoc,
              mul_inv_cancel₀ hcp.ne', mul_one]
            exact hb1
          · have hdi : ‖(d i : PadicAlgCl p)‖ = 1 := le_antisymm (hd1 i) (not_lt.1 h)
            rw [ha0 i h, ha1 i' h', pow_zero, one_mul, pow_one]
            rw [hdi, one_mul] at hb2
            have hdj : ‖(d i' : PadicAlgCl p)‖ ≤ ‖(c : PadicAlgCl p)‖ :=
              hmax i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
            have hdjp : 0 < ‖(d i' : PadicAlgCl p)‖ := norm_pos_iff.2 (d i').ne_zero
            exact (mul_le_mul_of_nonneg_left (inv_anti₀ hdjp hdj) hx).trans hb2
        · rw [ha0 i' h', pow_zero, mul_one]
          exact (mul_le_of_le_one_left hx (pow_le_one₀ (norm_nonneg _) hc1)).trans hb1
      have hfam : FamStepOn 𝒦'.fixingSubgroup ρ₀ ρ₁ :=
        ArtinAllFieldsProofs.DiagonalConjugationBounds.step 𝒦'.fixingSubgroup ρ₀ hL hc a c hc1 c₀ hc₀ b1 b1'
      obtain ⟨τ₁, hτ₁, -⟩ := KisinComponentConnection.carry 𝒦' k P j hR ρ₁ (fun g hg i i' => lt_of_le_of_lt (b1' g hg i i') hc₀)
      have h1 := KisinComponentConnection.fam 𝒦' k P j hR ρ₀ ρ₁ τ τ₁ hτ hτ₁ hfam hreg0
      obtain ⟨hc₁, hreg₁⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.transport _ ρ₀ T hc hreg0
      have hτ'' : Carries j 𝒦'.fixingSubgroup
          (fun g => ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d'' * ρ₁ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d'')⁻¹) τ' :=
        fun s hs => (hτ' s hs).trans (hconj s)
      have h2 := ih d'' hd''1 hcard ρ₁ hc₁ hreg₁ c₀ hc₀ hc₀' b1'
        (fun g hg i i' => by rw [← hconj g]; exact b2 g hg i i') τ₁ τ' hτ₁ hτ''
      exact KisinComponentConnection.trans k P hAt τ τ₁ τ' h1 h2
  obtain ⟨A, B, d₀, hA, hA', hB, hB', hXe⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.smithGL X
  obtain ⟨d, hd1, hdconj⟩ : ∃ d : Fin n → (PadicAlgCl p)ˣ, (∀ i, ‖(d i : PadicAlgCl p)‖ ≤ 1) ∧
      ∀ M, ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * M * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ =
        ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d₀ * M * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d₀)⁻¹ := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨d₀, fun i => (IsEmpty.false i).elim, fun M => rfl⟩
    · obtain ⟨i₀, -, hmax⟩ := Finset.univ.exists_max_image (fun i => ‖(d₀ i : PadicAlgCl p)‖) Finset.univ_nonempty
      refine ⟨fun i => d₀ i * (d₀ i₀)⁻¹, fun i => ?_, fun M => ArtinAllFieldsProofs.DiagonalConjugationBounds.diagUnit_conj_scale_eq d₀ _ M⟩
      rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) (norm_nonneg _)
  set ρ₀ : PadicHodge.LRep p n := fun g => B * ρ g * B⁻¹ with hρ₀
  obtain ⟨hc₀c, hreg₀⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.transport _ ρ B hcr hreg
  have hcont : ContinuousOn (fun g => (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))) 𝒦'.fixingSubgroup := hcr.1.2.2
  obtain ⟨c₁, hc₁, hc₁0, hb₁⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.ub _ hH ρ hcont hres
  have hcont' : ContinuousOn (fun g => (ρ' g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))) 𝒦'.fixingSubgroup := by
    have hf : ContinuousOn (fun g => (X : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) * (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) *
        ((X⁻¹ : GL (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))) 𝒦'.fixingSubgroup :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hcont
    refine hf.congr fun g hg => ?_
    simp only [hX g hg, Units.val_mul]
  obtain ⟨c₂, hc₂, hc₂0, hb₂⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.ub _ hH ρ' hcont' hres'
  have b1 : ∀ g ∈ 𝒦'.fixingSubgroup, ∀ i i', ‖((ρ₀ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i'‖ ≤ max c₁ c₂ :=
    fun g hg i i' => ArtinAllFieldsProofs.DiagonalConjugationBounds.conj_bound B (ρ g) hB hB' _ (le_max_of_le_left hc₁0)
      (fun a b => (hb₁ g hg a b).trans (le_max_left _ _)) i i'
  have hkey : ∀ g ∈ 𝒦'.fixingSubgroup, ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ = A⁻¹ * ρ' g * A :=
    fun g hg => by
      rw [hdconj, hX g hg, hXe, hρ₀]
      group
  have b2 : ∀ g ∈ 𝒦'.fixingSubgroup, ∀ i i', ‖(((ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹ :
      GL (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i'‖ ≤ max c₁ c₂ := fun g hg i i' => by
    rw [hkey g hg]
    have := ArtinAllFieldsProofs.DiagonalConjugationBounds.conj_bound A⁻¹ (ρ' g) hA' (by rw [inv_inv]; exact hA) _ (le_max_of_le_left hc₁0)
      (fun a b => (hb₂ g hg a b).trans (le_max_right _ _)) i i'
    rwa [inv_inv] at this
  obtain ⟨B', hB'l⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.liftGL B hB hB'
  obtain ⟨A', hA'l⟩ := ArtinAllFieldsProofs.DiagonalConjugationBounds.liftGL A hA hA'
  have hτ : Carries j 𝒦'.fixingSubgroup ρ₀ (LocalLiftingRing.cj B' σ) := fun s hs => by
    rw [ArtinAllFieldsProofs.DiagonalConjugationBounds.genericFibre_conj, hB'l, hC s hs]
  have hτ' : Carries j 𝒦'.fixingSubgroup (fun g => ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d * ρ₀ g * (ArtinAllFieldsProofs.DiagonalConjugationBounds.DiagonalOfUnits d)⁻¹)
      (LocalLiftingRing.cj A'⁻¹ σ') := fun s hs => by
    rw [ArtinAllFieldsProofs.DiagonalConjugationBounds.genericFibre_conj, map_inv, hA'l, hC' s hs, inv_inv]
    exact (hkey s hs).symm
  have hconn := chain _ d hd1 le_rfl ρ₀ hc₀c hreg₀ (max c₁ c₂) (max_lt hc₁ hc₂) (le_max_of_le_left hc₁0) b1 b2 _ _
    hτ hτ'
  have h := ArtinAllFieldsProofs.DiagonalConjugationBounds.connect_conj hAt B'⁻¹ A' hconn
  rw [ArtinAllFieldsProofs.DiagonalConjugationBounds.conj_inv_conj₂] at h
  have e2 : LocalLiftingRing.cj A' (LocalLiftingRing.cj A'⁻¹ σ') = σ' := by simpa using ArtinAllFieldsProofs.DiagonalConjugationBounds.conj_inv_conj₂ A'⁻¹ σ'
  rwa [e2] at h

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
