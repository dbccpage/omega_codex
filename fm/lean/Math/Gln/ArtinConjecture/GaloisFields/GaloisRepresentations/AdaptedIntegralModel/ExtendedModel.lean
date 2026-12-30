import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.Stabilizer
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Matrix Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section stage4b
variable {p : ℕ} [Fact p.Prime] {δ s : Qb} {F : Fld}

theorem stage4 (hp7 : 7 ≤ p) (ok : Ok δ s F) (r : Rep p (Ql p)) (hrep : DworkFamily.St.IsRep (kF δ F) r)
    (hirr : Irr (Gal (kF δ F)) r) (hcsd : IsConjugateSelfDual₄ δ F r) (hred : RedBar δ s F r) :
    ∃ (ρf : G → GL (Fin p) (Ql p)) (t₀ : G) (W : GL (Fin p) (Ql p)) (E : Cf p), FiniteDimensional ℚ_[p] E ∧
      IsTwistedGroupHom (sgn (Gal (kF δ F))) (Gal F) ρf ∧ t₀ ∈ Gal F ∧ t₀ ∉ Gal (kF δ F) ∧ t₀ s = s ∧ ρf t₀ = 1 ∧
      (∀ g ∈ Gal (kF δ F), ρf g = W * r g * W⁻¹) ∧
      (∀ g ∈ Gal (kF δ F), ∀ i j, (ρf g).val i j ∈ E) ∧
      (∀ g ∈ CompositumGaloisStabilizer δ s F, IsNearIdentity (ρf g).val) ∧
      (∀ g ∈ Gal (kF δ F), g ∉ CompositumGaloisStabilizer δ s F → IsNearIdentity (sg p (Ql p) (-1) * (ρf g).val)) := by
  obtain ⟨Z, E, u, hE, huH, hus, hZE, hZI, hZN, hZD, hZu⟩ := stage3 hp7 ok r hrep hred
  set H := Gal (kF δ F) with hH
  set Γ := Gal F with hΓ
  have hp2 : p ≠ 2 := by omega
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hr1 : r 1 = 1 := DworkFamily.SatakeParameterLemmas.rho_one hrep
  have hrmul : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b := hrep.1
  obtain ⟨ld, hd, hδ0⟩ := d_sq ok
  obtain ⟨ls, hs, hs0⟩ := s_sq ok
  obtain ⟨c, hcΓ, hcδ, hcs, hcc⟩ := exists_cc ok
  have hcH : c ∉ H := fun h => ne_neg_self hδ0 ((ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.1 h).2.symm.trans hcδ)
  obtain ⟨X₀, hX₀⟩ := hcsd c hcΓ (by rw [hcδ]; exact (ne_neg_self hδ0).symm)
  have hcH' : ∀ g ∈ H, c * g * c⁻¹ ∈ H := fun g hg => conj_mem ok hcΓ hg
  have hXs : X₀ * inverseTranspose₆ X₀ = 1 := sym_X (Nat.Prime.odd_of_ne_two Fact.out hp2) two_ne_zero H r hrmul hirr c hcc
    hcH' X₀ hX₀
  have hsgn := sgn_mul (H := H) gal_adjoin_le_gal (flipΓ ok)
  have hρ₀ := ext_hom (Γ := Γ) (H := H) gal_adjoin_le_gal (flipΓ ok) r hrmul hcΓ hcH hcc X₀ hX₀ hXs
  obtain ⟨ρ₃, hρ₃def⟩ : ∃ f : G → GL (Fin p) (Ql p), f = fun g => Z * indexTwoExtension H r c X₀ g * th (sgn H g) Z⁻¹ :=
    ⟨_, rfl⟩
  have hρ₃ : IsTwistedGroupHom (sgn H) Γ ρ₃ := by rw [hρ₃def]; exact GHom.conj hsgn hρ₀ Z
  have hsgnH : ∀ g ∈ H, sgn H g = 1 := fun g hg => if_pos hg
  have hsgnH' : ∀ g, g ∉ H → sgn H g = -1 := fun g hg => if_neg hg
  have hρ₃H : ∀ g ∈ H, ρ₃ g = Z * r g * Z⁻¹ := fun g hg => by
    rw [hρ₃def]; simp only [indexTwoExtension, if_pos hg, hsgnH g hg, th_one]
  have hρ₃mul : ∀ a ∈ H, ∀ b ∈ H, ρ₃ (a * b) = ρ₃ a * ρ₃ b := fun a ha b hb => by
    rw [hρ₃ a (gal_adjoin_le_gal ha) b (gal_adjoin_le_gal hb), hsgnH a ha, th_one]
  have hρ₃inv : ∀ g ∈ H, (ρ₃ g)⁻¹ = ρ₃ g⁻¹ := fun g hg => by
    rw [hρ₃H g hg, hρ₃H _ (H.inv_mem hg), DworkFamily.SatakeParameterLemmas.rho_inv hrep hg]; group
  set ρt : G → Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (Ql p) := fun g => emb (sgn H g) (ρ₃ g) with hρtdef
  have hρt : ∀ a ∈ Γ, ∀ b ∈ Γ, ρt (a * b) = ρt a * ρt b := fun a ha b hb => by
    simp only [ρt]; rw [hρ₃ a ha b hb, hsgn a ha b hb, emb_mul]
  have hρt1 : ρt 1 = 1 := by
    simp only [ρt, hsgnH 1 H.one_mem, hρ₃H 1 H.one_mem, hr1, mul_one, mul_inv_cancel, emb_one]
  have hρtH : ∀ g ∈ H, ρt g = Matrix.fromBlocks (ρ₃ g).val 0 0 (ρ₃ g⁻¹).valᵀ := fun g hg => by
    simp only [ρt, hsgnH g hg, emb, if_true, invTranspose_val_eq_transpose_inv, hρ₃inv g hg]
  haveI := fd_kF ok
  have hHo : IsOpen (H : Set G) := IntermediateField.fixingSubgroup_isOpen (kF δ F)
  have hc₀ := cont_one (H := H) r hr1 hrep.2
  have hc₃ := cont_conj (H := (H : Set G)) hc₀ Z.val (Z⁻¹).val (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hct : ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, g ∈ Γ → Bd (ρt g - 1) ε := by
    intro ε hε
    obtain ⟨U₁, hU₁, hUb⟩ := hc₃ ε hε
    refine ⟨U₁ ∩ (fun g => g⁻¹) ⁻¹' U₁ ∩ (H : Set G), Filter.inter_mem (Filter.inter_mem hU₁
      (continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hU₁))) (hHo.mem_nhds H.one_mem), ?_⟩
    rintro g ⟨⟨hg1, hg2⟩, hgH⟩ -
    rw [hρtH g hgH, ← Matrix.fromBlocks_one]
    have h1 := hUb g hg1 hgH
    have h2 := hUb g⁻¹ hg2 (H.inv_mem hgH)
    have e1 : (ρ₃ g).val - 1 = Z.val * (r g).val * (Z⁻¹).val - 1 := by rw [hρ₃H g hgH]; simp [Units.val_mul]
    have e2 : (ρ₃ g⁻¹).valᵀ - 1 = (Z.val * (r g⁻¹).val * (Z⁻¹).val - 1)ᵀ := by
      rw [hρ₃H _ (H.inv_mem hgH), Matrix.transpose_sub, Matrix.transpose_one]; simp [Units.val_mul]
    have e : Matrix.fromBlocks (ρ₃ g).val 0 0 (ρ₃ g⁻¹).valᵀ - Matrix.fromBlocks 1 0 0 1 =
        Matrix.fromBlocks ((ρ₃ g).val - 1) 0 0 ((ρ₃ g⁻¹).valᵀ - 1) := by
      ext (i | i) (j | j) <;> simp [Matrix.sub_apply, Matrix.one_apply]
    rw [e, e1, e2]
    exact Bd.fromBlocks_diag hε.le h1 h2.transpose'
  have huΓ : u ∈ Γ := gal_adjoin_le_gal huH
  have huc : u * c ∈ Γ := mul_mem huΓ hcΓ
  have hucH : u * c ∉ H := fun h => hcH (by simpa using H.mul_mem (H.inv_mem huH) h)
  have hus' : u s = -s := (sq_or hs u).resolve_left hus
  have hucs : u * c ∉ GaloisStabilizer s F := fun h => hus (by
    have := (mem_galoisStabilizer.1 h).2; rwa [AlgEquiv.mul_apply, hcs] at this)
  set Sv : Set G := (Γ : Set G) ∩ {g | g δ ≠ δ} ∩ {g | g s ≠ s} with hSv
  have hSvc : IsClosed Sv := ((closed_Gal _).inter (closed_ne δ)).inter (closed_ne s)
  have hoddv : ∀ m : ℕ, (u * c) ^ (p ^ m) ∈ Sv := by
    intro m
    obtain ⟨k, hk⟩ := (Nat.Prime.odd_of_ne_two Fact.out hp2).pow (n := m)
    have h1 := odd_pow_not_mem (flipΓ ok) huc hucH k
    have h2 := odd_pow_not_mem (mul_mem_galoisStabilizer_of_not_mem ok) huc hucs k
    rw [← hk] at h1 h2
    have hm : (u * c) ^ (p ^ m) ∈ Γ := Γ.pow_mem huc _
    exact ⟨⟨hm, fun e => h1 (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨hm, e⟩)⟩, fun e => h2 (mem_galoisStabilizer.2 ⟨hm, e⟩)⟩
  obtain ⟨v, ⟨⟨hvΓ, hvδ⟩, hvs⟩, hclv⟩ := exists_clusterPoint_of_continuousAt_one Γ Sv hSvc (fun g hg => hg.1.1) ρt hρt hct
    (fun m => (u * c) ^ (p ^ m)) hoddv
  have hvH : v ∉ H := fun h => hvδ (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.1 h).2
  have hvs' : v s = -s := (sq_or hs v).resolve_left hvs
  obtain ⟨C₀, hC₀, hBC⟩ := Bd.exists (ρt c)
  have hBH : ∀ g ∈ H, Bd (ρt g) 1 := fun g hg => by
    rw [hρtH g hg]
    refine Bd.fromBlocks_diag zero_le_one ?_ (Bd.transpose' ?_)
    · rw [hρ₃H g hg]; exact hZI g hg
    · rw [hρ₃H _ (H.inv_mem hg)]; exact hZI _ (H.inv_mem hg)
  have hBΓ : ∀ g ∈ Γ, Bd (ρt g) (max 1 C₀) := fun g hg => by
    by_cases hgH : g ∈ H
    · exact (hBH g hgH).mono (le_max_left _ _)
    · have hgc : g * c ∈ H := flipΓ ok g hg c hcΓ hgH hcH
      have e : ρt g = ρt (g * c) * ρt c := by
        rw [← hρt _ (mul_mem hg hcΓ) _ hcΓ, mul_assoc, hcc, mul_one]
      rw [e]
      exact ((hBH _ hgc).mul hBC zero_le_one hC₀).mono (by rw [one_mul]; exact le_max_right _ _)
  have hC : 0 ≤ max 1 C₀ := le_max_of_le_left zero_le_one
  have hD2 := sg_neg_one_mul_self (p := p)
  have hρ₃u : (ρ₃ u).val = sg p (Ql p) (-1) := by rw [hρ₃H u huH]; exact hZu
  have hρ₃uu : ρ₃ u * ρ₃ u = 1 := Units.ext (by rw [Units.val_mul, hρ₃u, hD2, Units.val_one])
  have hu2 : ρt u * ρt u = 1 := by
    simp only [ρt, hsgnH u huH]
    rw [← emb_mul, th_one, hρ₃uu, mul_one, emb_one]
  have hc2 : ρt c * ρt c = 1 := by rw [← hρt c hcΓ c hcΓ, hcc, hρt1]
  have hpowv : ∀ m, ρt ((u * c) ^ (p ^ m)) = (ρt u * ρt c) ^ (p ^ m) := fun m => by
    rw [hom_pow ρt hρt1 hρt huc, hρt u huΓ c hcΓ]
  have hid : ∀ m, ρt u * ρt ((u * c) ^ (p ^ m)) * ρt u * ρt ((u * c) ^ (p ^ m)) = 1 := fun m => by
    rw [hpowv]; exact invol_pow hu2 hc2 _
  have hv1 : ρt u * ρt v * ρt u * ρt v = 1 :=
    lim_quad hC (hBΓ u huΓ) (hBΓ u huΓ) (hBΓ v hvΓ) (fun m => hBΓ _ (hoddv m).1.1) hclv
      (fun ε hε => ⟨0, fun m _ => by rw [hid m, sub_self]; intro i j; simp [hε.le]⟩)
  have hw : (u * c) * (u * c) ∈ CompositumGaloisStabilizer δ s F :=
    mem_Hp.2 ⟨flipΓ ok _ huc _ huc hucH hucH, (mem_galoisStabilizer.1 (mul_mem_galoisStabilizer_of_not_mem ok _ huc _ huc hucs hucs)).2⟩
  have hwN : IsNearIdentity (ρt ((u * c) * (u * c))) := by
    have hwH := Hp_le hw
    rw [hρtH _ hwH]
    refine IsNearIdentity.fromBlocks_diag ?_ (IsNearIdentity.transpose ?_)
    · rw [hρ₃H _ hwH]; exact hZN _ hw
    · rw [hρ₃H _ (H.inv_mem hwH)]; exact hZN _ ((CompositumGaloisStabilizer δ s F).inv_mem hw)
  have hv2 : ρt v * ρt v = 1 := by
    have h := lim_quad (B₁ := 1) (B₂ := 1) hC (Bd.one.mono (le_max_left _ _)) (Bd.one.mono (le_max_left _ _))
      (hBΓ v hvΓ) (fun m => hBΓ _ (hoddv m).1.1) hclv (by
        intro ε hε
        obtain ⟨M, hM⟩ := lim_pow hwN p LocalLiftingRing.norm_l ε hε
        refine ⟨M, fun m hm => ?_⟩
        have e : ρt ((u * c) ^ p ^ m) * ρt ((u * c) ^ p ^ m) = ρt ((u * c) * (u * c)) ^ p ^ m := by
          rw [← hρt _ (Γ.pow_mem huc _) _ (Γ.pow_mem huc _), ← (Commute.refl (u * c)).mul_pow,
            hom_pow ρt hρt1 hρt (mul_mem huc huc)]
        simp only [Matrix.mul_one, Matrix.one_mul]
        rw [e]; exact hM m hm)
    simpa using h
  set t₀ := u * v with ht₀def
  have ht₀Γ : t₀ ∈ Γ := mul_mem huΓ hvΓ
  have ht₀H : t₀ ∉ H := fun h => hvH (by
    have := H.mul_mem (H.inv_mem huH) h; rwa [ht₀def, ← mul_assoc, inv_mul_cancel, one_mul] at this)
  have ht₀s : t₀ s = s := by rw [AlgEquiv.mul_apply, hvs', map_neg, hus', neg_neg]
  have ht₀t : ρt t₀ = ρt u * ρt v := hρt u huΓ v hvΓ
  have ht₀sq : ρt t₀ * ρt t₀ = 1 := by rw [ht₀t]; simpa only [mul_assoc] using hv1
  have ht₀c : ρt u * ρt t₀ = ρt t₀ * ρt u := by
    rw [ht₀t, ← mul_assoc, hu2, one_mul]
    calc ρt v = ρt u * ρt v * ρt u * ρt v * ρt v := by rw [hv1, one_mul]
      _ = ρt u * ρt v * ρt u := by rw [mul_assoc _ (ρt v) (ρt v), hv2, mul_one]
  set A := ρ₃ t₀ with hAdef
  have hsgt : sgn H t₀ = -1 := hsgnH' t₀ ht₀H
  have hAA : A * inverseTranspose₆ A = 1 := by
    have h := ht₀sq
    simp only [ρt, hsgt] at h
    rw [← emb_mul, th_neg, show (-1 : ℤˣ) * -1 = 1 by decide] at h
    exact emb_one_inj h
  have hinvu : (ρ₃ u)⁻¹ = ρ₃ u := (mul_eq_one_iff_eq_inv.mp hρ₃uu).symm
  have hinvTu : inverseTranspose₆ (ρ₃ u) = ρ₃ u :=
    Units.ext (by rw [invTranspose_val_eq_transpose_inv, hinvu, hρ₃u]; simp [sg, Matrix.diagonal_transpose])
  have hAD : sg p (Ql p) (-1) * A.val = A.val * sg p (Ql p) (-1) := by
    have h := ht₀c
    simp only [ρt, hsgnH u huH, hsgt] at h
    rw [← emb_mul, ← emb_mul, th_one, th_neg, hinvTu, show (1 : ℤˣ) * -1 = -1 by decide,
      show (-1 : ℤˣ) * 1 = -1 by decide] at h
    have e := emb_neg_inj h
    calc sg p (Ql p) (-1) * A.val = (ρ₃ u).val * A.val := by rw [hρ₃u]
      _ = (ρ₃ u * A).val := (Units.val_mul _ _).symm
      _ = (A * ρ₃ u).val := by rw [e]
      _ = A.val * (ρ₃ u).val := Units.val_mul _ _
      _ = A.val * sg p (Ql p) (-1) := by rw [hρ₃u]
  set sb : Fin p → Bool := fun i => decide ((i : ℕ) ≤ p / 2) with hsb
  set dd : Fin p → Ql p := fun i => if (i : ℕ) ≤ p / 2 then 1 else -1 with hddef
  have hsgd : sg p (Ql p) (-1) = Matrix.diagonal dd := sg_neg_one_eq_diagonal
  have hdd : ∀ i j, sb i = sb j → dd i = dd j := fun i j h => by
    simp only [hsb, decide_eq_decide] at h
    simp only [hddef, h]
  have hdd1 : ∀ i, dd i = 1 ∨ dd i = -1 := fun i => by
    simp only [hddef]; split_ifs <;> simp
  have hABlk : Blk sb A.val := fun i j hij => by
    have e := congrFun (congrFun hAD i) j
    rw [hsgd, Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    have hne : dd i - dd j ≠ 0 := by
      simp only [hsb, ne_eq, decide_eq_decide] at hij
      simp only [hddef]
      by_cases hi : (i : ℕ) ≤ p / 2
      · rw [if_pos hi, if_neg (fun h => hij ⟨fun _ => h, fun _ => hi⟩)]; norm_num
      · rw [if_neg hi, if_pos (by by_contra h; exact hij ⟨fun h' => absurd h' hi, fun h' => absurd h' h⟩)]; norm_num
    have h0 : (dd i - dd j) * A.val i j = 0 := by linear_combination e
    exact (mul_eq_zero.1 h0).resolve_left hne
  have h1A : A.val * (A⁻¹).valᵀ = 1 := by
    have := congrArg Units.val hAA; rwa [Units.val_mul, invTranspose_val_eq_transpose_inv, Units.val_one] at this
  have h2A : (A⁻¹).valᵀ * A.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  have hAsym : A.valᵀ = A.val := by
    calc A.valᵀ = (A.val * (A⁻¹).valᵀ) * A.valᵀ := by rw [h1A, Matrix.one_mul]
      _ = A.val := by rw [Matrix.mul_assoc, h2A, Matrix.mul_one]
  have hAinv : A.val * (A⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hconjA : ∀ g ∈ H, (A⁻¹).val * (ρ₃ g).val * A.val = (ρ₃ (t₀⁻¹ * g * t₀)⁻¹).valᵀ ∧ t₀⁻¹ * g * t₀ ∈ H := by
    intro g hg
    have hh : t₀⁻¹ * g * t₀ ∈ H := by
      have := conj_mem ok (inv_mem ht₀Γ) hg; rwa [inv_inv] at this
    refine ⟨?_, hh⟩
    have e1 : ρ₃ (t₀ * (t₀⁻¹ * g * t₀)) = A * inverseTranspose₆ (ρ₃ (t₀⁻¹ * g * t₀)) := by
      rw [hρ₃ t₀ ht₀Γ _ (gal_adjoin_le_gal hh), hsgt, th_neg]
    have e2 : ρ₃ (g * t₀) = ρ₃ g * A := by rw [hρ₃ g (gal_adjoin_le_gal hg) t₀ ht₀Γ, hsgnH g hg, th_one]
    have e3 : t₀ * (t₀⁻¹ * g * t₀) = g * t₀ := by group
    have e4 : ρ₃ g * A = A * inverseTranspose₆ (ρ₃ (t₀⁻¹ * g * t₀)) := by rw [← e2, ← e3, e1]
    have e5 : A⁻¹ * ρ₃ g * A = inverseTranspose₆ (ρ₃ (t₀⁻¹ * g * t₀)) := by
      rw [mul_assoc, e4, ← mul_assoc, inv_mul_cancel, one_mul]
    have e6 := congrArg Units.val e5
    rw [Units.val_mul, Units.val_mul, invTranspose_val_eq_transpose_inv, hρ₃inv _ hh] at e6
    exact e6
  have ht₀s' : t₀⁻¹ s = s := by rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ht₀s]
  have hDA : sg p (Ql p) (-1) * (A⁻¹).val = (A⁻¹).val * sg p (Ql p) (-1) := by
    have : (A⁻¹).val * (sg p (Ql p) (-1) * A.val) * (A⁻¹).val = (A⁻¹).val * (A.val * sg p (Ql p) (-1)) * (A⁻¹).val := by
      rw [hAD]
    have hAinv' : (A⁻¹).val * A.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc sg p (Ql p) (-1) * (A⁻¹).val = (A⁻¹).val * (A.val * sg p (Ql p) (-1)) * (A⁻¹).val := by
          rw [← Matrix.mul_assoc, hAinv', Matrix.one_mul]
      _ = (A⁻¹).val * (sg p (Ql p) (-1) * A.val) * (A⁻¹).val := this.symm
      _ = (A⁻¹).val * sg p (Ql p) (-1) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hAinv, Matrix.mul_one]
  set P : Set (Matrix (Fin p) (Fin p) (Ql p)) := {w | (∃ g ∈ CompositumGaloisStabilizer δ s F, w = (ρ₃ g).val) ∨
    (∃ g ∈ H, g ∉ CompositumGaloisStabilizer δ s F ∧ w = sg p (Ql p) (-1) * (ρ₃ g).val)} with hPdef
  have hP : ∀ w ∈ P, IsNearIdentity w ∧ IsNearIdentity ((A⁻¹).val * w * A.val) := by
    rintro w (⟨g, hg, rfl⟩ | ⟨g, hg, hg', rfl⟩)
    · have hgH := Hp_le hg
      obtain ⟨e, hh⟩ := hconjA g hgH
      refine ⟨by rw [hρ₃H g hgH]; exact hZN g hg, ?_⟩
      rw [e]
      have hhp : (t₀⁻¹ * g * t₀)⁻¹ ∈ CompositumGaloisStabilizer δ s F := by
        refine (CompositumGaloisStabilizer δ s F).inv_mem (mem_Hp.2 ⟨hh, ?_⟩)
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ht₀s, (mem_Hp.1 hg).2, ht₀s']
      refine IsNearIdentity.transpose ?_
      rw [hρ₃H _ (Hp_le hhp)]; exact hZN _ hhp
    · obtain ⟨e, hh⟩ := hconjA g hg
      refine ⟨by rw [hρ₃H g hg]; exact hZD g hg hg', ?_⟩
      have e' : (A⁻¹).val * (sg p (Ql p) (-1) * (ρ₃ g).val) * A.val =
          sg p (Ql p) (-1) * ((A⁻¹).val * (ρ₃ g).val * A.val) := by
        rw [← Matrix.mul_assoc, ← hDA]; simp only [Matrix.mul_assoc]
      rw [e', e]
      have hhs : (t₀⁻¹ * g * t₀)⁻¹ ∉ CompositumGaloisStabilizer δ s F := fun h' => hg' (by
        have h2 := (mem_Hp.1 ((CompositumGaloisStabilizer δ s F).inv_mem h')).2
        rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ht₀s] at h2
        have h3 := congrArg t₀ h2
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, ht₀s] at h3
        exact mem_Hp.2 ⟨hg, h3⟩)
      have hN := hZD _ (H.inv_mem hh) hhs
      rw [← hρ₃H _ (H.inv_mem hh)] at hN
      set M := (ρ₃ (t₀⁻¹ * g * t₀)⁻¹).val
      have eT : sg p (Ql p) (-1) * Mᵀ = (M * sg p (Ql p) (-1))ᵀ := by
        rw [Matrix.transpose_mul, hsgd, Matrix.diagonal_transpose]
      have eM : M * sg p (Ql p) (-1) = sg p (Ql p) (-1) * (sg p (Ql p) (-1) * M) * sg p (Ql p) (-1) := by
        rw [← Matrix.mul_assoc, sg_neg_one_mul_self, Matrix.one_mul]
      rw [eT, eM]
      refine IsNearIdentity.transpose ?_
      rw [hsgd]; rw [hsgd] at hN
      exact IsNearIdentity.diag_conj hdd1 hN
  obtain ⟨Y, Y', hYY', hYb, hY'b, hYAY, hYP⟩ := ortho (norm_two_eq_one₂ hp2) sb A.val (A⁻¹).val hAinv hAsym hABlk P hP
  have hY'Y : Y' * Y = 1 := mul_eq_one_comm.mp hYY'
  let Z₄ : GL (Fin p) (Ql p) := ⟨Y', Y, hY'Y, hYY'⟩
  obtain ⟨E₄, hE₄, hEE₄, hYE⟩ := ext_field E hE Y Y'
  refine ⟨fun g => Z₄ * ρ₃ g * th (sgn H g) Z₄⁻¹, t₀, Z₄ * Z, E₄, hE₄, GHom.conj hsgn hρ₃ Z₄, ht₀Γ, ht₀H, ht₀s,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine Units.ext ?_
    simp only [hsgt, th_neg, Units.val_mul, invTranspose_val_eq_transpose_inv, inv_inv, Units.val_one]
    exact hYAY
  · intro g hg
    simp only [hsgnH g hg, th_one, hρ₃H g hg]
    group
  · intro g hg i j
    simp only [hsgnH g hg, th_one, Units.val_mul]
    have hR : ∀ i j, (ρ₃ g).val i j ∈ E₄ := fun i j => hEE₄ (by rw [hρ₃H g hg]; exact hZE g hg i j)
    exact mat_mem (mat_mem (fun i j => (hYE i j).2) hR) (fun i j => (hYE i j).1) i j
  · intro g hg
    have hgH := Hp_le hg
    simp only [hsgnH g hgH, th_one, Units.val_mul]
    exact hYP _ (Or.inl ⟨g, hg, rfl⟩)
  · intro g hg hg'
    simp only [hsgnH g hg, th_one, Units.val_mul]
    have hc' : sg p (Ql p) (-1) * Y' = Y' * sg p (Ql p) (-1) := by
      rw [hsgd]; exact blk_comm hY'b dd hdd
    have e : sg p (Ql p) (-1) * (Y' * (ρ₃ g).val * (Z₄⁻¹).val) = Y' * (sg p (Ql p) (-1) * (ρ₃ g).val) * Y := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc']; simp only [Matrix.mul_assoc]; rfl
    rw [e]
    exact hYP _ (Or.inr ⟨g, hg, hg', rfl⟩)
end stage4b
end ArtinGaloisProofs.SchurConjugationElimination
