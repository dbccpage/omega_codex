import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.LocalConditions

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem psiAll (hB : LemmaB1_1) (hCh : CharactersWithLocalConditions.Chebotarev) (hNT : NontrivLoc) : PsiAll := by
  intro F W Ω hfdF hfdW hFW hSW hΩ t ht htΩ
  obtain ⟨⟨hFΩ, hSΩ, hTΩ, hPΩ, hdis⟩, hfdΩ⟩ := hΩ
  obtain ⟨hFF', hfd', hl, hZ, hdist⟩ := ht
  have hTF' : TotReal t.F' := fun c hc x hx => hTΩ c hc x (htΩ hx)
  have hNF : NumberField t.F' := { to_charZero := inferInstance, to_finiteDimensional := hfd' }
  have hfdN : FiniteDimensional ℚ (Ω ⊔ W : Fld) := inferInstance
  have hSN : Stab F (Ω ⊔ W) := Stab_sup hSΩ hSW
  have hNF' : Gal (Ω ⊔ W) ≤ Gal t.F' := Gal_anti (htΩ.trans le_sup_left)
  have hNW : Gal (Ω ⊔ W) ≤ Gal W := Gal_anti le_sup_right
  set B0 : Finset ℕ := t.Z.image pOf with hB0
  have hB0p : ∀ p ∈ B0, p.Prime := by
    intro p hp
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hp
    exact (pOf_spec (hZ P hP).1).1
  obtain ⟨P0, hP0m, hP0B, χ0, hχ0, g0, hg0, hyp408⟩ := hNT t.F' hfd' hTF' t.l hl B0 hB0p
  set B : Finset ℕ := insert (pOf P0) B0 with hBdef
  have hBp : ∀ p ∈ B, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (pOf_spec hP0m).1
    · exact hB0p p hp
  have hZB : ∀ P ∈ t.Z, pOf P ∈ B := fun P hP => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)
  have hP0Z : P0 ∉ t.Z := fun h => hP0B _ (Finset.mem_image_of_mem _ h) (pOf_spec hP0m).2
  obtain ⟨gs, hgsF, hgs⟩ := exists_reps F (Ω ⊔ W)
  have hch : ∀ g' ∈ gs, ∃ (P : Ideal Zb) (φ : AbsGaloisRat), P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ φ ∈ DecompositionGroupAt P ∧
      φ ∈ Gal Ω ∧ ∀ x ∈ W, φ x = g' x := by
    intro g' hg'
    obtain ⟨h, hh, hhW⟩ := surj hFΩ hSW hdis g' (hgsF g' hg')
    have hGal : CharactersWithLocalConditions.GalOver F (Ω ⊔ W) := ⟨hFΩ.trans le_sup_left, fun g hg k hk => Gal_conj hSN hg hk⟩
    obtain ⟨P, hPm, hPB, -, φ, hfr, hφ⟩ := hCh F (Ω ⊔ W) hfdN hGal h (Gal_anti hFΩ hh) B hBp
    have hφN : ∀ x ∈ (Ω ⊔ W : Fld), φ x = h x := by
      intro x hx
      have h1 := mem_Gal.mp hφ x hx
      calc φ x = φ ((φ⁻¹ * h) x) := by rw [h1]
        _ = h x := by rw [AlgEquiv.mul_apply]; exact AlgEquiv.apply_symm_apply φ (h x)
    refine ⟨P, φ, hPm, hPB, frob_dec' hPm hfr.2, mem_Gal.mpr fun x hx => ?_, fun x hx => ?_⟩
    · rw [hφN x ((le_sup_left : Ω ≤ Ω ⊔ W) hx)]; exact mem_Gal.mp hh x hx
    · rw [hφN x ((le_sup_right : W ≤ Ω ⊔ W) hx), hhW x hx]
  choose! Pf φf hPf using hch
  set S : Finset (Ideal Zb) := (gs ×ˢ gs).image fun q => q.2⁻¹ • Pf q.1 with hSdef
  have hSm : ∀ Q ∈ S, Q.IsMaximal ∧ ∀ p ∈ B, (p : Zb) ∉ Q := by
    intro Q hQ
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hQ
    have ha := (Finset.mem_product.mp hab).1
    exact ⟨smul_isMaximal (hPf a ha).1 _, fun p hp => natCast_notMem_smul ((hPf a ha).2.1 p hp) _⟩
  obtain ⟨hSr1, hSr2, hSr3⟩ := placeReps_spec t.F' S
  set Sr := placeReps t.F' S with hSrdef
  have hSrZ : ∀ Q ∈ Sr, Q ∉ t.Z := fun Q hQ hQZ =>
    (hSm Q (hSr1 Q hQ)).2 _ (hZB Q hQZ) (pOf_spec (hZ Q hQZ).1).2
  have hSr0 : ∀ Q ∈ Sr, Q ≠ P0 := fun Q hQ h =>
    (hSm Q (hSr1 Q hQ)).2 _ (Finset.mem_insert_self _ _) (h ▸ (pOf_spec hP0m).2)
  set RR : Finset (Qb →+* ℂ) := Finset.univ.image (extEmb t.F') with hRR
  set Zf : Finset (Ideal Zb) := t.Z ∪ {P0} ∪ Sr with hZf
  set Z1 : Finset PlaceOfAlgebraicClosure := Zf.image Sum.inl ∪ RR.image Sum.inr with hZ1
  let cv : PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod t.l := fun v => match v with
    | Sum.inl P => if P ∈ t.Z then t.χ P else if P = P0 then χ0 else fun _ => 0
    | Sum.inr _ => fun _ => 0
  have hZfm : ∀ P ∈ Zf, P.IsMaximal := by
    intro P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · rcases Finset.mem_union.mp hP with hP | hP
      · exact (hZ P hP).1
      · rw [Finset.mem_singleton.mp hP]; exact hP0m
    · exact (hSm P (hSr1 P hP)).1
  have hsep : ∀ P Q : Ideal Zb, ∀ p : ℕ, (p : Zb) ∈ P → (p : Zb) ∉ Q → ¬ LieOverSamePlace t.F' P Q ∧ ¬ LieOverSamePlace t.F' Q P :=
    fun P Q p h1 h2 => ⟨not_samePl h1 h2, fun h => not_samePl (F' := t.F') h1 h2 h.symm⟩
  have hZfd : ∀ P ∈ Zf, ∀ P' ∈ Zf, LieOverSamePlace t.F' P P' → P = P' := by
    intro P hP P' hP' h
    rcases Finset.mem_union.mp hP with hP | hP <;> rcases Finset.mem_union.mp hP' with hP' | hP'
    · rcases Finset.mem_union.mp hP with hP | hP <;> rcases Finset.mem_union.mp hP' with hP' | hP'
      · exact hdist P hP P' hP' h
      · rw [Finset.mem_singleton.mp hP'] at h ⊢
        exact absurd h (hsep P P0 _ (pOf_spec (hZ P hP).1).2 (hP0B _ (Finset.mem_image_of_mem _ hP))).1
      · rw [Finset.mem_singleton.mp hP] at h ⊢
        exact absurd h (hsep P' P0 _ (pOf_spec (hZ P' hP').1).2 (hP0B _ (Finset.mem_image_of_mem _ hP'))).2
      · rw [Finset.mem_singleton.mp hP, Finset.mem_singleton.mp hP']
    · rcases Finset.mem_union.mp hP with hP | hP
      · exact absurd h (hsep P P' _ (pOf_spec (hZ P hP).1).2 ((hSm P' (hSr1 P' hP')).2 _ (hZB P hP))).1
      · rw [Finset.mem_singleton.mp hP] at h
        exact absurd h (hsep P0 P' _ (pOf_spec hP0m).2
          ((hSm P' (hSr1 P' hP')).2 _ (Finset.mem_insert_self _ _))).1
    · rcases Finset.mem_union.mp hP' with hP' | hP'
      · exact absurd h (hsep P' P _ (pOf_spec (hZ P' hP').1).2 ((hSm P (hSr1 P hP)).2 _ (hZB P' hP'))).2
      · rw [Finset.mem_singleton.mp hP'] at h
        exact absurd h (hsep P0 P _ (pOf_spec hP0m).2
          ((hSm P (hSr1 P hP)).2 _ (Finset.mem_insert_self _ _))).2
    · exact hSr2 P hP P' hP' h
  have hRRd : ∀ φ ∈ RR, ∀ φ' ∈ RR, IsSamePlace t.F' (Sum.inr φ) (Sum.inr φ') → φ = φ' := by
    intro φ hφ φ' hφ' h
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hφ
    obtain ⟨σ', -, rfl⟩ := Finset.mem_image.mp hφ'
    have hag : ∀ x ∈ t.F', extEmb t.F' σ x = extEmb t.F' σ' x := by
      intro x hx
      rcases h with h | h
      · exact h x hx
      · rw [h x hx, real_on hTF' _ x hx]
    have : σ = σ' := by
      ext y
      rw [← extEmb_spec t.F' σ y, ← extEmb_spec t.F' σ' y]
      exact hag y y.2
    rw [this]
  have hZ1d : ∀ v ∈ Z1, ∀ v' ∈ Z1, IsSamePlace t.F' v v' → v = v' := by
    intro v hv v' hv' h
    rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hv' with hv' | hv'
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hv'
      rw [hZfd P hP P' hP' h]
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨φ', hφ', rfl⟩ := Finset.mem_image.mp hv'
      exact h.elim
    · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hv'
      exact h.elim
    · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨φ', hφ', rfl⟩ := Finset.mem_image.mp hv'
      rw [hRRd φ hφ φ' hφ' h]
  have hZ1m : ∀ v ∈ Z1, ∀ P, v = Sum.inl P → P.IsMaximal := by
    intro v hv P hvP
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hv
      exact Sum.inl.inj hvP ▸ hZfm Q hQ
    · obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hv
      cases hvP
  have hloc1 : ∀ v ∈ Z1, (∀ a ∈ DecompositionGroupAt₂ t.F' v, ∀ b ∈ DecompositionGroupAt₂ t.F' v, cv v (a * b) = cv v a + cv v b) ∧
      ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ DecompositionGroupAt₂ t.F' v, ∀ h ∈ DecompositionGroupAt₂ t.F' v ⊓ Gal F1, cv v (a * h) = cv v a := by
    intro v hv
    rcases v with P | φ
    · have hcvP : cv (Sum.inl P) = if P ∈ t.Z then t.χ P else if P = P0 then χ0 else fun _ => 0 := rfl
      rw [hcvP]
      by_cases h1 : P ∈ t.Z
      · rw [if_pos h1]
        obtain ⟨ha, hc⟩ := (hZ P h1).2
        exact ⟨ha, hc⟩
      · rw [if_neg h1]
        by_cases h2 : P = P0
        · rw [if_pos h2]
          subst h2
          exact ⟨hχ0.1, hχ0.2⟩
        · rw [if_neg h2]
          exact zero_loc t.F' t.l _
    · have hcvφ : cv (Sum.inr φ) = fun _ => 0 := rfl
      rw [hcvφ]
      exact zero_loc t.F' t.l _
  obtain ⟨ψ, hadd, hcont, hψloc⟩ := exists_character_restrict_eq_local hB hfd' hl Z1 cv hZ1m hZ1d (fun v hv => (hloc1 v hv).1)
    (fun v hv => (hloc1 v hv).2)
  have hmemP : ∀ P ∈ Zf, Sum.inl P ∈ Z1 := fun P hP => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP)
  have hzero : ∀ R ∈ Sr, ∀ y ∈ DecompositionGroupAt R ⊓ Gal t.F', ψ y = 0 := by
    intro R hR y hy
    have := hψloc (Sum.inl R) (hmemP R (Finset.mem_union_right _ hR)) y hy
    rw [this]
    show (if R ∈ t.Z then t.χ R else if R = P0 then χ0 else fun _ => 0) y = 0
    rw [if_neg (hSrZ R hR), if_neg (hSr0 R hR)]
  have hzeroS : ∀ Q ∈ S, ∀ y ∈ DecompositionGroupAt Q ⊓ Gal t.F', ψ y = 0 := by
    intro Q hQ
    obtain ⟨R, hR, hQR⟩ := hSr3 Q hQ
    obtain ⟨a, ha, hQa⟩ := trans_primes (hSm R (hSr1 R hR)).1.isPrime (hSm Q hQ).1.isPrime hQR
    exact sol_move (χ := fun _ => 0) ha hQa hadd (fun y hy => hzero R hR y hy)
  refine ⟨ψ, hadd, hcont, ?_, ?_, ⟨g0, (Subgroup.mem_inf.mp hg0).2, ?_⟩, ?_⟩
  ·
    intro c hc
    obtain ⟨φc, hφc⟩ := hc
    set σ : t.F' →+* ℂ := φc.comp (algebraMap t.F' Qb)
    have hag : ∀ x ∈ t.F', φc x = extEmb t.F' σ x := by
      intro x hx
      have := extEmb_spec t.F' σ ⟨x, hx⟩
      rw [this]; rfl
    obtain ⟨τ, hτ, hτc⟩ := cc_conj hφc hag
    have hcF : c ∈ Gal t.F' := mem_Gal.mpr (hTF' c ⟨φc, hφc⟩)
    have hmem : Sum.inr (extEmb t.F' σ) ∈ Z1 :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
    have hin : ccOf (extEmb t.F' σ) ∈ DecompositionGroupAt₂ t.F' (Sum.inr (extEmb t.F' σ)) :=
      Subgroup.mem_inf.mpr ⟨Subgroup.mem_zpowers _, hτc ▸ mul_mem (mul_mem hτ hcF) (inv_mem hτ)⟩
    have h0 := hψloc _ hmem _ hin
    rw [← hτc, add_conj hadd hτ hcF] at h0
    exact h0
  ·
    intro g hg
    obtain ⟨g', hg', hgN⟩ := hgs g hg
    obtain ⟨-, -, hφD, hφΩ, hφW⟩ := hPf g' hg'
    refine ⟨φf g', hφΩ, fun x hx => ?_, fun g'' hg'' => ?_⟩
    · have h1 : (g'⁻¹ * g) x = x := mem_Gal.mp (hNW hgN) x hx
      rw [hφW x hx]
      calc g' x = g' ((g'⁻¹ * g) x) := by rw [h1]
        _ = g x := by rw [AlgEquiv.mul_apply]; exact AlgEquiv.apply_symm_apply g' (g x)
    · obtain ⟨b, hb, hbN⟩ := hgs g'' hg''
      have hQ : b⁻¹ • Pf g' ∈ S := Finset.mem_image.mpr ⟨(g', b), Finset.mem_product.mpr ⟨hg', hb⟩, rfl⟩
      have hx0D : b⁻¹ * φf g' * b ∈ DecompositionGroupAt (b⁻¹ • Pf g') := by
        have := Dec_conj (a := b⁻¹) (R := Pf g') hφD
        simpa using this
      have hx0F : b⁻¹ * φf g' * b ∈ Gal t.F' := Gal_anti htΩ (Gal_conj' hSΩ (hgsF b hb) hφΩ)
      have h0 := hzeroS _ hQ _ (Subgroup.mem_inf.mpr ⟨hx0D, hx0F⟩)
      have hu : (b⁻¹ * g'')⁻¹ ∈ Gal t.F' := inv_mem (hNF' hbN)
      have hc := add_conj hadd hu hx0F
      have heq : g''⁻¹ * φf g' * g'' = (b⁻¹ * g'')⁻¹ * (b⁻¹ * φf g' * b) * (b⁻¹ * g'')⁻¹⁻¹ := by group
      rw [heq, hc, h0]
  ·
    have := hψloc (Sum.inl P0) (hmemP P0 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
      g0 hg0
    rw [this]
    show (if P0 ∈ t.Z then t.χ P0 else if P0 = P0 then χ0 else fun _ => 0) g0 ≠ 0
    rw [if_neg hP0Z, if_pos rfl]
    exact hyp408
  ·
    intro P hP g hg
    have := hψloc (Sum.inl P) (hmemP P (Finset.mem_union_left _ (Finset.mem_union_left _ hP))) g hg
    rw [this]
    show (if P ∈ t.Z then t.χ P else if P = P0 then χ0 else fun _ => 0) g = t.χ P g
    rw [if_pos hP]

end ArtinGaloisProofs.b1_omega
