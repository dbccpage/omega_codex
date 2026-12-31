import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrinciple.HasseNormTheorem
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.B3has2
open Matrix ArtinGalois.Data DworkFamily.St

theorem two_A1 : ∀ x : A1, (2 : ℕ) • x = 0 := by decide

theorem back (F : Fld) [FiniteDimensional ℚ F] (z : AbsGaloisRat → AbsGaloisRat → A1)
    (h : ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 ArtinSoluble.Brauer.act (Gal F) (fun a b => io (cz (Gal F) z a b))) :
    IsContinuousTwoCoboundary (d := 1) (fun _ => 1) (Gal F) z := by
  classical
  obtain ⟨u, hu, e⟩ := h
  have h2 : ∀ a ∈ Gal F, ∀ b ∈ Gal F, (2 : ℕ) • u (a * b) = a • ((2 : ℕ) • u b) + (2 : ℕ) • u a := by
    intro a ha b hb
    have := congrArg ((2 : ℕ) • ·) (e a ha b hb)
    simp only [ArtinSoluble.PoitouTate₃.d1, ArtinSoluble.Brauer.act_apply, nsmul_add, nsmul_sub, ← map_nsmul, two_A1, map_zero] at this
    have e2 : (2 : ℕ) • (a • u b) = a • ((2 : ℕ) • u b) := by
      rw [← ArtinSoluble.Brauer.act_apply, ← ArtinSoluble.Brauer.act_apply, map_nsmul]
    rw [e2] at this
    rw [eq_comm, ← sub_eq_zero]
    rw [this]; abel
  obtain ⟨m, hm⟩ := ArtinSoluble.Brauer.hilbert90 (H := Gal F) (hu.comp ((2 : ℕ) • ·)) h2
  obtain ⟨r, hr⟩ := ArtinSoluble.Brauer.Gm.exists_div two_pos m
  set u' : AbsGaloisRat → ArtinSoluble.Brauer.Gm := fun g => u g - (g • r - r) with hu'
  have hsm : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 u' := hu.comp₂ (ArtinSoluble.Brauer.Gm.sm r) (fun x t => x - (t - r))
  have h2' : ∀ g ∈ Gal F, (2 : ℕ) • u' g = 0 := fun g hg => by
    simp only [hu', nsmul_sub, hm g hg, ← hr]
    rw [← ArtinSoluble.Brauer.act_apply, map_nsmul, ArtinSoluble.Brauer.act_apply]; abel
  have hval : ∀ g ∈ Gal F, (u' g).val = 1 ∨ (u' g).val = -1 := fun g hg => by
    have := congrArg ArtinSoluble.Brauer.Gm.val (h2' g hg)
    rw [ArtinSoluble.Brauer.Gm.val_nsmul, ArtinSoluble.Brauer.Gm.val_zero] at this
    have h3 : ((u' g).val - 1) * ((u' g).val + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left; linear_combination h4
    · right; linear_combination h4
  set y : AbsGaloisRat → A1 := fun g _ => if (u' g).val = 1 then 0 else 1 with hyd
  have hio : ∀ g ∈ Gal F, io (y g) = u' g := fun g hg => by
    ext
    rw [signEmbedding_val]
    simp only [hyd]
    by_cases h1 : (u' g).val = 1
    · simp [h1]
    · simp only [if_neg h1]
      rcases hval g hg with h5 | h5
      · exact absurd h5 h1
      · simp [h5]
  have hfix : ∀ g (m : A1), g • io m = io m := fun g m => by
    rw [← ArtinSoluble.Brauer.act_apply, ← signEmbedding_equivariant, tw_two]
  have hd : ∀ a ∈ Gal F, ∀ b ∈ Gal F, io (z a b) = io (y b - y (a * b) + y a) := fun a ha b hb => by
    have := e a ha b hb
    simp only [cz, if_pos (And.intro ha hb)] at this
    have fixb := hfix a (y b)
    rw [hio b hb] at fixb
    simp only [hu'] at fixb
    rw [smul_sub, smul_sub, ← mul_smul] at fixb
    have hab : a • u b = u b - (b • r - r) + ((a * b) • r - a • r) := by rw [← fixb]; abel
    rw [this, map_add, map_sub, hio b hb, hio _ ((Gal F).mul_mem ha hb), hio a ha]
    simp only [ArtinSoluble.PoitouTate₃.d1, ArtinSoluble.Brauer.act_apply, hu']
    rw [hab]; abel
  have hsy : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 y := hsm.comp fun w => (fun _ => if w.val = 1 then 0 else 1 : A1)
  obtain ⟨N, hN⟩ := hsy
  obtain ⟨K, hK, hKN⟩ := ArtinGaloisProofs.RestrictionInjectiveH2.exists_fld N.isOpen
  refine ⟨y, ⟨K, hK, fun a _ h hh => hN a h (by have h' := hh.2; rw [hKN] at h'; exact h')⟩, fun a ha b hb => ?_⟩
  rw [signEmbedding_injective (hd a ha b hb), one_mulVec]

theorem main (F : Fld) [FiniteDimensional ℚ F] (z : AbsGaloisRat → AbsGaloisRat → A1) (hz : IsContinuousTwoCocycle (d := 1) (fun _ => 1) F z)
    (hloc : ∀ v : PlaceOfAlgebraicClosure, (∀ P, v = .inl P → P.IsMaximal) → IsContinuousTwoCoboundary (d := 1) (fun _ => 1) (DecompositionGroupAt₂ F v) z) :
    IsContinuousTwoCoboundary (d := 1) (fun _ => 1) (Gal F) z := by
  have hf : ∀ (H : Subgroup AbsGaloisRat), ∀ g ∈ H, ∀ m, io (ArtinSoluble.PoitouTate₃.tw (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter 2) A1 g m) = ArtinSoluble.Brauer.act g (io m) :=
    fun _ g _ m => signEmbedding_equivariant g m
  have zG : ArtinSoluble.PoitouTate₃.Z2 ArtinSoluble.Brauer.act (Gal F) (fun a b => io (cz (Gal F) z a b)) :=
    (isTwoCocycle_transferCochain F z hz _ le_rfl).map io (hf _)
  have hfin : ∀ P : Ideal Zb, P.IsMaximal → IsContinuousTwoCoboundary (d := 1) (fun _ => 1) (DecompositionGroupAt P ⊓ Gal F) z :=
    fun P hP => hloc (.inl P) (fun P' e => Sum.inl_injective e ▸ hP)
  have b1 : ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 ArtinSoluble.Brauer.act (isChar (Gal F)).ker (fun a b => io (cz (Gal F) z a b)) :=
    (step1 F z hz hfin).map io (hf _)
  obtain ⟨a, fa, coh⟩ := (isChar (Gal F)).exists_sym zG b1
  have o : ArtinSoluble.Brauer.Ok (Gal F) chi a := ⟨ArtinGaloisProofs.RestrictionInjectiveH2.isOpen_gal F, isChar _, fa⟩
  obtain ⟨n, σ, y⟩ := (isChar (Gal F)).exists_gen
  have hsym : ∀ D : Subgroup AbsGaloisRat, D ≤ Gal F → ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 ArtinSoluble.Brauer.act D (fun a b => io (cz (Gal F) z a b)) →
      ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 ArtinSoluble.Brauer.act D (ArtinSoluble.Brauer.sym chi a) := fun D hD hb =>
    ArtinSoluble.Brauer.Coh.bd (ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2.mono (ArtinSoluble.Brauer.Coh.symm coh) hD) hb
  have h0 : ∀ v, ArtinSoluble.Brauer.Artin.s (Gal F) v chi a = 0 := fun v =>
    (ArtinSoluble.Brauer.Symbols.eq_zero ArtinSoluble.Brauer.Artin.symbols o).2 (hsym _ inf_le_right
      ((isCoboundary_transferCochain F z (v.D ⊓ Gal F) (DecompositionGroupAt v.ideal ⊓ Gal F)
        (fun g hg => Subgroup.mem_inf.2 ⟨ArtinGaloisProofs.RestrictionInjectiveH2.mem_dec (Subgroup.mem_inf.1 hg).1, (Subgroup.mem_inf.1 hg).2⟩) inf_le_right
        (hfin v.ideal v.isMaximal)).map io (hf _)))
  have hr : ∀ (φ : Qb →+* ℂ) (c : AbsGaloisRat), (∀ w, φ (c w) = starRingEnd ℂ (φ w)) → c ∈ Gal F → chi c ≠ 0 →
      ∃ b : ArtinSoluble.Brauer.Gm, b + c • b = a := by
    intro φ c hc hcG hχ
    have hcc : ccOf φ = c := by
      have spec : ∀ w, φ (ccOf φ w) = star (φ w) :=
        Classical.epsilon_spec (p := fun c : AbsGaloisRat => ∀ w, φ (c w) = star (φ w)) ⟨c, fun w => hc w⟩
      ext w; exact φ.injective ((spec w).trans (hc w).symm)
    have hD := hloc (.inr φ) (fun P e => absurd e Sum.inr_ne_inl)
    have bD : ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 ArtinSoluble.Brauer.act (Subgroup.zpowers c ⊓ Gal F) (fun a b => io (cz (Gal F) z a b)) :=
      (isCoboundary_transferCochain F z _ _ le_rfl inf_le_right (by rw [← hcc]; exact hD)).map io (hf _)
    have bs := hsym _ inf_le_right bD
    have gen : ArtinSoluble.Brauer.Gen (Subgroup.zpowers c ⊓ Gal F) chi 2 c :=
      ⟨isChar _, two_pos, Subgroup.mem_inf.2 ⟨Subgroup.mem_zpowers c, hcG⟩, chi_ne c hχ, fun g _ => two_chi g⟩
    obtain ⟨b, -, hb⟩ := (gen.bd_iff (fa.mono inf_le_right)).1 bs
    exact ⟨b, by simpa [Finset.sum_range_succ] using hb⟩
  exact back F z (ArtinSoluble.Brauer.Coh.bd coh ((y.bd_iff fa).2 (hasseR o y h0 hr)))

end ArtinGaloisProofs.B3has2
