import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.UnramifiedParameters
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_lev
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)
open ArtinGalois.Fam
open ArtinGalois.Fam.F8B_lev

variable {B : Base}

def Ram (D : Datum B) (w : RamanujanSelberg.Pl D.K) : Prop := ∀ x ∈ D.nn, Valued.v (baseToCompletion (D := D) w (x : D.F)) < 1

theorem mem_formSpace_self {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨h.2, h.1, Filter.Eventually.of_forall fun _ _ ha => ha⟩

theorem fwd (hDn : LevDn) (hSm : LocalComponentIsotypic) (hLLC : LocalCorrespondence.LLC) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ) (hCu : IsAlmostSphericalCuspForm φ)
    (h : HasLevelFixedVector D φ) : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1),
      ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsSum U 0 V → ∀ (u : (lf w).W) j,
        (∃ x ∈ D.nn, Valued.v (((ar (lf w) u : (lf w).Kˣ) : (lf w).K) - 1) ≤ Valued.v (baseToCompletion w (x : D.F))) →
        LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = 1 := by
  intro ar ε r hL w hw V U hP hS u j hu hd
  obtain ⟨ψ, hψ, hψ0, hfix⟩ := h
  obtain ⟨σ, hloc, hiso⟩ := hP
  have hn : 0 < D.N := Fin.pos j
  obtain ⟨y, hy0, hy⟩ := (hSm D.K D.N φ ψ w σ hn hCu hloc hψ hψ0).2 (Ucg w) (congruenceSet_subset_integralPoints w)
    (fun k hk g => hfix w hw k hk g)
  refine hDn hLLC ar ε r hL (lf w) D.N σ V U (LocalLevelIdealImage D w) (levSet w) hiso hS
    ⟨y, hy0, fun k hk => hy k (by rw [congruenceSet_eq]; exact hk)⟩ u j ?_ hd
  obtain ⟨x, hx, h⟩ := hu
  exact ⟨_, ⟨x, hx, rfl⟩, h⟩

theorem bwd (hUp : LevUp) (hSm : LocalComponentIsotypic) (hLLC : LocalCorrespondence.LLC) (hSMO : StrongMultiplicityOneHypothesis) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (hCu : IsAlmostSphericalCuspForm φ) (hTor : ∀ w, Toral w φ)
    (hR : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1),
      ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsSum U 0 V → ∀ (u : (lf w).W) j,
        (∃ x ∈ D.nn, Valued.v (((ar (lf w) u : (lf w).Kˣ) : (lf w).K) - 1) ≤ Valued.v (baseToCompletion w (x : D.F))) →
        LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = 1) : HasLevelFixedVector D φ := by
  rcases Nat.eq_zero_or_pos D.N with hn | hn
  · refine ⟨φ, mem_formSpace_self hCu, hCu.1.ne, fun w _ k _ g => ?_⟩
    have : k = 1 := Units.ext (Matrix.ext fun i _ => absurd i.2 (by omega))
    rw [this, map_one, mul_one]
  obtain ⟨ar, ε, r, hL⟩ := hLLC.2.2.1
  obtain ⟨ψ0, hψ0, hCu0, hsat⟩ := (hSMO D.K D.N φ hn hCu).2.2
  have hunr : ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ Ram D w → ∀ k ∈ Ucg w, ∀ g, ψ0 (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ0 g := by
    intro w hw hnr k hk g
    obtain ⟨V, hV⟩ := ((hSMO D.K D.N φ hn hCu).1 ar ε r hL w).1
    obtain ⟨U, hU⟩ := hTor w ar ε r hL V hV
    simp only [Ram, not_forall, not_lt] at hnr
    obtain ⟨x, hx, hx1⟩ := hnr
    have htriv : ∀ (u : (lf w).W) i, LocalCorrespondence.LF.deg u = 0 → (U i).ρ u 0 0 = 1 := fun u i hu =>
      hR ar ε r hL w hw V U hV hU u i ⟨x, hx, (deg0_le hL.1 _ u hu).trans hx1⟩ hu
    have hVu := unr_of hU htriv
    obtain ⟨Φ0, hΦ0⟩ := (hLLC.2.1.1 (lf w)).2.2
    have hsa : SatAt w φ (V.ρ Φ0).charpoly.roots :=
      (((hSMO D.K D.N φ hn hCu).1 ar ε r hL w).2.2 V _ hV).2 ⟨hVu, fun Φ hΦ => by rw [rho_eq hVu hΦ0 hΦ]⟩
    exact (hsat w _ hsa).2.1 k (congruenceSet_subset_integralPoints w hk) g
  have key : ∀ T : Finset (RamanujanSelberg.Pl D.K), (∀ w ∈ T, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w ∧ Ram D w) →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (¬ Ram D w ∨ w ∈ T) →
        ∀ k ∈ Ucg w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨ψ0, hψ0, hCu0.1.ne, fun w hw h => hunr w hw (h.resolve_right (Finset.notMem_empty w))⟩
    | insert w T hwT ih =>
      intro hT
      obtain ⟨ψ, hψ, hψn, hfix⟩ := ih fun w' hw' => hT w' (Finset.mem_insert_of_mem hw')
      obtain ⟨hw, hram⟩ := hT w (Finset.mem_insert_self w T)
      obtain ⟨σ, hloc⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.loc_ex hn φ hCu.1 hCu.2 w
      have hP : ArtinGalois.Aut.HasFiniteLocalParameter r w φ (r _ D.N σ) := ⟨σ, hloc, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_refl _⟩
      obtain ⟨U, hU⟩ := hTor w ar ε r hL _ hP
      have htr : Triv ar U (LocalLevelIdealImage D w) := fun u i hu hd => by
        obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hu
        exact hR ar ε r hL w hw _ U hP hU u i ⟨x, hx, h⟩ hd
      obtain ⟨y, hy0, hy⟩ := hUp hLLC ar ε r hL (lf w) D.N σ _ U (LocalLevelIdealImage D w) (levSet w)
        (by rintro _ ⟨x, hx, rfl⟩; exact hram x hx) (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_refl _) hU htr
      let S : ∀ w' : RamanujanSelberg.Pl D.K, Set (GL (Fin D.N) (w'.adicCompletion D.K)) := fun w' =>
        if D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' ∧ (¬ Ram D w' ∨ w' ∈ T) then Ucg w' else ∅
      have hSK : ∀ w', S w' ⊆ RamanujanSelberg.KO w' D.N := fun w' => by
        simp only [S]
        split_ifs
        · exact congruenceSet_subset_integralPoints w'
        · exact Set.empty_subset _
      have hSf : ∀ w', w' ≠ w → ∀ k ∈ S w', ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w' k) = ψ g := fun w' _ k hk g => by
        simp only [S] at hk
        split_ifs at hk with hc
        · exact hfix w' hc.1 hc.2 k hk g
        · exact absurd hk (Set.notMem_empty k)
      obtain ⟨j, hjinj, hjeq, hjS⟩ := (hSm D.K D.N φ ψ w σ hn hCu hloc hψ hψn).1 S hSK hSf
      refine ⟨j y, (hjS y).1, fun h0 => hy0 (hjinj (h0.trans (map_zero j).symm)), fun w' hw' hc k hk g => ?_⟩
      rcases eq_or_ne w' w with rfl | hww
      · rw [← hjeq k y g, hy k (by rw [congruenceSet_eq] at hk; exact hk)]
      · have hc' : ¬ Ram D w' ∨ w' ∈ T := hc.imp_right fun h => (Finset.mem_insert.1 h).resolve_left hww
        have hkS : k ∈ S w' := by
          simp only [S]
          rw [if_pos ⟨hw', hc'⟩]
          exact hk
        exact (hjS y).2 w' hww k hkS g
  have hfin : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w ∧ Ram D w}.Finite :=
    (ram_finite (D := D)).subset fun w hw => hw.2
  obtain ⟨ψ, hψ, hψn, hfix⟩ := key hfin.toFinset fun w hw => (Set.Finite.mem_toFinset hfin).1 hw
  refine ⟨ψ, hψ, hψn, fun w hw k hk g => hfix w hw ?_ k hk g⟩
  by_cases h : Ram D w
  · exact Or.inr ((Set.Finite.mem_toFinset hfin).2 ⟨hw, h⟩)
  · exact Or.inl h

end ArtinGaloisProofs.F8B_lev

theorem ArtinGalois.Fam.F8B_lev.n_join_holds : ArtinGalois.Fam.F8B_lev.N_join := by
  unfold ArtinGalois.Fam.F8B_lev.N_join ArtinGalois.Fam.N_InLev ArtinGalois.Fam.InLev
  intro hDn hUp hSm hLLC hSMO B D φ hCu _ hTor
  exact ⟨ArtinGaloisProofs.F8B_lev.fwd hDn hSm hLLC D φ hCu, ArtinGaloisProofs.F8B_lev.bwd hUp hSm hLLC hSMO D φ hCu hTor⟩
