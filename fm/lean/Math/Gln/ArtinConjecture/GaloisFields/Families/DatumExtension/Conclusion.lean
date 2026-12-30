import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.ReindexingInverse
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt IsFrob)
open ArtinGalois.Fam (PlaceLiesAbove Lies Base Datum)
noncomputable section
namespace ArtinGaloisProofs.DatumExtensionRelation

theorem sup_eq_aux {α : Type} [Lattice α] {x a b c : α} (h : a ≤ b) : x ⊔ b ⊔ c = (x ⊔ a ⊔ c) ⊔ b := by
  apply le_antisymm
  · exact sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right)
      (le_sup_right.trans le_sup_left)
  · exact sup_le (sup_le (sup_le (le_sup_left.trans le_sup_left) (h.trans (le_sup_right.trans le_sup_left)))
      le_sup_right) (le_sup_right.trans le_sup_left)

end ArtinGaloisProofs.DatumExtensionRelation

open ArtinGaloisProofs.DatumExtensionRelation in
theorem ArtinGaloisProofs.rks_one.join_holds : ArtinGaloisProofs.rks_one.Join := by
  unfold ArtinGaloisProofs.rks_one.Join ArtinGaloisProofs.rk_sk.OneDatumEv
  intro hSp hPl hLv hFr hRe hPE B Δ D₀ A₀ hGr hF0 F' hG
  have hGr' := hGr
  obtain ⟨hDat, hyp151, -⟩ := hGr'
  obtain ⟨-, a2, a3, a4, a5, a6, a7, a8, g, hg, hev⟩ := hDat
  have hFF : D₀.F ≤ F' := by rw [hF0]; exact ArtinGaloisProofs.F0_join.ground_le hG
  have fd0 : FiniteDimensional ℚ Δ.d9.F := by
    have : FiniteDimensional ℚ D₀.F := inferInstance
    rw [hF0] at this
    exact this
  haveI : FiniteDimensional ℚ F' := fd_ground hG
  haveI : NumberField F' := ⟨⟩
  have hΩ := Δ.d10.hΩ
  have hFΩ : F' ≤ Δ.d10.Ω := ArtinGaloisProofs.F0_join.le_of_ground hΩ.1 hG
  have hTR : ArtinGalois.Data.TotReal F' := fun c hc x hx => hΩ.2.2.1 c hc x (hFΩ hx)
  haveI : IsTotallyReal F' := isTotallyReal_of_totReal F' hTR
  have hG1 := hSp B Δ D₀ A₀ hGr hF0 F' hG
  obtain ⟨φ, hinj, hle, hmem, hfix⟩ := hRe _ hG1
  have hspl : ∀ i n (P : Ideal Zb), Lies P ((ArtinGaloisProofs.rks_bad.reidx D₀ φ hle hinj).q i n) →
      DecompositionGroupAt P ⊓ Gal (ArtinGaloisProofs.rks_bad.reidx D₀ φ hle hinj).F ≤ Gal F' := fun i n P hP => hmem n i P hP
  have hKeq : ArtinGalois.Data.Kf Δ.d7 F' = D₀.K ⊔ F' := by
    rw [a2]
    unfold ArtinGalois.Data.Kf
    exact sup_eq_aux hFF
  haveI : FiniteDimensional ℚ (ArtinGalois.Data.Kf Δ.d7 F') := by rw [hKeq]; infer_instance
  haveI : NumberField (ArtinGalois.Data.Kf Δ.d7 F') := ⟨⟩
  have hEK : B.E ≤ ArtinGalois.Data.Kf Δ.d7 F' := by rw [hKeq]; exact D₀.hEK.trans le_sup_left
  have hFK : F' ≤ ArtinGalois.Data.Kf Δ.d7 F' := by rw [hKeq]; exact le_sup_right
  have hK : ∀ P : Ideal Zb, DecompositionGroupAt P ⊓ Gal (ArtinGaloisProofs.rks_bad.reidx D₀ φ hle hinj).F ≤ Gal (ArtinGaloisProofs.rks_bad.reidx D₀ φ hle hinj).K →
      DecompositionGroupAt P ⊓ Gal F' ≤ Gal (ArtinGalois.Data.Kf Δ.d7 F') := by
    intro P hle' x hx
    rw [hKeq, ArtinGaloisProofs.F0_join.gal_sup]
    obtain ⟨hx1, hx2⟩ := Subgroup.mem_inf.1 hx
    exact Subgroup.mem_inf.2 ⟨hle' (Subgroup.mem_inf.2 ⟨hx1, ArtinGaloisProofs.F0_join.gal_anti hFF hx2⟩), hx2⟩
  let D₁ := ArtinGaloisProofs.rks_bad.reidx D₀ φ hle hinj
  let D' := bcD D₁ hFF hPl hspl (ArtinGalois.Data.Kf Δ.d7 F') hEK hFK (inf_bot B F' hTR) hK
  have hq : ∀ n, φ n = n → ∀ i, D₁.q i n = D₀.q i n := fun n hfn i => by
    show D₀.q i (φ n) = D₀.q i n
    rw [hfn]
  have hNn : ArtinGaloisProofs.rk_sk.NnExt D₀ D' := ⟨hFF, rfl⟩
  have hPrel : ∀ v', v' ∈ D'.P ↔ ∃ v ∈ D₀.P, PlaceLiesAbove v' v := hPE B D₀ D' hFF rfl rfl ⟨Δ.d7.fv, a4, a4⟩
  have hKK : D₀.K ≤ D'.K := by
    show D₀.K ≤ ArtinGalois.Data.Kf Δ.d7 F'
    rw [hKeq]; exact le_sup_left
  have hcyc : DworkFamily.St.cyc B.p ≤ D₀.K := by rw [a2]; unfold ArtinGalois.Data.Kf; exact le_sup_right
  obtain ⟨hNS, hNe⟩ := hLv B D₀ D' hFF hKK hcyc hNn a6 (fun v' => mem_S0' v') hPrel a7 a8
  refine ⟨D', rfl, ⟨hG, rfl, a3, a4, a5, fun v' => mem_S0' v', hNS, hNe, fun j => g (rho D₁ F' j),
    fun j => hg _, ?_⟩, hNn, ⟨hFF, rho D₁ F', hr_of_hr_reindex D₀ φ hle hinj D' hFF _
      (hr_bcD_rho D₁ hFF hPl hspl (ArtinGalois.Data.Kf Δ.d7 F') hEK hFK (inf_bot B F' hTR) hK) hfix⟩, ?_⟩
  · filter_upwards [hev, hfix] with n hn hfn
    obtain ⟨e1, e2⟩ := hn
    refine ⟨fun j P hP => ?_, fun g' hg' σ hσ => ?_⟩
    · have hL := lies_of_lies_of_liesOver hFF hP (extendedPrime_liesOver D₁ hFF hPl hspl j n)
      rw [hq n hfn] at hL
      exact e1 _ P hL
    · obtain ⟨i, hi, hL⟩ := e2 g' hg' σ hσ
      have hL1 : Lies (σ • Δ.d11.q g' n) (D₁.q i n) := by rw [hq n hfn i]; exact hL
      obtain ⟨j, hj, hL'⟩ := exists_j D₁ hFF hPl hspl hL1
      exact ⟨j, by rw [hj, hi], hL'⟩
  · refine ⟨_, Filter.inter_mem hfix A₀.ωR, ?_⟩
    intro a n hn P hP
    obtain ⟨hfn, hω⟩ := hn
    obtain ⟨f, hf⟩ := hFr F' P hP.1
    refine ⟨f, Subgroup.mem_inf.2 ⟨frob_dec hP.1 hf, hf.1⟩, ?_⟩
    have hL := lies_of_lies_of_liesOver hFF hP (extendedPrime_liesOver D₁ hFF hPl hspl a n)
    have hf0 := frob_down hFF hP hL (exists_completion_image_valuation_eq D₁ hFF hPl hspl a n).1 hf
    rw [hq n hfn] at hL
    rw [← hyp151.2.1]
    exact hω _ P f hL hf0
