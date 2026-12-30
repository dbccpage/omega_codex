import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.DiagonalSurjective
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
open ArtinGalois.ReciprocityTheoremAssembly

set_option maxHeartbeats 800000 in
theorem ArtinGaloisProofs.rk5_d.n_Glue_holds : ArtinGaloisProofs.rk5_d.N_Glue := by
  unfold ArtinGaloisProofs.rk5_d.N_Glue
  intro hSpl hLO hRS hRL hRT hMbc
  unfold ArtinGaloisProofs.rk_l5.ForallFamilyDescent ArtinGaloisProofs.rk_l5.FamilyDescent
  intro inst hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl i' i h n C τ hP k₀
  obtain ⟨k₁, h01, hk⟩ := hLO hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl h n C τ hP k₀
  refine ⟨k₁, h01, fun k h1k hcard Y γ hYL hYγ hYs hγ hγF L _ _ σ y hσ hys hyγ hker => ?_⟩
  have hQ : (RingHom.ker y).comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _) = RingHom.ker (𝓦.sm h k) := by
    ext s
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hys, map_eq_zero_iff σ hσ]
  have hQ'ker : (RingHom.ker y).comap (hW.l₀ i' k).eT.symm.toRingHom =
      RingHom.ker (y.comp (hW.l₀ i' k).eT.symm.toRingHom) := RingHom.comap_ker _ _
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime _
  have : ((RingHom.ker y).comap (hW.l₀ i' k).eT.symm.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  have hBC : ArtinGalois.Fam.IsFamilyBaseChangeMap (hW.𝓕 i' k) (hW.𝓕 i k) Y.L
      (((hW.l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (hW.l₀ i' k).eT.symm.toRingHom) := by
    rw [hYL]; exact hW.bc h k
  have hdiag : ∀ s₀, 𝓦.sm h k s₀ = 0 ↔ (hW.L h).sm (hW.c k) (hW.e i' k s₀) = 0 := by
    intro s₀
    rw [← hW.sm h k s₀]
    constructor
    · intro hs; rw [hs, map_zero]
    · intro hs; exact (hW.e i k).injective (by rw [hs, map_zero])
  have hmem : ∀ s₀, algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i') (hW.c k)) (hW.𝓕 i' k).TT (hW.e i' k s₀) =
      (hW.l₀ i' k).eT (algebraMap _ _ s₀) := fun s₀ => ((hW.l₀ i' k).alg s₀).symm
  have hle : (Y.diag (hW.c k)).map (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i') (hW.c k)) (hW.𝓕 i' k).TT) ≤
      (RingHom.ker y).comap (hW.l₀ i' k).eT.symm.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    obtain ⟨s₀, rfl⟩ := (hW.e i' k).surjective s
    have hs' : (hW.L h).sm (hW.c k) (hW.e i' k s₀) = 0 := by
      have := hs; rw [ArtinGalois.Fam.Cyc.diag, RingHom.mem_ker, hYL] at this; exact this
    have h0 : s₀ ∈ (RingHom.ker y).comap (algebraMap _ _) := by rw [hQ, RingHom.mem_ker]; exact (hdiag s₀).2 hs'
    rw [Ideal.mem_comap, hmem, Ideal.mem_comap]
    simpa using h0
  have hCp : Y.IsBaseChangedComponent (hW.𝓕 i' k) ((RingHom.ker y).comap (hW.l₀ i' k).eT.symm.toRingHom) := by
    refine ⟨⟨inferInstance, hle⟩, ?_⟩
    rintro q ⟨hq, hIq⟩ hqQ
    let q₀ := q.comap (hW.l₀ i' k).eT.toRingHom
    have hq₀Q : q₀ ≤ RingHom.ker y := by
      intro x hx
      have := hqQ hx
      rw [Ideal.mem_comap] at this
      simpa using this
    have hcq : q₀.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _) = (RingHom.ker y).comap (algebraMap _ _) := by
      refine le_antisymm (Ideal.comap_mono hq₀Q) ?_
      intro s₀ hs₀
      rw [hQ, RingHom.mem_ker] at hs₀
      have hd : hW.e i' k s₀ ∈ Y.diag (hW.c k) := by
        rw [ArtinGalois.Fam.Cyc.diag, RingHom.mem_ker, hYL]; exact (hdiag s₀).1 hs₀
      have := hIq (Ideal.mem_map_of_mem _ hd)
      rw [hmem] at this
      exact this
    have heq := ArtinGaloisProofs.rk_l5.eq_of_comap (𝓦.Y i' k) q₀ (RingHom.ker y) hq₀Q hcq
    intro x hx
    have hx' : (hW.l₀ i' k).eT.symm x ∈ q₀ := by rw [heq]; exact hx
    have hx'' : (hW.l₀ i' k).eT.toRingHom ((hW.l₀ i' k).eT.symm x) ∈ q := hx'
    simpa using hx''
  have hPle : (RingHom.ker y).comap (hW.l₀ i' k).eT.symm.toRingHom ≤
      (hW.a i k).PP.comap (((hW.l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (hW.l₀ i' k).eT.symm.toRingHom) := by
    intro x hx
    exact ArtinGaloisProofs.rk_l5.ple B Δ D₀ 𝓦 hW i k (hker hx)
  have hg : ∀ u, (((hW.l₀ i' k).eT.symm.trans γ).trans (hW.l₀ i' k).eT) u - u ∈
      (RingHom.ker y).comap (hW.l₀ i' k).eT.symm.toRingHom := by
    intro u
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp [RingEquiv.trans_apply, hyγ]
  obtain ⟨χ', x', φ', hanc, happr, hQx, hxO, hsat⟩ := hk k h1k hcard Y _ hYL hYγ hYs hγF _ hCp hPle hg
  obtain ⟨S, hS0, hq, hSiff⟩ := hRS hF hS B Δ D₀ 𝓦 hW h n C τ hP Y hYL hYs
  have hmu : ∀ z : DworkFamily.St.Ql B.p, z ^ (B.p ^ n) = 1 → z ∈ ArtinGalois.Fam.Oof B (hW.c k).Ep := fun z hz => by
    rw [← hW.hk k]
    exact ArtinGaloisProofs.DiagonalSurjective.mu_mem _ _ (pow_pos (Fact.out : B.p.Prime).pos n) hcard z hz
  obtain ⟨-, hrest⟩ := hF.fixedComponentDescentBaseChangeHolds B (hW.D i) (hW.D i') (hW.c k) (hW.A i) (hW.A i') (B.p ^ n) Y (hW.𝔊 i k) (hW.φ i)
    (hW.𝓕 i k) (hW.a i k) (hW.𝔊 i' k) (hW.φ i') (hW.𝓕 i' k) _ (hW.seed i (hW.c k) (hW.big k))
    (hW.seed i' (hW.c k) (hW.big k)) ⟨_, (hW.gr i').2.2⟩ hBC hYs ⟨n, rfl⟩ _ _ hγF hCp hPle hg S hS0 hq hSiff hmu
    χ' x' φ' hanc happr hQx
  obtain ⟨nn, hnn, φ, -, hOK, -, hc, hfam⟩ := hrest hxO hsat
  obtain ⟨𝔊1, hcan⟩ := hF.up.ex B ((hW.D i).lev S hS0 hq nn hnn) (hW.c k) hOK
  obtain ⟨⟨𝓕1⟩, -⟩ := hfam 𝔊1 hcan
  obtain ⟨j, hjS, hjnn, hjφ⟩ := hW.levelFamilyMap_exhaustive i k ⟨S, hS0, hq, nn, hnn, φ, 𝔊1, 𝓕1, fun w hw hPw =>
    hc w (fun P hPl => hSpl B (hW.D i) (hW.D i') (hW.A i) (hW.A i') (B.p ^ n) Y hYs w hw P hPl) hPw⟩
  subst hjS hjnn hjφ
  obtain ⟨-, hall⟩ := hfam (hW.lk i k j).1.𝔊 (hW.lk i k j).1.𝓕.can
  obtain ⟨t, hHM, hkt, hfr, hpts, hd⟩ := hall (hW.lk i k j).1.𝓕
  obtain ⟨β, hβt, hBCs⟩ := hMbc hF hS B Δ (hW.D i) (hW.D i') (hW.A i) (hW.A i') (hW.c k) (hW.lk i k j).1 (hW.φ i')
    (hW.𝔊 i' k) (hW.𝓕 i' k) (𝓦.D i) (𝓦.D i') (𝓦.cf k) (𝓦.m i) (𝓦.m i') (hW.bas i) (hW.bas i') (hW.e i k) (hW.e i' k)
    (𝓦.X i k j) (𝓦.Y i' k) (hW.lk i k j).2 (hW.l₀ i' k) (hW.L h) (𝓦.sm h k) (hW.gr i) (hW.gr i') (hW.fits i)
    (hW.fits i') (hW.seed i' (hW.c k) (hW.big k)) (hW.hk k) (hW.he i k) (hW.he i' k) (hW.sm h k) t (hYL ▸ hHM)
  obtain ⟨ι₀, hι₀, hι₀t⟩ := ArtinGaloisProofs.rk5_d.iota_ex t (y.comp (hW.l₀ i' k).eT.symm.toRingHom) (hkt.trans hQ'ker) hfr
  have hβ : ∀ a, (hW.lk i k j).2.eT (β.b a) = t ((hW.l₀ i' k).eT a) := by
    intro a
    have := RingHom.congr_fun hβt ((hW.l₀ i' k).eT a)
    simpa using this
  have hι : ∀ a, ι₀ (t a) = y ((hW.l₀ i' k).eT.symm a) := fun a => RingHom.congr_fun hι₀t a
  have hisBC := (hW.isBC h k j β).2 ⟨hBCs, by unfold IsFam.Pts; rw [hβt]; exact hpts⟩
  refine ⟨j, β, ι₀.comp (hW.lk i k j).2.eT.toRingHom, hisBC, hι₀.comp (hW.lk i k j).2.eT.injective, ?_, ?_,
    hRL hF hS B Δ D₀ 𝓦 hW h n C τ hP Y hYL hYs k j hSiff,
    hRT hF hS B Δ D₀ 𝓦 hW h n C τ hP k hcard Y hYL hYγ hYs j β hisBC hSiff (hW.lk i k j).1.𝓕.anc.1 ?_⟩
  · refine RingHom.ext fun s => ?_
    obtain ⟨e, he, -⟩ := hγ.coord
    obtain ⟨b, hb⟩ := ArtinGaloisProofs.DiagonalSurjective.diag_surj (𝓦.cf k).O (𝓦.m i) (B.p ^ n) s
    rw [← e.apply_symm_apply b, he] at hb
    subst hb
    have h1 := (hW.lk i k j).2.alg (𝓦.sm h k (e.symm b))
    have hLs : ∀ x, Y.L.sm (hW.c k) x = (hW.L h).sm (hW.c k) x := fun x => by rw [hYL]
    show ι₀ ((hW.lk i k j).2.eT (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) (𝓦.X i k j).T (𝓦.sm h k (e.symm b)))) =
      σ (𝓦.sm h k (e.symm b))
    have h6 : hW.e i k (𝓦.sm h k (e.symm b)) = Y.L.sm (hW.c k) (hW.e i' k (e.symm b)) :=
      (hW.sm h k _).trans (hLs _).symm
    have h3 := hHM.1 (hW.e i' k (e.symm b))
    have h4 := (hW.l₀ i' k).alg (e.symm b)
    have h5 := hι ((hW.l₀ i' k).eT (algebraMap _ _ (e.symm b)))
    rw [RingEquiv.symm_apply_apply, hys, h4, h3] at h5
    exact (congrArg ι₀ h1).trans ((congrArg (fun x : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k) =>
      ι₀ (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra ((hW.D i).lev (hW.lk i k j).1.S (hW.lk i k j).1.h (hW.lk i k j).1.hq
        (hW.lk i k j).1.nn (hW.lk i k j).1.hnn) (hW.c k)) (hW.lk i k j).1.𝓕.TT x)) h6).trans h5)
  · refine RingHom.ext fun a => ?_
    show ι₀ ((hW.lk i k j).2.eT (β.b a)) = y a
    rw [hβ, hι, RingEquiv.symm_apply_apply]
  · unfold ArtinGaloisProofs.rk5_d.CyclicDescentClause
    rw [hβt]
    exact hd
