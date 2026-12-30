import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.ClosedConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient

theorem isCNL_ser_quotient_bot {O σ : Type} [CommRing O] [IsCNL O] [Finite σ] : IsCNL (Ser O σ ⧸ (⊥ : Ideal (Ser O σ))) := by
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := σ)
  have : IsCNL (MvPowerSeries σ O) := ⟨⟩
  have : IsCNL (Ser O σ) := isCNL_of_surjective_of_nontrivial e.symm.toRingHom e.symm.surjective
  have : Nontrivial (Ser O σ ⧸ (⊥ : Ideal (Ser O σ))) := Ideal.Quotient.nontrivial_iff.2 bot_ne_top
  exact isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk ⊥) Ideal.Quotient.mk_surjective

theorem smooth_rel {O τ σ : Type} [CommRing O] [IsCNL O] [Fintype σ] [DecidableEq σ] {I 𝔭 : Ideal (Ser O τ)}
    (hO : SmoothAt (Algebra.ofId O (Ser O τ)) ⊥ I 𝔭) (h : Ser O σ →ₐ[O] Ser O τ) (u : Ser O τ) (hu : u ∉ 𝔭)
    (T : ∀ i : σ, ∃ d : Ser O τ → Ser O τ ⧸ 𝔭, Smo.Der (Ideal.Quotient.mk 𝔭) d ∧ (∀ x ∈ I, d x = 0) ∧
      (∀ a : O, d (algebraMap O _ a) = 0) ∧ ∀ j, d (h (Ser.X O j)) = if i = j then Ideal.Quotient.mk 𝔭 u else 0) :
    SmoothAt h ⊥ I 𝔭 := by
  classical
  have := hO.isCompleteNoetherianLocal_quotient₄
  have q := hO.prime
  have m := hO.mem
  have : IsCNL (Ser O σ ⧸ (⊥ : Ideal (Ser O σ))) := isCNL_ser_quotient_bot
  have lb : (⊥ : Ideal (Ser O σ)) ≤ I.comap h := bot_le
  obtain ⟨n, π, sπ, cπ⟩ := Smo.pres (I := I) lb
  have : IsCNL (Smo.PS n (Ser O σ ⧸ (⊥ : Ideal (Ser O σ)))) := ⟨⟩
  refine Smo.of_pres q m lb π sπ cπ fun l hl => ?_
  obtain ⟨u0, hu0, st⟩ := hO.strong'
  let j : O →+* Smo.PS n (Ser O σ ⧸ (⊥ : Ideal (Ser O σ))) :=
    (MvPowerSeries.C.comp (Ideal.Quotient.mk ⊥)).comp (algebraMap O (Ser O σ))
  have cj : ∀ a, π (j a) = Ideal.quotientMap I (Algebra.ofId O (Ser O τ)).toRingHom hO.le (Ideal.Quotient.mk ⊥ a) := by
    intro a
    show π (MvPowerSeries.C (Ideal.Quotient.mk ⊥ (algebraMap O (Ser O σ) a))) = _
    rw [cπ, h.commutes]; rfl
  have sα : Function.Surjective (Ideal.Quotient.mk (⊥ : Ideal O)) := Ideal.Quotient.mk_surjective
  have l0 : l 0 = 0 := by
    have := hl.mul 0 0 (RingHom.ker π).zero_mem
    simpa using this
  obtain ⟨d0, hd0, d0j, d0k⟩ := st (P := O) (Ideal.Quotient.mk ⊥) j π sα sπ cj (δ := fun _ => 0) (l := l) Smo.Der.zero hl
    (fun a ha => by
      have : a = 0 := Ideal.mem_bot.1 (Ideal.Quotient.eq_zero_iff_mem.1 ha)
      subst this; simp [j, l0])
  choose d hd dI dO dX using T
  have e (i : σ) : ∃ dB : Ser O τ ⧸ I → Ser O τ ⧸ 𝔭, Smo.Der (Ideal.Quotient.factor m) dB ∧ ∀ x, dB (Ideal.Quotient.mk I x) = d i x :=
    Smo.Der.desc (hd i) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (fun x => by simp)
      (fun x hx => dI i x (Ideal.Quotient.eq_zero_iff_mem.1 hx))
  choose dB hdB edB using e
  have he (i : σ) := Smo.Der.comp (hdB i) π (ψ := (Ideal.Quotient.factor m).comp π) (fun x => rfl)
  let c : σ → Ser O τ ⧸ 𝔭 := fun i => d0 (MvPowerSeries.C (Ideal.Quotient.mk ⊥ (Ser.X O i)))
  let δ : Smo.PS n (Ser O σ ⧸ (⊥ : Ideal (Ser O σ))) → Ser O τ ⧸ 𝔭 :=
    fun x => Ideal.Quotient.mk 𝔭 u * d0 x - ∑ i, c i * dB i (π x)
  have hδ : Smo.Der ((Ideal.Quotient.factor m).comp π) δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [δ, hd0.add, (he _).add, mul_add, Finset.sum_add_distrib]; ring
    · simp only [δ, hd0.mul, (he _).mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
      ring_nf
  have φC (r : Ser O σ) : ((Ideal.Quotient.factor m).comp π) (MvPowerSeries.C (Ideal.Quotient.mk ⊥ r)) =
      Ideal.Quotient.mk 𝔭 (h r) := by simp [cπ]
  refine ⟨Ideal.Quotient.mk 𝔭 u * u0, mul_ne_zero (fun z => hu (Ideal.Quotient.eq_zero_iff_mem.1 z)) hu0, δ, hδ, ?_, fun x hx => ?_⟩
  ·
    have := RankInduction₂.FlaggedLoci.local_mk (O := O) 𝔭
    have : Nontrivial (Ser O τ ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 q.ne_top
    have := RankInduction₂.FlaggedLoci.local_mk (O := O) 𝔭
    have : IsCNL (Ser O τ ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le m le_rfl q
    have : IsLocalHom (Ideal.Quotient.mkₐ O 𝔭) := RankInduction₂.FlaggedLoci.local_mk 𝔭
    have := RankInduction₂.FlaggedLoci.analyticLocalRing_of_isLocalHom (Ideal.Quotient.mkₐ O 𝔭)
    let F : Ser O σ →ₐ[O] Ser O τ ⧸ 𝔭 := (Ideal.Quotient.mkₐ O 𝔭).comp h
    have : IsLocalHom F := RankInduction₂.Rep.local_comp _ _
    have kO (a : O) : δ (MvPowerSeries.C (Ideal.Quotient.mk ⊥ (algebraMap O _ a))) = 0 := by
      have h1 : d0 (j a) = 0 := by simpa using d0j a
      have h2 (i : σ) : dB i (π (j a)) = 0 := by
        rw [cj]
        show dB i (Ideal.Quotient.mk I (algebraMap O (Ser O τ) a)) = 0
        rw [edB, dO]
      simp only [j, RingHom.comp_apply] at h1 h2
      simp only [δ]
      rw [h1]
      simp only [h2, mul_zero, Finset.sum_const_zero, sub_zero]
    let D : Ser O σ →ₗ[O] Ser O τ ⧸ 𝔭 :=
      { toFun := fun r => δ (MvPowerSeries.C (Ideal.Quotient.mk ⊥ r))
        map_add' := fun r s => by simp [hδ.add]
        map_smul' := fun a r => by
          rw [Algebra.smul_def, map_mul, map_mul, hδ.mul, kO, mul_zero, add_zero, φC, h.commutes]
          simp [Algebra.smul_def] }
    have hD : D ∈ Tan F ∅ := ⟨fun a b => by
      show δ _ = F a * δ _ + F b * δ _
      rw [map_mul, map_mul, hδ.mul, φC, φC]; rfl, by simp⟩
    have h0 : (0 : Ser O σ →ₗ[O] Ser O τ ⧸ 𝔭) ∈ Tan F ∅ := (Tan F ∅).zero_mem
    have hX (i : σ) : D (Ser.X O i) = (0 : Ser O σ →ₗ[O] Ser O τ ⧸ 𝔭) (Ser.X O i) := by
      show δ _ = 0
      simp only [δ]
      rw [Finset.sum_eq_single i (fun k _ hk => by
          rw [cπ, edB, dX]; simp [hk]) (by simp)]
      rw [cπ, edB, dX]
      simp [c]; ring_nf
    have := Ser.tan_ext F hD h0 hX
    intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact LinearMap.congr_fun this r
  · have hπ : π x = 0 := hx
    simp only [δ, hπ, d0k x hπ]
    have : ∀ i, dB i 0 = 0 := fun i => by simpa using (hdB i).mul 0 0
    simp [this]; ring_nf

end ArtinAllFieldsProofs.TwoFlagLocus.L
