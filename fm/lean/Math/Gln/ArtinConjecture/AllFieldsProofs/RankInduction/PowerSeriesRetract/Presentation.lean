import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteVariableRetract.Pres
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Filter

theorem exists_pres {O σ : Type} [CommRing O] [IsCNL O] (J : Ideal (Ser O σ)) [IsCNL (Ser O σ ⧸ J)] (s0 : Finset σ) :
    ∃ s : Finset σ, s0 ⊆ s ∧ ∀ r : Ser O σ, ∃ x : MvPowerSeries s O, r - SerAux.inc O s x ∈ J := by
  let π : Ser O σ →+* Ser O σ ⧸ J := Ideal.Quotient.mk J
  have su : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := su.isLocalHom
  have m {r : Ser O σ} : π r ∈ maximalIdeal (Ser O σ ⧸ J) ↔ r ∈ maximalIdeal (Ser O σ) := (isUnit_map_iff π r).not
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal (Ser O σ ⧸ J))
  choose l hl using su
  obtain ⟨s, e, hle⟩ := ((T.eventually_all.2 fun x _ => SerAux.inc_res (l x)).and (eventually_ge_atTop s0)).exists
  let φ : MvPowerSeries s O →+* Ser O σ ⧸ J := π.comp (SerAux.inc O s).toRingHom
  have hmap : (maximalIdeal (MvPowerSeries s O)).map φ = maximalIdeal (Ser O σ ⧸ J) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => m.2 (Ser.inc_mem_max.2 hx))
      (hT.ge.trans (Submodule.span_le.2 fun x hx => ?_))
    have := hT.le (Submodule.subset_span hx)
    rw [← hl x, ← e x hx] at this ⊢
    exact Ideal.mem_map_of_mem φ (Ser.inc_mem_max.1 (m.1 this))
  have surj : Function.Surjective φ := by
    have : IsHausdorff ((maximalIdeal (MvPowerSeries s O)).map φ) (Ser O σ ⧸ J) := by rw [hmap]; infer_instance
    refine surjective_of_mk_map_comp_surjective (I := maximalIdeal (MvPowerSeries s O)) φ fun z => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) z
    refine ⟨algebraMap O _ (Ser.const O r), ?_⟩
    have h1 : φ (algebraMap O _ (Ser.const O r)) = π (algebraMap O _ (Ser.const O r)) := by
      change π (SerAux.inc O s (algebraMap O _ _)) = _
      rw [(SerAux.inc O s).commutes]
    rw [RingHom.comp_apply, h1]
    refine Ideal.Quotient.eq.2 ?_
    rw [hmap, ← map_sub]
    have k := neg_mem (Ser.sub_const_mem_max r)
    rw [neg_sub] at k
    exact m.2 k
  refine ⟨s, hle, fun r => ?_⟩
  obtain ⟨x, hx⟩ := surj (π r)
  exact ⟨x, Ideal.Quotient.eq.1 hx.symm⟩

theorem mem_range {O τ : Type} [CommRing O] [IsCNL O] (F : Finset τ) {u : Type} [Finite u]
    (G : MvPowerSeries u O →ₐ[O] Ser O τ) (k : u → F) (hG : ∀ i, G (MvPowerSeries.X i) = Ser.X O (k i : τ))
    (x : MvPowerSeries u O) : G x ∈ (Ser.ev O (fun b : F => Ser.X O (b : τ)) : Ser O F →ₐ[O] Ser O τ).range := by
  obtain ⟨eq, heq⟩ := Ser.exists_equiv (O := O) (σ := u)
  let H : Ser O u →ₐ[O] Ser O F := Ser.ev O (fun i => Ser.X O (k i))
  let E : Ser O F →ₐ[O] Ser O τ := Ser.ev O (fun b : F => Ser.X O (b : τ))
  have hE : ∀ b : F, E (Ser.X O b) = Ser.X O (b : τ) := Ser.ev_X fun b => Ser.X_mem _
  have hH : ∀ i, H (Ser.X O i) = Ser.X O (k i) := Ser.ev_X fun i => Ser.X_mem _
  have := AnalyticLocalRing.sep (O := O) (B := Ser O τ)
  have hs : ∀ i, eq.symm (MvPowerSeries.X i) = Ser.X O i := fun i => by rw [AlgEquiv.symm_apply_eq, heq]
  have key : G = (E.comp H).comp (eq.symm : MvPowerSeries u O →ₐ[O] Ser O u) :=
    SerAux.alg_ext (maximalIdeal (Ser O τ)) (fun i => by rw [hG]; exact Ser.X_mem _) fun i => by
      rw [hG, AlgHom.comp_apply, AlgHom.comp_apply]
      change Ser.X O (k i : τ) = E (H (eq.symm (MvPowerSeries.X i)))
      rw [hs, hH, hE]
  exact ⟨H (eq.symm x), by rw [key]; rfl⟩

end ArtinAllFieldsProofs.FiniteVariableRetract.Pres
