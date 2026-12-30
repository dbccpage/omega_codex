import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.LocalHomomorphisms

set_option autoImplicit false
open scoped Matrix Pointwise

noncomputable section
namespace ArtinGaloisProofs.CorestrictionAverage
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
open ArtinGalois.Data (PlaceOfAlgebraicClosure ccOf DecompositionGroupAt₂ IsSamePlace LieOverSamePlace IsContinuousOneCocycle Coh)

theorem red (hC : Core) : ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses := by
  classical
  unfold ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses
  intro F hF l hl d ρ hρ hcont hc Z cv hZm hZd hcv
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨F1, hF1, hr⟩ := hcont
  have h1 : ρ 1 = 1 := hr 1 ⟨(Gal F1).one_mem, (Gal F).one_mem⟩
  have hNo := N0_open F ρ hρ h1 hl.pos hF hF1 hr
  obtain ⟨K, hK, hKN⟩ := open_field _ hNo
  have hNH := N0_le F ρ hρ h1
  have hNn := N0_normal F ρ hρ h1
  have hN1 : ∀ x ∈ N0 F ρ hρ h1, ρ x = 1 := fun x hx => hx.2.1
  have hNμ : ∀ x ∈ N0 F ρ hρ h1, ∀ z : Qb, z ^ l = 1 → x z = z := fun x hx => hx.2.2
  have hcop := N0_coprime F ρ hρ h1 hl hc
  generalize N0 F ρ hρ h1 = N at hNo hKN hNH hNn hN1 hNμ hcop
  have hKF : Gal K ≤ Gal F := by rw [hKN]; exact hNH
  have hμ : ∀ z : Qb, z ^ l = 1 → z ∈ K := fun z hz => CharactersWithLocalConditions.mem_of_fixed (k := K) fun g hg => by
    have hg' : g ∈ Gal K := hg
    rw [hKN] at hg'
    exact hNμ g hg' z hz
  have hK1 : ∀ x ∈ Gal K, ρ x = 1 := fun x hx => by rw [hKN] at hx; exact hN1 x hx
  have hKn : ∀ h ∈ Gal F, ∀ x ∈ Gal K, h * x * h⁻¹ ∈ Gal K := fun h hh x hx => by
    rw [hKN] at hx ⊢; exact hNn h hh x hx
  have hidx : N.relIndex (Gal F) ≠ 0 := fun h0 => by
    rw [h0, Nat.coprime_zero_left] at hcop; exact hl.one_lt.ne' hcop
  haveI : (N.subgroupOf (Gal F)).FiniteIndex := ⟨hidx⟩
  haveI : Fintype (Gal F ⧸ N.subgroupOf (Gal F)) := Fintype.ofFinite _
  have hn : ((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop.symm hd)
  let S : Finset PlaceOfAlgebraicClosure := (Z ×ˢ (Finset.univ : Finset (Gal F ⧸ N.subgroupOf (Gal F)))).image
    (fun p => act ((p.2.out : Gal F) : AbsGaloisRat) p.1)
  obtain ⟨T, hTS, hcov, hdist⟩ := exists_subset_representatives_pairwise_unrelated (IsSamePlace K) (samePlace_refl K) (fun _ _ => samePlace_symm K) S
  have hpr : ∀ w : PlaceOfAlgebraicClosure, ∃ p : PlaceOfAlgebraicClosure × (Gal F ⧸ N.subgroupOf (Gal F)),
      w ∈ S → p.1 ∈ Z ∧ act ((p.2.out : Gal F) : AbsGaloisRat) p.1 = w := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨p, hp, e⟩ := Finset.mem_image.1 hw
      exact ⟨p, fun _ => ⟨(Finset.mem_product.1 hp).1, e⟩⟩
    · exact ⟨(.inl ⊥, (QuotientGroup.mk (1 : Gal F) : Gal F ⧸ N.subgroupOf (Gal F))), fun h => absurd h hw⟩
  choose pr hpr using hpr
  have hχ : ∀ i : Fin d, ∃ y : AbsGaloisRat → ZMod l, IsContinuousAdditiveOn₃ (Gal K) y ∧ ∀ w ∈ T, ∀ x ∈ DecompositionGroupAt₂ K w,
      y x = (((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l)⁻¹ •
        (ρ (((pr w).2.out : Gal F) : AbsGaloisRat)⁻¹ *ᵥ cv (pr w).1
          ((((pr w).2.out : Gal F) : AbsGaloisRat) * x * (((pr w).2.out : Gal F) : AbsGaloisRat)⁻¹))) i := by
    intro i
    refine hC K hK l hl hμ T (fun w x => (((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l)⁻¹ •
        (ρ (((pr w).2.out : Gal F) : AbsGaloisRat)⁻¹ *ᵥ cv (pr w).1
          ((((pr w).2.out : Gal F) : AbsGaloisRat) * x * (((pr w).2.out : Gal F) : AbsGaloisRat)⁻¹))) i)
      (fun w hw P hP => ?_) hdist (fun w hw => ?_)
    · obtain ⟨hz, e⟩ := hpr w (hTS hw)
      rw [← e] at hP
      exact act_max _ _ (hZm _ hz) P hP
    · obtain ⟨hz, e⟩ := hpr w (hTS hw)
      have := continuousAdditiveOn_conj_cocycle_coord F K ρ hKF hK1 hKn (((pr w).2.out).2) (pr w).1 (cv (pr w).1) (hcv _ hz)
        (((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l)⁻¹) i
      rw [e] at this
      exact this
  choose yc hyc using hχ
  let yv : AbsGaloisRat → Fin d → ZMod l := fun x i => yc i x
  have hyadd : ∀ a ∈ N, ∀ b ∈ N, yv (a * b) = yv a + yv b := fun a ha b hb => funext fun i => by
    rw [← hKN] at ha hb
    exact (hyc i).1.1 a ha b hb
  choose E hE hEc using fun i => (hyc i).1.2
  let W : Subgroup AbsGaloisRat := ⨅ i, Gal (E i)
  have hWo : IsOpen (W : Set AbsGaloisRat) := by
    simp only [W, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => @gal_open (E i) (hE i)
  have hy0 : ∀ h ∈ N, h ∈ W → yv h = 0 := fun h hh hW => funext fun i => by
    rw [← hKN] at hh
    have := hEc i 1 (Gal K).one_mem h ⟨hh, Subgroup.mem_iInf.1 hW i⟩
    rw [one_mul] at this
    simp only [yv, Pi.zero_apply]
    rw [this, continuousAdditiveOn_map_one (hyc i).1]
  have hpres : ∀ v ∈ Z, ∀ q : Gal F ⧸ N.subgroupOf (Gal F), ∀ x ∈ N,
      ((q.out : Gal F) : AbsGaloisRat) * x * ((q.out : Gal F) : AbsGaloisRat)⁻¹ ∈ DecompositionGroupAt₂ F v →
      ρ ((q.out : Gal F) : AbsGaloisRat) *ᵥ yv x = ((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l)⁻¹ •
        cv v (((q.out : Gal F) : AbsGaloisRat) * x * ((q.out : Gal F) : AbsGaloisRat)⁻¹) := by
    intro v hv q x hx hmem
    have hs : ((q.out : Gal F) : AbsGaloisRat) ∈ Gal F := (q.out).2
    have hwS : act ((q.out : Gal F) : AbsGaloisRat) v ∈ S :=
      Finset.mem_image.2 ⟨(v, q), Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩
    obtain ⟨w', hw'T, hsame⟩ := hcov _ hwS
    obtain ⟨hv', e'⟩ := hpr w' (hTS hw'T)
    rw [← e'] at hsame
    obtain ⟨hvv, τ, hτ, dd, hdd, hs'⟩ := same_act K F hKF Z hZd hZm hv hv' hs ((pr w').2.out).2 hsame
    have key := fun i => (hyc i).2 w' hw'T
    rw [← hvv] at key
    revert key hs' e' hmem hs
    generalize (((pr w').2.out : Gal F) : AbsGaloisRat) = s'
    generalize ((q.out : Gal F) : AbsGaloisRat) = s
    intro hmem hs e' hs' key
    have hsF : s' ∈ Gal F := by rw [hs']; exact (Gal F).mul_mem ((Gal F).mul_mem hdd.2 hs) (hKF hτ)
    have hxK : x ∈ Gal K := by rw [hKN]; exact hx
    have hx'K : τ⁻¹ * x * τ ∈ Gal K := (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hτ) hxK) hτ
    have hdD : dd ∈ DecompositionGroupAt₂ F v := by rw [decompositionGroup_eq_inf_gal]; exact hdd
    have hmem' : s * x * s⁻¹ ∈ dp v := by rw [decompositionGroup_eq_inf_gal] at hmem; exact hmem.1
    have hconj : s' * (τ⁻¹ * x * τ) * s'⁻¹ = dd * (s * x * s⁻¹) * dd⁻¹ := by rw [hs']; group
    have hx'D : τ⁻¹ * x * τ ∈ DecompositionGroupAt₂ K w' := by
      rw [← e', ← hvv, mem_decompositionGroup_act, hconj]
      exact ⟨(dp v).mul_mem ((dp v).mul_mem hdd.1 hmem') ((dp v).inv_mem hdd.1), hx'K⟩
    have hyx : yv x = ((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l)⁻¹ •
        (ρ s'⁻¹ *ᵥ cv v (s' * (τ⁻¹ * x * τ) * s'⁻¹)) := funext fun i => by
      simp only [yv]
      rw [← continuousAdditiveOn_map_conj (hyc i).1 hτ hxK, key i _ hx'D]
    have hu1 : ρ (s * x * s⁻¹) = 1 := hN1 _ (hNn s hs x hx)
    have hρD : ∀ a ∈ DecompositionGroupAt₂ F v, ∀ b ∈ DecompositionGroupAt₂ F v, ρ (a * b) = ρ a * ρ b := fun a ha b hb => by
      rw [decompositionGroup_eq_inf_gal] at ha hb; exact hρ a ha.2 b hb.2
    have hcc := cocycle_conj_of_map_eq_one hρD h1 (hcv v hv).1 hdD hmem hu1
    have hprod : ρ s * ρ s'⁻¹ * ρ dd = 1 := by
      rw [← hρ _ hs _ ((Gal F).inv_mem hsF), ← hρ _ ((Gal F).mul_mem hs ((Gal F).inv_mem hsF)) _ hdd.2]
      have e2 : s * s'⁻¹ * dd = s * τ⁻¹ * s⁻¹ := by rw [hs']; group
      rw [e2]
      exact hN1 _ (hNn s hs _ (by rw [← hKN]; exact (Gal K).inv_mem hτ))
    rw [hyx, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hconj, hcc, Matrix.mulVec_mulVec, hprod,
      Matrix.one_mulVec]
  refine ⟨cor ρ (Gal F) N yv, isContinuousOneCocycle_corestriction F ρ hρ N hNH hNn hN1 hNo yv hyadd W hWo hy0, fun v hv => ?_⟩
  exact loc_coh F ρ hρ N hNH hNn hN1 hn (DecompositionGroupAt₂ F v) (by rw [decompositionGroup_eq_inf_gal]; exact inf_le_right) yv (cv v) hyadd
    (hcv v hv).1 (hpres v hv)

end ArtinGaloisProofs.CorestrictionAverage
