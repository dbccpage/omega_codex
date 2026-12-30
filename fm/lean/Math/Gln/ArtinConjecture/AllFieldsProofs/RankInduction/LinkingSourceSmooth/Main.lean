import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Coordinates
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingSourceSmooth.SmoothProduct
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingSourceSmooth.RankOneTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SourceSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing ArtinAllFieldsProofs.TwoBlockLinking
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)} {S : D.K.Lev}

theorem core_t (U : IsUnobstructed₃ 𝔶 S) (j : Fin n) : (uS O D.K n).t j ∈ 𝔶 :=
  U.ge (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _)))))

theorem core_alg (U : IsUnobstructed₃ 𝔶 S) (o : O) (ho : ¬ IsUnit o) : algebraMap O (𝒰 O D.K n) o ∈ 𝔶 :=
  U.ge (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.modp o trivial ho))))

theorem sols_le (U : IsUnobstructed₃ 𝔶 S) : sols O n S ≤ 𝔶 := fun _ hx => U.ge (Ideal.mem_sup_left (Ideal.mem_sup_left hx))

theorem toLoc_t (j : Fin n) : toLoc O D.K n ((uL O D.K n).t j) = (uS O D.K n).t j := by
  show Ser.ev O (uS O D.K n).toLoc.co (Ser.X O (LCo.t j)) = _
  exact Ser.ev_X (fun a => Summands₂.universalSolution_coord_mem (.loc a)) (LCo.t j)

theorem map_edge (C : Cut n) :
    (Ideal.span ((uL O D.K n).t '' {j | j.1 = C.edge})).map (toLoc O D.K n) = tIdeal O D n {C.edge} := by
  rw [Ideal.map_span, Set.image_image]
  simp only [toLoc_t, tIdeal, Set.mem_singleton_iff]

theorem triv_comp_inQ : (triv O D (n := n)).comp (inQ O D n) = (Algebra.ofId O _).comp (Ser.const O) :=
  Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, inQ_X, triv_inr, AlgHom.comp_apply, SerAux.const_X, map_zero]

theorem point_comap_inS : (pt O D 𝔶).comap (inS O D) = 𝔶 :=
  Ideal.ext fun x => by simp only [pt, Ideal.mem_comap]; rw [← AlgHom.comp_apply, triv_comp_inS, AlgHom.id_apply]

theorem smooth_src (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    SmoothAt ((Φ O D C).comp (inL O D C)) (locIdeal O D C) (tgtIdeal O D C S X) (pt O D 𝔶) := by
  filter_upwards [h.eventually_isUnobstructed, twists_smooth (O := O) A X] with S hU hT
  have := h.prime
  have tle : tIdeal O D n {C.edge} ≤ 𝔶 := Ideal.span_le.2 (by rintro _ ⟨j, -, rfl⟩; exact core_t hU j)
  have Jle : sols O n S ⊔ tIdeal O D n {C.edge} ≤ 𝔶 := sup_le (sols_le hU) tle
  have h1 : SmoothAt (toLoc O D.K n) (locIdeal O D C) (sols O n S ⊔ tIdeal O D n {C.edge}) 𝔶 := by
    have := hU.smooth.sup (𝔠' := Ideal.span ((uL O D.K n).t '' {j | j.1 = C.edge}))
      (by rw [← Ideal.map_le_iff_le_comap, map_edge]; exact tle)
    rw [map_edge] at this
    exact this
  have ptP : (pt O D 𝔶).IsPrime := by unfold pt; exact Ideal.comap_isPrime _ _
  have qP : ((pt O D 𝔶).comap (inQ O D n)).IsPrime := Ideal.comap_isPrime _ _
  have twle : twists O D S X ≤ (pt O D 𝔶).comap (inQ O D n) := fun r hr => by
    have hm := hT.mem hr
    rw [Ser.mem_max_iff] at hm
    simp only [pt, Ideal.mem_comap]
    rw [← AlgHom.comp_apply (triv O D) (inQ O D n), triv_comp_inQ, AlgHom.comp_apply, Algebra.ofId_apply]
    exact core_alg hU _ hm
  have hT' : SmoothAt (Algebra.ofId O (𝒰 O D.K 0)) ⊥ (twists O D S X) ((pt O D 𝔶).comap (inQ O D n)) :=
    hT.mono qP twle (le_maximalIdeal qP.ne_top)
  have hI : (sols O n S ⊔ tIdeal O D n {C.edge}).map (inS O D) ⊔ (twists O D S X).map (inQ O D n) ≤ pt O D 𝔶 :=
    sup_le (Ideal.map_le_iff_le_comap.2 (point_comap_inS (O := O) (D := D) ▸ Jle)) (Ideal.map_le_iff_le_comap.2 twle)
  rw [phi_comp_inL]
  exact smoothAt_prod (σ := SCo D.K n) (ρ := SCo D.K 0) h1 hT' ptP hI point_comap_inS.le le_rfl

end ArtinAllFieldsProofs.SourceSmoothness
