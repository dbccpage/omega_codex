import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open Polynomial
section
variable {L D : Type} [NormedField L] [NormedField D]

def embIso (G : Subring (L × D)) : Prop := ∀ z ∈ G, ‖z.1‖ = ‖z.2‖

theorem emb_poly {K : Type} [Field K] [IsAlgClosed K] (a : K →+* L) (b : K →+* D) (x : L) (y : D)
    (h0 : ∀ c, ‖a c‖ = ‖b c‖) (h1 : ∀ c, ‖x - a c‖ = ‖y - b c‖) (P : K[X]) :
    ‖eval₂RingHom a x P‖ = ‖eval₂RingHom b y P‖ := by
  have hs : ∀ s : Multiset K, ‖eval₂RingHom a x (s.map fun c => X - C c).prod‖ = ‖eval₂RingHom b y (s.map fun c => X - C c).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, norm_mul, norm_mul, ih]
      simp [h1]
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, map_mul, norm_mul, norm_mul, hs]
  simp [h0]

theorem emb_inj1 {G : Subring (L × D)} (hG : embIso G) : Function.Injective ((RingHom.fst L D).comp G.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : z.1.1 = 0 := hz
  have h2 : z.1.2 = 0 := by rw [← norm_eq_zero, ← hG _ z.2, h1, norm_zero]
  exact Subtype.ext (Prod.ext h1 h2)

theorem snd_comp_subtype_injective_of_embIso {G : Subring (L × D)} (hG : embIso G) : Function.Injective ((RingHom.snd L D).comp G.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h2 : z.1.2 = 0 := hz
  have h1 : z.1.1 = 0 := by rw [← norm_eq_zero, hG _ z.2, h2, norm_zero]
  exact Subtype.ext (Prod.ext h1 h2)

theorem emb_frac {G : Subring (L × D)} (hG : embIso G) : ∃ (F : Type) (_ : Field F) (a : F →+* L) (b : F →+* D),
    (∀ c, ‖b c‖ = ‖a c‖) ∧ ∀ z ∈ G, ∃ c, a c = z.1 ∧ b c = z.2 := by
  have : IsDomain G := Function.Injective.isDomain _ (emb_inj1 hG)
  refine ⟨FractionRing G, inferInstance, IsFractionRing.lift (emb_inj1 hG), IsFractionRing.lift (snd_comp_subtype_injective_of_embIso hG), fun c => ?_, fun z hz => ?_⟩
  · obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective G c
    simp only [map_div₀, IsFractionRing.lift_algebraMap, norm_div]
    have hu := hG _ u.2
    have hv := hG _ v.2
    change ‖u.1.2‖ / ‖v.1.2‖ = ‖u.1.1‖ / ‖v.1.1‖
    rw [hu, hv]
  · exact ⟨algebraMap G _ ⟨z, hz⟩, by simp only [IsFractionRing.lift_algebraMap]; rfl, by simp only [IsFractionRing.lift_algebraMap]; rfl⟩

theorem emb_step (hA : IsometryExtendsAlgebraic) [IsUltrametricDist L] [IsAlgClosed L] [Countable L] [IsUltrametricDist D] [IsAlgClosed D] [CompleteSpace D]
    (hP : HasPointAtPrescribedDistances D) {G : Subring (L × D)} (hG : embIso G) (x : L) : ∃ G' : Subring (L × D), embIso G' ∧ G ≤ G' ∧ ∃ y, (x, y) ∈ G' := by
  obtain ⟨F, _, a, b, hab, hF⟩ := emb_frac hG
  let : Algebra F L := a.toAlgebra
  have : IsAlgClosed (algebraicClosure F L) := IsAlgClosure.isAlgClosed F
  obtain ⟨g, hg, hgb⟩ := hA F (algebraicClosure F L) D b hab
  obtain ⟨y, hy⟩ := hP (algebraicClosure F L) g (fun c => ‖x - c‖) (fun c => norm_nonneg _) fun c d => by
    rw [← map_sub, hg]
    change ‖(c : L) - d‖ ≤ _ ∧ _ ≤ max ‖(c : L) - d‖ _
    constructor
    · have := IsUltrametricDist.norm_add_le_max (-(x - c)) (x - d)
      rwa [norm_neg, show -(x - c) + (x - d) = (c : L) - d by ring] at this
    · have := IsUltrametricDist.norm_add_le_max (-((c : L) - d)) (x - d)
      rwa [norm_neg, show -((c : L) - d) + (x - d) = x - c + 0 by ring, add_zero] at this
  refine ⟨((eval₂RingHom (algebraMap (algebraicClosure F L) L) x).prod (eval₂RingHom g y)).range, ?_, fun z hz => ?_, y, X, ?_⟩
  · rintro _ ⟨P, rfl⟩
    exact emb_poly _ g x y (fun c => (hg c).symm) (fun c => (hy c).symm) P
  · obtain ⟨c, h1, h2⟩ := hF z hz
    refine ⟨C (algebraMap F _ c), Prod.ext ?_ ?_⟩
    · rw [← h1]
      exact eval₂_C _ _
    · rw [← h2, ← hgb]
      exact eval₂_C _ _
  · exact Prod.ext (eval₂_X _ _) (eval₂_X _ _)

theorem emb_zorn (hA : IsometryExtendsAlgebraic) [IsUltrametricDist L] [IsAlgClosed L] [Countable L] [IsUltrametricDist D] [IsAlgClosed D] [CompleteSpace D]
    (hP : HasPointAtPrescribedDistances D) {G : Subring (L × D)} (hG : embIso G) : ∃ g : L →+* D, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ z ∈ G, g z.1 = z.2 := by
  obtain ⟨M, hGM, hM⟩ := zorn_le_nonempty₀ {G : Subring (L × D) | embIso G} (fun c hc hch y hy => by
    refine ⟨sSup c, fun z hz => ?_, fun z hz => le_sSup hz⟩
    obtain ⟨S, hS, hz⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hz
    exact hc hS z hz) G hG
  have hs : Function.Surjective ((RingHom.fst L D).comp M.subtype) := fun x => by
    obtain ⟨G', h1, h2, y, hy⟩ := emb_step hA hP hM.prop x
    exact ⟨⟨(x, y), hM.le_of_ge h1 h2 hy⟩, rfl⟩
  let e : M ≃+* L := RingEquiv.ofBijective _ ⟨emb_inj1 hM.prop, hs⟩
  have key : ∀ z : M, ((RingHom.snd L D).comp M.subtype).comp e.symm.toRingHom z.1.1 = z.1.2 := fun z => by
    have : e.symm z.1.1 = z := e.symm_apply_apply z
    change (e.symm z.1.1).1.2 = _
    rw [this]
  refine ⟨_, fun x => ?_, fun z hz => key ⟨z, hGM hz⟩⟩
  obtain ⟨z, rfl⟩ := hs x
  exact (congrArg norm (key z)).trans (hM.prop _ z.2).symm
end

theorem emb_of : StandardPartFieldExists → UnitDistancePoint → NormExtendsToAlgClosure → IsometryExtendsAlgebraic → UltrafilterLimitEmbedding := by
  intro hS hE hC hA I C D _ _ _ _ 𝒰 l ν H hν k K _ _ f hK hf
  obtain ⟨_, _⟩ := (hS I C 𝒰).2 D l H
  obtain ⟨_, hP⟩ := hE I C D 𝒰 l ν H hν
  obtain ⟨L, _, j, _, _, _, hj⟩ := hC K hK
  obtain ⟨g, hg, hG⟩ := emb_zorn hA hP (G := ((j.comp f).prod k.subtype).range) (by
    rintro _ ⟨a, rfl⟩
    exact (hj _).trans (hf a))
  exact ⟨g.comp j, fun x => (hg _).trans (hj x), fun a => hG _ ⟨a, rfl⟩⟩
end ProPGrothendieck.SeriesGrowthTranscendence
