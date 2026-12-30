import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.CuspPlaces

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] {ac : G →* RingAut KK}
  {M : Type} [Field M] [Algebra k M] [CompactSpace G] {j : M →ₐ[k] KK}
  {N : Subgroup G} {n : ℕ} {x : Fin n → G} {O : Fin n → Place k KK}

theorem card_places_over_cusps_eq (hOrb : Orb_Cut) (hlin : Lin k ac) (hfix : Fix ac j) (hP : HasCuspStabilisers ac N x O) (malnormal_quotientKernel : Mal N x)
    (hN : N.Normal) (U : Subgroup G) (hNU : N ≤ U) (hU : IsOpen (U : Set G))
    (bp : Fin n → Place k M) (hbp : ∀ c, (O c).1.comap (j : M →+* KK) = (bp c).1) (S : Finset (Place k M))
    (hSb : ∀ V, V ∈ S ↔ ∃ c, bp c = V) {B : Type} [Field B] [Algebra k B] (j' : B →ₐ[k] KK) (i : M →ₐ[k] B)
    (hfix' : Fix (ac.comp U.subtype) j') (hji : ∀ m : M, j' (i m) = j m) (S' : Finset (Place k B))
    (hS' : ∀ V' : Place k B, V' ∈ S' ↔ ∃ V ∈ S, V'.1.comap (i : M →+* B) = V.1)
    {n1 : ℕ} {cb : Fin n1 → Fin n} {tb : Fin n1 → G} (hL : ListsCuspDoubleCosets x U cb tb) : S'.card = n1 := by
  classical
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen U hU).isCompact
  have hlinU : Lin k (ac.comp U.subtype) :=
    ⟨fun f c => hlin.1 f c, fun z => (hlin.2 z).preimage continuous_subtype_val⟩
  obtain ⟨c1, c2, c3⟩ := hOrb k B U KK (ac.comp U.subtype) j' hlinU hfix'
  have hF3 := (hOrb k M G KK ac j hlin hfix).2.2
  choose res hres using c2
  have hjj : (j' : B →+* KK).comp (i : M →+* B) = (j : M →+* KK) := RingHom.ext hji
  have hXj : ∀ b, (translatePlace hlin.1 (tb b) (O (cb b))).1.comap (j : M →+* KK) = (bp (cb b)).1 := fun b => by
    rw [tr_over hlin.1 hfix, hbp]
  have hresM : ∀ O' : Place k KK, (res O').1.comap (i : M →+* B) = O'.1.comap (j : M →+* KK) := fun O' => by
    rw [← hres, ValuationSubring.comap_comap, hjj]
  let β : Fin n1 → Place k B := fun b => res (translatePlace hlin.1 (tb b) (O (cb b)))
  have hmem : ∀ b, β b ∈ S' := fun b =>
    (hS' _).2 ⟨bp (cb b), (hSb _).2 ⟨_, rfl⟩, (hresM _).trans (hXj b)⟩
  have hinj : Function.Injective β := by
    intro b b' h
    have h1 := (hres _).trans ((congrArg Subtype.val h).trans (hres _).symm)
    obtain ⟨u, hu⟩ := (c3 _ _).1 h1
    have hu' : MapsPlaceTo ac (u : G) (translatePlace hlin.1 (tb b) (O (cb b))) (translatePlace hlin.1 (tb b') (O (cb b'))) := hu
    have h2 := (hF3 _ _).2 ⟨_, hu'⟩
    have hc : cb b = cb b' := cusp_places_injective hOrb hlin hfix hP malnormal_quotientKernel bp hbp
      (Subtype.ext ((hXj b).symm.trans (h2.trans (hXj b'))))
    have h3 := movesPlace_mul (movesPlace_mul (movesPlace_translatePlace hlin.1 (tb b) (O (cb b))) hu')
      (movesPlace_inv (movesPlace_translatePlace hlin.1 (tb b') (O (cb b'))))
    rw [← hc] at h3
    obtain ⟨z, hz, m, hm, hzm⟩ := Subgroup.mem_sup_of_normal_right.1 ((hP.1 _ _).1 h3)
    obtain ⟨b0, -, huniq⟩ := hL (cb b) (tb b)
    refine (huniq b ⟨rfl, 1, U.one_mem, 1, (Cyc _).one_mem, by group⟩).trans
      (huniq b' ⟨hc.symm, (u : G)⁻¹ * (tb b' * (z * m * z⁻¹) * (tb b')⁻¹),
        U.mul_mem (U.inv_mem u.2) (hNU (hN.conj_mem _ (hN.conj_mem m hm z) (tb b'))), z, hz, ?_⟩).symm
    calc tb b = (u : G)⁻¹ * tb b' * ((tb b')⁻¹ * ((u : G) * tb b)) := by group
      _ = (u : G)⁻¹ * tb b' * (z * m) := by rw [hzm]
      _ = _ := by group
  have himg : S' = Finset.univ.image β := by
    ext V'
    constructor
    · intro hV'
      obtain ⟨V, hV, hVi⟩ := (hS' V').1 hV'
      obtain ⟨c, rfl⟩ := (hSb V).1 hV
      obtain ⟨O', hO'⟩ := c1 V'
      have h1 : (O c).1.comap (j : M →+* KK) = O'.1.comap (j : M →+* KK) := by
        rw [hbp, ← hVi, ← hO', ValuationSubring.comap_comap, hjj]
      obtain ⟨f, hf⟩ := (hF3 _ _).1 h1
      obtain ⟨b, ⟨hb, u, hu, z, hz, hfe⟩, -⟩ := hL c f
      subst hb
      have h2 := movesPlace_mul (movesPlace_mul (movesPlace_inv (movesPlace_translatePlace hlin.1 (tb b) (O (cb b))))
        (movesPlace_inv (fixes_cuspPlace_of_mem_procyclic hP _ hz))) hf
      have e : f * (z⁻¹ * (tb b)⁻¹) = u := by rw [hfe]; group
      rw [e] at h2
      have h3 := (c3 _ _).2 ⟨⟨u, hu⟩, h2⟩
      exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, Subtype.ext ((hres _).symm.trans (h3.trans hO'))⟩
    · intro h
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h
      exact hmem b
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
