import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.ConeTranslation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanOfComponentFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan ArtinGalois.FineOrderedFan

theorem locallyFiniteOrderedFan_of_componentFans (h : CFanEx) : OFanLEx := by
  intro K _ _ N X o hS c' hc' ε hε
  have hd : 0 < Fintype.card X.ι := by
    obtain ⟨φ⟩ := Fintype.card_pos_iff.1 (ArtinGaloisProofs.z4trunc.card_pos X)
    exact Fintype.card_pos_iff.2 ⟨(φ, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩
  let rel : Setoid (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :=
    { r := fun q q' => ∃ g : GL (Fin N) K, iK K N g • q = q'
      iseqv := ⟨fun q => ⟨1, by rw [map_one, one_smul]⟩,
        fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, map_inv, inv_smul_smul]⟩,
        fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, by rw [map_mul, mul_smul, hg, hg']⟩⟩ }
  let rep : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → FiniteAdelicGeneralLinear₂ K N ⧸ X.U := fun q => (Quotient.mk rel q).out
  have hrep : ∀ q, ∃ g : GL (Fin N) K, iK K N g • rep q = q := fun q => Quotient.mk_out (s := rel) q
  have hrep_eq : ∀ q q', (∃ g : GL (Fin N) K, iK K N g • q = q') → rep q = rep q' := fun q q' hq => by
    show (Quotient.mk rel q).out = (Quotient.mk rel q').out
    rw [Quotient.sound (s := rel) hq]
  have hrep_rep : ∀ q, rep (rep q) = rep q := fun q => hrep_eq _ _ (hrep q)
  choose S hSC using fun q => h K N X o hS ε hε q
  let T : Set (Fin (Fintype.card X.ι) → X.Z) :=
    {σ | ∃ (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), ∃ s ∈ S (rep q), σ = tr X g (lift X s (rep q))}
  have hnorm : ∀ σ ∈ T, ∀ (g₀ : GL (Fin N) K) (q₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), X.tag σ = iK K N g₀ • rep q₀ →
      ∃ s₁ ∈ S (rep q₀), σ = tr X g₀ (lift X s₁ (rep q₀)) := by
    rintro σ ⟨g, q, s, hs, rfl⟩ g₀ q₀ ht
    rw [tr_lift, tag_lift X hd] at ht
    have hr : rep q = rep q₀ := by
      rw [← hrep_rep q, ← hrep_rep q₀]
      exact hrep_eq _ _ ⟨g₀⁻¹ * g, by rw [map_mul, mul_smul, ht, map_inv, inv_smul_smul]⟩
    rw [hr] at hs ⊢
    have hh : iK K N (g₀⁻¹ * g) • rep q₀ = rep q₀ := by
      rw [map_mul, mul_smul, ← hr, ht, hr, map_inv, inv_smul_smul]
    refine ⟨_, (hSC (rep q₀)).1 _ hh s hs, ?_⟩
    conv_rhs => rw [← hh, ← tr_lift, ← ArtinGaloisProofs.z4comb.tr_mul, mul_inv_cancel_left]
  have hmemT : ∀ (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), ∀ s ∈ S (rep q), tr X g (lift X s (rep q)) ∈ T :=
    fun g q s hs => ⟨g, q, s, hs, rfl⟩
  have hvert : ∀ σ ∈ T, ∀ i, (σ i).2 = X.tag σ := by
    rintro σ ⟨g, q, s, hs, rfl⟩ i
    rw [tr_lift, tag_lift X hd]
    rfl
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro g' σ ⟨g, q, s, hs, rfl⟩
    rw [← ArtinGaloisProofs.z4comb.tr_mul]
    exact hmemT _ q s hs
  · rintro σ ⟨g, q, s, hs, rfl⟩
    obtain ⟨hc, hn⟩ := (hSC (rep q)).2.1 s hs
    exact ⟨fun i => ArtinGaloisProofs.StabilizerFiniteness.act_cone X g (hc i), fun i j => rfl, fun i j => near_act X ε g (hn i j)⟩
  · rintro σ ⟨g, q, s, hs, rfl⟩
    rw [ArtinGaloisProofs.OrientationInvariance.orient_tr]
    exact (hSC (rep q)).2.2.1 s hs
  · rintro ⟨y, q⟩ hy -
    obtain ⟨g₀, hg₀⟩ := hrep q
    obtain ⟨s, hs, hys⟩ := (hSC (rep q)).2.2.2.1 (X.act g₀⁻¹ y) (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hy)
    refine ⟨_, hmemT g₀ q s hs, ?_, ?_⟩
    · have := closure_openSimplexCone_tr X g₀ hys
      rwa [act_act_inv] at this
    · rw [tr_lift, tag_lift X hd, hg₀]
  · intro σ hσ σ' hσ' htag hne
    obtain ⟨g, q, s, hs, rfl⟩ := hσ
    have ht : X.tag (tr X g (lift X s (rep q))) = iK K N g • rep q := by rw [tr_lift, tag_lift X hd]
    obtain ⟨s₁, hs₁, rfl⟩ := hnorm σ' hσ' g q (htag ▸ ht)
    obtain ⟨w, hw, hw'⟩ := hne
    rw [(hSC (rep q)).2.2.2.2.1 s hs s₁ hs₁ ⟨_, openSimplexCone_tr_inv X g hw, openSimplexCone_tr_inv X g hw'⟩]
  · rintro ⟨y, q⟩ hy
    obtain ⟨g₀, hg₀⟩ := hrep q
    obtain ⟨V, hV, hVf⟩ := (hSC (rep q)).2.2.2.2.2.1 (X.act g₀⁻¹ y) (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hy)
    refine ⟨X.act g₀⁻¹ ⁻¹' V, (ArtinGaloisProofs.StabilizerFiniteness.act_cont X g₀⁻¹).continuousAt.preimage_mem_nhds hV, ?_⟩
    refine (hVf.image fun s => tr X g₀ (lift X s (rep q))).subset ?_
    rintro σ ⟨hσ, ⟨w, hw, hwV⟩, hq⟩
    obtain ⟨s₁, hs₁, rfl⟩ := hnorm σ hσ g₀ q (by rw [← hq, hg₀])
    exact ⟨s₁, ⟨hs₁, ⟨_, closure_openSimplexCone_tr_inv X g₀ hw, hwV⟩⟩, rfl⟩
  · intro e σ hσ k hmeet
    obtain ⟨t, -, a₀, -, -⟩ := hmeet
    have hd1 : 0 < Fintype.card X.ι - 1 := a₀.pos
    obtain ⟨g, q, s, hs, rfl⟩ := hσ
    obtain ⟨s', hs', hne, hface, hor, huniq⟩ := (hSC (rep q)).2.2.2.2.2.2 e hd1 s hs k
    refine ⟨tr X g (lift X s' (rep q)), hmemT g q s' hs', ?_, ?_, ?_, ?_⟩
    · exact fun h' => hne (lift_injective X (tr_injective X g h'))
    · rw [face_tr, face_tr, hface]
    · rw [ArtinGaloisProofs.OrientationInvariance.orient_tr, ArtinGaloisProofs.OrientationInvariance.orient_tr, hor]
    · intro σ'' hσ'' k'' hf
      have htag : X.tag σ'' = iK K N g • rep q := by
        rw [← hvert σ'' hσ'' (e ▸ k''.succAbove a₀)]
        have h1 := congrFun hf a₀
        simp only [face] at h1
        rw [h1, hvert _ (hmemT g q s hs), tr_lift, tag_lift X hd]
      obtain ⟨s₁, hs₁, rfl⟩ := hnorm σ'' hσ'' g q htag
      rw [face_tr, face_tr] at hf
      rcases huniq s₁ hs₁ k'' (tr_injective X g hf) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1], h2⟩
      · exact Or.inr ⟨by rw [h1], h2⟩

end ArtinGaloisProofs.OrderedFanOfComponentFan
