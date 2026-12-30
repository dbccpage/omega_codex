import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.PlacesOverCount
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.PlacesOverCount₂ in
theorem ArtinAllFieldsProofs.Z.B.headResCount_holds : ArtinAllFieldsProofs.Z.B.HeadResCount := by
  unfold ArtinAllFieldsProofs.Z.B.HeadResCount
  intro hR hI p _ ι E _ _ ιE hs K _ _ _ K₁ _ _ _ hab S hS hu N hN Q w hQ
  have hK : IsTotallyComplex K := by
    have := hs.imag
    exact isTotallyComplex_of_algebra E K
  have : IsGalois K K₁ := hab.1
  let : CommGroup (K₁ ≃ₐ[K] K₁) :=
    { (inferInstance : Group (K₁ ≃ₐ[K] K₁)) with mul_comm := IsMulCommutative.is_comm.comm }
  have hopen : IsOpen (N.toMonoidHom.range : Set (Gal K S)) :=
    ArtinAllFieldsLemmas.KatzArtinFormalismAssembly.isOpen_range hR ArtinAllFieldsProofs.Z.U.headProfinite_holds K K₁ hab hK S hS.finite hu N hN
  obtain ⟨rec, hsurj, hker, -, hloc⟩ := hR K K₁ hab hK S hS.finite hu N hN
  have hk : ∀ g, rec g = 1 ↔ g ∈ N.toMonoidHom.range := fun g => by
    rw [hker g, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
      (Subgroup.isClosed_of_isOpen _ hopen).closure_eq, SetLike.mem_coe]
  let f := rec.comp (atW w S)
  have hf : ∀ u, f u = 1 ↔ ∃ x : Q.adicCompletion K₁, x ≠ 0 ∧ locNorm K K₁ Q w x = (u : w.adicCompletion K) := fun u => by
    have h := hloc w Q hQ (emb w u) fun v hv => emb_ne w u hv
    rw [emb_self] at h
    exact h
  have hfr : Nat.card f.range = Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K) := by
    rw [← Subgroup.index_ker, ← hI K K₁ hab Q w hQ]
    refine congrArg Subgroup.index (le_antisymm (fun u hu' => ?_) ?_)
    · exact Subgroup.subset_closure ((hf u).1 hu')
    · exact (Subgroup.closure_le _).2 fun u hu' => (hf u).2 hu'
  have hge : f.range.index = Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} := by
    have e := (f.range.index_mul_card).trans (card_over_mul hQ).symm
    rw [← hfr] at e
    exact mul_right_cancel₀ Nat.card_pos.ne' e
  have hfac : ∀ α : Gal K S →* ℂ_[p]ˣ, (∀ g, α (N g) = 1) ↔ rec.ker ≤ α.ker := fun α => by
    refine ⟨fun h g hg => ?_, fun h g => h ((hk _).2 ⟨g, rfl⟩)⟩
    obtain ⟨g', rfl⟩ := (hk g).1 hg
    exact h g'
  let lift := (Equiv.subtypeEquivRight hfac).trans (rec.liftOfSurjective hsurj)
  have lift_spec : ∀ (α) (g : Gal K S), lift α (rec g) = α.1 g := fun α g =>
    MonoidHom.liftOfRightInverse_comp_apply rec _ (Function.rightInverse_surjInv hsurj) _ g
  have hsm : ∀ (α) (u : (w.adicCompletion K)ˣ),
      smoothCharacterAt ι S (Subtype.val α) (fun _ => 0) w (u : w.adicCompletion K) = inv ι (lift α (f u) : ℂ_[p]) := fun α u => by
    rw [smoothPartAt_weight_zero, ← lift_spec α (atW w S u)]
    rfl
  have hsm' : ∀ (α) (x : w.adicCompletion K) (hx : x ≠ 0),
      smoothCharacterAt ι S (Subtype.val α) (fun _ => 0) w x = inv ι (lift α (f (Units.mk0 x hx)) : ℂ_[p]) :=
    fun α x hx => hsm α (Units.mk0 x hx)
  have hz : ∀ (α : Gal K S →* ℂ_[p]ˣ) (x : w.adicCompletion K) (hx : x ≠ 0),
      smoothCharacterAt ι S α (fun _ => 0) w x = inv ι (α (atW w S (Units.mk0 x hx)) : ℂ_[p]) :=
    fun α x hx => smoothPartAt_weight_zero ι w S α (Units.mk0 x hx)
  refine ⟨fun α => ?_, fun β hβ hβ0 hβN => ?_⟩
  · refine ⟨fun x => if x = 0 then 0 else smoothCharacterAt ι S α.1 (fun _ => 0) w x, ⟨fun x y hx hy => ?_, fun x hx => ?_, ?_⟩,
      if_pos rfl, fun x hx => ?_, fun x hx => (if_neg hx).symm⟩
    · simp only [if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy)]
      have e := hsm α (Units.mk0 x hx * Units.mk0 y hy)
      rw [Units.val_mul, Units.val_mk0, Units.val_mk0, map_mul] at e
      rw [e, hsm' α x hx, hsm' α y hy]
      apply ι.injective
      rw [map_mul ι, ι_inv_char, ι_inv_char, ι_inv_char, map_mul, Units.val_mul]
    · simp only [if_neg hx]
      rw [hsm' α x hx]
      intro h0
      have := ι_inv_char ι (lift α) (f (Units.mk0 x hx))
      rw [h0, map_zero] at this
      exact Units.ne_zero _ this.symm
    · filter_upwards [eventually_localClassMap_mem w S hopen, eventually_ne_nhds one_ne_zero] with x hx hx0
      rw [if_neg hx0, hz α.1 x hx0]
      obtain ⟨g, hg⟩ := hx (Units.mk0 x hx0) rfl
      rw [← hg, show α.1 (N.toMonoidHom g) = 1 from α.2 g, Units.val_one, ← map_one ι, inv_apply]
    · obtain ⟨y₁, hy₁, rfl⟩ : ∃ y₁ : (FiniteAdeles₆ K₁)ˣ, (∀ Q', Q' ≠ Q → y₁.val Q' = 1) ∧ y₁.val Q = x :=
        ⟨emb Q (Units.mk0 x hx), fun v hv => emb_ne Q _ hv, emb_self Q _⟩
      have h0 := ArtinAllFieldsLemmas.SmoothPartLocalNorm.locNorm_ne_zero hQ hy₁
      simp only [if_neg h0]
      rw [ hsm' α _ h0,
        (hf (Units.mk0 _ h0)).2 ⟨_, hx, rfl⟩, map_one, Units.val_one, ← map_one ι, inv_apply]
  · obtain ⟨hmul, hne, -⟩ := hβ
    let b : (w.adicCompletion K)ˣ →* ℂ_[p]ˣ :=
      { toFun := fun u => Units.mk0 (ι (β u)) ((map_ne_zero ι).2 (hne _ u.ne_zero))
        map_one' := Units.ext <| by
          have h := hmul 1 1 one_ne_zero one_ne_zero
          rw [one_mul] at h
          show ι (β 1) = 1
          rw [(mul_eq_left₀ (hne 1 one_ne_zero)).1 h.symm, map_one]
        map_mul' := fun u u' => Units.ext <| by
          show ι (β _) = ι (β _) * ι (β _)
          rw [Units.val_mul, hmul _ _ u.ne_zero u'.ne_zero, map_mul] }
    have hb : f.rangeRestrict.ker ≤ b.ker := fun u hu' => by
      rw [f.ker_rangeRestrict] at hu'
      obtain ⟨x, hx, e⟩ := (hf u).1 hu'
      apply Units.ext
      show ι (β u) = 1
      rw [← e, hβN x hx, map_one]
    let χ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨b, hb⟩
    have χ_spec : ∀ u, χ (f.rangeRestrict u) = b u := fun u =>
      MonoidHom.liftOfRightInverse_comp_apply f.rangeRestrict _
        (Function.rightInverse_surjInv f.rangeRestrict_surjective) _ u
    rw [← hge, ← card_ext p f.range χ]
    refine Nat.card_congr (lift.subtypeEquiv fun α => ⟨fun h => ?_, fun h x hx => ?_⟩)
    · refine MonoidHom.ext fun d => ?_
      obtain ⟨u, rfl⟩ := f.rangeRestrict_surjective d
      rw [χ_spec]
      apply Units.ext
      show (lift α (f u) : ℂ_[p]) = ι (β u)
      rw [← h _ u.ne_zero, hsm, ι_inv_char]
    · rw [hsm' α x hx]
      have e := DFunLike.congr_fun h (f.rangeRestrict (Units.mk0 x hx))
      rw [χ_spec] at e
      change lift α (f (Units.mk0 x hx)) = _ at e
      rw [e]
      exact inv_apply ι _
