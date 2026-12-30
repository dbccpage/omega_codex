import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateStatements


namespace AbsoluteGrothendieck.CrossedProductTowers.LN
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_freeSys_of_genus_zero_atEveryPrime (X : CtxAtEveryPrime p) (hg : X.g = 0) : ∃ (m : ℕ) (_ : X.n = m + 1) (b : Fin m → (⊤ : Subgroup X.F)),
    FreeSys p ⊤ m b := by
  obtain ⟨H0, F, ρ, g, n, α, β, x, hyp, w01, good⟩ := X
  obtain rfl : g = 0 := hg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hyp.2.1.1; omega⟩
  have h := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hyp.2.1
  exact ⟨0 + 0 + m, by simp, _, h⟩

theorem projectiveLine_of_galoisTheory_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) : Line_Cut_atEveryPrime p := by
  rintro X A T hg ⟨hE, -, hF3, hF4⟩ ⟨τ, d, O, ν, h, h1, h2, h3, h3', h4, ⟨ci, hci⟩, ⟨c0, hc0⟩, h5⟩
  obtain ⟨ι, π, i1, i2, i3, i4, i5, i6, i7, i8⟩ := exists_embedding_algClosure_line_atEveryPrime T.toPre0AtEveryPrime hG hE h1 h2
  have hun : ∀ a, ι (unK τ a) = un p a := fun a => by
    cases a with
    | none => show ι τ⁻¹ = (tt p)⁻¹; rw [map_inv₀, i1]
    | some a => show ι (τ - _) = tt p - _; rw [map_sub, i1, i2]
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have hker : ∀ γ, FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ → π γ = 1 := by
    intro γ hγ
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := π γ)) (Ne.symm hne)
    refine hN (hγ (N.toSubgroup.comap π) inferInstance (N.isOpen.preimage i3) ?_ ?_) rfl
    · rw [Subgroup.index_comap_of_surjective _ i4]
      exact hP _ N.isOpen inferInstance
    · intro a ha O' hO' δ hδ
      let O1 : Place (Qb p) T.KK := ⟨O'.comap ι, fun c => by
        show ι _ ∈ O'
        rw [i2]
        exact hO'.1 c, fun ht => by
          have h6 : (unK τ a)⁻¹ ∈ O'.comap ι := by rw [ht]; exact ValuationSubring.mem_top _
          have h7 := hO'.2
          rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₂] at h7
          rcases h7 with h7 | h7
          · exact un_ne_zero₂ p a h7
          · exact h7 (by rw [← hun, ← map_inv₀]; exact h6)⟩
      have hm : T.MapsPlaceTo₃ (π δ) O1 O1 := (moves_place_iff_lineAction_atEveryPrime _ hE _ _ _).2 fun z => by
        show ι z ∈ O' ↔ ι _ ∈ O'
        rw [← i5]
        exact hδ _
      rcases hF4 O1 with h6 | ⟨c, t, h6⟩
      · show π δ ∈ N.toSubgroup
        rw [h6 _ hm]
        exact one_mem _
      · exfalso
        have h7 : O1 = lnPAtEveryPrime T.toPre0AtEveryPrime hE t (O c) := (hF3 c t).unique h6 fun g => by
          rw [stabilizes_translatedPlace_iff_atEveryPrime, (h5 c).1, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem]
        obtain ⟨-, -, -, u1, u2, u3, -⟩ := h5 c
        refine ha ⟨c, eq_of_ov_of_ov p (O := O') ⟨hO'.1, ?_⟩ hO'⟩
        rw [← hun, ← comap_valuation_lt_one_iff₆, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂]
        right
        show ¬ _ ∈ O1.1
        rw [h7, mem_translatedPlace_atEveryPrime, (mem_fixedField_iff_lineAction_atEveryPrime _ hE ⊤ _).1 (inv_mem u1) _ (Subgroup.mem_top _)]
        exact ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).1 u3).resolve_left u2
  have hker2 : ∀ γ, π γ = 1 → FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ := by
    obtain ⟨m, hm, b, hb⟩ := exists_freeSys_of_genus_zero_atEveryPrime X hg
    have hr : Set.range (d ∘ Fin.cast hm.symm) = Set.range d :=
      (finCongr hm.symm).surjective.range_comp d
    rw [← hr] at hker ⊢
    exact gens p m _ X.F b π (h4.comp (Fin.cast_injective _)) hP hb i3 i4 hker
  refine ⟨d, π, rootOfUnityPadicPow₂ p (h⁻¹ : ℤ_[p]ˣ), h4, i3, i4, fun γ => ⟨hker2 γ, hker γ⟩, fun σ => ?_, rootOfUnityPadicPow_primitive_compatible p _, fun c => ?_⟩
  · let e : T.E := ⟨SemidirectProduct.inr σ, hE ▸ Subgroup.mem_top _⟩
    have he : ∀ (g : X.F) z, T.act e (lnAAtEveryPrime T.toPre0AtEveryPrime hE g z) = lnAAtEveryPrime T.toPre0AtEveryPrime hE (A.ρ1 σ g) (T.act e z) := by
      intro g z
      have h6 : e * ⟨SemidirectProduct.inl g, mem_geometricSubgroup_of_eq_top_atEveryPrime _ hE g⟩ = ⟨SemidirectProduct.inl (A.ρ1 σ g), mem_geometricSubgroup_of_eq_top_atEveryPrime _ hE _⟩ * e := by
        apply Subtype.ext
        show SemidirectProduct.inr σ * SemidirectProduct.inl g =
          SemidirectProduct.inl (A.ρ1 σ g) * (SemidirectProduct.inr σ : ArithSemidirectProduct₂AtEveryPrime A)
        rw [SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]
      have h7 := congrArg (fun u => T.act u z) h6
      simp only [map_mul] at h7
      exact h7
    refine ⟨h3' σ, ?_⟩
    · obtain ⟨T1, hT⟩ := i6 (T.act e)
      refine ⟨T1, by rw [← i1, hT, h3], fun c => by rw [← i2, hT, T.semi, i2]; rfl, fun γ γ' hγ => ?_⟩
      refine eq_of_lineAction_eq_atEveryPrime T.toPre0AtEveryPrime hE fun z => ι.injective ?_
      obtain ⟨z, rfl⟩ := (T.act e).surjective z
      rw [← i5, ← hT, hγ, i5, hT, he]
  · obtain ⟨u0, ⟨-, u1⟩, ⟨e, e1, e2, e3⟩, u2⟩ := h5 c
    obtain ⟨O', hO'⟩ := exists_valuationSubring_comap_eq₁₇ ι (O c).1
    have hm : ∀ z, ι z ∈ O' ↔ z ∈ (O c).1 := fun z => by rw [← hO']; rfl
    obtain ⟨γ0, hγ0⟩ := i4 (X.x c)
    have hx := (moves_place_iff_lineAction_atEveryPrime _ hE _ _ _).1 ((u0 (X.x c)⁻¹).2
      (inv_mem (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))))
    obtain ⟨δ, hδ1, hδ2⟩ := i8 (O'.comap (γ0⁻¹ : RatFuncAbsGaloisGroup p).toRingEquiv.toRingHom) O' fun z => by
      show γ0⁻¹ (ι z) ∈ O' ↔ _
      rw [i5, hm, hm, map_inv, hγ0, ← hx]
    have hπ : π (δ * γ0) = X.x c := by rw [map_mul, hδ1, hγ0, one_mul]
    refine ⟨O', δ * γ0, ⟨fun a => by rw [← i2, hm]; exact (O c).2.1 a, ?_⟩, fun z => ?_, by rw [hπ], fun k r hr => ?_⟩
    · rw [← hun, ← comap_valuation_lt_one_iff₆, hO']
      exact u2.2.2.1
    · rw [AlgEquiv.mul_apply, ← hδ2]
      show _ ↔ γ0.symm (γ0 z) ∈ O'
      rw [AlgEquiv.symm_apply_apply]
    · obtain ⟨s, rfl⟩ := i7 r fun γ hγ => kummer_apply_root_un_eq_of_inM p (D := Set.range d) ⟨c0, hc0⟩ ⟨ci, hci⟩ ⟨c, rfl⟩ hr (hker2 γ hγ)
      have hs : s ^ p ^ k = unK τ (d c) := ι.injective (by rw [map_pow, hr, hun])
      have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [zero_pow hN.ne'] at hs
        exact u2.2.1 hs.symm
      have h6 := u1 _ s k u2 (by rw [← map_pow, hs])
      rw [action_eq_lineAction_atEveryPrime _ hE] at h6
      obtain ⟨ζ, -, hζ⟩ := exists_root_of_unity_eq_algebraMap p (z := lnAAtEveryPrime T.toPre0AtEveryPrime hE (ν c) s / s) hN (by
        rw [div_pow, ← map_pow, hs, (mem_fixedField_iff_lineAction_atEveryPrime _ hE ⊤ _).1 u2.1 _ (Subgroup.mem_top _), div_self u2.2.1])
      rw [hζ] at h6
      have h7 : ζ = algClosureRootOfUnity p k := eq_of_congruentToConstant_algebraMap (O c).2.1 h6
      rw [h7, div_eq_iff hs0, ← e3] at hζ
      have h8 := lineAction_padic_pow_root_atEveryPrime T.toPre0AtEveryPrime hE e1 _ (h⁻¹ : ℤ_[p]ˣ) hζ
      rw [Units.mul_inv, e2] at h8
      rw [i5, hπ, h8, map_mul, i2]

end

end AbsoluteGrothendieck.CrossedProductTowers.LN
