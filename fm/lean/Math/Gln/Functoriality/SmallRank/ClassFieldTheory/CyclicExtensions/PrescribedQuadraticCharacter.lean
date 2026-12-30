import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.QuadraticCMStep
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.A AutomorphicRepresentationsGL GrunwaldSplitAuxiliaryPlaces

theorem quadratic_step_prescribed_character (hPl : Places) (hSF : SplitF) : QuadraticExtensionWithCharacter := by
  intro k _ _ B U t₀ η hU ht₀ hB₀ hc₀ hηc hη2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have hK : kp k ≤ k := maximalRealSubfield_le₃ k
  have hPm : ∀ v : Pl k, ((ptV k v).P).IsMaximal := fun v => (ptV k v).max
  have hPo : ∀ v : Pl k, ((ptV k v).P).under (𝓞 k) = v.asIdeal := fun v => (ptV k v).ov
  have plck : ∀ v : Pl k, @placeUnderMaximalIdeal₃ k _ (ptV k v).P (hPm v) = v := fun v => HeightOneSpectrum.ext (hPo v)
  let uv : Pl k → Pl (kp k) := fun v => @placeUnderMaximalIdeal₃ (kp k) _ (ptV k v).P (hPm v)
  let Rn := B.filter fun v => ¬ Split v
  have same : ∀ v w : Pl k, uv v = uv w → w = v ∨ w = cv v := fun v w e => by
    have := @place_eq_or_eq_conjPlace k _ _ (ptV k v).P (ptV k w).P (hPm v) (hPm w) e
    rwa [plck, plck] at this
  have hinj : ∀ v ∈ Rn, ∀ w, uv v = uv w → w = v := fun v h w e =>
    (same v w e).elim id fun e' => e'.trans (not_not.1 (Finset.mem_filter.1 h).2)
  have hsa₀ : SplitAt (ptV k t₀).P (kp k) k := (@split_iff k _ _ (ptV k t₀).P (hPm t₀)).1 (by rw [plck]; exact ht₀)
  obtain ⟨F₀, hF₁, hF₂⟩ := split_F hK t₀ (ptV k t₀).P (hPm t₀) (hPo t₀) hsa₀
  have hη2' : ∀ x, η x ^ 2 = 1 := fun x => by have := congrArg (fun f => f x) hη2; simpa using this
  let c₀ : ((uv t₀).adicCompletion (kp k))ˣ →* Multiplicative (ZMod 2) :=
    lhom (η.comp (Units.map F₀.toRingHom.toMonoidHom)) fun x => hη2' _
  have hu₀ : ∀ v ∈ B ∪ U, uv v ≠ uv t₀ := fun v hv e => by
    rcases same t₀ v e.symm with rfl | rfl
    · exact hB₀ hv
    · exact hc₀ hv
  obtain ⟨N', hN'f, hXN', hNml, -⟩ := exists_normal' (N := k) inferInstance
  have := hN'f
  obtain ⟨B', hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B (insert (uv t₀) ((B ∪ U).image uv)) (m := 1) one_ne_zero
  obtain ⟨Q, hQ, hQB, hQs, -⟩ := exists_t hC (hK.trans hXN') B' hB 0
  have := hQ
  let t := placeUnderMaximalIdeal₃ (kp k) Q
  have ht : t ∉ insert (uv t₀) ((B ∪ U).image uv) := (@hB' Q hQ hQB).1
  have tsp : SplitAt Q (kp k) k := fun g hg => Gal_anti hXN' (hQs hg)
  let S' : Finset (Pl (kp k)) := insert t (Rn.image uv)
  have h₀S' : uv t₀ ∉ S' := fun h => by
    rcases Finset.mem_insert.1 h with e | h
    · exact ht (e ▸ Finset.mem_insert_self _ _)
    · obtain ⟨v, hv, e⟩ := Finset.mem_image.1 h
      exact hu₀ v (Finset.mem_union_left _ (Finset.mem_filter.1 hv).1) e
  let l := ideleCharOfLocalChars S' id (fun w => ut (d := 2) w) * c₀.comp (evI (uv t₀))
  let S : Finset (Pl (kp k)) := insert t (insert (uv t₀) ((B ∪ U).image uv))
  have hS' : ∀ w ∈ S', w ∈ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Finset.mem_insert_self _ _
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_union_left _ (Finset.mem_filter.1 hv).1)))
  have hlj : ∀ w y, w ≠ uv t₀ → l (localIdeleEmbedding₂ w y) = if w ∈ S' then ut w y else 1 := fun w y hw => by
    show ideleCharOfLocalChars S' id _ (localIdeleEmbedding₂ w y) * c₀ (evI (uv t₀) (localIdeleEmbedding₂ w y)) = _
    rw [ideleEval_localIdele_of_ne (Ne.symm hw), map_one, mul_one]
    split_ifs with h
    · exact idc_jI_eq_of_mem S' id _ (Set.injOn_id _) h y
    · exact idc_jI_eq_one_of_ne S' id _ (fun i hi e => h (by rw [← show i = w from e]; exact hi)) y
  have hl₀ : ∀ y, l (localIdeleEmbedding₂ (uv t₀) y) = c₀ y := fun y => by
    show ideleCharOfLocalChars S' id _ (localIdeleEmbedding₂ (uv t₀) y) * c₀ (evI (uv t₀) (localIdeleEmbedding₂ (uv t₀) y)) = _
    rw [ideleEval_localIdele_self, idc_jI_eq_one_of_ne S' id _ (fun i hi e => h₀S' (by rw [← show i = uv t₀ from e]; exact hi)), one_mul]
  have hlu : ∀ w y, w ≠ uv t₀ → WeilDeligneTheory.F.od y = 0 → l (localIdeleEmbedding₂ w y) = 1 := fun w y hw hy => by
    rw [hlj w y hw]; split_ifs
    · exact ut_of_od_eq_zero w y hy
    · rfl
  have hl : ∀ᶠ a in 𝓝 1, l a = 1 := by
    have hcont : Continuous (η.comp (Units.map F₀.toRingHom.toMonoidHom)) :=
      hηc.comp (Continuous.units_map _ hF₁.1)
    have h1 := idc_eventually_eq_one S' id (fun w => ut (d := 2) w) fun w => ut_eventually_nhds_one w
    have h3 : ∀ᶠ y in 𝓝 (1 : ((uv t₀).adicCompletion (kp k))ˣ), c₀ y = 1 := by
      filter_upwards [evt _ hcont fun x => hη2' _] with y hy
      exact zc_injective 2 ((zc_lhom_eq_apply _ _ y).trans (hy.trans (map_one _).symm))
    have h2 : ∀ᶠ a : IdeleGroup₄ (kp k) in 𝓝 1, c₀ (evI (uv t₀) a) = 1 :=
      (continuous_ideleComponent₄ (uv t₀)).continuousAt.eventually (by rw [map_one]; exact h3)
    filter_upwards [h1, h2] with a a1 a2
    show ideleCharOfLocalChars S' id _ a * c₀ (evI (uv t₀) a) = 1
    rw [a1, a2, one_mul]
  have hq : 2 = 2 → ∀ a : (kp k)ˣ, (∃ y ∈ k, y ∉ kp k ∧ y ^ 2 = ((a : kp k) : Qb)) →
      l (principalIdele₄ (kp k) a) = 1 := by
    rintro - a ⟨y, hy, -, e⟩
    show ideleCharOfLocalChars S' id _ (principalIdele₄ (kp k) a) * c₀ (evI (uv t₀) (principalIdele₄ (kp k) a)) = 1
    obtain ⟨z, hz⟩ := sq_split (hPm t₀) (hPo t₀) F₀ hF₁ a hy e
    rw [hz, map_pow, multiplicative_zmod_pow_eq_one₃, mul_one, ideleCharOfLocalChars_apply]
    refine Finset.prod_eq_one fun w _ => ?_
    obtain ⟨P, hP, rfl⟩ := exists_over w
    show Multiplicative.ofAdd (((WeilDeligneTheory.F.od (evI (placeUnderMaximalIdeal₃ (kp k) P) (principalIdele₄ (kp k) a)) : ℤ)) : ZMod 2) = 1
    rw [order_principalIdele]
    exact ofAdd_zmod_two_eq_one_iff_even.2 (even_ord hU P a hy e)
  obtain ⟨μ, T, hTS, hTs, hμo, hμp, hμl⟩ := muT hC (kp k) k hK (relIndex_gal_realSubfield_eq_two k) Nat.prime_two S l hl hq
  have hμS : ∀ a, (∀ w ∉ S, evI w a = 1) → μ a = l a := fun a ha =>
    hμl a (mem_idelesUnitOutside₂.2 fun w hw => by rw [ha w hw]; simp) fun w hw =>
      ⟨1, by rw [one_pow, ha w (Finset.disjoint_left.1 hTS hw)]⟩
  have hμj : ∀ w ∈ S, ∀ y, μ (localIdeleEmbedding₂ w y) = l (localIdeleEmbedding₂ w y) := fun w hw y =>
    hμS _ fun w' hw' => ideleEval_localIdele_of_ne (fun e => hw' (by rw [e]; exact hw)) y
  have hμu : ∀ w ∉ T, w ≠ uv t₀ → ∀ y, WeilDeligneTheory.F.od y = 0 → μ (localIdeleEmbedding₂ w y) = 1 := fun w hw hw₀ y hy => by
    have ev : ∀ w', w' ≠ w → evI w' (localIdeleEmbedding₂ w y) = 1 := fun w' h => ideleEval_localIdele_of_ne h y
    rw [hμl _ (mem_idelesUnitOutside₂.2 fun w' _ => ?_) (fun w' hw' => ⟨1, ?_⟩), hlu w y hw₀ hy]
    · by_cases e : w' = w
      · subst e; rw [ideleEval_localIdele_self]; exact (WeilDeligneTheory.F.completion_ord_eq_iff.1 hy).trans (by simp)
      · rw [ev w' e]; simp
    · rw [one_pow, ev w' fun e => hw (e ▸ hw')]
  obtain ⟨ξp, N, hN, h0, -, h4, h5⟩ := exists_gal (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) μ hμo hμp
  have hr : RealTrivial ξp := fun φ c hc => by
    obtain ⟨w, -, e⟩ := real_glob ClassFieldsTheory.classFieldTheory_of_reciprocity.gr φ c hc
    have := h4 _ _ e
    rw [hμS _ fun w' _ => ideleComponent_infinite_eq_one₂ w' _] at this
    change ideleCharOfLocalChars S' id _ _ * c₀ (evI (uv t₀) _) = _ at this
    rw [ideleCharOfLocalChars_infinite, ideleComponent_infinite_eq_one₂, map_one, one_mul] at this
    exact inv_eq_one.1 this.symm
  have hWd : ∀ (P : Ideal Zb) [hP : P.IsMaximal], placeUnderMaximalIdeal₃ (kp k) P ∈ S' → ∀ w : (dn (K := kp k) P hP).W,
      μ (localIdeleEmbedding₂ (placeUnderMaximalIdeal₃ (kp k) P) (weilReciprocityMap (dn (K := kp k) P hP) w)) =
        Multiplicative.ofAdd ((-deg (kp k) P w : ℤ) : ZMod 2) := by
    intro P hP hm w
    rw [hμj _ (hS' _ hm), hlj _ _ (fun e => h₀S' (e ▸ hm)), if_pos hm]
    show Multiplicative.ofAdd _ = _
    have hv := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).val (dn (K := kp k) P hP) w
    rw [(WeilDeligneTheory.F.completion_ord_eq_iff (n := -deg (kp k) P w)).2 (by rw [hv, neg_neg])]
  obtain ⟨hW, hdeg, -, -⟩ := WeilDeligneTheory.weil.phi (dn (K := kp k) Q hQ)
  have g0N : Phi (kp k) Q ∈ Gal N' := hQs ((WeilDeligneTheory.weil.le (dn (K := kp k) Q hQ)).2 hW)
  have g0k : Phi (kp k) Q ∈ Gal k := Gal_anti hXN' g0N
  have hne : ξp ⟨_, Gal_anti hK g0k⟩ ≠ 1 := by
    have hWt : μ (localIdeleEmbedding₂ t (weilReciprocityMap ⟨kp k, inferInstance, t, Q, hQ, rfl⟩ ⟨_, hW⟩)) =
        Multiplicative.ofAdd ((-deg (kp k) Q (Phi (kp k) Q) : ℤ) : ZMod 2) :=
      hWd Q (Finset.mem_insert_self _ _) ⟨_, hW⟩
    rw [← h5 t Q hQ rfl ⟨_, hW⟩ ⟨_, Gal_anti hK g0k⟩ _ rfl (isConcentratedAt_localIdeleInclusion _ _), hWt, Ne, ofAdd_zmod_two_eq_one_iff_even, hdeg, neg_neg]
    exact Int.not_even_one
  obtain ⟨k', _, _, s, σ, C, hU', -, hmem, hkp⟩ := build (hN := hN) h0 hr hU k g0k g0k hne
  have nsAt : ∀ (P : Ideal Zb) [P.IsMaximal], ¬ Split (placeUnderMaximalIdeal₃ k P) → ¬ SplitAt P (kp k) k :=
    fun P _ h hs => h ((split_iff k P).2 hs)
  have ns_uv : ∀ v : Pl k, ¬ Split v → uv v ∉ T ∧ uv v ≠ uv t₀ := fun v hv => ⟨fun hT => by
    obtain ⟨Q', hQ', e, hs⟩ := hTs _ hT
    exact hv (by rw [← plck v]; exact @split_of k _ _ (ptV k v).P Q' (hPm v) hQ' e.symm hs), fun e =>
    hv (by rw [← plck v]; exact @split_of k _ _ (ptV k v).P (ptV k t₀).P (hPm v) (hPm t₀) e hsa₀)⟩
  have hloc1 : ∀ v ∈ B ∪ U, (heckeCharOfGaloisChar₃ (continuous_restrictedComplexChar hK hN h0)).loc v = 1 := fun v hv => by
    refine MonoidHom.ext fun b => (heckeCharOfGaloisChar_loc _ v b).trans ?_
    have hvS : uv v ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
    by_cases hvn : v ∈ Rn
    · have hns : ¬ SplitAt (ptV k v).P (kp k) k :=
        @nsAt _ (hPm v) (by rw [plck]; exact (Finset.mem_filter.1 hvn).2)
      obtain ⟨w, rfl⟩ := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).surj ⟨k, inferInstance, v, _, hPm v, hPo v⟩ b
      rw [loc_rec hK hN h0 h5 v _ (hPm v) (hPo v) w]
      have hm : uv v ∈ S' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hvn)
      rw [@hWd _ (hPm v) hm]
      have hev := (parity hU _ (hPm v) hns ⟨w, W_le hK (hPm v) (hPo v) w⟩).1 (weilGroup_le_loc w.2).2
      rw [ofAdd_zmod_two_eq_one_iff_even.2 (even_neg.2 hev), map_one]; rfl
    · refine loc_one hK hN h0 h5 v _ (hPm v) (hPo v) (fun y => ?_) b
      rw [hμj _ hvS, hlj _ _ (hu₀ v hv), if_neg]
      intro hm
      rcases Finset.mem_insert.1 hm with e | hm
      · exact ht (by rw [← e]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
      · obtain ⟨v', hv', e⟩ := Finset.mem_image.1 hm
        exact hvn (hinj v' hv' v e ▸ hv')
  have hspl : ∀ v ∈ B, ∀ w : Pl k', und C.le w = v → Split w := fun v hv w hw => by
    by_cases hsv : Split v
    · exact (hSF k k' k' C.le le_rfl).2.2.2.2.2.2 w (hw ▸ hsv)
    have hvn : v ∈ Rn := Finset.mem_filter.2 ⟨hv, hsv⟩
    obtain ⟨Q', hQ', rfl⟩ := exists_over w
    refine (split_iff k' Q').2 fun g hg => ?_
    obtain ⟨gD, gK'⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨gK, hξg⟩ := hkp g gK'
    have hQk : placeUnderMaximalIdeal₃ k Q' = v := by
      rw [← hw]; exact HeightOneSpectrum.ext (under_eq_placeUnder_of_under (h := C.le) (w := placeUnderMaximalIdeal₃ k' Q') rfl)
    have hQK : placeUnderMaximalIdeal₃ (kp k) Q' = uv v := HeightOneSpectrum.ext
      ((under_eq_placeUnder_of_under (h := hK) (w := placeUnderMaximalIdeal₃ k Q') rfl).trans
        (by rw [hQk]; exact (under_eq_placeUnder_of_under (h := hK) (w := v) (hPo v)).symm))
    have hns : ¬ SplitAt Q' (kp k) k := nsAt Q' (hQk ▸ hsv)
    obtain ⟨w', hw', e⟩ := WeilDeligneTheory.weil.dense (dn (K := kp k) Q' hQ') (N ⊔ k) inferInstance g ⟨gD, gK⟩
    rw [Gal_sup] at e
    have hw'K : w' ∈ Gal (kp k) := ((WeilDeligneTheory.weil.le _).2 hw').2
    have h1 : ξp ⟨w', hw'K⟩ = 1 := by
      have := map_mul ξp ⟨w', hw'K⟩ ⟨w'⁻¹ * g, mul_mem (inv_mem hw'K) gK⟩
      rw [h0 ⟨w'⁻¹ * g, mul_mem (inv_mem hw'K) gK⟩ e.1, mul_one] at this
      rw [← this, ← hξg]; congr 1; exact Subtype.ext (by simp)
    have hm : placeUnderMaximalIdeal₃ (kp k) Q' ∈ S' := hQK ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hvn)
    rw [← h5 (placeUnderMaximalIdeal₃ (kp k) Q') Q' hQ' rfl ⟨w', hw'⟩ ⟨w', hw'K⟩ _ rfl (isConcentratedAt_localIdeleInclusion _ _), hWd Q' hm, ofAdd_zmod_two_eq_one_iff_even,
      even_neg] at h1
    have hw'k := (parity hU Q' hQ' hns ⟨w', hw'⟩).2 h1
    exact (hmem g (by simpa using mul_mem hw'k e.2)).2 hξg
  refine ⟨k', inferInstance, inferInstance, s, σ, _, C, ⟨hU', fun v => ?_⟩, ?_, fun v hv => ⟨?_, hspl v hv⟩,
    fun v hv => ?_⟩
  · by_cases hs : Split v
    · exact .inl hs
    right
    refine ((hPl k k' 2 s σ _ C Nat.prime_two v).2.2.2.1).2 (Nat.sInf_eq_zero.2 (.inl fun b hb _ => ?_))
    refine (heckeCharOfGaloisChar_loc _ v b).trans ?_
    exact loc_unr hK hN h0 h5 v _ (hPm v) (hPo v) (fun y hy => hμu _ (ns_uv v hs).1 (ns_uv v hs).2 y
      (WeilDeligneTheory.F.completion_ord_eq_iff.2 (by rw [hy, neg_zero, WithZero.exp_zero]))) b hb
  · refine MonoidHom.ext fun b => (heckeCharOfGaloisChar_loc _ t₀ b).trans ?_
    rw [loc_split hK hN h0 h5 t₀ _ (hPm t₀) (hPo t₀) F₀ hF₂ b,
      hμj _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hl₀, zc_lhom_eq_apply]
    change η _ = η b
    exact congrArg η (Units.ext (F₀.apply_symm_apply _))
  · exact ((hPl k k' 2 s σ _ C Nat.prime_two v).2.1).2 (hloc1 v (Finset.mem_union_left _ hv))
  · exact ((hPl k k' 2 s σ _ C Nat.prime_two v).2.1).2 (hloc1 v (Finset.mem_union_right _ hv))
end AutomorphicTensorProduct

end
end
section
namespace AutomorphicTensorProduct
theorem fl : Fl := ⟨places, grunwaldWangPrimeDegreeSplit_of_places places, quad places splitF, comp, towerF, splitF⟩
theorem grunwaldWangPrimeDegreeSplit_holds : GrunwaldWangPrimeDegreeSplit := fl.a21
theorem quad' : Quad := fl.quad
end AutomorphicTensorProduct
end
