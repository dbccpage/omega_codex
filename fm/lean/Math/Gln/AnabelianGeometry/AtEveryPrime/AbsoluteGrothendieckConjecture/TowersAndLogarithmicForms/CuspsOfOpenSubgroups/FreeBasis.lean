import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.FreeBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.CappedCuspValues

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

theorem bas_main_atEveryPrime (p : ℕ) [Fact p.Prime] : BasicStatementAtEveryPrime p := by
  intro X Y A A' U c t y0 π hy h V' V R b' hV' hVV hb'
  have hV : IsOpen (V : Set X.F) := by
    have : (V : Set X.F) = (U : Set X.F) ∩ π ⁻¹' (V' : Set Y.F) := Set.ext hVV
    rw [this]; exact h.2.2.1.isOpen_inter_preimage h.1 hV'
  have hVc := V.isClosed_of_isOpen hV
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace V := isCompact_iff_compactSpace.mp hVc.isCompact
  have hVU : V ≤ U := fun v hv => ((hVV v).1 hv).1
  obtain ⟨q, f, hf0, hf, hfu⟩ := exists_coset_representatives_with_one U V
  let πV : V →* V' := MonoidHom.mk' (fun v => ⟨π v, ((hVV v).1 v.2).2⟩) fun v v' =>
    Subtype.ext (h.2.2.2.1 v (hVU v.2) v' (hVU v'.2))
  have hπc : Continuous πV :=
    (h.2.2.1.comp_continuous continuous_subtype_val fun v : V => hVU v.2).subtype_mk _
  have hπs : Function.Surjective πV := fun γ => by
    obtain ⟨u, hu, e⟩ := h.2.2.2.2.1 γ
    exact ⟨⟨u, (hVV u).2 ⟨hu, e ▸ γ.2⟩⟩, Subtype.ext e⟩
  have hz : ∀ k, f k * y0 * (f k)⁻¹ ∈ U ∧ π (f k * y0 * (f k)⁻¹) = 1 := fun k =>
    mem_and_apply_eq_one_of_mem_cyc_conj_atEveryPrime h (hf k) (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ _)
  let z : Fin (q + 1) → V := fun k => ⟨f k * y0 * (f k)⁻¹, (hVV _).2 ⟨(hz k).1, (hz k).2 ▸ V'.one_mem⟩⟩
  have hπz : ∀ k, πV (z k) = 1 := fun k => Subtype.ext (hz k).2
  choose a ha using fun i => hπs (b' i)
  obtain ⟨h0, a0, ha0⟩ := X.hyp.1.2.2.2.1
  obtain ⟨h1, a1, ha1, -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p X.hyp.1.2.2.1 a0 ha0 V hV
  refine ⟨q, f, Fin.append a z, hV, isFreeProPBasis_of_exists_character_apply_eq p V a1 ha1 _ ?_ ?_, fun i => ?_, fun k => ?_, hf0, hf, hfu⟩
  · intro P _ _ hP T hT hb
    have hTa : ∀ i, T (a i) = 1 := fun i => by simpa using hb (Fin.castAdd (q + 1) i)
    have hTz : ∀ k, T (z k) = 1 := fun k => by simpa using hb (Fin.natAdd R k)
    have hS : IsClosed ((T.ker.map V.subtype : Subgroup X.F) : Set X.F) :=
      hVc.isClosedMap_subtype_val _ (hT.isClosed_fiber 1)
    have hker : πV.ker ≤ T.ker := fun v hv => by
      have h2 := (h.2.2.2.2.2.1 v (hVU v.2)).1 (congrArg Subtype.val hv)
      have h3 := Subgroup.topologicalClosure_minimal _ (t := T.ker.map V.subtype) (by
        rw [Subgroup.closure_le]
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨k, hk, -⟩ := hfu u hu
        refine ⟨⟨_, hk⟩ * z k * ⟨_, hk⟩⁻¹, ?_, ?_⟩
        · show T _ = 1
          rw [map_mul, map_mul, hTz, map_inv, mul_one, mul_inv_cancel]
        · show u * (f k)⁻¹ * (f k * y0 * (f k)⁻¹) * (u * (f k)⁻¹)⁻¹ = _
          group) hS h2
      obtain ⟨w, hw, e⟩ := h3
      rwa [← (Subtype.ext e : w = v)]
    let T' : V' →* P := πV.liftOfRightInverse _ (Function.rightInverse_surjInv hπs) ⟨T, hker⟩
    have hT' : ∀ v, T' (πV v) = T v := fun v => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ v
    have hq : IsQuotientMap πV := hπc.isClosedMap.isQuotientMap hπc hπs
    have hlc : IsLocallyConstant T' := fun s => by
      rw [← hq.isOpen_preimage]
      have : πV ⁻¹' (T' ⁻¹' s) = T ⁻¹' s := by ext v; simp [hT']
      rw [this]; exact hT s
    have h4 : T' = 1 := (hb' P hP fun _ => 1).unique ⟨hlc, fun i => by rw [← ha, hT', hTa]⟩
      ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
    ext v
    rw [← hT', h4]; rfl
  · intro α
    let φ : ℤ_[p] →+* ZMod p := (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).comp (PadicInt.toZModPow 1)
    obtain ⟨l, hl, hlz⟩ := exists_isHom_apply_conj_eq_of_distinct_cosets_atEveryPrime hy h hV hVV f hf
      (fun k k' hk => (hfu (f k) (hf k)).unique (by simp) hk)
      fun k => (((α (Fin.natAdd R k)).toAdd.val : ℕ) : ℤ_[p])
    let T1 : V →* Multiplicative (ZMod p) := (AddMonoidHom.toMultiplicative φ.toAddMonoidHom).comp (isHomToMultiplicative p hl)
    have hT1 : IsLocallyConstant T1 :=
      ((AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p 1).comp_continuous
        (hl.1.comp_continuous continuous_subtype_val fun v : V => v.2)).comp
        fun s => Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) s)
    have hT1z : ∀ k, T1 (z k) = α (Fin.natAdd R k) := fun k => by
      show Multiplicative.ofAdd (φ (l (f k * y0 * (f k)⁻¹))) = _
      rw [hlz, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    obtain ⟨T2, ⟨h2, h3⟩, -⟩ := hb' _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.isPGroup_multiplicative_zmod_prime₂ p) fun i => α (Fin.castAdd (q + 1) i) / T1 (a i)
    refine ⟨T1 * T2.comp πV, hT1.mul (h2.comp_continuous hπc), fun i => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp [ha, h3]
    · simp [hπz, hT1z]
  · rw [Fin.append_left]; exact congrArg Subtype.val (ha i)
  · rw [Fin.append_right]

end AbsoluteGrothendieck.CrossedProductTowers.CP
