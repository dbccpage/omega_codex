import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology
open ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
theorem layerFromLayer_of (rs : SmoothVectorsAlongTorus) (ib : AnalyticQuotientKernelDetects) (pc : ProPQuotientCocyclesPass) : LayerFromLayer := by
  intro p _ Y P A D _ _ _ _ _ _ _ _ _ _ _ _ q σ σ' ρ ρ' i O S f g a b cq sq cσ cσ' eq ci e inn sf ef ir nt bu
  have cρ : Continuous fun z : A × Y.Q => ρ z.1 z.2 := continuous_prod_descend_of_surjective q cq sq _ (fun z => σ z.1 z.2) cσ fun z => (eq z.1 z.2).1
  have cρ' : Continuous fun z : A × Y.Q => ρ' z.1 z.2 := continuous_prod_descend_of_surjective q cq sq _ (fun z => σ' z.1 z.2) cσ' fun z => (eq z.1 z.2).2
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : CompactSpace S.toSubgroup := isCompact_iff_compactSpace.1 S.isClosed.isCompact
  have : O.toSubgroup.FiniteIndex := O.toSubgroup.finiteIndex_of_finite_quotient
  have : S.toSubgroup.FiniteIndex := S.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨h, -, -, z, -, sfS⟩ := (systemsCocyclesSecondHomology_holds p Y S.toSubgroup).1 S.isOpen
  let Z : ClosedProPSurfaceGroup p := { Q := S.toSubgroup, g := h, a := _, b := _, odd := Y.odd, pro := exists_index_eq_prime_pow_of_isOpen Y _ S.isOpen, sf := sfS }
  let BS : Subgroup A := finiteIndexSubgroupStabilizer ρ S.toSubgroup
  let B : Subgroup A := (finiteIndexSubgroupStabilizer σ O.toSubgroup ⊓ finiteIndexSubgroupStabilizer σ' O.toSubgroup) ⊓ (BS ⊓ finiteIndexSubgroupStabilizer ρ' S.toSubgroup)
  have nS : (BS : Set A) ∈ 𝓝 1 := finiteIndexStabilizer_mem_nhds_one ρ _ cρ S.isOpen S.isClosed.isCompact
  have nb : (B : Set A) ∈ 𝓝 1 := inter_mem (inter_mem (finiteIndexStabilizer_mem_nhds_one σ _ cσ O.isOpen O.isClosed.isCompact) (finiteIndexStabilizer_mem_nhds_one σ' _ cσ' O.isOpen O.isClosed.isCompact))
    (inter_mem nS (finiteIndexStabilizer_mem_nhds_one ρ' _ cρ' S.isOpen S.isClosed.isCompact))
  have ob : IsOpen (B : Set A) := B.isOpen_of_mem_nhds nb
  have oS : IsOpen (BS : Set A) := BS.isOpen_of_mem_nhds nS
  have : CompactSpace (B.comap i) := isCompact_iff_compactSpace.1 ((B.isClosed_of_isOpen ob).preimage ci).isCompact
  have : CompactSpace (BS.comap i) := isCompact_iff_compactSpace.1 ((BS.isClosed_of_isOpen oS).preimage ci).isCompact
  obtain ⟨σO, s1⟩ := l1_res σ O.toSubgroup B fun a m => m.1.1
  obtain ⟨σO', s2⟩ := l1_res σ' O.toSubgroup B fun a m => m.1.2
  obtain ⟨ρS, s3⟩ := l1_res ρ S.toSubgroup B fun a m => m.2.1
  obtain ⟨ρS', s4⟩ := l1_res ρ' S.toSubgroup B fun a m => m.2.2
  obtain ⟨κ0, s5⟩ := l1_res ρ S.toSubgroup BS fun a m => m
  have cvO : Continuous fun z : B × O.toSubgroup => (z.1.1, z.2.1) := by fun_prop
  have cvS : Continuous fun z : B × S.toSubgroup => (z.1.1, z.2.1) := by fun_prop
  have c1 : Continuous fun z : B × O.toSubgroup => σO z.1 z.2 := continuous_induced_rng.2 ((cσ.comp cvO).congr fun z => (s1 _ _).symm)
  have c2 : Continuous fun z : B × O.toSubgroup => σO' z.1 z.2 := continuous_induced_rng.2 ((cσ'.comp cvO).congr fun z => (s2 _ _).symm)
  have c3 : Continuous fun z : B × S.toSubgroup => ρS z.1 z.2 := continuous_induced_rng.2 ((cρ.comp cvS).congr fun z => (s3 _ _).symm)
  have c4 : Continuous fun z : B × S.toSubgroup => ρS' z.1 z.2 := continuous_induced_rng.2 ((cρ'.comp cvS).congr fun z => (s4 _ _).symm)
  have cf : Continuous f := continuous_induced_rng.2 ((cq.comp continuous_subtype_val).congr fun y => (ef y).symm)
  obtain ⟨Y', r, -, cr, sr, kr, zr, ar⟩ := pc p O.toSubgroup g a b Y.odd sf
  obtain ⟨τ1, d1, e1⟩ := ar B σO c1
  obtain ⟨τ2, d2, e2⟩ := ar B σO' c2
  obtain ⟨f', cf', ef'⟩ := exists_continuous_monoidHom_lift_of_ker_le r cr sr f cf (kr ▸ sInf_open_normal_pPower_index_le_ker Z f cf)
  have ee : ∀ d, σ (i d) = σ' (i d) := fun d => DFunLike.congr_fun e d
  have cj : ∀ x : P, ∃ d, σ (i d) = MulAut.conj x ∧ ρ (i d) = MulAut.conj (q x) ∧ ρ' (i d) = MulAut.conj (q x) := by
    intro x
    obtain ⟨d, hd⟩ := inn ⟨x, rfl⟩
    replace hd : σ (i d) = MulAut.conj x := hd
    refine ⟨d, hd, MulEquiv.ext fun y => ?_, MulEquiv.ext fun y => ?_⟩
    · obtain ⟨y, rfl⟩ := sq y
      rw [← (eq _ _).1, hd]; simp
    · obtain ⟨y, rfl⟩ := sq y
      rw [← (eq _ _).2, ← ee, hd]; simp
  have cB : ∀ o : O.toSubgroup, ∃ d : B.comap i, σ (i d.1) = MulAut.conj o.1 := by
    intro o
    obtain ⟨d, x1, x2, x3⟩ := cj o.1
    have qo : q o.1 ∈ S.toSubgroup := ef o ▸ (f o).2
    refine ⟨⟨d, ⟨fun y m => ?_, fun y m => ?_⟩, fun y m => ?_, fun y m => ?_⟩, x1⟩
    · rw [x1]; exact mul_mem (mul_mem o.2 m) (inv_mem o.2)
    · rw [← ee, x1]; exact mul_mem (mul_mem o.2 m) (inv_mem o.2)
    · rw [x2]; exact mul_mem (mul_mem qo m) (inv_mem qo)
    · rw [x3]; exact mul_mem (mul_mem qo m) (inv_mem qo)
  let i' := i.subgroupComap B
  have ci' : Continuous i' := (ci.comp continuous_subtype_val).subtype_mk _
  have q12 : τ1.comp i' = τ2.comp i' := MonoidHom.ext fun d => MulEquiv.ext fun y => by
    obtain ⟨o, rfl⟩ := sr y
    show τ1 (i' d) (r o) = τ2 (i' d) (r o)
    rw [← e1, ← e2]
    exact congrArg r (Subtype.ext ((s1 _ _).trans ((DFunLike.congr_fun (ee d) o.1).trans (s2 (i' d) o).symm)))
  have in' : MulAut.conj.range ≤ (τ1.comp i').range := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨o, rfl⟩ := sr y
    obtain ⟨d, x1⟩ := cB o
    refine ⟨d, MulEquiv.ext fun y => ?_⟩
    obtain ⟨w, rfl⟩ := sr y
    show τ1 (i' d) (r w) = r o * r w * (r o)⁻¹
    rw [← e1, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg r (Subtype.ext ((s1 _ _).trans (DFunLike.congr_fun x1 w.1)))
  have g1 : ∀ a y, f' (τ1 a y) = ρS a (f' y) := fun a y => by
    obtain ⟨o, rfl⟩ := sr y
    rw [← e1, ef', ef']
    exact Subtype.ext (by rw [ef, s1, s3, (eq _ _).1, ef])
  have g2 : ∀ a y, f' (τ2 a y) = ρS' a (f' y) := fun a y => by
    obtain ⟨o, rfl⟩ := sr y
    rw [← e2, ef', ef']
    exact Subtype.ext (by rw [ef, s2, s4, (eq _ _).2, ef])
  obtain ⟨e0, k, ce0, hb⟩ := bu
  have ke : r.ker ≤ e0.ker := fun o m => by
    obtain ⟨c', hc', ec⟩ := zr 1 (IsLocallyConstant.const 1) (fun o => zC p (e0 o).toAdd) (IR.mem_continuousTwistedCocycles_iff₂.2 ⟨IR.continuous_padicInt_to_padicComplex₂.comp (continuous_toAdd.comp ce0), fun u v => by simp⟩)
    have z1 : c' 1 = 0 := by simpa using (IR.mem_continuousTwistedCocycles_iff₂.1 hc').2 1 1
    have := congrFun ec o
    rw [Function.comp_apply, MonoidHom.mem_ker.1 m, z1] at this
    exact MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective (IR.padicInt_to_padicComplex_injective (this.trans (map_zero _).symm)))
  obtain ⟨e0', ce0', ee0⟩ := exists_continuous_monoidHom_lift_of_ker_le r cr sr e0 ce0 ke
  let ι : Y'.Q →* (⊤ : Subgroup Y'.Q) := (MonoidHom.id _).codRestrict ⊤ fun _ => Subgroup.mem_top _
  have cι : Continuous ι := continuous_id.subtype_mk _
  have bu' : CharacterConditionAlongHom p (f'.comp (⊤ : Subgroup Y'.Q).subtype) (ActionPairRelation ⊤ · τ1 τ2) := by
    refine ⟨e0'.comp (Subgroup.subtype ⊤), k, ce0'.comp continuous_subtype_val, fun l cl => (hb l cl).mono ?_⟩
    rintro m ⟨θ, ψ, pr, eψ, ak⟩
    let F : (⊤ : Subgroup Y'.Q) → ℂ_[p] := fun y => θ ^ ((e0' y.1).toAdd + p ^ k * (l (f' y.1)).toAdd).appr m
    have eF : ∀ o, ψ o = F (ι (r o)) := fun o => by
      show _ = θ ^ ((e0' (r o)).toAdd + p ^ k * (l (f' (r o))).toAdd).appr m
      rw [eψ, ee0, ef']
    have su : ∀ y, ∃ o, ι (r o) = y := fun y => (sr y.1).imp fun o h => Subtype.ext h
    let ψ' : (⊤ : Subgroup Y'.Q) →* ℂ_[p] :=
      { toFun := F
        map_one' := by rw [← map_one ι, ← map_one r, ← eF, map_one]
        map_mul' := fun u v => by
          obtain ⟨u, rfl⟩ := su u
          obtain ⟨v, rfl⟩ := su v
          rw [← map_mul, ← map_mul, ← eF, ← eF, ← eF, map_mul] }
    refine ⟨θ, ψ', pr, fun y => rfl, ?_⟩
    refine ((continuous_subtype_val.tendsto' (1 : B) 1 rfl).eventually ak).mono fun a x c hc y z z' u v w => ?_
    obtain ⟨o, rfl⟩ := su y
    obtain rfl : z = ι (r (σO a o)) := Subtype.ext (u.trans (e1 a o).symm)
    obtain rfl : z' = ι (r (σO' a o)) := Subtype.ext (v.trans (e2 a o).symm)
    exact x _ (cocycle_comp_monoidHom_mem (ι.comp r) (cι.comp cr) eF hc) o (σO a o) (σO' a o) (s1 a o) (s2 a o) ((eF _).trans w)
  obtain ⟨m, m0, H⟩ := rs p Y' B (B.comap i) τ1 τ2 i' d1 d2 ci' q12 in' Z f' cf' bu'
  let DS : Subgroup D := BS.comap i
  let κ : DS →* MulAut S.toSubgroup := κ0.comp (i.subgroupComap BS)
  have cκ : Continuous fun z : DS × S.toSubgroup => κ z.1 z.2 := continuous_induced_rng.2 ((cρ.comp
    ((ci.comp (continuous_subtype_val.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd))).congr fun z => (s5 (i.subgroupComap BS z.1) z.2).symm)
  let U : OpenSubgroup DS := ⟨(B.comap i).subgroupOf DS, (ob.preimage ci).preimage continuous_subtype_val⟩
  let φ : U.toSubgroup →* B.comap i := (DS.subtype.comp U.toSubgroup.subtype).codRestrict (B.comap i) fun u => u.2
  have cφ : Continuous φ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let ω : U.toSubgroup →* MulAut Y'.Q := (τ1.comp i').comp φ
  have cω : Continuous fun z : U.toSubgroup × Y'.Q => ω z.1 z.2 := d1.comp (((ci'.comp cφ).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨e', τ, cτ, hτ⟩ := exists_matrix_rep_action_on_homology Y' ω cω
  have gω : ∀ u y, f' (ω u y) = κ u.1 (f' y) := fun u y => (g1 _ _).trans (Subtype.ext ((s3 _ _).trans (s5 (i.subgroupComap BS u.1) (f' y)).symm))
  have inκ : MulAut.conj.range ≤ κ.range := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := sq y.1
    obtain ⟨d, -, x2, -⟩ := cj x
    refine ⟨⟨d, fun w m => by rw [x2, hx]; exact mul_mem (mul_mem y.2 m) (inv_mem y.2)⟩, MulEquiv.ext fun w => Subtype.ext ((s5 _ _).trans ?_)⟩
    show ρ (i d) w.1 = _
    rw [x2, hx]; rfl
  let ε : (⊤ : Subgroup S.toSubgroup) ≃* S.toSubgroup := Subgroup.topEquiv
  have h1 : Continuous ε := continuous_subtype_val
  have h2 : Continuous ε.symm := continuous_id.subtype_mk _
  have T : ∀ k ∈ HomologyTrivialStabilizer₂ p (cs (ρ.comp i).range) S.toSubgroup, ε.symm ∘ k ∘ ε ∈ HomologyTrivialStabilizer₂ p (cs κ.range) ⊤ := by
    rintro k ⟨⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, a⟩, b⟩
    have md : d ∈ DS := fun y n => by
      have := (k ⟨y, n⟩).2
      rw [a] at this
      exact this
    exact ⟨⟨_, ⟨κ ⟨d, md⟩, ⟨_, rfl⟩, rfl⟩, fun u => Subtype.ext ((a _).trans (s5 (i.subgroupComap BS ⟨d, md⟩) u.1).symm)⟩, fun l cl u => b (l.comp ε.symm.toMonoidHom) (cl.comp h2) (ε u)⟩
  have fi : f'.range.FiniteIndex := by
    have : (O.toSubgroup.map q).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_map_dvd O.toSubgroup sq)⟩
    have eR : f'.range = (O.toSubgroup.map q).subgroupOf S.toSubgroup := Subgroup.ext fun y => ⟨by
      rintro ⟨w, rfl⟩
      obtain ⟨o, rfl⟩ := sr w
      exact ⟨o.1, o.2, by rw [ef']; exact (ef o).symm⟩, by
      rintro ⟨o, m, ho⟩
      exact ⟨r ⟨o, m⟩, by rw [ef']; exact Subtype.ext ((ef _).trans ho)⟩⟩
    rw [eR]; infer_instance
  let Tv : Subgroup (MulAut Y'.Q) :=
    { carrier := {k | ∀ l : Y'.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}
      one_mem' := fun _ _ _ => rfl
      mul_mem' := fun a b l o y => (a l o _).trans (b l o y)
      inv_mem' := fun {k} a l o y => (a l o _).symm.trans (by rw [MulAut.apply_inv_self]) }
  let sB : B → MulAut S.toSubgroup := fun a => ρS a * (ρS' a)⁻¹
  have csB : Continuous fun z : B × S.toSubgroup => sB z.1 z.2 := by
    have : (fun z : B × S.toSubgroup => sB z.1 z.2) = fun z => ρS z.1 (ρS' z.1⁻¹ z.2) := funext fun z => by simp [sB]
    rw [this]
    exact c3.comp (continuous_fst.prodMk (c4.comp (continuous_inv.prodMap continuous_id)))
  have K := p_sq_dvd_character_act_sub_near_one Z (1 : B) (fun a y => sB a y) csB fun y => by simp [sB]
  refine mem_of_superset (ob.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds K) ?_
  rintro _ ⟨a, x, rfl⟩ c hc y z z' u v -
  obtain rfl : z = ρS a y := Subtype.ext (u.trans (s3 a y).symm)
  obtain rfl : z' = ρS' a y := Subtype.ext (v.trans (s4 a y).symm)
  have hz : ρS a y = sB a (ρS' a y) := by simp [sB]
  have cs' : Continuous (sB a) := csB.comp (Continuous.prodMk_right a)
  rw [hz]
  refine ib p Z DS κ U e' m f'.range.normalCore.index τ (sB a) _ cκ inκ (transfer_first_group_condition ε h1 h2 T ir) (transfer_second_group_condition ε h1 h2 T nt) cτ m0 Subgroup.FiniteIndex.index_ne_zero cs' rfl x ?_ c hc _
  intro u hu ψ cψ ψn c hc y hy
  have hw : ω u ∈ ⁅Subgroup.closure ((· ^ m) '' {k ∈ (τ1.comp i').range | ∀ l : Y'.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}),
      Subgroup.closure ((· ^ m) '' {k ∈ (τ1.comp i').range | ∀ l : Y'.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y})⁆ := by
    have := Subgroup.mem_map_of_mem ω hu
    rw [Subgroup.map_commutator, MonoidHom.map_closure] at this
    have le := Subgroup.closure_mono (show ω '' ((· ^ m) '' (τ.ker : Set U.toSubgroup)) ⊆ (· ^ m) '' {k ∈ (τ1.comp i').range | ∀ l : Y'.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y} by
      rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨ω d, ⟨⟨φ d, rfl⟩, hτ d hd⟩, (map_pow ω d m).symm⟩)
    exact Subgroup.commutator_mono le le this
  have lT : Subgroup.closure ((· ^ m) '' {k ∈ (τ1.comp i').range | ∀ l : Y'.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}) ≤ Tv := (Subgroup.closure_le _).2 (by
    rintro _ ⟨k, ⟨-, hk⟩, rfl⟩
    exact Tv.pow_mem hk m)
  have tw : ω u ∈ Tv := Subgroup.commutator_le.2 (fun a ha b hb => Tv.mul_mem (Tv.mul_mem (Tv.mul_mem (lT ha) (lT hb)) (Tv.inv_mem (lT ha))) (Tv.inv_mem (lT hb))) hw
  have tS : ∀ l : S.toSubgroup →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ u.1 y) = l y := by
    intro l cl y
    obtain ⟨n, n0, -, w, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := f'.range)) y
    have t : l (f' (ω u w)) = l (f' w) := tw (l.comp f') (cl.comp cf') w
    rw [gω, hn, map_pow, map_pow, map_pow] at t
    replace t := congrArg Multiplicative.toAdd t
    rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at t
    exact Multiplicative.toAdd.injective (mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') t)
  have pk : ∀ ψ' : S.toSubgroup →* ℂ_[p], Continuous ψ' → ∀ y, ψ' (κ u.1 y) = ψ' y := fun ψ' c' y => character_eq_of_padicInt_characters_eq Z (fun l cl => tS l cl y) ψ' c'
  have R := H _ rfl (ω u) hw a (τ1 a * (τ2 a)⁻¹) (ρS a).toMonoidHom rfl (c3.comp (Continuous.prodMk_right a)) (g1 a) ψ cψ (c ∘ f') (cocycle_comp_monoidHom_mem f' cf' (fun _ => rfl) hc)
  have gs : ∀ y, f' ((τ1 a * (τ2 a)⁻¹) y) = sB a (f' y) := fun y => by
    show f' (τ1 a ((τ2 a)⁻¹ y)) = ρS a ((ρS' a)⁻¹ (f' y))
    rw [g1]
    refine congrArg _ ((ρS' a).injective ?_)
    rw [MulAut.apply_inv_self, ← g2, MulAut.apply_inv_self]
  have co := (IR.mem_continuousTwistedCocycles_iff₂.1 hc).2
  obtain ⟨x0, xN, x1⟩ : ∃ x ∈ f'.range.normalCore, ψ (sB a x) ≠ 1 := by
    by_contra! o
    refine ψn (MonoidHom.ext fun y => ?_)
    have := o _ (f'.range.normalCore.pow_index_mem ((sB a).symm y))
    rw [map_pow, MulEquiv.apply_symm_apply, map_pow] at this
    exact this
  refine sub_eq_zero.1 (cocycle_eq_zero_on_commutator_of_finiteIndex (ψ.comp (sB a).toMonoidHom) (fun y => c (sB a (κ u.1 y)) - c (κ u.1 (sB a y))) f' f'.range.normalCore (fun v w => ?_) (fun y hy => ?_)
    (Subgroup.normalCore_le _) xN x1 y hy)
  · have p1 : ψ (sB a (κ u.1 v)) = ψ (sB a v) := pk (ψ.comp (sB a).toMonoidHom) (cψ.comp cs') v
    have p2 : ψ (κ u.1 (sB a v)) = ψ (sB a v) := pk ψ cψ _
    show _ = _ + ψ (sB a v) * _
    simp only [map_mul, co, p1, p2]
    ring
  · show c (sB a (κ u.1 (f' y))) - c (κ u.1 (sB a (f' y))) = 0
    rw [← gω u y, ← gs (ω u y), ← gs y, ← gω u]
    exact sub_eq_zero.2 (R y hy)
end ProPGrothendieck.MotivicMarkedExtensions.T1
