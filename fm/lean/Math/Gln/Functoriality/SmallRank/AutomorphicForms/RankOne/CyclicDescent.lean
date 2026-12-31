import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
open NumberField IsDedekindDomain Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement LocalCoefficients.BaseChangeRankOne
section
variable {K : Type} [Field K] [NumberField K]
theorem split_co (z : CP K → ℂˣ) : (((1, z), 1) : IdeleGroup₃ K) = ∏ w, iE w.1.embedding (z w) := by
  let i : (CP K → ℂˣ) →* IdeleGroup₃ K := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
  show i z = _
  conv_lhs => rw [← univ_prod_mulSingle z, map_prod]
  exact prod_congr rfl fun w _ => by rw [iE, embeddingCases_complex]; rfl
theorem iE_mem_C0 (φ : K →+* ℂ) (z) : iE φ z ∈ ClassFieldsTheory.C0 K := ⟨iE_snd_eq_one φ z, fun w => by
  rcases emb_tri φ with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', rfl⟩
  · rw [iE, embeddingCases_real]
    by_cases e : w = w'
    · subst e; simp [iR]
    · simp [iR, e]
  · rw [iE, embeddingCases_complex]; simp [iC]
  · rw [iE, embeddingCases_conj]; simp [iC]⟩
theorem ext_c {A B : Type} [CommGroup A] [CommGroup B] (f : B →* A) (g : B →* ℂˣ) (h : f.ker ≤ g.ker) :
    ∃ χ : A →* ℂˣ, ∀ b, χ (f b) = g b := by
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  obtain ⟨χ, e⟩ := WeilDeligneTheory.A.ext_hom (l := 2) f ((Units.map ι.symm.toRingHom.toMonoidHom).comp g) fun b hb =>
    (congrArg (Units.map _) (h hb)).trans (map_one _)
  exact ⟨(Units.map ι.toRingHom.toMonoidHom).comp χ, fun b => Units.ext (by simp [e])⟩
end
variable {k k' : Fld} [NumberField k] [NumberField k']
def nN (h : k ≤ k') : IdeleGroup₃ k' →* IdeleGroup₃ k := letI := (incl h).toAlgebra; nmI k
theorem nN_div (h : k ≤ k') (x) : nN h x / ClassFieldsTheory.B.nI h x ∈ ClassFieldsTheory.C0 k := by
  let _ := (incl h).toAlgebra
  show x ∈ (ClassFieldsTheory.C0 k).comap (nN h / ClassFieldsTheory.B.nI h)
  rw [idele_eq_real_mul_complex_mul_finite₂ x, split_co]
  refine mul_mem (mul_mem (prod_mem fun w _ => ?_) (prod_mem fun w _ => ?_)) ?_ <;>
    rw [Subgroup.mem_comap, MonoidHom.div_apply]
  · rw [ClassFieldsTheory.B.ideleNormMap_realIdele, show nN h (atR w _) = _ from relativeIdeleNorm_realInclusion w (reBelow h w) rfl _]
    exact (div_self' (iR (reBelow h w) _)).symm ▸ one_mem _
  · rw [show nN h _ = _ from relativeIdeleNorm_embeddingInclusion _ _, iE, iE, embeddingCases_complex, show ClassFieldsTheory.B.nI h (iC w _) = 1 from ClassFieldsTheory.B.ideleNormMap_complex_eq_one _, div_one]
    exact iE_mem_C0 _ _
  · rw [show nN h (1, x.2) = ClassFieldsTheory.B.nI h (1, x.2) from idele_ext₃ ?_ fun v => Units.ext ?_, div_self']
    · exact one_mem _
    · refine (congrArg Prod.fst (idele_ext_embeddingComponent (x := nN h (1, x.2)) (y := (1, (nN h (1, x.2)).2)) (fun τ => ?_) rfl)).trans ?_
      · simp [nN, embeddingComponent_nmI, embeddingComponent_eq_one_of_fst_eq_one (x := (1, _)) rfl]
      · rw [ClassFieldsTheory.B.ideleNormMap_fst]; ext <;> simp
    · rw [ClassFieldsTheory.B.finiteComponent_ideleNormMap, Units.coe_prod]
      refine (congrArg (fun y : (FiniteAdeles₄ k)ˣ => ev v y.val) (relativeIdeleNorm_finite _)).trans ((eval_finiteAdeleNorm _).trans (prod_congr
        (Finset.ext fun w => mem_placesOver_iff₃.trans (mem_plOver h v).symm) fun w hw => ?_))
      rw [ClassFieldsTheory.B.localNormAtPlace, dif_pos hw, localNorm_eq (isContinuousExtension_placesOverHom ⟨w, hw⟩)]; rfl
theorem C0_le (h : k ≤ k') : ClassFieldsTheory.C0 k ≤ (nN h).range := fun a ha => by
  let _ := (incl h).toAlgebra
  have e : ∀ τ z, iE τ z ∈ (nN h).range := fun τ z => by
    obtain ⟨φ, e⟩ := CharactersWithLocalConditions.exists_ext k τ
    exact ⟨iE (φ.comp (algebraMap k' Qb)) z, (relativeIdeleNorm_embeddingInclusion _ _).trans (congrArg (iE · z) (RingHom.ext e))⟩
  rw [idele_eq_real_mul_complex_mul_finite₂ a, split_co, ha.1]
  refine mul_mem (mul_mem (prod_mem fun v _ => ?_) (prod_mem fun w _ => e _ _)) (one_mem _)
  have t0 : ((√(a.1.1 v) : ℝ) : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 (ha.2 v)).ne'
  convert e v.1.embedding (Units.mk0 _ t0) using 1
  rw [iE, embeddingCases_real]
  exact congrArg (iR v) (Units.ext (by simp [(ha.2 v).le]))
theorem nN_range (G : GalOver k k') (a) : a ∈ NmI k k' ↔ a ∈ (nN G.1).range := by
  rw [ClassFieldsTheory.B.mem_normIdeles_iff_mem_range_sup (h := G.1) G]
  refine ⟨fun H => (sup_le ?_ (C0_le G.1) : _ ≤ (nN G.1).range) H, ?_⟩
  · rintro _ ⟨x, rfl⟩
    simpa using div_mem (⟨x, rfl⟩ : nN G.1 x ∈ (nN G.1).range) (C0_le G.1 (nN_div G.1 x))
  · rintro ⟨x, rfl⟩
    simpa using mul_mem (Subgroup.mem_sup_right (nN_div G.1 x)) (Subgroup.mem_sup_left (S := (ClassFieldsTheory.B.nI G.1).range) (x := ClassFieldsTheory.B.nI G.1 x) ⟨x, rfl⟩)
variable {d : ℕ} {σ : k' ≃+* k'} {η : Hecke k}
theorem desc (C : CyclicExtensionNormCharacter k k' d σ η) {χ' : Hecke k'} (inv : cjH σ χ' = χ') (u : χ'.cusp.Unitary) :
    ∃ χ : Hecke k, χ.cusp.Unitary ∧ χ' = heckeCharCompNorm C.le χ := by
  let _ := (incl C.le).toAlgebra
  obtain ⟨ga, hs, -, ab, cy, -⟩ := cyc_gal C
  have G := ClassFieldsTheory.I.ab_over ab
  obtain ⟨χ, e⟩ := ext_c ((nN C.le).coprod (principalIdele₂ k)) (χ'.χ.coprod 1) fun ⟨x, a⟩ h => by
    have h : nN C.le x = principalIdele₂ k a⁻¹ := by rw [map_inv]; exact eq_inv_of_mul_eq_one_left h
    obtain ⟨b, hb⟩ := ClassFieldsTheory.hasseF k k' C.le ab cy (ClassFieldsTheory.secondInequality_holds k k' inferInstance G) a⁻¹ ((nN_range G _).2 ⟨x, h⟩)
    have : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
    have : Module.Free k k' := Module.Free.of_divisionRing _ _
    have b0 : b ≠ 0 := by rintro rfl; exact a⁻¹.ne_zero (hb.symm.trans (Algebra.norm_zero))
    have := idelic_hilbertNinety_hecke_eq_one_of_norm_eq_one hs (χ := χ') (fun y => congrArg (fun z : Hecke k' => z.χ y) inv) (x := x / principalIdele₂ k' (Units.mk0 b b0)) (by
      rw [map_div, relativeIdeleNorm_principal, div_eq_one]; exact h.trans (congrArg _ (Units.ext hb.symm)))
    simpa [χ'.triv] using this
  have e1 : ∀ x, χ (nN C.le x) = χ'.χ x := fun x => by simpa using e (x, 1)
  have e2 : ∀ a, χ (principalIdele₂ k a) = 1 := fun a => by simpa using e (1, a)
  have o : IsOpen ((nN C.le).range : Set (IdeleGroup₃ k)) := by
    convert ClassFieldsTheory.B.isOpen_normIdeles₂ (ClassFieldsTheory.locUnr ClassFieldsTheory.herbrandQuotientProperties_holds) G using 1
    exact Set.ext fun a => (nN_range G a).symm
  have := o.locallyCompactSpace
  have cN : Continuous (nN C.le).rangeRestrict := continuous_relativeIdeleNorm.subtype_mk _
  have q := ((nN C.le).rangeRestrict.isOpenMap_of_sigmaCompact (nN C.le).rangeRestrict_surjective cN).isQuotientMap cN
    (nN C.le).rangeRestrict_surjective
  have c : Continuous χ := continuous_of_continuousAt_one _ ((continuousOn_iff_continuous_domRestrict.2
    (q.continuous_iff.2 (χ'.cont.congr fun x => (e1 x).symm))).continuousAt (o.mem_nhds (one_mem _)))
  refine ⟨⟨χ, c, e2⟩, (Hecke.unitary_iff _).2 fun a => ?_, Hecke.ext' fun x => congrArg _ (e1 x).symm⟩
  have fi : η.χ.ker.FiniteIndex := (ClassFieldsTheory.openSub k _ (ker_eq C).2).2.2.1 (by rintro _ ⟨a, rfl⟩; exact η.triv a)
  obtain ⟨a', _, hb, h⟩ := (C.ker _).1 (η.χ.ker.pow_index_mem a)
  obtain ⟨x, rfl⟩ := (nN_range G _).1 hb
  have := congrArg (fun z => ‖(χ z : ℂ)‖) h
  simp only [map_pow, map_mul, show χ (WeilDeligneTheory.principalIdele₄ k a') = 1 from e2 a', e1, one_mul, Units.val_pow_eq_pow_val, norm_pow,
    χ'.unitary_iff.1 u x] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) fi.index_ne_zero).1 this
theorem pow_of_ker {A : Type} [CommGroup A] {η ψ : A →* ℂˣ} [η.ker.FiniteIndex] (h : η.ker ≤ ψ.ker) :
    ∃ i : ℕ, ∀ a, ψ a = η a ^ i := by
  have : Finite η.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange η).toEquiv
  obtain ⟨⟨_, a, rfl⟩, g⟩ := IsCyclic.exists_generator (α := η.range)
  have f : IsOfFinOrder (η a) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero η.ker.index_ne_zero_of_finite,
    (map_pow _ _ _).symm.trans (η.ker.pow_index_mem a)⟩
  have : NeZero (orderOf (η a)) := ⟨f.orderOf_pos.ne'⟩
  obtain ⟨i, -, e⟩ := (IsPrimitiveRoot.orderOf (η a)).eq_pow_of_mem_rootsOfUnity (ξ := ψ a) (by
    rw [mem_rootsOfUnity, ← map_pow]; exact h (by rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]))
  refine ⟨i, fun b => ?_⟩
  obtain ⟨m, hm⟩ := g ⟨_, b, rfl⟩
  replace hm : η a ^ m = η b := congrArg Subtype.val hm
  have := h (show b / a ^ m ∈ η.ker by rw [MonoidHom.mem_ker, map_div, map_zpow, hm, div_self'])
  rw [MonoidHom.mem_ker, map_div, div_eq_one, map_zpow, ← e] at this
  rw [this, ← hm, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
theorem cyclicDescentRank_one : CyclicDescentRank 1 := fun k k' _ _ d σ η C _ π' _ u i => by
  obtain ⟨χ', rfl⟩ := exists_hecke π'
  refine ⟨?_, fun π₁ π₂ _ _ w₁ w₂ => ?_⟩
  · obtain ⟨χ, a, b⟩ := desc C (Hecke.hecke_cusp_injective ((unitaryIso_iff_eq_rankOne.1 i).trans (BaseChangeRankOne.cusp_conj_eq_cjH_cusp σ χ'))).symm u
    exact ⟨_, a, (weakLift_iff_eq_heckeCharCompNorm C.le).2 b⟩
  obtain ⟨χ₁, rfl⟩ := exists_hecke π₁
  obtain ⟨χ₂, rfl⟩ := exists_hecke π₂
  have e := ((weakLift_iff_eq_heckeCharCompNorm C.le).1 w₂).symm.trans ((weakLift_iff_eq_heckeCharCompNorm C.le).1 w₁)
  have fi : η.χ.ker.FiniteIndex := (ClassFieldsTheory.openSub k _ (ker_eq C).2).2.2.1 (by rintro _ ⟨a, rfl⟩; exact η.triv a)
  obtain ⟨i, hi⟩ := pow_of_ker (η := η.χ) (ψ := (hdiv χ₂ χ₁).χ) fun a ha => by
    obtain ⟨a', _, hb, rfl⟩ := (C.ker _).1 ha
    obtain ⟨x, rfl⟩ := (nN_range (ClassFieldsTheory.I.ab_over (cyc_gal C).2.2.2.1) _).1 hb
    rw [MonoidHom.mem_ker, map_mul, show (hdiv χ₂ χ₁).χ (WeilDeligneTheory.principalIdele₄ k a') = 1 from (hdiv χ₂ χ₁).triv a', one_mul]
    exact div_eq_one.2 (congrArg (fun z : Hecke k' => z.χ x) e)
  have it : ∀ j : ℕ, ∃ χ : Hecke k, (fun π => π.tw η)^[j] χ₁.cusp = χ.cusp ∧ ∀ a, χ.χ a = χ₁.χ a * η.χ a ^ j := fun j => by
    induction j with
    | zero => exact ⟨χ₁, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨χ, a, b⟩ := ih
      exact ⟨χ.hmul η, by rw [Function.iterate_succ_apply', a, Hecke.cusp_tw], fun x => by
        simp [Hecke.hmul, b, pow_succ, mul_assoc]⟩
  obtain ⟨χ, a, b⟩ := it i
  refine ⟨i, unitaryIso_iff_eq_rankOne.2 (a ▸ congrArg _ (Hecke.ext' fun x => ?_))⟩
  rw [b, ← hi]; simp [hdiv]
end LocalCoefficients.Lift
