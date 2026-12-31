import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
section
variable (p : ℕ) [Fact p.Prime]
structure freeGroupQuotientIndex where
  N : Subgroup (FreeGroup (Fin 2))
  no : N.Normal
  fi : Finite (FreeGroup (Fin 2) ⧸ N)
  pg : IsPGroup p (FreeGroup (Fin 2) ⧸ N)
variable {p}
def freeGroupQuotient (N : freeGroupQuotientIndex p) : Type := FreeGroup (Fin 2) ⧸ N.N
instance instGroupFreeGroupQuotient (N : freeGroupQuotientIndex p) : Group (freeGroupQuotient N) := haveI := N.no; QuotientGroup.Quotient.group N.N
instance instTopologicalSpaceFreeGroupQuotient (N : freeGroupQuotientIndex p) : TopologicalSpace (freeGroupQuotient N) := ⊥
instance instDiscreteTopologyFreeGroupQuotient (N : freeGroupQuotientIndex p) : DiscreteTopology (freeGroupQuotient N) := ⟨rfl⟩
instance instFiniteFreeGroupQuotient (N : freeGroupQuotientIndex p) : Finite (freeGroupQuotient N) := N.fi
def padicHomPair (N : freeGroupQuotientIndex p) : Type := Fin 2 → (Multiplicative ℤ_[p] →ₜ* freeGroupQuotient N)
variable (p) in
abbrev freeQuotientProduct : Type := ∀ N : freeGroupQuotientIndex p, padicHomPair N → freeGroupQuotient N
def padicMulLeftHom₂ (a : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] where
  toFun t := ofAdd (a * toAdd t)
  map_one' := by simp
  map_mul' s t := by simp [mul_add, ofAdd_add]
  continuous_toFun := by fun_prop
def scalePadicHomPair {N : freeGroupQuotientIndex p} (a : ℤ_[p]) (ι : padicHomPair N) : padicHomPair N := fun i => (ι i).comp (padicMulLeftHom₂ a)
def freeQuotientProductScaling (a : ℤ_[p]) : freeQuotientProduct p →* freeQuotientProduct p where
  toFun f N ι := f N (scalePadicHomPair a ι)
  map_one' := rfl
  map_mul' _ _ := rfl
theorem freeQuotientProductScaling_one (f : freeQuotientProduct p) : freeQuotientProductScaling 1 f = f := by
  funext N ι
  change f N _ = f N ι
  congr 1
  funext i
  ext t
  change ι i (ofAdd (1 * toAdd t)) = _
  simp
theorem freeQuotientProductScaling_mul (a b : ℤ_[p]) (f : freeQuotientProduct p) : freeQuotientProductScaling (a * b) f = freeQuotientProductScaling a (freeQuotientProductScaling b f) := by
  funext N ι
  change f N _ = f N _
  congr 1
  funext i
  ext t
  change ι i (ofAdd (a * b * toAdd t)) = ι i (ofAdd (a * (b * toAdd t)))
  rw [mul_assoc]
theorem isLocallyConstant_scalePadicHomPair {N : freeGroupQuotientIndex p} (ι : padicHomPair N) : IsLocallyConstant fun a => scalePadicHomPair a ι := by
  have h : IsLocallyConstant fun a : ℤ_[p] => fun i => ι i (ofAdd a) :=
    (IsLocallyConstant.iff_continuous _).2 (by fun_prop)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [h.eventually_eq a] with b hb
  funext i
  have := continuous_hom_padicInt_ext_one (scalePadicHomPair b ι i).toMonoidHom (scalePadicHomPair a ι i).toMonoidHom (scalePadicHomPair b ι i).continuous_toFun (scalePadicHomPair a ι i).continuous_toFun (by
    change ι i (ofAdd (b * 1)) = ι i (ofAdd (a * 1))
    simpa using congrFun hb i)
  ext t
  exact DFunLike.congr_fun this t
theorem continuous_freeQuotientProductScaling : Continuous fun z : ℤ_[p] × freeQuotientProduct p => freeQuotientProductScaling z.1 z.2 := by
  refine continuous_pi fun N => continuous_pi fun ι => ?_
  rw [continuous_iff_continuousAt]
  intro z
  have h : ContinuousAt (fun w : ℤ_[p] × freeQuotientProduct p => w.2 N (scalePadicHomPair z.1 ι)) z := Continuous.continuousAt (by fun_prop)
  refine h.congr ?_
  filter_upwards [((isLocallyConstant_scalePadicHomPair ι).comp_continuous (continuous_fst (Y := freeQuotientProduct p))).eventually_eq z] with w hw
  exact congrArg (w.2 N) hw.symm
def evalPadicHomPair (i : Fin 2) (t : Multiplicative ℤ_[p]) : freeQuotientProduct p := fun _ ι => ι i t
variable (p) in
def evaluationClosure : Subgroup (freeQuotientProduct p) := (Subgroup.closure (Set.range fun z : Fin 2 × Multiplicative ℤ_[p] => evalPadicHomPair z.1 z.2)).topologicalClosure
theorem evalPadicHomPair_mem_evaluationClosure (i : Fin 2) (t : Multiplicative ℤ_[p]) : evalPadicHomPair i t ∈ evaluationClosure p :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨(i, t), rfl⟩)
def evaluationClosureGenerator (i : Fin 2) : Multiplicative ℤ_[p] →ₜ* evaluationClosure p where
  toFun t := ⟨evalPadicHomPair i t, evalPadicHomPair_mem_evaluationClosure i t⟩
  map_one' := Subtype.ext (by funext N ι; exact map_one (ι i))
  map_mul' s t := Subtype.ext (by funext N ι; exact map_mul (ι i) s t)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun N => continuous_pi fun ι => (ι i).continuous_toFun) _
theorem evaluationClosure_le_comap_scaling (a : ℤ_[p]) : evaluationClosure p ≤ (evaluationClosure p).comap (freeQuotientProductScaling a) := by
  refine Subgroup.topologicalClosure_minimal _ ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨z, rfl⟩
    exact evalPadicHomPair_mem_evaluationClosure z.1 (padicMulLeftHom₂ a z.2)
  · exact (Subgroup.isClosed_topologicalClosure _).preimage (continuous_freeQuotientProductScaling.comp (Continuous.prodMk_right a))
instance instIsProfiniteGroupEvaluationClosure : Pf (evaluationClosure p) :=
  have : CompactSpace (evaluationClosure p) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  {}
def evaluationClosureUnitsAction : ℤ_[p]ˣ →* MulAut (evaluationClosure p) where
  toFun a :=
    { toFun f := ⟨freeQuotientProductScaling (a : ℤ_[p]) f.1, evaluationClosure_le_comap_scaling (a : ℤ_[p]) f.2⟩
      invFun f := ⟨freeQuotientProductScaling ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) f.1, evaluationClosure_le_comap_scaling ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) f.2⟩
      left_inv f := Subtype.ext (by simp [← freeQuotientProductScaling_mul, freeQuotientProductScaling_one])
      right_inv f := Subtype.ext (by simp [← freeQuotientProductScaling_mul, freeQuotientProductScaling_one])
      map_mul' f g := Subtype.ext (map_mul (freeQuotientProductScaling (a : ℤ_[p])) f.1 g.1) }
  map_one' := MulEquiv.ext fun f => Subtype.ext (freeQuotientProductScaling_one f.1)
  map_mul' a b := MulEquiv.ext fun f => Subtype.ext (freeQuotientProductScaling_mul (a : ℤ_[p]) (b : ℤ_[p]) f.1)
theorem index_openSubgroup_evaluationClosure_eq_pow (U : OpenSubgroup (evaluationClosure p)) : ∃ e, U.toSubgroup.index = p ^ e := by
  have : U.toSubgroup.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  have ho : IsOpen (U.toSubgroup.normalCore : Set (evaluationClosure p)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ U.isClosed)
  have hp : IsPGroup p (evaluationClosure p ⧸ U.toSubgroup.normalCore) := by
    intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    have : Filter.Tendsto (fun k : ℕ => g ^ p ^ k) Filter.atTop (nhds 1) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro N
      rw [tendsto_pi_nhds]
      intro ι
      obtain ⟨k, hk⟩ := N.pg (g.1 N ι)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k] with l hl
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
      change (1 : freeGroupQuotient N) = g.1 N ι ^ p ^ (k + d)
      have hk' : (g.1 N ι : freeGroupQuotient N) ^ p ^ k = 1 := hk
      rw [pow_add, pow_mul, hk', one_pow]
    obtain ⟨k, hk⟩ := (this.eventually (ho.mem_nhds (one_mem _))).exists
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have := Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le
  rw [Subgroup.index_eq_card U.toSubgroup.normalCore, hn, Nat.dvd_prime_pow Fact.out] at this
  obtain ⟨e, -, he⟩ := this
  exact ⟨e, he⟩
theorem exists_padicHom_apply_one_of_pow_prime_pow_eq_one {D : Type} [Group D] [TopologicalSpace D] (u : D) (k : ℕ) (h : u ^ p ^ k = 1) :
    ∃ c : Multiplicative ℤ_[p] →ₜ* D, c (ofAdd 1) = u := by
  have h2 (n : ℕ) : u ^ (n % p ^ k) = u ^ n := (pow_eq_pow_mod n h).symm
  refine ⟨{ toFun t := u ^ (PadicInt.toZModPow k (toAdd t)).val
            map_one' := by simp
            map_mul' s t := by simp [ZMod.val_add, h2, pow_add]
            continuous_toFun := (((isLocallyConstant_toZModPow₉ k).comp_continuous continuous_toAdd).comp fun z => u ^ z.val).continuous }, ?_⟩
  change u ^ (PadicInt.toZModPow k (1 : ℤ_[p])).val = u
  rw [map_one, ZMod.val_one_eq_one_mod, h2, pow_one]
theorem isFreeProPOnPair_evaluationClosureGenerator : Fr p (evaluationClosureGenerator (p := p) 0 (ofAdd 1)) (evaluationClosureGenerator 1 (ofAdd 1)) := by
  refine ⟨index_openSubgroup_evaluationClosure_eq_pow, fun D _ _ hD u v => existsUnique_of_exists_of_unique ?_ ?_⟩
  · let r : FreeGroup (Fin 2) →* D := FreeGroup.lift ![u, v]
    let N : freeGroupQuotientIndex p := ⟨r.ker, inferInstance, Finite.of_injective _ (QuotientGroup.kerLift_injective r),
      hD.of_injective _ (QuotientGroup.kerLift_injective r)⟩
    have h (i : Fin 2) : ∃ c : Multiplicative ℤ_[p] →ₜ* freeGroupQuotient N, c (ofAdd 1) = QuotientGroup.mk (FreeGroup.of i) := by
      obtain ⟨k, hk⟩ := N.pg (QuotientGroup.mk (FreeGroup.of i))
      exact exists_padicHom_apply_one_of_pow_prime_pow_eq_one (D := freeGroupQuotient N) _ k hk
    choose ι hι using h
    let l : freeGroupQuotient N →* D := QuotientGroup.kerLift r
    let t : evaluationClosure p →* D := { toFun f := l (f.1 N ι), map_one' := map_one l, map_mul' f g := map_mul l _ _ }
    have ht (i : Fin 2) : t (evaluationClosureGenerator i (ofAdd 1)) = ![u, v] i := by
      change l (ι i (ofAdd 1)) = _
      rw [hι]
      exact (QuotientGroup.kerLift_mk r _).trans (FreeGroup.lift_apply_of)
    refine ⟨t, ?_, ht 0, ht 1⟩
    have : IsLocallyConstant fun f : evaluationClosure p => f.1 N ι := (IsLocallyConstant.iff_continuous _).2
      ((continuous_apply ι).comp ((continuous_apply N).comp continuous_subtype_val))
    exact this.comp l
  · rintro t t' ⟨h, h0, h1⟩ ⟨h', h0', h1'⟩
    let _ : TopologicalSpace D := ⊥
    have : DiscreteTopology D := ⟨rfl⟩
    refine continuous_hom_ext_of_topological_generators (S := Set.range fun z : Fin 2 × Multiplicative ℤ_[p] => evaluationClosureGenerator z.1 z.2) ?_ t t' h.continuous h'.continuous ?_
    · rw [Subtype.dense_iff]
      have := MonoidHom.map_closure (evaluationClosure p).subtype (Set.range fun z : Fin 2 × Multiplicative ℤ_[p] => evaluationClosureGenerator z.1 z.2)
      rw [← Set.range_comp] at this
      have h3 := congrArg (fun H : Subgroup (freeQuotientProduct p) => (H : Set (freeQuotientProduct p))) this
      simp only [Subgroup.coe_map, Subgroup.coe_subtype] at h3
      exact (congrArg closure h3).symm.subset
    · rintro _ ⟨⟨i, z⟩, rfl⟩
      have := continuous_hom_padicInt_ext_one (t.comp (evaluationClosureGenerator i).toMonoidHom) (t'.comp (evaluationClosureGenerator i).toMonoidHom) (h.continuous.comp (evaluationClosureGenerator i).continuous_toFun)
        (h'.continuous.comp (evaluationClosureGenerator i).continuous_toFun) (by
          fin_cases i
          · exact h0.trans h0'.symm
          · exact h1.trans h1'.symm)
      exact DFunLike.congr_fun this z
theorem exists_markedFreeProPExtension {G : Type} [Group G] [TopologicalSpace G] [Pf G] (χ : G →* ℤ_[p]ˣ) (hχ : Continuous χ) :
    ∃ (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
    , Nonempty (MarkedFreeProPExtension (n := 0) χ 1 P E) := by
  let E := evaluationClosure p ⋊[evaluationClosureUnitsAction.comp χ] G
  let q : E ≃ evaluationClosure p × G := SemidirectProduct.equivProd
  let _ : TopologicalSpace E := TopologicalSpace.induced q inferInstance
  let h : E ≃ₜ evaluationClosure p × G := q.toHomeomorphOfIsInducing ⟨rfl⟩
  have hl : Continuous fun e : E => e.left := continuous_fst.comp h.continuous
  have hr : Continuous fun e : E => e.right := continuous_snd.comp h.continuous
  have ha : Continuous fun z : G × evaluationClosure p => evaluationClosureUnitsAction (χ z.1) z.2 :=
    Continuous.subtype_mk (continuous_freeQuotientProductScaling.comp (f := fun z : G × evaluationClosure p => ((χ z.1 : ℤ_[p]), z.2.1))
      ((Units.continuous_val.comp (hχ.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd))) _
  have : CompactSpace E := h.symm.compactSpace
  have : TotallyDisconnectedSpace E := h.symm.totallyDisconnectedSpace
  have : ContinuousMul E := ⟨by
    rw [h.isInducing.continuous_iff]
    exact ((hl.comp continuous_fst).mul (ha.comp ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))).prodMk
      ((hr.comp continuous_fst).mul (hr.comp continuous_snd))⟩
  have : ContinuousInv E := ⟨by
    rw [h.isInducing.continuous_iff]
    exact (ha.comp (hr.inv.prodMk hl.inv)).prodMk hr.inv⟩
  have : IsTopologicalGroup E := {}
  refine ⟨evaluationClosure p, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, {},
    ⟨{
      j := ⟨SemidirectProduct.inl, by rw [h.isInducing.continuous_iff]; exact continuous_id.prodMk continuous_const⟩
      π := ⟨SemidirectProduct.rightHom, hr⟩
      c := evaluationClosureGenerator
      inj := SemidirectProduct.inl_injective
      surj := SemidirectProduct.rightHom_surjective
      ex := fun e => ?_
      free := isFreeProPOnPair_evaluationClosureGenerator
      mark := fun e i => ⟨e.left, ?_⟩ }⟩⟩
  · change e ∈ (SemidirectProduct.rightHom : E →* G).ker ↔ e ∈ (SemidirectProduct.inl : _ →* E).range
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  · have h1 : evaluationClosureGenerator i (ofAdd (χ e.right : ℤ_[p])) = (evaluationClosureUnitsAction.comp χ) e.right (evaluationClosureGenerator i (ofAdd 1)) := by
      refine Subtype.ext ?_
      funext N ι
      change ι i _ = ι i (ofAdd (_ * 1))
      rw [mul_one]
    change e * SemidirectProduct.inl _ * e⁻¹ = SemidirectProduct.inl (e.left * evaluationClosureGenerator i (ofAdd (χ e.right : ℤ_[p])) * e.left⁻¹)
    rw [h1, map_mul, map_mul, SemidirectProduct.inl_aut, map_inv, map_inv]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right e]
    simp only [mul_inv_rev, mul_assoc]
end

theorem marked_extension_existence : ExistsExtensionTwoClasses := by
  intro p _ K Ω _ _ _ _ _
  have : IsGalois K Ω := {}
  have : Pf (Ω ≃ₐ[K] Ω) := {}
  obtain ⟨P, E, a, b, c, d, e, f, ⟨M⟩⟩ := exists_markedFreeProPExtension (cy p K Ω) (cyclotomicCharacter.continuous p K Ω)
  refine ⟨P, E, a, b, c, d, e, f, M, fun J => ⟨.refl _, fun _ => rfl, fun i e he => ⟨1, ?_⟩⟩⟩
  rw [one_mul, inv_one, mul_one]
  exact he
end ProPGrothendieck.MeasureValuedCocycles
