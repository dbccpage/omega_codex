import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.Cx.Lc
open ArtinSoluble.Z.K.Ad (ev_ext)
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

theorem exists_adele (f : ∀ v : Pl K, v.adicCompletion K)
    (h : ∀ᶠ v : Pl K in Filter.cofinite, f v ∈ v.adicCompletionIntegers K) : ∃ x : Af K, ∀ v, ev v x = f v :=
  ⟨⟨f, h⟩, fun _ => rfl⟩

theorem exists_single (w : Pl K) (a : GL (Fin N) (w.adicCompletion K)) :
    ∃ x : GA K N, evG w x = a ∧ ∀ v, v ≠ w → evG v x = 1 := by
  let A : GL (Fin N) (w.adicCompletion K) → ∀ v : Pl K, GL (Fin N) (v.adicCompletion K) := fun a => Function.update 1 w a
  have ev1 : ∀ (a : GL (Fin N) (w.adicCompletion K)) i k,
      ∀ᶠ v : Pl K in Filter.cofinite, (A a v).val i k ∈ v.adicCompletionIntegers K := fun a i k =>
    (Filter.eventually_cofinite_ne w).mono fun v hv => by
      simp only [A, Function.update_of_ne hv, Pi.one_apply, Units.val_one, Matrix.one_apply]
      split_ifs <;> simp [one_mem, zero_mem]
  choose M hM using fun a i k => exists_adele (fun v => (A a v).val i k) (ev1 a i k)
  have hm : ∀ a v, (Matrix.of (M a)).map (ev v) = (A a v).val := fun a v => Matrix.ext fun i k => hM a i k v
  have inv : ∀ v, A a v * A a⁻¹ v = 1 ∧ A a⁻¹ v * A a v = 1 := fun v => by
    by_cases hv : v = w
    · subst hv; simp [A]
    · simp [A, hv]
  refine ⟨⟨Matrix.of (M a), Matrix.of (M a⁻¹), mat_ext fun v => ?_, mat_ext fun v => ?_⟩, ?_, fun v hv => ?_⟩
  · rw [Matrix.map_mul, hm, hm, ← Units.val_mul, (inv v).1, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]
  · rw [Matrix.map_mul, hm, hm, ← Units.val_mul, (inv v).2, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]
  · exact Units.ext ((hm a w).trans (congrArg Units.val (Function.update_self ..)))
  · exact Units.ext ((hm a v).trans (congrArg Units.val (Function.update_of_ne hv ..)))

theorem exists_lift (inj : Function.Injective fun j => (g j).w) (a : ∀ j, GL (Fin N) ((g j).w.adicCompletion K)) :
    ∃ x : GA K N, (∀ j, evG (g j).w x = a j) ∧ ∀ v, (∀ j, v ≠ (g j).w) → evG v x = 1 := by
  suffices ∀ s : Finset ι, ∃ x : GA K N, (∀ j ∈ s, evG (g j).w x = a j) ∧ ∀ v, (∀ j ∈ s, v ≠ (g j).w) → evG v x = 1 by
    obtain ⟨x, h1, h2⟩ := this Finset.univ
    exact ⟨x, fun j => h1 j (Finset.mem_univ j), fun v hv => h2 v fun j _ => hv j⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _⟩
  | @insert j s hj ih =>
    obtain ⟨x, h1, h2⟩ := ih
    obtain ⟨y, hy, hy'⟩ := exists_single (g j).w (a j)
    refine ⟨x * y, fun i hi => ?_, fun v hv => ?_⟩
    · rw [map_mul]
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [h2 _ fun k hk e => (by cases inj e; exact hj hk), hy, one_mul]
      · rw [h1 i hi', hy' _ fun e => hj (inj e ▸ hi'), mul_one]
    · rw [map_mul, h2 v fun k hk => hv k (Finset.mem_insert_of_mem hk), hy' v (hv j (Finset.mem_insert_self ..)), one_mul]

theorem exists_idele (w : Pl K) (a : (w.adicCompletion K)ˣ) : ∃ x : (Af K)ˣ, evU w x = a ∧ ∀ v, v ≠ w → evU v x = 1 := by
  obtain ⟨x, h1, h2⟩ := exists_single (N := 1) w (ArtinAllFields.Loc.diag fun _ => a)
  refine ⟨x.det, ?_, fun v hv => by rw [evalUnits_det, h2 v hv, map_one]⟩
  rw [evalUnits_det, h1]
  exact Units.ext (by simp [ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val])

def sec (w : Pl K) : (w.adicCompletion K)ˣ →* (Af K)ˣ :=
  MonoidHom.mk' (fun a => (exists_idele w a).choose) fun a b => idele_ext fun v => by
    rw [map_mul]
    by_cases hv : v = w
    · subst hv; rw [(exists_idele v (a * b)).choose_spec.1, (exists_idele v a).choose_spec.1, (exists_idele v b).choose_spec.1]
    · rw [(exists_idele w (a * b)).choose_spec.2 v hv, (exists_idele w a).choose_spec.2 v hv, (exists_idele w b).choose_spec.2 v hv, mul_one]

theorem localComponent_section (w : Pl K) (a : (w.adicCompletion K)ˣ) : evU w (sec w a) = a := (exists_idele w a).choose_spec.1
theorem localComponent_section_of_ne {v w : Pl K} (h : v ≠ w) (a : (w.adicCompletion K)ˣ) : evU v (sec w a) = 1 :=
  (exists_idele w a).choose_spec.2 v h
theorem section_localComponent (w : Pl K) (x : (Af K)ˣ) : sec w (evU w x) = part {w} x := idele_ext fun v => by
  by_cases hv : v = w
  · subst hv; simp [localComponent_section]
  · simp [localComponent_section_of_ne hv, hv]

theorem prod_sec (inj : Function.Injective fun j => (g j).w) (x : (Af K)ˣ) :
    part (Set.range fun j => (g j).w) x = ∏ j, sec (g j).w (evU (g j).w x) := idele_ext fun v => by
  rw [map_prod, evalUnits_part]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Fintype.prod_eq_single j fun k hk => localComponent_section_of_ne (fun e => hk (inj e.symm)) _, localComponent_section]
  · exact (Finset.prod_eq_one fun k _ => localComponent_section_of_ne (fun e => h ⟨k, e.symm⟩) _).symm

variable (p g) in
abbrev diamondUnitSubgroup (j : ι) : Subgroup ((g j).w.adicCompletion K)ˣ :=
  (ArtinAllFields.Loc.units ((g j).w.adicCompletion K)).map (powMonoidHom (p ^ depth p (g j).w))

variable (p N g) in
abbrev iwahoriAt₂ (j : ι) : Subgroup (GL (Fin N) ((g j).w.adicCompletion K)) := ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (diamondUnitSubgroup p g j)

theorem mem_iwahoriLevel_iff_iwahoriAt {x : GA K N} : x ∈ iwQ p N g ↔ ∀ j, evG (g j).w x ∈ iwahoriAt₂ p N g j := by
  simp only [iwQ, Subgroup.mem_iInf, Subgroup.mem_comap]; rfl

variable (p N g) in
def comps (c : GA K N ⧸ iwQ p N g) (j : ι) : GL (Fin N) ((g j).w.adicCompletion K) ⧸ iwahoriAt₂ p N g j :=
  (evG (g j).w c.out : GL (Fin N) ((g j).w.adicCompletion K))

theorem comps_mk (x : GA K N) (j : ι) : comps p N g x j = (evG (g j).w x : GL (Fin N) ((g j).w.adicCompletion K)) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (iwQ p N g) x
  rw [comps, hu, map_mul, QuotientGroup.mk_mul_of_mem _ (mem_iwahoriLevel_iff_iwahoriAt.1 u.2 j)]

theorem comps_smul (x : GA K N) (c : GA K N ⧸ iwQ p N g) (j : ι) :
    comps p N g (x • c) j = evG (g j).w x • comps p N g c j := by
  induction c using QuotientGroup.induction_on with | H c =>
  rw [MulAction.Quotient.smul_mk, comps_mk, comps_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, map_mul]

theorem comps_injective : Function.Injective (comps p N g) := fun c d h => by
  induction c using QuotientGroup.induction_on with | H c =>
  induction d using QuotientGroup.induction_on with | H d =>
  refine QuotientGroup.eq.2 (mem_iwahoriLevel_iff_iwahoriAt.2 fun j => ?_)
  have := congrFun h j
  rw [comps_mk, comps_mk, QuotientGroup.eq] at this
  simpa using this

theorem coset_eq {x y : GA K N} (h : ∀ j, evG (g j).w x = evG (g j).w y) : (x : GA K N ⧸ iwQ p N g) = y :=
  comps_injective (funext fun j => by rw [comps_mk, comps_mk, h])

theorem mem_orbit (hc : IsChart p g η I) (x : GA K N) (c : GA K N ⧸ iwQ p N g) :
    c ∈ MulAction.orbit (iwQ p N g) (x : GA K N ⧸ iwQ p N g) ↔
      ∀ j, comps p N g c j ∈ MulAction.orbit (iwahoriAt₂ p N g j) (evG (g j).w x : GL (Fin N) ((g j).w.adicCompletion K) ⧸ iwahoriAt₂ p N g j) := by
  constructor
  · rintro ⟨u, rfl⟩ j
    exact ⟨⟨_, mem_iwahoriLevel_iff_iwahoriAt.1 u.2 j⟩, ((comps_smul (u : GA K N) _ j).trans (congrArg _ (comps_mk x j))).symm⟩
  · intro h
    choose u hu using h
    obtain ⟨y, hy, -⟩ := exists_lift hc.inj fun j => (u j).1
    refine ⟨⟨y, mem_iwahoriLevel_iff_iwahoriAt.2 fun j => hy j ▸ (u j).2⟩, comps_injective (funext fun j => ?_)⟩
    refine (comps_smul (p := p) (g := g) y (x : GA K N ⧸ iwQ p N g) j).trans ?_
    rw [comps_mk, hy]
    exact hu j

theorem tame (hc : IsChart p g η I) (j : ι) : ArtinAllFields.Loc.IsTame (diamondUnitSubgroup p g j) := (ArtinAllFieldsProofs.ChartLocalHeckeOperators.deep hc j).toIsTame

theorem finite_loc (hc : IsChart p g η I) (j : ι) (c : GL (Fin N) ((g j).w.adicCompletion K) ⧸ iwahoriAt₂ p N g j) :
    (MulAction.orbit (iwahoriAt₂ p N g j) c).Finite :=
  ArtinAllFields.Loc.finite_orbit (tame hc j) (ArtinAllFields.Loc.iwahori_le_maxCompact (tame hc j)) le_rfl c

theorem finite_orbit (hc : IsChart p g η I) (x : GA K N) : (MulAction.orbit (iwQ p N g) (x : GA K N ⧸ iwQ p N g)).Finite := by
  refine Set.Finite.of_finite_image (f := comps p N g) ?_ comps_injective.injOn
  refine (Set.Finite.pi fun j => finite_loc hc j (evG (g j).w x : GL (Fin N) ((g j).w.adicCompletion K))).subset ?_
  rintro _ ⟨c, h, rfl⟩ j -
  exact (mem_orbit hc x c).1 h j

theorem sum_orbit (hc : IsChart p g η I) (x : GA K N)
    (F : ∀ j, GL (Fin N) ((g j).w.adicCompletion K) ⧸ iwahoriAt₂ p N g j → R) :
    ∑ᶠ c ∈ MulAction.orbit (iwQ p N g) (x : GA K N ⧸ iwQ p N g), ∏ j, F j (comps p N g c j) =
      ∏ j, ∑ᶠ d ∈ MulAction.orbit (iwahoriAt₂ p N g j) (evG (g j).w x : GL (Fin N) ((g j).w.adicCompletion K) ⧸ iwahoriAt₂ p N g j), F j d := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_orbit hc x),
    Finset.prod_congr rfl fun j _ => finsum_mem_eq_finite_toFinset_sum _ (finite_loc hc j _), Finset.prod_univ_sum]
  refine Finset.sum_bij (fun c _ => comps p N g c) (fun c h => ?_) (fun c _ d _ e => comps_injective e) (fun d h => ?_) fun c _ => rfl
  · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset] at h ⊢
    exact (mem_orbit hc x c).1 h
  · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset] at h
    obtain ⟨y, hy, -⟩ := exists_lift hc.inj fun j => (d j).out
    have e : comps p N g y = d := funext fun j => by rw [comps_mk, hy, QuotientGroup.out_eq']
    exact ⟨y, by simp only [Set.Finite.mem_toFinset]; exact (mem_orbit hc x _).2 fun j => e.symm ▸ h j, e⟩

variable (p N g R) in
theorem hecke_iwahoriLevel_hom_apply (x : GA K N) (f : GA K N ⧸ iwQ p N g →₀ R) :
    (hk N R (iwQ p N g) x).hom f = ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x f := by
  have h : ∃ φ : perm R (iwQ p N g) ⟶ perm R (iwQ p N g), ⇑φ.hom = ⇑(ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x) :=
    ⟨Rep.ofHom ⟨ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x, fun a => LinearMap.ext fun f => ArtinAllFields.Loc.hecke_mapDomain_smul _ _ _ a f⟩, rfl⟩
  rw [hk, lin, dif_pos h]
  exact congrFun h.choose_spec f

theorem hecke_congr_of_localMatrix_eq {x y : GA K N} (h : ∀ j, evG (g j).w x = evG (g j).w y) :
    hk N R (iwQ p N g) x = hk N R (iwQ p N g) y := by
  have : ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x = ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) y := by
    rw [ArtinAllFields.Loc.hk, ArtinAllFields.Loc.hk, coset_eq (p := p) h]
  rw [hk, hk, this]

theorem hecke_coeff_eq_prod (hc : IsChart p g η I) (y : GA K N) (c d : GA K N ⧸ iwQ p N g) :
    ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) y (Finsupp.single c 1) d =
      ∏ j, ArtinAllFields.Loc.hk R (iwahoriAt₂ p N g j) (iwahoriAt₂ p N g j) (evG (g j).w y) (Finsupp.single (comps p N g c j) 1) (comps p N g d j) := by
  induction c using QuotientGroup.induction_on with | H c =>
  induction d using QuotientGroup.induction_on with | H d =>
  simp only [comps_mk, ArtinAllFields.Loc.hecke_single_one_apply (finite_orbit hc y), ArtinAllFields.Loc.hecke_single_one_apply (finite_loc hc _ _)]
  split_ifs with h
  · refine (Finset.prod_eq_one fun j _ => if_pos ?_).symm
    obtain ⟨a, ha, b, hb, e⟩ := h
    exact ⟨_, mem_iwahoriLevel_iff_iwahoriAt.1 ha j, _, mem_iwahoriLevel_iff_iwahoriAt.1 hb j, by rw [← map_inv, ← map_mul, e, map_mul, map_mul]⟩
  · by_contra ne
    refine h ?_
    have k : ∀ j, ∃ a ∈ iwahoriAt₂ p N g j, ∃ b ∈ iwahoriAt₂ p N g j, (evG (g j).w c)⁻¹ * evG (g j).w d = a * evG (g j).w y * b := fun j => by
      by_contra kk
      exact ne (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg kk)).symm
    choose a ha b hb e using k
    obtain ⟨A, hA, -⟩ := exists_lift hc.inj a
    refine ⟨A, mem_iwahoriLevel_iff_iwahoriAt.2 fun j => (hA j).symm ▸ ha j, (A * y)⁻¹ * (c⁻¹ * d), mem_iwahoriLevel_iff_iwahoriAt.2 fun j => ?_, by group⟩
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, hA, e]
    simpa [mul_assoc] using hb j

theorem hecke_mul_of_monomial (hc : IsChart p g η I) {x y : GA K N}
    (hx : ∀ j, evG (g j).w x ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K))
    (hy : ∀ j, evG (g j).w y ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K)) :
    hk N R (iwQ p N g) (x * y) = hk N R (iwQ p N g) x ≫ hk N R (iwQ p N g) y := by
  have key : ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) (x * y) =
      ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) y ∘ₗ ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x := by
    ext c d
    induction c using QuotientGroup.induction_on with | H c =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [hecke_coeff_eq_prod hc, ArtinAllFields.Loc.hecke_single₂ (iwQ p N g) (iwQ p N g) x c, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit hc x), map_sum,
      Finset.sum_apply', ← finsum_mem_eq_finite_toFinset_sum (fun a => ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) y (Finsupp.single (c • a) 1) d) (finite_orbit hc x)]
    simp only [hecke_coeff_eq_prod hc, comps_smul, comps_mk, map_mul]
    rw [sum_orbit hc x fun j a => ArtinAllFields.Loc.hk R (iwahoriAt₂ p N g j) (iwahoriAt₂ p N g j) (evG (g j).w y)
      (Finsupp.single (evG (g j).w c • a) 1) (comps p N g d j)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_loc hc j _), ArtinAllFields.Loc.hecke_mul_of_mem_monomials (ArtinAllFieldsProofs.ChartLocalHeckeOperators.deep hc j) (hx j) (hy j),
      LinearMap.comp_apply, ArtinAllFields.Loc.hecke_single₂, finsum_mem_eq_finite_toFinset_sum _ (finite_loc hc j _), map_sum, Finset.sum_apply']
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  show (hk N R (iwQ p N g) (x * y)).hom f = (hk N R (iwQ p N g) x ≫ hk N R (iwQ p N g) y).hom f
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hecke_iwahoriLevel_hom_apply, hecke_iwahoriLevel_hom_apply, hecke_iwahoriLevel_hom_apply, key, LinearMap.comp_apply]

end ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
