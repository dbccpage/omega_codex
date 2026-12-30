import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesRelations.TorusAction
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.TorusOperatorFormula
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
open CategoryTheory Polynomial _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open _root_.ArtinAllFields.Cx.Lc
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → R[X]} {I : Ideal R} (X : Side p K) {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem sum_ap {G : Type} [Group G] {V W : Rep.{0} R G} {α : Type} (s : Finset α) (F : α → (V ⟶ W)) (x : V) :
    (∑ a ∈ s, F a).hom x = ∑ a ∈ s, (F a).hom x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_ap, ih]

theorem comp_ap {G : Type} [Group G] {U V W : Rep.{0} R G} (f : U ⟶ V) (h : V ⟶ W) (x : U) : (f ≫ h).hom x = h.hom (f.hom x) := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]

theorem localMatrix_adelicPermMatrix_eq (v : Pl K) (σ : Equiv.Perm (Fin N)) : evG v (adelicPermMatrix N σ) = ArtinAllFields.Loc.perm σ⁻¹ := by
  refine Units.ext (Matrix.ext fun i k => ?_)
  rw [val_evalGL, ArtinAllFields.Loc.IwahoriSchwartzHecke.perm_val, Matrix.map_apply, adelicPermMatrix]
  simp only [PEquiv.toMatrix_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : σ i = k
  · subst h; simp
  · rw [if_neg h, if_neg fun e => h (by rw [e, Equiv.Perm.inv_def, Equiv.apply_symm_apply]), map_zero]

theorem localMatrix_weylElementAtPrimes_of_isChart (hc : IsChart p g η I) (σ : ι → Equiv.Perm (Fin N)) (j : ι) :
    evG (g j).w (weylElementAtPrimes N g σ) = ArtinAllFields.Loc.perm (σ j)⁻¹ := by
  have : ∀ l : List ι, l.Nodup → evG (g j).w (l.map fun k => part {(g k).w} (adelicPermMatrix N (σ k))).prod =
      if j ∈ l then ArtinAllFields.Loc.perm (σ j)⁻¹ else 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons k l ih =>
      obtain ⟨hk, hl⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.prod_cons, map_mul, ih hl, evalGL_part]
      by_cases e : j = k
      · subst e; rw [if_pos (Set.mem_singleton _), if_neg hk, localMatrix_adelicPermMatrix_eq, if_pos (List.mem_cons_self ..), mul_one]
      · rw [if_neg (fun h => e (hc.inj (Set.mem_singleton_iff.1 h))), one_mul]
        simp [e]
  rw [weylElementAtPrimes, this _ (Finset.nodup_toList _), if_pos (Finset.mem_toList.2 (Finset.mem_univ j))]

theorem mono_wEl (hc : IsChart p g η I) (σ : ι → Equiv.Perm (Fin N)) (j : ι) :
    evG (g j).w (weylElementAtPrimes N g σ) ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K) := by
  rw [localMatrix_weylElementAtPrimes_of_isChart hc]; exact ArtinAllFields.Loc.ApartmentLocalization.mono_perm _

theorem mono_diag (t : Fin N → (Af K)ˣ) (v : Pl K) : evG v (ArtinAllFields.Cx.diag t) ∈ ArtinAllFields.Loc.monomials (Fin N) (v.adicCompletion K) := by
  rw [localMatrix_diag_eq]; exact ArtinAllFields.Loc.ApartmentLocalization.mono_diag _

variable (g δ) in
def term (σ : ι → Equiv.Perm (Fin N)) : perm R (iwQ p N g) ⟶ ps X (pQ g) δ := hk N R (iwQ p N g) (weylElementAtPrimes N g σ) ≫ toPs X g δ

theorem norm_toPs (x : perm R (iwQ p N g)) : (norm p N R g ≫ toPs X g δ).hom x = ∑ σ, (term g X δ σ).hom x := by
  rw [comp_ap, ArtinAllFieldsProofs.ChartPrincipalSeriesMap.norm, sum_ap, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (comp_ap _ _ _).symm

theorem term_tor (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (j : ι) (t : Fin N → (Af K)ˣ)
    (ht : ∀ i, part {(g j).w} (t i) = t i) (σ : ι → Equiv.Perm (Fin N)) :
    hk N R (iwQ p N g) (ArtinAllFields.Cx.diag t) ≫ term g X δ σ = ((∏ k, δ (σ j k) (t k) : Rˣ) : R) • term g X δ σ := by
  set t' : Fin N → (Af K)ˣ := fun i => t ((σ j)⁻¹ i)
  have h1 : ∀ k, evG (g k).w (ArtinAllFields.Cx.diag t * weylElementAtPrimes N g σ) = evG (g k).w (weylElementAtPrimes N g σ * ArtinAllFields.Cx.diag t') := fun k => by
    rw [map_mul, map_mul, localMatrix_diag_eq, localMatrix_diag_eq, localMatrix_weylElementAtPrimes_of_isChart hc, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_mul_perm]
    by_cases e : k = j
    · subst e; rfl
    · have one : ∀ i, evU (g k).w (t i) = 1 := fun i => by
        rw [← ht i, evalUnits_part, if_neg (fun h => e (hc.inj (Set.mem_singleton_iff.1 h)))]
      congr 2; funext i; simp [t', one]
  have h2 : ∀ i, part (pQ g) (t' i) = t' i := fun i => by
    simp only [t']
    rw [← ht, part_part, Set.inter_singleton_of_mem (Set.mem_range_self j)]
  have h3 : (∏ i, δ i (part (pQ g) (t' i)) : Rˣ) = ∏ k, δ (σ j k) (t k) := by
    simp only [h2]
    exact (Fintype.prod_equiv (σ j) _ _ fun k => by simp [t']).symm
  rw [term, ← Category.assoc, ← hecke_mul_of_monomial hc (fun k => mono_diag t (g k).w) (mono_wEl hc σ), hecke_congr_of_localMatrix_eq h1,
    hecke_mul_of_monomial hc (mono_wEl hc σ) (fun k => mono_diag t' (g k).w), Category.assoc, tor_toPs X hc hd, Linear.comp_smul, h3]

theorem aeval_ap {G : Type} [Group G] {V W : Rep.{0} R G} (T : End V) (f : V ⟶ W) (c : R) (h : ∀ x, f.hom (T.hom x) = c • f.hom x)
    (q : R[X]) : ∀ x, f.hom ((aeval T q).hom x) = q.eval c • f.hom x := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => intro x; rw [map_add, add_ap, map_add, ha, hb, eval_add, add_smul]
  | monomial n a =>
    have hn : ∀ m x, f.hom ((T ^ m : End V).hom x) = c ^ m • f.hom x := fun m => by
      induction m with
      | zero => intro x; rw [pow_zero, End.one_def, id_ap, pow_zero, one_smul]
      | succ m ih => intro x; rw [pow_succ', End.mul_def, comp_ap, h, ih, pow_succ', mul_smul]
    intro x
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_ap, map_smul, hn, eval_monomial, mul_smul]

theorem term_diagHeckeOperator_eq_smul (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (j : ι) (i : Fin N) {a : (Af K)ˣ}
    (ha : part {(g j).w} a = a) (σ : ι → Equiv.Perm (Fin N)) (x : perm R (iwQ p N g)) :
    (term g X δ σ).hom ((iwQDiagHeckeOperator p N R g i a).hom x) = (δ (σ j i) a : R) • (term g X δ σ).hom x := by
  have h := ap_eq (term_tor X hc hd j (Pi.mulSingle i a) (fun k => by
    by_cases e : k = i
    · subst e; rw [Pi.mulSingle_eq_same, ha]
    · rw [Pi.mulSingle_eq_of_ne e, map_one]) σ) x
  rw [comp_ap, smul_ap, Fintype.prod_eq_single i fun k hk => by rw [Pi.mulSingle_eq_of_ne hk, map_one],
    Pi.mulSingle_eq_same] at h
  exact h

theorem kills (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I)
    (hη : ∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1))
    {x : perm R (iwQ p N g)} (hx : x ∈ chartRel p N g η ∪ weylRel p N g) : (norm p N R g ≫ toPs X g δ).hom x = 0 := by
  rw [norm_toPs]
  rcases hx with hx | hx
  · simp only [chartRel, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨j, i, y, rfl⟩ := hx
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hw : ∀ y, (term g X δ σ).hom ((show End (perm R (iwQ p N g)) from iwQDiagHeckeOperator p N R g i (g j).ϖ - 1).hom y) =
        ((δ (σ j i) (g j).ϖ : R) - 1) • (term g X δ σ).hom y := fun y => by
      rw [sub_ap, End.one_def, id_ap, map_sub, term_diagHeckeOperator_eq_smul X hc hd j i (hc.valid j).ϖ_at, sub_smul, one_smul]
    rw [sub_ap, sub_ap, End.one_def, id_ap, map_sub, map_sub, term_diagHeckeOperator_eq_smul X hc hd j i (hc.valid j).τ_at, ← End.one_def,
      aeval_ap _ _ _ hw, hη, add_smul, one_smul]
    abel
  · simp only [weylRel, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨j, s, ⟨τ, hs⟩, y, rfl⟩ := hx
    obtain rfl : s = adelicPermMatrix N τ := Units.ext hs

    have hmul : ∀ σ, hk N R (iwQ p N g) (part {(g j).w} (adelicPermMatrix N τ)) ≫ term g X δ σ = term g X δ (Function.update σ j (σ j * τ)) := fun σ => by
      have m : ∀ k, evG (g k).w (part {(g j).w} (adelicPermMatrix N τ)) ∈ ArtinAllFields.Loc.monomials (Fin N) ((g k).w.adicCompletion K) := fun k => by
        rw [evalGL_part]; split_ifs
        · rw [localMatrix_adelicPermMatrix_eq]; exact ArtinAllFields.Loc.ApartmentLocalization.mono_perm _
        · exact ArtinAllFields.Loc.ApartmentLocalization.mono_one
      rw [term, term, ← Category.assoc, ← hecke_mul_of_monomial hc m (mono_wEl hc σ), hecke_congr_of_localMatrix_eq (y := weylElementAtPrimes N g (Function.update σ j (σ j * τ))) fun k => by
        rw [map_mul, evalGL_part, localMatrix_weylElementAtPrimes_of_isChart hc, localMatrix_weylElementAtPrimes_of_isChart hc]
        by_cases e : k = j
        · subst e; rw [if_pos (Set.mem_singleton _), localMatrix_adelicPermMatrix_eq, Function.update_self, ← map_mul, mul_inv_rev]
        · rw [if_neg (fun h => e (hc.inj (Set.mem_singleton_iff.1 h))), Function.update_of_ne e, one_mul]]
    have per : ∀ σ, (term g X δ σ).hom ((hk N R (iwQ p N g) (part {(g j).w} (adelicPermMatrix N τ)) - 1).hom y) =
        (term g X δ (Function.update σ j (σ j * τ))).hom y - (term g X δ σ).hom y := fun σ => by
      rw [sub_ap, End.one_def, id_ap, map_sub, ← comp_ap, hmul]
    rw [Finset.sum_congr rfl fun σ _ => per σ, Finset.sum_sub_distrib, sub_eq_zero]
    let e : (ι → Equiv.Perm (Fin N)) ≃ (ι → Equiv.Perm (Fin N)) :=
      ⟨fun σ => Function.update σ j (σ j * τ), fun σ => Function.update σ j (σ j * τ⁻¹), fun σ => by simp, fun σ => by simp⟩
    exact Equiv.sum_comp e fun σ => (term g X δ σ).hom y

theorem piMap_mk (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I)
    (hη : ∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1)) (c : perm R (iwQ p N g)) :
    (piMap X g η δ).hom (Submodule.Quotient.mk c) = (norm p N R g ≫ toPs X g δ).hom c := by
  set F := norm p N R g ≫ toPs X g δ
  have le : gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) ≤ LinearMap.ker F.hom.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩
    show F.hom ((perm R (iwQ p N g)).ρ a x) = 0
    rw [Rep.hom_comm_apply, kills X hc hd hη hx, map_zero]
  have h : ∃ φ : chart p N g η ⟶ ps X (pQ g) δ, ⇑φ.hom = fun c => F.hom c.out := by
    refine ⟨Rep.ofHom ⟨(gen _ _).liftQ F.hom.toLinearMap le, fun a => Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)⟩, funext fun c => ?_⟩
    · show F.hom ((perm R (iwQ p N g)).ρ a x) = (ps X (pQ g) δ).ρ a (F.hom x)
      exact Rep.hom_comm_apply F a x
    · conv_lhs => rw [← Quotient.out_eq c]
      rfl
  rw [piMap, lin, dif_pos h]
  refine (congrFun h.choose_spec _).trans ?_
  have : (Submodule.Quotient.mk c : chart p N g η).out - c ∈ gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) :=
    (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
  have := le this
  rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this

theorem kos_zero (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I)
    (hη : ∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1)) (x : ι × Fin N) :
    chartKoszulOperator g η δ x ≫ piMap X g η δ = 0 := by
  obtain ⟨j, i⟩ := x
  refine ext_ap fun c => ?_
  induction c using Submodule.Quotient.induction_on with | H c =>
  rw [comp_ap, chartKoszulOperator, sub_ap, smul_ap, id_ap, zero_ap, map_sub, map_smul, ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom hc, piMap_mk X hc hd hη,
    piMap_mk X hc hd hη, norm_toPs, norm_toPs, sub_eq_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [map_sum, esym, Finset.sum_smul]
  refine Finset.sum_equiv (σ j).finsetCongr (fun s => by simp [Finset.mem_powersetCard]) fun s hs => ?_
  have h := ap_eq (term_tor X hc hd j (fun k => if k ∈ s then (g j).ϖ else 1) (fun k => by
    split_ifs
    · exact (hc.valid j).ϖ_at
    · exact map_one _) σ) c
  rw [comp_ap, smul_ap] at h
  rw [h]
  congr 1
  simp [apply_ite, Finset.prod_ite_mem, Finset.prod_map, Equiv.finsetCongr_apply]

end ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
