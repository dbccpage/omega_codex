import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesKernel.TorusOperators
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesKernel.DiscriminantSymmetrisation
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.KoszulExactness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.ProjectionEigenvalues
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.TorusOperatorFormula
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Topology
namespace ArtinAllFieldsProofs.PrincipalSeriesInjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx Polynomial
open _root_.ArtinAllFields.Cx.Lc
open ArtinAllFieldsProofs.ChartPrincipalSeriesMap (pQ adelicPermMatrix weylElementAtPrimes toPs piMap chartKoszulOperator S)
open ArtinSoluble.Z.K.Ad (val val_eq)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {g : ι → Gen K}
variable {R : Type} [CommRing R] {N : ℕ} {η : ι → R[X]} {I : Ideal R}

def lm : CategoryTheory.End (perm R (iwQ p N g)) →+* Module.End R (GA K N ⧸ iwQ p N g →₀ R) where
  toFun φ := φ.hom.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem lm_aeval (A : CategoryTheory.End (perm R (iwQ p N g))) (P : R[X]) : lm (aeval A P) = aeval (lm A) P := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial k r =>
    rw [aeval_monomial, aeval_monomial, map_mul, map_pow]
    congr 1

variable (inj : Function.Injective fun j => (g j).w) (hU : ∀ j, ArtinAllFields.Loc.IsDeep R (LocalPowerUnitsAt p g j))

theorem diagHeckeOperator_eq_torusOperator_mulSingle (i : Fin N) (a : (Af K)ˣ) : lm (iwQDiagHeckeOperator p N R g i a) = torOp inj hU (Pi.mulSingle i a) :=
  LinearMap.ext fun c => hecke_hom_apply _ _ c

variable (p g N R) in
abbrev relOp (η : ι → R[X]) (j : ι) (i : Fin N) : Module.End R (GA K N ⧸ iwQ p N g →₀ R) :=
  torOp inj hU (Pi.mulSingle i (g j).τ) - 1 - aeval (torOp inj hU (Pi.mulSingle i (g j).ϖ) - 1) (η j)

theorem lm_rel (j : ι) (i : Fin N) :
    lm (iwQDiagHeckeOperator p N R g i (g j).τ - 1 - aeval (iwQDiagHeckeOperator p N R g i (g j).ϖ - 1) (η j)) = relOp p g R N inj hU η j i := by
  simp only [map_sub, map_one, lm_aeval, diagHeckeOperator_eq_torusOperator_mulSingle inj hU, relOp]

theorem rel_mem (j : ι) (i : Fin N) (c : GA K N ⧸ iwQ p N g →₀ R) :
    relOp p g R N inj hU η j i c ∈ gen (perm R (iwQ p N g)) (chartRel p N g η) := by
  refine Submodule.subset_span (Set.mem_iUnion.2 ⟨1, ⟨_, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨i, c, rfl⟩⟩, ?_⟩⟩)
  rw [map_one, Module.End.one_apply]
  exact LinearMap.congr_fun (lm_rel inj hU j i) c

abbrev torAlg : Subalgebra R (Module.End R (GA K N ⧸ iwQ p N g →₀ R)) := Algebra.adjoin R (Set.range (torOp (N := N) inj hU))

theorem torOp_mem (t : Fin N → (Af K)ˣ) : torOp inj hU t ∈ torAlg (N := N) inj hU := Algebra.subset_adjoin ⟨t, rfl⟩

theorem torAlg_comm : ∀ a ∈ Set.range (torOp (N := N) inj hU), ∀ b ∈ Set.range (torOp (N := N) inj hU), a * b = b * a := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  rw [← map_mul, ← map_mul, mul_comm]

theorem torAlg_smul {a : Module.End R (GA K N ⧸ iwQ p N g →₀ R)} (ha : a ∈ torAlg (N := N) inj hU) (x : GA K N) :
    ∀ c, a ((perm R (iwQ p N g)).ρ x c) = (perm R (iwQ p N g)).ρ x (a c) := by
  induction ha using Algebra.adjoin_induction with
  | mem b hb => obtain ⟨t, rfl⟩ := hb; exact fun c => ArtinAllFields.Loc.hecke_mapDomain_smul _ _ _ x c
  | algebraMap r => exact fun c => (map_smul ((perm R (iwQ p N g)).ρ x) r c).symm
  | add b b' _ _ h h' => exact fun c => by simp only [LinearMap.add_apply, h, h', map_add]
  | mul b b' _ _ h h' => exact fun c => by simp only [Module.End.mul_apply, h, h']

theorem torAlg_gen {a : Module.End R (GA K N ⧸ iwQ p N g →₀ R)} (ha : a ∈ torAlg (N := N) inj hU)
    {c : GA K N ⧸ iwQ p N g →₀ R} (hc : c ∈ gen (perm R (iwQ p N g)) (chartRel p N g η)) :
    a c ∈ gen (perm R (iwQ p N g)) (chartRel p N g η) := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, d, hd, rfl⟩ := Set.mem_iUnion.1 hc
    obtain ⟨j, hd⟩ := Set.mem_iUnion.1 hd
    obtain ⟨i, e, rfl⟩ := Set.mem_iUnion.1 hd
    rw [torAlg_smul inj hU ha]
    have hr : relOp p g R N inj hU η j i ∈ torAlg (N := N) inj hU := by
      refine sub_mem (sub_mem (torOp_mem inj hU _) (one_mem _)) ?_
      have hA : torOp inj hU (Pi.mulSingle i (g j).ϖ) - 1 ∈ torAlg (N := N) inj hU := sub_mem (torOp_mem inj hU _) (one_mem _)
      rw [show aeval (torOp inj hU (Pi.mulSingle i (g j).ϖ) - 1) (η j) = (aeval (⟨_, hA⟩ : torAlg (N := N) inj hU) (η j)).1 from Polynomial.aeval_algHom_apply (Subalgebra.val _) ⟨_, hA⟩ (η j)]
      exact SetLike.coe_mem _
    letI := Algebra.adjoinCommRingOfComm R (fun a_ ha_ b_ hb_ _ => ((torAlg_comm (N := N) inj hU)) a_ ha_ b_ hb_)
    have cm : a * relOp p g R N inj hU η j i = relOp p g R N inj hU η j i * a :=
      congrArg Subtype.val (mul_comm (⟨a, ha⟩ : torAlg (N := N) inj hU) ⟨_, hr⟩)
    have e1 : a ((iwQDiagHeckeOperator p N R g i (g j).τ - 1 - aeval (iwQDiagHeckeOperator p N R g i (g j).ϖ - 1) (η j)).hom e) = relOp p g R N inj hU η j i (a e) :=
      (congrArg a (LinearMap.congr_fun (lm_rel inj hU j i) e)).trans (LinearMap.congr_fun cm e)
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨x, _, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨i, a e, rfl⟩⟩, ?_⟩)
    exact congrArg _ ((LinearMap.congr_fun (lm_rel inj hU j i) _).trans e1.symm)
  | zero => rw [map_zero]; exact zero_mem _
  | add b b' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul r b _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

section Torus
variable (δ : Fin N → (Af K)ˣ →* Rˣ)

def wT : (Fin N → (Af K)ˣ) →* Rˣ := ∏ i, (δ i).comp (Pi.evalMonoidHom _ i)

theorem torusWeight_mulSingle (i : Fin N) (a : (Af K)ˣ) : wT δ (Pi.mulSingle i a) = δ i a := by
  simp only [wT, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  rw [Finset.prod_eq_single i (fun k _ hk => by rw [Pi.mulSingle_eq_of_ne hk, map_one]) (by simp), Pi.mulSingle_eq_same]

def torusEigenSubgroupModulo (T : Submodule R (GA K N ⧸ iwQ p N g →₀ R)) : Subgroup (Fin N → (Af K)ˣ) where
  carrier := {t | ∀ c, torOp inj hU t c - (wT δ t : R) • c ∈ T}
  one_mem' c := by simp
  mul_mem' {s t} hs ht c := by
    have e : torOp inj hU (s * t) c - (wT δ (s * t) : R) • c =
        (torOp inj hU s (torOp inj hU t c) - (wT δ s : R) • torOp inj hU t c) + (wT δ s : R) • (torOp inj hU t c - (wT δ t : R) • c) := by
      rw [map_mul, map_mul, Module.End.mul_apply, Units.val_mul, smul_sub, smul_smul]; abel
    rw [e]
    exact add_mem (hs _) (T.smul_mem _ (ht c))
  inv_mem' {t} ht c := by
    have e : torOp inj hU t⁻¹ c - (wT δ t⁻¹ : R) • c =
        -((wT δ t⁻¹ : R) • (torOp inj hU t (torOp inj hU t⁻¹ c) - (wT δ t : R) • torOp inj hU t⁻¹ c)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, smul_sub, smul_smul,
        ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_smul]
      abel
    rw [e]
    exact neg_mem (T.smul_mem _ (ht _))

variable {δ}

theorem single_mem_good (h : IsChart p g η I) (hδ : ∀ i a, (δ i a : R) - 1 ∈ I)
    (hrel : ∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1))
    (T : Submodule R (GA K N ⧸ iwQ p N g →₀ R)) (h0 : gen (perm R (iwQ p N g)) (chartRel p N g η) ≤ T)
    (h1 : ∀ j i, LinearMap.range (torOp inj hU (Pi.mulSingle i (g j).ϖ) - algebraMap R _ (δ i (g j).ϖ : R)) ≤ T)
    (j : ι) (i : Fin N) (x : (LF g j)ˣ) : Pi.mulSingle i (ui (g j).w x) ∈ torusEigenSubgroupModulo inj hU δ T := by
  let G : Subgroup (Af K)ˣ := (torusEigenSubgroupModulo inj hU δ T).comap (MonoidHom.mulSingle (fun _ : Fin N => (Af K)ˣ) i)
  suffices ui (g j).w x ∈ G from this
  have hG : ∀ a, a ∈ G ↔ ∀ c, torOp inj hU (Pi.mulSingle i a) c - (δ i a : R) • c ∈ T := fun a => by
    show (∀ c, _) ↔ _
    simp only [MonoidHom.mulSingle_apply, torusWeight_mulSingle]
  have hϖ : (g j).ϖ ∈ G := (hG _).2 fun c => h1 j i ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩
  have hτ : (g j).τ ∈ G := (hG _).2 fun c => by
    set A := torOp inj hU (Pi.mulSingle i (g j).ϖ) - 1
    set a : R := (δ i (g j).ϖ : R) - 1
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := η j)
    have e : torOp inj hU (Pi.mulSingle i (g j).τ) c - (δ i (g j).τ : R) • c = relOp p g R N inj hU η j i c +
        (aeval A (η j - C ((η j).eval a))) c := by
      simp only [hrel, relOp, map_sub, aeval_C, LinearMap.sub_apply, Module.End.one_apply, Module.algebraMap_end_apply, add_smul, one_smul, a, A]
      abel
    rw [e]
    refine add_mem (h0 (rel_mem inj hU j i c)) (h1 j i ?_)
    rw [hq, map_mul, Module.End.mul_apply]
    refine ⟨aeval A q c, ?_⟩
    simp [A, a, Algebra.algebraMap_eq_smul_one, sub_smul]
    try abel
  have hpow : ∀ y : (Af K)ˣ, part {(g j).w} y = y → IsSUnit ∅ y → y ^ p ^ depth p (g j).w ∈ G := fun y hy uy => by
    refine (hG _).2 fun c => ?_
    rw [map_pow, pow_depth_eq_one h j (hδ i y), Units.val_one, one_smul]
    have : torOp inj hU (Pi.mulSingle i (y ^ p ^ depth p (g j).w)) = 1 := by
      refine ArtinAllFields.Loc.hecke_eq_one_of_mem (mem_iwahoriLevel_iff_localPowerUnits.2 fun k => ?_)
      rw [localMatrix_diag]
      refine ArtinAllFields.Loc.ApartmentLocalization.diag_mem_iwahori (fun l => ?_) (hU k).toIsTame
      rcases eq_or_ne l i with rfl | nl
      · rw [Pi.mulSingle_eq_same]
        rcases eq_or_ne k j with rfl | nk
        · exact ⟨evU (g k).w y, localComponent_mem_units uy, (map_pow _ _ _).symm⟩
        · rw [map_pow, ← hy, evalUnits_part, if_neg (by simpa using inj.ne nk), one_pow]
          exact one_mem _
      · rw [Pi.mulSingle_eq_of_ne nl, map_one]; exact one_mem _
    rw [this, Module.End.one_apply, sub_self]
    exact zero_mem _
  have hv := h.valid j
  have hunit : ∀ y : (Af K)ˣ, part {(g j).w} y = y → IsSUnit ∅ y → y ∈ G := fun y hy uy => by
    have key : ∀ d : ℕ, ∃ (k : ℕ) (z : (Af K)ˣ), part {(g j).w} z = z ∧ IsSUnit ∅ z ∧ y = (g j).τ ^ k * z ^ p ^ d := fun d => by
      induction d with
      | zero => exact ⟨0, y, hy, uy, by simp⟩
      | succ d ih =>
        obtain ⟨k, z, hz, uz, e⟩ := ih
        obtain ⟨k', z', e'⟩ := hv.τ_gen z uz
        have e2 : z = (g j).τ ^ k' * part {(g j).w} z' ^ p := by
          conv_lhs => rw [← hz, e']
          have := congrArg (part {(g j).w}) e'
          rw [part_part, Set.inter_self, map_mul, map_pow, map_pow, hv.τ_at] at this
          rw [← this, e']
        refine ⟨k + p ^ d * k', part {(g j).w} z', by rw [part_part, Set.inter_self], fun v hvv => ?_, ?_⟩
        · have h1 : val v (part {(g j).w} z').val ^ p = 1 := by
            have := uz v hvv
            rw [e2, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow,
              hv.τ_unit v hvv, one_pow, one_mul] at this
            exact this
          exact (pow_eq_one_iff.1 h1).resolve_right (Fact.out : p.Prime).ne_zero
        · rw [e, e2, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_succ' p d, mul_comm k' (p ^ d)]
    obtain ⟨k, z, hz, uz, e⟩ := key (depth p (g j).w)
    rw [e]
    exact mul_mem (pow_mem hτ k) (hpow z hz uz)
  have hxp : part {(g j).w} (ui (g j).w x) = ui (g j).w x := by rw [← ui_evU_eq_part_singleton, localComponent_singleIdele]
  have hval : val (g j).w (g j).ϖ.val = WithZero.exp (-1) := by
    have := hv.ϖ_unif (g j).w (Set.notMem_empty _)
    rw [div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, valuation_unif, if_pos rfl, ← div_eq_mul_inv] at this
    exact eq_of_div_eq_one this
  obtain ⟨n, hn⟩ := exists_zpow hxp hv.ϖ_at hval
  have := mul_mem (hunit _ (by rw [_root_.map_div, map_zpow, hv.ϖ_at, hxp]) hn) (zpow_mem hϖ n)
  rwa [div_mul_cancel] at this

theorem op_diag_sub_chiQ_smul_mem (h : IsChart p g η I) (hδ : ∀ i a, (δ i a : R) - 1 ∈ I)
    (hrel : ∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1))
    (T : Submodule R (GA K N ⧸ iwQ p N g →₀ R)) (h0 : gen (perm R (iwQ p N g)) (chartRel p N g η) ≤ T)
    (h1 : ∀ j i, LinearMap.range (torOp inj hU (Pi.mulSingle i (g j).ϖ) - algebraMap R _ (δ i (g j).ϖ : R)) ≤ T)
    (j : ι) (t : Fin N → (LF g j)ˣ) (c : GA K N ⧸ iwQ p N g →₀ R) :
    op p g R (HeckeOperators.put (g j).w (ArtinAllFields.Loc.diag t)) c - (localTorusCharacterAtPrime g δ j t : R) • c ∈ T := by
  have e : (fun i => ui (g j).w (t i)) ∈ torusEigenSubgroupModulo inj hU δ T := by
    rw [← Finset.univ_prod_mulSingle fun i => ui (g j).w (t i)]
    exact prod_mem fun i _ => single_mem_good inj hU h hδ hrel T h0 h1 j i (t i)
  have e1 : ArtinAllFields.Cx.diag (fun i => ui (g j).w (t i)) = HeckeOperators.put (g j).w (ArtinAllFields.Loc.diag t) := by
    refine HeckeOperators.ext_at (g j).w ?_ fun v n => ?_
    · rw [localMatrix_diag, HeckeOperators.evG_put_self]; simp
    · rw [localMatrix_diag, HeckeOperators.evG_put_of_ne n]
      simp only [localComponent_singleIdele_of_ne n]
      exact map_one _
  have e2 : wT δ (fun i => ui (g j).w (t i)) = localTorusCharacterAtPrime g δ j t := by simp [wT, localTorusCharacterAtPrime_apply]
  have := e c
  rw [e2] at this
  rw [← e1]
  exact this

end Torus

theorem mono_perm_wEl (σ : ι → Equiv.Perm (Fin N)) (j : ι) (h : Function.Injective fun j => (g j).w) :
    evG (g j).w (weylElementAtPrimes N g σ) ∈ ArtinAllFields.Loc.monomials (Fin N) (LF g j) := by
  rw [localMatrix_weylElementAtPrimes_of_injective h]; exact ArtinAllFields.Loc.ApartmentLocalization.mono_perm _

theorem tor_wEl (σ : ι → Equiv.Perm (Fin N)) (j : ι) (l : Fin N) (hϖ : part {(g j).w} (g j).ϖ = (g j).ϖ) :
    torOp inj hU (Pi.mulSingle l (g j).ϖ) * op p g R (weylElementAtPrimes N g σ) =
      op p g R (weylElementAtPrimes N g σ) * torOp inj hU (Pi.mulSingle ((σ j).symm l) (g j).ϖ) := by
  change op p g R (ArtinAllFields.Cx.diag _) * op p g R _ = op p g R _ * op p g R (ArtinAllFields.Cx.diag _)
  rw [← op_mul inj hU (fun k => mono_perm_wEl σ k inj) (mono_diag _), ← op_mul inj hU (mono_diag _) fun k => mono_perm_wEl σ k inj]
  refine op_ext inj (fun k => (hU k).toIsTame) fun k => ?_
  rw [map_mul, map_mul, localMatrix_weylElementAtPrimes_of_injective inj, localMatrix_diag, localMatrix_diag]
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, Units.val_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (if a = (σ k)⁻¹ b then (1 : LF g k) else 0) * _ = _ * (if a = (σ k)⁻¹ b then (1 : LF g k) else 0)
  by_cases e : a = (σ k)⁻¹ b
  · rw [if_pos e, one_mul, mul_one]
    refine congrArg Units.val ?_
    rcases eq_or_ne k j with rfl | n
    · by_cases hb : b = l
      · subst hb; subst e; simp
      · rw [Pi.mulSingle_eq_of_ne hb, Pi.mulSingle_eq_of_ne]
        subst e
        exact fun e => hb ((σ k).symm.injective e)
    · have : evU (g k).w (g j).ϖ = 1 := by rw [← hϖ, evalUnits_part, if_neg (by simpa using inj.ne n)]
      simp only [Pi.mulSingle_apply, apply_ite (evU (g k).w), this, map_one, ite_self]
  · rw [if_neg e, zero_mul, mul_zero]

include inj hU in
theorem mem_weyl (σ : ι → Equiv.Perm (Fin N)) (c : GA K N ⧸ iwQ p N g →₀ R) :
    op p g R (weylElementAtPrimes N g σ) c - c ∈ gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) := by
  have key : ∀ (l : List ι) (c : GA K N ⧸ iwQ p N g →₀ R),
      op p g R (l.map fun k => part {(g k).w} (adelicPermMatrix N (σ k))).prod c - c ∈ gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) ∧
        ∀ j, evG (g j).w (l.map fun k => part {(g k).w} (adelicPermMatrix N (σ k))).prod ∈ ArtinAllFields.Loc.monomials (Fin N) (LF g j) := by
    intro l
    induction l with
    | nil => exact fun c => ⟨by simp [op_one], fun j => by simpa using ArtinAllFields.Loc.ApartmentLocalization.mono_one⟩
    | cons a l ih =>
      intro c
      have ma : ∀ j, evG (g j).w (part {(g a).w} (adelicPermMatrix N (σ a))) ∈ ArtinAllFields.Loc.monomials (Fin N) (LF g j) := fun j => by
        rw [evalGL_part, localMatrix_adelicPermMatrix]
        split_ifs
        · exact ArtinAllFields.Loc.ApartmentLocalization.mono_perm _
        · exact ArtinAllFields.Loc.ApartmentLocalization.mono_one
      rw [List.map_cons, List.prod_cons]
      refine ⟨?_, fun j => by rw [map_mul]; exact ArtinAllFields.Loc.ApartmentLocalization.mono_mul (ma j) ((ih 0).2 j)⟩
      rw [op_mul inj hU ma (ih 0).2, Module.End.mul_apply]
      have h2 : op p g R (part {(g a).w} (adelicPermMatrix N (σ a))) c - c ∈ gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) := by
        refine Submodule.subset_span (Set.mem_iUnion.2 ⟨1, ⟨_, Or.inr (Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨adelicPermMatrix N (σ a),
          Set.mem_iUnion.2 ⟨⟨σ a, rfl⟩, c, rfl⟩⟩⟩), ?_⟩⟩)
        rw [map_one, Module.End.one_apply]
        change (hk N R (iwQ p N g) _).hom c - c = _
        rw [hecke_hom_apply]
      simpa using add_mem (ih (op p g R (part {(g a).w} (adelicPermMatrix N (σ a))) c)).1 h2
  exact (key _ c).1

variable [Algebra ℤ_[p] R]

theorem main [IsSt p R] (X : Side p K) (δ : Fin N → (Af K)ˣ →* Rˣ) (h : IsChart p g η I) (hδ : ∀ i a, (δ i a : R) - 1 ∈ I)
    (hrel : ∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1))
    (y : chart p N g η) (hy : (piMap X g η δ).hom y = 0) :
    disc (fun j i => (δ i (g j).ϖ : R)) • y ∈ S (chartKoszulOperator g η δ) Finset.univ := by
  have ht := tame_of_chart X h hδ
  have inj := h.inj
  have hU := ht.deep
  letI := Algebra.adjoinCommRingOfComm R (fun a_ ha_ b_ hb_ _ => ((torAlg_comm (N := N) inj hU)) a_ ha_ b_ hb_)
  let A := torAlg (N := N) inj hU
  let T1 : ι → Fin N → A := fun j i => ⟨_, torOp_mem inj hU (Pi.mulSingle i (g j).ϖ)⟩
  let x : ι → Fin N → R := fun j i => (δ i (g j).ϖ : R)
  let D : A := semiDisc T1 x
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let T0 := gen (perm R (iwQ p N g)) (chartRel p N g η)
  let T : Submodule R (GA K N ⧸ iwQ p N g →₀ R) :=
    T0 ⊔ ⨆ a : ι × Fin N, LinearMap.range (torOp inj hU (Pi.mulSingle a.2 (g a.1).ϖ) - algebraMap R _ (x a.1 a.2))
  let π : (GA K N ⧸ iwQ p N g →₀ R) →ₗ[R] chart p N g η := Submodule.mkQ _
  let K0 : Submodule R (GA K N ⧸ iwQ p N g →₀ R) := (S (chartKoszulOperator g η δ) Finset.univ).comap π
  have hnorm : (ArtinAllFieldsProofs.ChartPrincipalSeriesMap.norm p N R g).hom c = ∑ σ : ι → Equiv.Perm (Fin N), op p g R (weylElementAtPrimes N g σ) c := by
    change lm (∑ σ : ι → Equiv.Perm (Fin N), hk N R (iwQ p N g) (weylElementAtPrimes N g σ)) c = _
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun σ _ => hecke_hom_apply _ _ c
  have hT : (ArtinAllFieldsProofs.ChartPrincipalSeriesMap.norm p N R g).hom c ∈ T := by
    refine ht.mem_of_toPs T (fun j t c => ?_) ?_
    · exact op_diag_sub_chiQ_smul_mem inj hU h hδ hrel T le_sup_left
        (fun j i => le_sup_of_le_right (le_iSup (fun a : ι × Fin N => LinearMap.range (torOp inj hU (Pi.mulSingle a.2 (g a.1).ϖ) - algebraMap R _ (x a.1 a.2))) (j, i))) j t c
    · have hk := ArtinAllFieldsProofs.ChartPrincipalSeriesMap.pi_kill (p := p) (K := K) N (Fintype.card ι)
      have := (hk X R ι g η I le_rfl h δ hδ hrel).1 c
      exact this.symm.trans hy
  have hsym : ∀ a ∈ symIdeal T1 x, ∀ z, (a : A).1 z ∈ K0 := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨j, i⟩, rfl⟩ := ha
      intro z
      have e : π ((esym (T1 j) i - algebraMap R A (esym (x j) i) : A).1 z) = (chartKoszulOperator g η δ (j, i)).hom (π z) := by
        change _ = (chartT p N g η j i).hom (π z) - esym (x j) i • π z
        rw [show (chartT p N g η j i).hom (π z) = _ from ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h j i z]
        simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul]
        congr 2
        rw [show (esym (T1 j) i).1 = A.val (esym (T1 j) i) from rfl]
        simp only [esym, map_sum, map_prod, LinearMap.sum_apply]
        change _ = π _
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => congrArg π ?_
        have e1 : (fun k => if k ∈ s then (g j).ϖ else 1) = ∏ k ∈ s, Pi.mulSingle k (g j).ϖ := by
          funext k
          simp [Finset.prod_apply, Pi.mulSingle_apply, Finset.prod_ite_eq]
        have e2 : ∀ t : Finset (Fin N), (∏ k ∈ t, T1 j k : A).1 = torOp inj hU (∏ k ∈ t, Pi.mulSingle k (g j).ϖ) := fun t => by
          induction t using Finset.induction_on with
          | empty => simp
          | insert b s hb ih => rw [Finset.prod_insert hb, Finset.prod_insert hb, map_mul, Subalgebra.coe_mul, ih]
        rw [hecke_hom_apply, e1]
        exact LinearMap.congr_fun (e2 s) z

      change π _ ∈ S (chartKoszulOperator g η δ) Finset.univ
      rw [e]
      exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨(j, i), Finset.mem_univ _, π z, rfl⟩)
    | zero => intro z; exact zero_mem _
    | add a b _ _ h1 h2 => intro z; exact add_mem (h1 z) (h2 z)
    | smul r a _ h1 =>
      intro z
      rw [smul_eq_mul, mul_comm, Subalgebra.coe_mul, Module.End.mul_apply]
      exact h1 _
  have hgen : T0 ≤ K0 := fun z hz => by
    change π z ∈ S (chartKoszulOperator g η δ) Finset.univ
    rw [show π z = 0 from (Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_mono (Set.iUnion_mono fun _ => Set.image_mono Set.subset_union_left) hz)]
    exact zero_mem _
  have hD : T ≤ K0.comap D.1 := by
    refine sup_le (fun z hz => hgen (torAlg_gen inj hU D.2 hz)) (iSup_le fun a => ?_)
    rintro _ ⟨z, rfl⟩
    exact hsym _ (semiDisc_kill T1 x a.1 a.2) z
  have hW : ∀ σ : ι → Equiv.Perm (Fin N),
      π (D.1 (op p g R (weylElementAtPrimes N g σ) c)) = π ((semiDisc (fun j => T1 j ∘ (σ j).symm) x : A).1 c) := fun σ => by
    let W := op p g R (weylElementAtPrimes N g σ)
    let L : A → Prop := fun _ => True
    let f := MvPolynomial.aeval (R := R) fun a : ι × Fin N => T1 a.1 a.2
    let f' := MvPolynomial.aeval (R := R) fun a : ι × Fin N => T1 a.1 ((σ a.1).symm a.2)
    have comm : ∀ P, (f P).1 * W = W * (f' P).1 := fun P => by
      induction P using MvPolynomial.induction_on with
      | C r => simp only [f, f', MvPolynomial.aeval_C, Subalgebra.coe_algebraMap]; exact Algebra.commutes r W
      | add P Q h1 h2 => rw [map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, add_mul, mul_add, h1, h2]
      | mul_X P a h1 =>
        rw [map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← mul_assoc W, ← h1, mul_assoc, mul_assoc]
        simp only [f, f', MvPolynomial.aeval_X]
        exact congrArg _ (tor_wEl inj hU σ a.1 a.2 (h.valid a.1).ϖ_at)
    let P : MvPolynomial (ι × Fin N) R := semiDisc (fun j i => MvPolynomial.X (j, i)) x
    have e1 : f P = D := by simp [P, D, f, semiDisc, map_prod]
    have e2 : f' P = semiDisc (fun j => T1 j ∘ (σ j).symm) x := by simp [P, f', semiDisc, map_prod]
    have e := LinearMap.congr_fun (comm P) c
    rw [e1, e2] at e
    change π ((D.1 * W) c) = _
    rw [show (D.1 * W) c = _ from e]
    exact (Submodule.Quotient.eq _).2 (mem_weyl inj hU σ _)
  have hsum : π (D.1 ((ArtinAllFieldsProofs.ChartPrincipalSeriesMap.norm p N R g).hom c)) ∈ S (chartKoszulOperator g η δ) Finset.univ := hD hT
  rw [hnorm, map_sum, map_sum] at hsum
  simp only [hW] at hsum
  have hσ : ∑ σ : ι → Equiv.Perm (Fin N), π ((semiDisc (fun j => T1 j ∘ (σ j).symm) x : A).1 c) =
      π ((∑ σ : ι → Equiv.Perm (Fin N), semiDisc (fun j => T1 j ∘ σ j) x : A).1 c) := by
    rw [show (∑ σ : ι → Equiv.Perm (Fin N), semiDisc (fun j => T1 j ∘ σ j) x : A).1 = A.val _ from rfl, map_sum, LinearMap.sum_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => ⟨Equiv.symm, Equiv.symm, fun e => e.symm_symm, fun e => e.symm_symm⟩) _ _ fun σ => rfl
  rw [hσ] at hsum
  have hd := hsym _ (sum_semiDisc T1 x) c
  change π _ ∈ S (chartKoszulOperator g η δ) Finset.univ at hd
  rw [Subalgebra.coe_sub, LinearMap.sub_apply, map_sub, Subalgebra.coe_algebraMap, Module.algebraMap_end_apply, map_smul] at hd
  exact (Submodule.sub_mem_iff_right _ hsum).1 hd

end ArtinAllFieldsProofs.PrincipalSeriesInjectivity
