import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartModule.DiamondOperators
import Gln.ArtinConjecture.AllFields.Assembly.ChartLinearAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical Pointwise Topology
open Finset CategoryTheory
namespace ArtinAllFieldsProofs.DiamondOperatorTwists
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh

section algebra
open TensorProduct IsLocalRing
variable {Λ M N : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

theorem free_of_pure [IsLocalRing Λ] (hm : IsNilpotent (maximalIdeal Λ)) [Module.Flat Λ N] (f : M →ₗ[Λ] N)
    (h : ∀ x, f x ∈ maximalIdeal Λ • (⊤ : Submodule Λ N) → x ∈ maximalIdeal Λ • (⊤ : Submodule Λ M)) : Module.Free Λ M := by
  let b := Module.Basis.ofVectorSpace (ResidueField Λ) (ResidueField Λ ⊗[Λ] M)
  have hs := TensorProduct.mk_surjective Λ M (ResidueField Λ) residue_surjective
  choose v hv using fun i => hs (b i)
  have hf : LinearMap.ker (f.baseChange (ResidueField Λ)) = ⊥ := LinearMap.ker_eq_bot'.2 fun y hy => by
    obtain ⟨x, rfl⟩ := hs y
    exact (Top.ChartAux.one_tmul_eq_zero x).2 (h x ((Top.ChartAux.one_tmul_eq_zero _).1 hy))
  have li : LinearIndependent Λ (f ∘ v) := Module.IsLocalRing.linearIndependent_of_flat _ (by
    have : TensorProduct.mk Λ (ResidueField Λ) N 1 ∘ f ∘ v = f.baseChange (ResidueField Λ) ∘ b := funext fun i => by
      simp [← hv]
    rw [this]
    exact b.linearIndependent.map' _ hf)
  have sp : Submodule.span Λ (Set.range v) = ⊤ := Top.ChartAux.nakayama hm _ fun x => by
    have : (Submodule.span Λ (Set.range v)).map (TensorProduct.mk Λ (ResidueField Λ) M 1) = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp, show _ ∘ v = b from funext hv,
        ← Submodule.restrictScalars_span Λ (ResidueField Λ) residue_surjective, b.span_eq, Submodule.restrictScalars_top]
    obtain ⟨u, hu, e⟩ := this.ge (Submodule.mem_top (x := 1 ⊗ₜ x))
    exact ⟨u, hu, (Top.ChartAux.one_tmul_eq_zero _).1 (by rw [tmul_sub, ← e]; exact sub_self _)⟩
  exact Module.Free.of_basis (Module.Basis.mk li.of_comp sp.ge)

theorem mem_smul_top {X : Type} {J : Ideal Λ} {f : X →₀ Λ} : f ∈ J • (⊤ : Submodule Λ (X →₀ Λ)) ↔ ∀ x, f x ∈ J := by
  constructor
  · intro h x
    induction h using Submodule.smul_induction_on' with
    | smul r hr v _ => exact J.mul_mem_right _ hr
    | add u _ v _ hu hv => exact J.add_mem hu hv
  · intro h
    rw [← Finsupp.sum_single f]
    refine sum_mem fun x _ => ?_
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem_smul (h x) trivial

theorem map_mem_smul_top {J : Ideal Λ} (f : M →ₗ[Λ] N) {x : M} (h : x ∈ J • (⊤ : Submodule Λ M)) : f x ∈ J • (⊤ : Submodule Λ N) := by
  have := Submodule.mem_map_of_mem (f := f) h
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

end algebra

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

section chart
variable (h : IsChart p g η I)
include h

def W₁ (j : ι) (σ : Equiv.Perm (Fin N)) : Module.End R (ChartLevelModule p N R g) := W p N R g h.inj (Pi.mulSingle j σ)

def rel : Submodule R (ChartLevelModule p N R g) :=
  (⨆ (j) (σ : Equiv.Perm (Fin N)), LinearMap.range (W₁ h j σ - 1)) ⊔ ⨆ q : ι × Fin N, LinearMap.range (alg h (DD N R g q - TwistedDiamondValue N g η q))

def wNorm : Module.End R (ChartLevelModule p N R g) := ∑ σ : ι → Equiv.Perm (Fin N), W p N R g h.inj σ

def norm' : Module.End R (ChartLevelModule p N R g) := alg h (twNorm p N g η) * wNorm h

theorem rel_le_ker : rel (N := N) h ≤ LinearMap.ker (norm' h) := by
  refine sup_le (iSup_le fun j => iSup_le fun τ => ?_) (iSup_le fun q => ?_)
  · rw [LinearMap.range_le_ker_iff, norm', ← Module.End.mul_eq_comp, mul_assoc]
    suffices e : wNorm h * (W₁ h j τ - 1) = 0 by rw [e, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero, W₁, wNorm, Finset.sum_mul]
    simp only [← W_mul h]
    exact Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle j τ : ι → Equiv.Perm (Fin N))) (W p N R g h.inj)
  · rw [LinearMap.range_le_ker_iff, norm', ← Module.End.mul_eq_comp, mul_assoc, wNorm, Finset.sum_mul, Finset.mul_sum]
    refine sum_eq_zero fun σ _ => ?_
    have e : SemiconjBy (W p N R g h.inj σ) (alg h (DD N R g q - TwistedDiamondValue N g η q))
        (alg h (DD N R g (q.1, σ q.1 q.2) - TwistedDiamondValue N g η (q.1, σ q.1 q.2))) := by
      simp only [map_sub]; exact (weyl_semiconjBy_diamond h σ q).sub_right (weyl_semiconjBy_twistedDiamondValue h σ q)
    rw [e.eq, ← mul_assoc, ← map_mul, alg_twNorm h, zero_mul]

variable [IsLocalRing R] (le : I ≤ IsLocalRing.maximalIdeal R)
include le

theorem alg_mem {b : Tor (K := K) N R} (hb : b ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R (Tor (K := K) N R))) (x : ChartLevelModule p N R g) :
    alg h b x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (ChartLevelModule p N R g)) := by
  induction hb using Submodule.span_induction generalizing x with
  | mem b hb =>
    obtain ⟨r, hr, rfl⟩ := hb
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem_smul hr trivial
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha x) (hb x)
  | smul c b _ hb => rw [smul_eq_mul, map_mul, Module.End.mul_apply]; exact map_mem_smul_top _ (hb x)

theorem norm'_congr (x : ChartLevelModule p N R g) (b : GA K N) :
    norm' h x (b : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) - projM N R g (proj p N R g x) (b : GA K N ⧸ ChartLargeLevel N g) ∈ IsLocalRing.maximalIdeal R := by
  have := mem_smul_top.1 (alg_mem h le (twNorm_sub_mem h le) (wNorm h x)) (b : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g))
  rw [map_sub, LinearMap.sub_apply, Finsupp.sub_apply, diamondNorm_apply h] at this
  have e : proj p N R g (wNorm h x) (b : GA K N ⧸ ChartIntermediateLevel N g) = projM N R g (proj p N R g x) (b : GA K N ⧸ ChartLargeLevel N g) := by
    rw [← sum_W_apply h, wNorm, LinearMap.sum_apply, map_sum]
    simp only [proj_W h.inj]
  rw [e] at this
  exact this

def red : Submodule R (ChartLevelModule p N R g) := rel h ⊔ IsLocalRing.maximalIdeal R • ⊤

def trivialTranslationSubgroup : Subgroup (GA K N) where
  carrier := {k | ∀ a : GA K N, (red h).mkQ (Finsupp.single ((a * k : GA K N) : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) 1) =
    (red h).mkQ (Finsupp.single (a : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) 1)}
  one_mem' a := by rw [mul_one]
  mul_mem' {k k'} hk hk' a := by rw [← mul_assoc, hk', hk]
  inv_mem' {k} hk a := by have := hk (a * k⁻¹); rwa [inv_mul_cancel_right, eq_comm] at this

theorem JQ_lvU_le_fixer : ProductLocalLevel (wp g) (lvU p N g) ≤ trivialTranslationSubgroup (N := N) h := fun k hk a => by rw [QuotientGroup.mk_mul_of_mem _ hk]

theorem diag_mem_trivialTranslationSubgroup (k : ι × Fin N → ℕ) : diag (ta g k) ∈ trivialTranslationSubgroup h := by
  suffices key : ∀ q, diag (tt g q) ∈ trivialTranslationSubgroup h by
    have := Subgroup.prod_mem ((trivialTranslationSubgroup h).comap (diag : (Fin N → (Af K)ˣ) →* GA K N)) (t := univ) (f := fun q => tt g q ^ k q)
      fun q _ => pow_mem (Subgroup.mem_comap.2 (key q)) _
    rw [ta]
    exact Subgroup.mem_comap.1 this
  intro q a
  have hu : ∀ j i, Top.PrincipalSeries₂.cu (wp g j) (tt g q i) ∈ Loc.units (Fld (wp g) j) := fun j i => by
    rw [tt, cu_mulSingle_apply h q (h.valid q.1).τ_at]
    split_ifs with e
    · obtain rfl : q.1 = j := by rw [← e]
      exact tau_unit h q.1
    · exact one_mem _
  rw [← L_translate (R := R) (diag_normal hu) a, ← alg_of h, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [show alg h (MonoidAlgebra.of R _ (tt g q)) = alg h (DD N R g q - TwistedDiamondValue N g η q) + alg h (TwistedDiamondValue N g η q - 1) + 1 by
    simp only [map_sub, map_one, DD]; abel]
  rw [LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_right]
  exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem q ⟨_, rfl⟩)))
    (Submodule.mem_sup_right (alg_mem h le (EE_sub_one_mem_map h le q) _))

theorem JT_le_fixer : ChartIntermediateLevel N g ≤ trivialTranslationSubgroup (N := N) h := by
  intro x hx
  choose t ht hb using fun j => exists_diag_mul (tameU (p := p) j) (isTame_localUnits j) ((mem_productLocalLevel_iff (wp g) (lvT N g)).1 hx j)
  choose k _ hk2 using fun q : ι × Fin N => tau_gen_ord h q.1 (ht q.1 q.2)
  rw [← mul_inv_cancel_left (diag (ta g k)) x]
  refine mul_mem (diag_mem_trivialTranslationSubgroup h le k) (JQ_lvU_le_fixer h le ((mem_productLocalLevel_iff (wp g) (lvU p N g)).2 fun j => ?_))
  rw [map_mul, map_inv, atPlace_diag_eq_localDiag]
  have e : (Loc.diag fun i => Top.PrincipalSeries₂.cu (wp g j) (ta g k i))⁻¹ = Loc.diag (fun i => (localTauUnit g j ^ k (j, i))⁻¹ * t j i) * (Loc.diag (t j))⁻¹ := by
    rw [← map_inv, ← map_inv, ← map_mul]
    congr 1; funext i
    simp [cu_ta_eq_tauL_pow h]
  rw [e, mul_assoc]
  exact mul_mem (Loc.ApartmentLocalization.diag_mem_iwahori (fun i => hk2 (j, i)) (tameU j)) (hb j)

variable (two : IsUnit (2 : R))
include two

theorem locGL_mem_trivialTranslationSubgroup (j : ι) {κ : GL (Fin N) (Fld (wp g) j)} (hκ : κ ∈ lvM N g j) : ArithmeticGroupCohomology.localToAdelicGL (wp g j) κ ∈ trivialTranslationSubgroup h := by
  intro a
  let γ : (GA K N ⧸ ChartIntermediateLevel N g →₀ R) →ₗ[R] ChartLevelModule p N R g ⧸ red h :=
    Finsupp.linearCombination R fun z => (red h).mkQ (Finsupp.single (z.out : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) 1)
  have hγs (b : GA K N) : γ (Finsupp.single (b : GA K N ⧸ ChartIntermediateLevel N g) 1) = (red h).mkQ (Finsupp.single (b : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) 1) := by
    rw [Finsupp.linearCombination_single, one_smul]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ChartIntermediateLevel N g) b
    rw [hk]; exact JT_le_fixer h le k.2 b
  have hγ : ∀ x, γ (proj p N R g x) = (red h).mkQ x := LinearMap.congr_fun (f := γ ∘ₗ proj p N R g) <| Finsupp.lhom_ext' fun z =>
    LinearMap.ext_ring (by
      induction z using QuotientGroup.induction_on with | H b =>
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, proj_single, hγs])
  have surj : Function.Surjective (proj p N R g) := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add u v hu hv => obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; exact ⟨a + b, map_add _ _ _⟩
    | single z c => induction z using QuotientGroup.induction_on with | H b => exact ⟨_, proj_single b c⟩
  have hW (σ : Equiv.Perm (Fin N)) (y : GA K N ⧸ ChartIntermediateLevel N g →₀ R) :
      γ (Loc.hk R (ChartIntermediateLevel N g) (ChartIntermediateLevel N g) (wx N g h.inj (Pi.mulSingle j σ)) y) = γ y := by
    obtain ⟨x, rfl⟩ := surj y
    rw [← proj_W h.inj, hγ, hγ, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem σ ⟨x, rfl⟩)))
  let v₀ : ∀ i, LG (wp g) N i ⧸ lvT N g i →₀ R := fun i => Finsupp.single (atPlace₂ (wp g i) a : LG (wp g) N i ⧸ lvT N g i) 1
  let Sl := slot (wp g) (lvT N g) h.inj v₀ j
  have hS (σ : Equiv.Perm (Fin N)) (v) :
      Loc.hk R (ChartIntermediateLevel N g) (ChartIntermediateLevel N g) (wx N g h.inj (Pi.mulSingle j σ)) (Sl v) = Sl (Loc.weyl R (Loc.units (Fld (wp g) j)) σ v) := by
    simp only [Sl, slot, LinearMap.coe_mk, AddHom.coe_mk, hecke_tensor_eq_tensor_local (wp g) h.inj finite_levelT_levelT, localComponent_wx_eq_perm_inv]
    congr 1; funext i
    rcases eq_or_ne i j with rfl | ne
    · simp only [Function.update_self, Pi.mulSingle_eq_same]; rfl
    · simp only [Function.update_of_ne ne, Pi.mulSingle_eq_of_ne ne, inv_one, map_one, Loc.hecke_eq_one_of_mem (one_mem _)]
      rfl
  have hS1 (c : GA K N) (e : ∀ i, i ≠ j → atPlace₂ (wp g i) c = atPlace₂ (wp g i) a) :
      γ (Sl (Finsupp.single (atPlace₂ (wp g j) c : LG (wp g) N j ⧸ lvT N g j) 1)) = (red h).mkQ (Finsupp.single (c : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) 1) := by
    rw [← hγs, ← T_single (wp g) h.inj (lvT N g) c]
    simp only [Sl, slot, LinearMap.coe_mk, AddHom.coe_mk]
    congr 2; funext i
    rcases eq_or_ne i j with rfl | ne
    · rw [Function.update_self]
    · rw [Function.update_of_ne ne, e i ne]
  have kills : LinearMap.ker (Loc.down R (Loc.units (Fld (wp g) j))) ≤ LinearMap.ker (γ ∘ₗ Sl) := by
    rw [Loc.ker_down (deepT h j) two]
    refine iSup_le fun σ => ?_
    rw [LinearMap.range_le_ker_iff]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.zero_apply, ← hS, hW, sub_self]
  have oth : ∀ i, i ≠ j → atPlace₂ (wp g i) (a * ArithmeticGroupCohomology.localToAdelicGL (wp g j) κ) = atPlace₂ (wp g i) a := fun i ne => by
    rw [map_mul, show atPlace₂ (wp g i) (ArithmeticGroupCohomology.localToAdelicGL (wp g j) κ) = 1 from Top.PrincipalSeries₂.cmp_loc_ne (fun e => ne (h.inj e)) _, mul_one]
  rw [← hS1 _ oth, ← hS1 a fun _ _ => rfl, ← sub_eq_zero, ← map_sub, ← map_sub]
  refine kills ?_
  rw [LinearMap.mem_ker, map_sub, Loc.down_single (isTame_localUnits j), Loc.down_single (isTame_localUnits j), map_mul,
    show atPlace₂ (wp g j) (ArithmeticGroupCohomology.localToAdelicGL (wp g j) κ) = κ from Top.PrincipalSeries₂.cmp_loc_self _, QuotientGroup.mk_mul_of_mem _ hκ, sub_self]

theorem JM_le_fixer : ChartLargeLevel N g ≤ trivialTranslationSubgroup (N := N) h := by
  intro x hx
  have : ∀ s : Finset ι, ∃ y ∈ trivialTranslationSubgroup h, ∀ j, atPlace₂ (wp g j) y = if j ∈ s then atPlace₂ (wp g j) x else 1 := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨1, one_mem _, fun j => by simp⟩
    | insert a s ha ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨ArithmeticGroupCohomology.localToAdelicGL (wp g a) (atPlace₂ (wp g a) x) * y, mul_mem (locGL_mem_trivialTranslationSubgroup h le two a ((mem_productLocalLevel_iff (wp g) (lvM N g)).1 hx a)) hy, fun j => ?_⟩
      rw [map_mul, e]
      rcases eq_or_ne j a with rfl | ne
      · rw [show atPlace₂ (wp g j) (ArithmeticGroupCohomology.localToAdelicGL (wp g j) (atPlace₂ (wp g j) x)) = atPlace₂ (wp g j) x from Top.PrincipalSeries₂.cmp_loc_self _]; simp [ha]
      · rw [show atPlace₂ (wp g j) (ArithmeticGroupCohomology.localToAdelicGL (wp g a) (atPlace₂ (wp g a) x)) = 1 from Top.PrincipalSeries₂.cmp_loc_ne (fun e => ne (h.inj e)) _]; simp [ne]
  obtain ⟨y, hy, e⟩ := this univ
  rw [← mul_inv_cancel_left y x]
  refine mul_mem hy (JQ_lvU_le_fixer h le ((mem_productLocalLevel_iff (wp g) (lvU p N g)).2 fun j => ?_))
  rw [map_mul, map_inv, e j, if_pos (mem_univ _), inv_mul_cancel]
  exact one_mem _

theorem pure (x : ChartLevelModule p N R g) (hx : norm' h x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (ChartLevelModule p N R g))) : x ∈ red h := by
  let s : (GA K N ⧸ ChartLargeLevel N g →₀ R) →ₗ[R] ChartLevelModule p N R g :=
    Finsupp.linearCombination R fun z => Finsupp.single (z.out : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) 1
  have hs : (red h).mkQ ∘ₗ s ∘ₗ projM N R g ∘ₗ proj p N R g = (red h).mkQ := by
    refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
    induction z using QuotientGroup.induction_on with | H b =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, proj_single, projM_single, s, Finsupp.linearCombination_single, one_smul]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ChartLargeLevel N g) b
    rw [hk]; exact JM_le_fixer h le two k.2 b
  rw [← Submodule.Quotient.mk_eq_zero (red h), ← Submodule.mkQ_apply, ← hs, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_sup_right (map_mem_smul_top s (mem_smul_top.2 fun z => ?_))
  induction z using QuotientGroup.induction_on with | H b =>
  have h1 := mem_smul_top.1 hx (b : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g))
  have := Ideal.sub_mem _ h1 (norm'_congr h le x b)
  rwa [sub_sub_cancel] at this

theorem free_rel (nil : IsNilpotent (IsLocalRing.maximalIdeal R)) : Module.Free R (ChartLevelModule p N R g ⧸ rel (N := N) h) := by
  refine free_of_pure nil ((rel h).liftQ (norm' h) (rel_le_ker h)) fun z hz => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (rel h) z
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply] at hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (pure h le two x hz)
  rw [map_add, Submodule.mkQ_apply _ u, (Submodule.Quotient.mk_eq_zero _).2 hu, zero_add]
  exact map_mem_smul_top _ hv

end chart

def homAlg {G : Type} [Group G] (V : Rep.{0} R G) : End V →ₐ[R] Module.End R V where
  toFun f := f.hom.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem homAlg_hecke (J : Subgroup (GA K N)) (x : GA K N) : homAlg _ (ArtinAllFields.EF.Sh.hk N R J x) = Loc.hk R J J x := by
  have ex : ∃ φ : perm R J ⟶ perm R J, ⇑φ.hom = ⇑(Loc.hk R J J x) :=
    ⟨Rep.ofHom ⟨Loc.hk R J J x, fun a => LinearMap.ext fun f => Loc.hecke_mapDomain_smul J J x a f⟩, rfl⟩
  have := ex.choose_spec
  rw [ArtinAllFields.EF.Sh.hk, ArtinAllFields.EF.Sh.lin, dif_pos ex]
  exact LinearMap.ext fun f => congrFun this f

theorem localComponent_permMatrix {v : Pl K} {s : GA K N} {σ : Equiv.Perm (Fin N)} (hs : s.val = σ.permMatrix _) : atPlace₂ v s = Loc.perm σ⁻¹ := by
  refine Units.ext (Matrix.ext fun i k => ?_)
  change ArtinSoluble.Z.K.Ad.ev v (s.val i k) = _
  rw [hs, Loc.ApartmentLocalization.perm_val, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp [Equiv.eq_symm_apply, apply_ite (ArtinSoluble.Z.K.Ad.ev v), Equiv.Perm.inv_def]

theorem exists_perm (σ : Equiv.Perm (Fin N)) : ∃ s : GA K N, s.val = σ.permMatrix _ :=
  ⟨⟨σ.permMatrix _, σ⁻¹.permMatrix _, by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩, rfl⟩

variable (p N R g) in
def opAlg : End (perm R (iwQ p N g)) →ₐ[R] Module.End R (ChartLevelModule p N R g) := homAlg (perm R (iwQ p N g))

theorem opAlg_hecke (x : GA K N) : opAlg p N R g (ArtinAllFields.EF.Sh.hk N R (iwQ p N g) x) = L p N R g x := homAlg_hecke _ x

theorem weyl_hom (h : IsChart p g η I) (j : ι) {s : GA K N} {σ : Equiv.Perm (Fin N)} (hs : s.val = σ.permMatrix _) :
    opAlg p N R g (ArtinAllFields.EF.Sh.hk N R (iwQ p N g) (part {(g j).w} s)) = W₁ h j σ := by
  rw [opAlg_hecke]
  refine L_congr h.inj fun k => ?_
  rw [localComponent_wx_eq_perm_inv, show atPlace₂ (wp g k) (part {(g j).w} s) = if wp g k ∈ ({(g j).w} : Set (Pl K)) then atPlace₂ (wp g k) s else 1 from Top.PrincipalSeries₂.cmp_part _]
  rcases eq_or_ne k j with rfl | ne
  · rw [if_pos (Set.mem_singleton _), Pi.mulSingle_eq_same, localComponent_permMatrix hs]
  · rw [if_neg (fun e => ne (h.inj (Set.mem_singleton_iff.1 e))), Pi.mulSingle_eq_of_ne ne, inv_one, map_one]

theorem chart_hom (h : IsChart p g η I) (j : ι) (i : Fin N) :
    opAlg p N R g (iwQDiagHeckeOperator p N R g i (g j).τ - 1 - Polynomial.aeval (iwQDiagHeckeOperator p N R g i (g j).ϖ - 1) (η j)) = alg h (DD N R g (j, i) - TwistedDiamondValue N g η (j, i)) := by
  rw [map_sub, map_sub, map_one, ← Polynomial.aeval_algHom_apply, map_sub, map_one, iwQDiagHeckeOperator, iwQDiagHeckeOperator, opAlg_hecke, opAlg_hecke, DD, TwistedDiamondValue, map_sub, map_add, map_one,
    ← Polynomial.aeval_algHom_apply, map_sub, map_one, alg_of, alg_of, sub_sub]
  rfl

theorem range_stable (f : End (perm R (iwQ p N g))) (a : GA K N) {x : ChartLevelModule p N R g} (hx : x ∈ LinearMap.range (opAlg p N R g f)) :
    (perm R (iwQ p N g)).ρ a x ∈ LinearMap.range (opAlg p N R g f) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(perm R (iwQ p N g)).ρ a y, LinearMap.congr_fun (f.hom.isIntertwining' a) y⟩

theorem subset_gen {G : Type} [Group G] {V : Rep.{0} R G} {A : Set V} : A ⊆ gen V A := fun x hx =>
  Submodule.subset_span (Set.mem_iUnion.2 ⟨1, x, hx, by rw [map_one]; rfl⟩)

theorem range_le_rel (h : IsChart p g η I) (q : ι × Fin N) :
    LinearMap.range (alg h (DD N R g q - TwistedDiamondValue N g η q)) ≤ rel h := fun _ hx => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem q hx)

theorem range_le_rel' (h : IsChart p g η I) (j : ι) (σ : Equiv.Perm (Fin N)) : LinearMap.range (W₁ h j σ - 1) ≤ rel h := fun _ hx =>
  Submodule.mem_sup_left (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem σ hx))

theorem gen_eq (h : IsChart p g η I) :
    gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) = rel (N := N) h := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩
    rcases hx with hx | hx
    · simp only [chartRel, Set.mem_iUnion] at hx
      obtain ⟨j, i, y, rfl⟩ := hx
      refine range_le_rel h (j, i) ?_
      rw [← chart_hom h]
      exact range_stable _ a ⟨y, rfl⟩
    · simp only [weylRel, Set.mem_iUnion] at hx
      obtain ⟨j, s, ⟨σ, hs⟩, y, rfl⟩ := hx
      refine range_le_rel' h j σ ?_
      rw [← weyl_hom h j hs, ← map_one (opAlg p N R g), ← map_sub]
      exact range_stable _ a ⟨y, rfl⟩
  · refine sup_le (iSup_le fun j => iSup_le fun σ => ?_) (iSup_le fun q => ?_)
    · obtain ⟨s, hs⟩ := exists_perm (K := K) σ
      rw [← weyl_hom h j hs, ← map_one (opAlg p N R g), ← map_sub]
      rintro _ ⟨y, rfl⟩
      exact subset_gen (.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨⟨σ, hs⟩, y, rfl⟩⟩⟩))
    · rw [← chart_hom h q.1 q.2]
      rintro _ ⟨y, rfl⟩
      exact subset_gen (.inl (Set.mem_iUnion.2 ⟨q.1, Set.mem_iUnion.2 ⟨q.2, y, rfl⟩⟩))

theorem isOpen_iwahoriLevel : IsOpen (iwQ p N g : Set (GA K N)) := by
  rw [iwQ, Subgroup.coe_iInf]
  refine isOpen_iInter_of_finite fun j => ?_
  refine (Loc.isOpen_iwahori₈ (tameU (p := p) j)).preimage ?_
  exact Units.continuous_iff.2 ⟨continuous_matrix fun i k => (ArtinSoluble.Z.K.Ad.continuous_ev _).comp (Units.continuous_val.matrix_elem i k),
    continuous_matrix fun i k => (ArtinSoluble.Z.K.Ad.continuous_ev _).comp (Units.continuous_coe_inv.matrix_elem i k)⟩

theorem chart_smooth : IsSmoothRep (chart p N g η) := by
  intro v
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g)) v
  suffices e : ∀ᶠ a in 𝓝 (1 : GA K N), (perm R (iwQ p N g)).ρ a f = f by
    exact e.mono fun a ha => congrArg Submodule.Quotient.mk ha
  induction f using Finsupp.induction_linear with
  | zero => exact .of_forall fun a => map_zero _
  | add u w hu hw => exact (hu.and hw).mono fun a ha => by rw [map_add, ha.1, ha.2]
  | single z c =>
    induction z using QuotientGroup.induction_on with | H b =>
    have op : IsOpen ((fun a => b⁻¹ * a * b) ⁻¹' (iwQ p N g : Set (GA K N))) :=
      isOpen_iwahoriLevel.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    filter_upwards [op.mem_nhds (show (1 : GA K N) ∈ _ by simp)] with a ha
    change Finsupp.mapDomain (a • ·) (Finsupp.single _ c) = _
    rw [Finsupp.mapDomain_single]
    congr 1
    exact (QuotientGroup.eq.2 (by simpa [mul_assoc] using ha)).symm

theorem chart_at (a : GA K N) : (chart p N g η).ρ (part (Set.range fun j => (g j).w) a) = (chart p N g η).ρ a := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g)) v
  refine congrArg Submodule.Quotient.mk ?_
  change Finsupp.mapDomain _ f = Finsupp.mapDomain _ f
  refine Finsupp.mapDomain_congr fun z _ => ?_
  induction z using QuotientGroup.induction_on with | H b =>
  refine QuotientGroup.eq.2 ((mem_productLocalLevel_iff (wp g) (lvU p N g)).2 fun j => ?_)
  simp only [smul_eq_mul]
  rw [map_mul, map_inv, map_mul, map_mul, show atPlace₂ (wp g j) (part (Set.range fun j => (g j).w) a) = atPlace₂ (wp g j) a from (Top.PrincipalSeries₂.cmp_part _).trans (if_pos ⟨j, rfl⟩),
    inv_mul_cancel]
  exact one_mem _

theorem isMod [IsSt p R] (h : IsChart p g η I) (odd : p ≠ 2) : IsMod (Set.range fun j => (g j).w) (chart p N g η) := by
  refine ⟨chart_smooth, ?_, chart_at⟩
  have := IsSt.isLocal (p := p) (R := R)
  have := IsSt.artinian (p := p) (R := R)
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R := fun hu => (IsSt.nil (p := p) (R := R)).not_isUnit hu
  have nil : IsNilpotent (IsLocalRing.maximalIdeal R) := by
    simpa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] using IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have h' : IsChart p g η (I ⊓ IsLocalRing.maximalIdeal R) := by
    refine ⟨h.inj, h.valid, ⟨h.p_mem, hp⟩, fun j k => ⟨h.coeff j k, ?_⟩, fun j => ?_⟩
    · refine IsLocalRing.le_maximalIdeal (fun e => ?_) (h.coeff j k)
      have := h.deep j
      rw [e, Ideal.top_pow] at this
      exact top_ne_bot this
    · exact le_bot_iff.1 (h.deep j ▸ Ideal.pow_right_mono inf_le_left _)
  have two : IsUnit (2 : R) := by
    by_contra hu
    obtain ⟨k, hk⟩ := (Fact.out (p := p.Prime)).odd_of_ne_two odd
    have : ((p : R) - 2 * (k : R)) ∈ IsLocalRing.maximalIdeal R := sub_mem hp (Ideal.mul_mem_right _ _ hu)
    rw [hk] at this
    push_cast at this
    rw [add_sub_cancel_left] at this
    exact this isUnit_one
  have := free_rel (N := N) h' inf_le_right two nil
  let e : (ChartLevelModule p N R g ⧸ rel (N := N) h') ≃ₗ[R] chart p N g η :=
    Submodule.quotEquivOfEq (rel (N := N) h') (gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g)) (gen_eq h').symm
  exact Module.Free.of_equiv e

end ArtinAllFieldsProofs.DiamondOperatorTwists
