import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
section contr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)]
  [∀ i, Module ℂ (Y i)]
def contrM (lam : ∀ j, Y j →ₗ[ℂ] ℂ) (i : ι) : MultilinearMap ℂ Y (Y i) :=
  MultilinearMap.mk' (fun y => (∏ j ∈ Finset.univ.erase i, lam j (y j)) • y i)
    (fun y j a b => by
      by_cases h : j = i
      · subst h
        have : ∀ c, ∏ l ∈ Finset.univ.erase j, lam l (Function.update y j c l) =
            ∏ l ∈ Finset.univ.erase j, lam l (y l) := fun c => Finset.prod_congr rfl fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_self, smul_add]
      · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
        have : ∀ c, ∏ l ∈ Finset.univ.erase i, lam l (Function.update y j c l) =
            lam j c * ∏ l ∈ (Finset.univ.erase i).erase j, lam l (y l) := fun c => by
          rw [← Finset.mul_prod_erase _ _ hj, Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_of_ne (Ne.symm h), map_add, add_mul, add_smul])
    (fun y j c a => by
      by_cases h : j = i
      · subst h
        have : ∀ c, ∏ l ∈ Finset.univ.erase j, lam l (Function.update y j c l) =
            ∏ l ∈ Finset.univ.erase j, lam l (y l) := fun c => Finset.prod_congr rfl fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_self]
        rw [smul_comm]
      · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
        have : ∀ c, ∏ l ∈ Finset.univ.erase i, lam l (Function.update y j c l) =
            lam j c * ∏ l ∈ (Finset.univ.erase i).erase j, lam l (y l) := fun c => by
          rw [← Finset.mul_prod_erase _ _ hj, Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_of_ne (Ne.symm h), map_smul, smul_eq_mul, mul_assoc, mul_smul])
theorem contrM_apply (lam : ∀ j, Y j →ₗ[ℂ] ℂ) (i : ι) (y) :
    contrM lam i y = (∏ j ∈ Finset.univ.erase i, lam j (y j)) • y i := rfl
theorem contr_map (lam : ∀ j, Y j →ₗ[ℂ] ℂ) (i : ι) (g : ∀ j, Y j →ₗ[ℂ] Y j)
    (hg : ∀ j ≠ i, g j = LinearMap.id) (x : ⨂[ℂ] j, Y j) :
    PiTensorProduct.lift (contrM lam i) (PiTensorProduct.map g x) =
      g i (PiTensorProduct.lift (contrM lam i) x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, contrM_apply]
    congr 2
    exact Finset.prod_congr rfl fun l hl => by rw [hg l (Finset.ne_of_mem_erase hl)]; rfl
  | add x y a b => simp only [map_add, a, b]
theorem exists_contr {x : ⨂[ℂ] j, Y j} (hx : x ≠ 0) (i : ι) :
    ∃ lam, PiTensorProduct.lift (contrM lam i) x ≠ 0 := by
  let b := fun j => Module.Basis.ofVectorSpace ℂ (Y j)
  obtain ⟨p, hp⟩ : ∃ p, (Basis.piTensorProduct b).repr x p ≠ 0 := by
    by_contra h
    push Not at h
    exact hx ((Basis.piTensorProduct b).repr.injective (by ext p; simp [h p]))
  refine ⟨fun j => (b j).coord (p j), fun h => hp ?_⟩
  have : ∀ x, (Basis.piTensorProduct b).repr x p =
      (b i).coord (p i) (PiTensorProduct.lift (contrM (fun j => (b j).coord (p j)) i) x) := fun x => by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c y =>
      simp only [map_smul, PiTensorProduct.lift.tprod, contrM_apply, Finsupp.smul_apply,
        Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, Module.Basis.coord_apply]
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    | add x y a b => simp only [map_add, Finsupp.add_apply, a, b]
  rw [this, h, map_zero]
end contr
theorem finiteAdelicAbs_embAt {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {v : Pf F S0}
    {g : GL ι (Fv F v.1)} {h} (e : EmbAt v g h) : finiteAdelicAbs F S0 h.val.det = ‖g.val.det‖ := by
  have : ∀ v', finiteAdeleEval v' h.val.det = (GeneralLinearGroup.map (finiteAdeleEval v') h).val.det := fun v' =>
    RingHom.map_det _ _
  rw [finiteAdelicAbs, finprod_eq_single _ v fun v' hv => by rw [this, e.2 v' hv]; simp, this, e.1]
theorem inQ_localEmbedding {β : Blocks n} {v : Pf F S0} {l : ∀ i, GL (β.B i) (Fv F v.1)} {p}
    (h : β.HasLeviComponent l p) : β.HasLeviComponent (fun i => localToFiniteAdelicGL₂ v (l i)) (localToFiniteAdelicGL₂ v p) := by
  have e : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : GL ι (Af F S0)) v' a b,
    finiteAdeleEval v' (x.val a b) = (GeneralLinearGroup.map (finiteAdeleEval v') x).val a b := fun _ _ _ _ => rfl
  refine ⟨fun a b hab => finiteAdelesAway_ext fun v' => ?_, fun i a b => finiteAdelesAway_ext fun v' => ?_⟩
  · rw [e, map_zero]
    by_cases hv : v' = v
    · subst hv; rw [(finitePlaceEmbeddingGL_spec _ p).1]; exact h.1 a b hab
    · rw [(finitePlaceEmbeddingGL_spec v p).2 v' hv]; exact (Blocks.HasLeviComponent.one (β := β)).1 a b hab
  · rw [e, e]
    by_cases hv : v' = v
    · subst hv; rw [(finitePlaceEmbeddingGL_spec _ p).1, (finitePlaceEmbeddingGL_spec _ (l i)).1]; exact h.2 i a b
    · rw [(finitePlaceEmbeddingGL_spec v p).2 v' hv, (finitePlaceEmbeddingGL_spec v (l i)).2 v' hv]; exact (Blocks.HasLeviComponent.one (β := β)).2 i a b
theorem localEmbedding_comm_of_eval_eq_one {v : Pf F S0} {h : FiniteAdelicGL₅ F S0 n} (hh : GeneralLinearGroup.map (finiteAdeleEval v) h = 1) (g) :
    h * localToFiniteAdelicGL₂ v g = localToFiniteAdelicGL₂ v g * h := finiteAdelicGL_ext fun v' => by
  by_cases hv : v' = v
  · subst hv; simp [hh]
  · simp [(finitePlaceEmbeddingGL_spec v g).2 v' hv]
theorem levi_mem_integralGLSubgroup {β : Blocks n} {v : Pl F} {l : ∀ i, GL (β.B i) (Fv F v)}
    (h : ∀ i, l i ∈ IntegralGLSubgroup v (β.B i)) : β.levi l ∈ IntegralGLSubgroup v (Fin n) := by
  have key : ∀ l : ∀ i, GL (β.B i) (Fv F v), (∀ i, IsIntegralMatrix₃ v (l i).val) → IsIntegralMatrix₃ v (β.levi l).val :=
    fun l h a b => by
    by_cases hab : β.blk a = β.blk b
    · have := (Blocks.hasLeviComponent_levi l).2 (β.blk b) ⟨a, hab⟩ ⟨b, rfl⟩
      rw [this]; exact h _ _ _
    · rw [Blocks.levi_val, Blocks.leviMatrix]
      simp [Ne.symm hab]
  refine mem_integralGLSubgroup.2 ⟨key l fun i => (mem_integralGLSubgroup.1 (h i)).1, ?_⟩
  rw [← map_inv]
  exact key _ fun i => (mem_integralGLSubgroup.1 (h i)).2
theorem localConclusionOfMain_of_flath_of_iwasawa (e5 : FlathLocalFactorGL F S0 n) (e7 : StandardModuleWhittakerExistence F n) (hI : IwasawaDecompositionGL F n) : LocalConclusionOfMain F S0 n := by
  intro b0 ψ φ β ρ z ⟨T, hT1, hT2, hT3⟩ v
  obtain ⟨c, hc⟩ := e5 β ρ v
  obtain ⟨W, hW, hTW⟩ := Datum.exists_pure T hT3
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hTW
  obtain ⟨q, hq, hqe⟩ := hc _ hg₀
  set gv := GeneralLinearGroup.map (finiteAdeleEval v) g₀ with hgv
  set g₁ := g₀ * localToFiniteAdelicGL₂ v gv⁻¹ with hg₁
  have h1 : GeneralLinearGroup.map (finiteAdeleEval v) g₁ = 1 := by
    rw [hg₁, map_mul, (finitePlaceEmbeddingGL_spec v _).1, mul_inv_cancel]
  let Tv : (GL (Fin n) (Fv F v.1) → ℂ) →ₗ[ℂ] (GL (Fin n) (Fv F v.1) → ⨂[ℂ] i, (c i).Y) :=
    LinearMap.pi fun g => q ∘ₗ LinearMap.proj (g₁ * localToFiniteAdelicGL₂ v g) ∘ₗ T ∘ₗ tensorExtendAtPlace W v
  have hTv : ∀ ξ g, Tv ξ g = q (T (tensorExtendAtPlace W v ξ) (g₁ * localToFiniteAdelicGL₂ v g)) := fun _ _ => rfl
  have eqv : ∀ h, ∀ ξ ∈ φ.P ψ v, Tv (rt h ξ) = rt h (Tv ξ) := fun h ξ hξ => funext fun g => by
    rw [rightTranslate_apply₂, hTv, hTv, ← rightTranslate_embP_extL, hT2 _ _ (hW.tensorExtendAtPlace_mem v hξ), rightTranslate_apply₂, finitePlaceEmbeddingGL_mul, mul_assoc]
  have mem : ∀ ξ ∈ φ.P ψ v, Tv ξ ∈ IndV β c z := fun ξ hξ => by
    refine ⟨smooth_of_eventually_rightTranslate_eq ?_, fun l p g hp => ?_⟩
    · filter_upwards [(Fam.fSmooth_of_mem_whittakerModel hξ).mem_nhds (rightTranslate_one₃ ξ)] with j hj
      rw [← eqv j ξ hξ, show rt j ξ = ξ from hj]
    · rw [hTv, hTv, finitePlaceEmbeddingGL_mul, ← mul_assoc, localEmbedding_comm_of_eval_eq_one h1, mul_assoc,
        (hT1 _ (hW.tensorExtendAtPlace_mem v hξ)).2 _ _ _ (inQ_localEmbedding hp), map_smul,
        hqe l _ _ fun i => finitePlaceEmbeddingGL_spec v (l i)]
      simp only [finiteAdelicAbs_embAt (finitePlaceEmbeddingGL_spec v _)]
  have nz : Tv (W v) ≠ 0 := Function.ne_iff.2 ⟨gv, by
    rw [hTv, tensorExtendAtPlace_self hW.2, hg₁, mul_assoc, ← finitePlaceEmbeddingGL_mul, inv_mul_cancel, finitePlaceEmbeddingGL_one, mul_one]
    exact hq⟩
  refine ⟨c, Tv, ⟨mem, eqv, W v, hW.1 v, nz⟩, fun hu => ?_, fun hirr x hx => ?_⟩
  · obtain ⟨W₀, h0, -, hK, -, -, hsp⟩ :=
      (e7 v.1 (ψ.loc v) (φ.fam v) (φ.z v) (ψ.loc_cont v) (ψ.ne v)).2 hu (φ.lang v)
    have nz0 : Tv W₀ ≠ 0 := fun h => nz (by
      have : φ.P ψ v ≤ LinearMap.ker Tv := by
        show Fam.FamilyWhittakerModel _ _ _ ≤ _
        rw [← hsp, Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        show Tv (rt g W₀) = 0
        rw [eqv g _ h0, h, rightTranslate_zero]
      exact this (hW.1 v))
    refine ⟨⟨W₀, h0, hK, nz0⟩, fun i => ?_⟩
    have hf := (mem _ h0).2
    have fK : ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), Tv W₀ k = Tv W₀ 1 := fun k hk => by
      have := congrFun (eqv k _ h0) 1
      rw [hK k hk, rightTranslate_apply₂, one_mul] at this
      exact this.symm
    have n1 : Tv W₀ 1 ≠ 0 := fun h => nz0 (funext fun g => by
      obtain ⟨u, μ, k, hk, hu, rfl⟩ := hI v.1 g
      obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := u * tμ n v.1 μ) fun a b hab => by
        have hba : b < a := lt_of_not_ge fun h => absurd (β.mono h) (not_le.2 hab)
        show (u.val * diagonal _ : Matrix _ _ _) a b = 0
        rw [Matrix.mul_diagonal, hu a b hba.le, Matrix.one_apply_ne hba.ne', zero_mul]
      rw [hf l _ _ hl, fK k hk, h]; simp)
    obtain ⟨lam, hl⟩ := exists_contr n1 i
    refine ⟨_, hl, fun k hk => ?_⟩
    let l : ∀ j, GL (β.B j) (Fv F v.1) := Pi.mulSingle i k
    have lK : ∀ j, l j ∈ IntegralGLSubgroup v.1 (β.B j) := fun j => by
      by_cases h : j = i
      · subst h; simpa [l] using hk
      · simp [l, Pi.mulSingle_eq_of_ne h]
    have := hf l _ 1 (Blocks.hasLeviComponent_levi l)
    rw [mul_one, fK _ (levi_mem_integralGLSubgroup lK)] at this
    simp only [norm_det_integralGLSubgroup (lK _), Complex.ofReal_one, Complex.one_cpow, Finset.prod_const_one,
      one_smul] at this
    have e := contr_map lam i (fun j => (c j).π (l j))
      (fun j h => by simp only [l, Pi.mulSingle_eq_of_ne h, map_one]; rfl) (Tv W₀ 1)
    rw [← this] at e
    simpa [l] using e.symm
  · rcases hirr ((φ.P ψ v).map Tv) (by rintro _ ⟨ξ, hξ, rfl⟩; exact Submodule.subset_span (mem ξ hξ))
      (by rintro h _ ⟨ξ, hξ, rfl⟩; exact ⟨rt h ξ, Fam.rInv_whittakerModel _ _ _ _ hξ, eqv h ξ hξ⟩) with h | h
    · exact absurd (h ▸ Submodule.mem_map_of_mem (hW.1 v) : Tv (W v) ∈ (⊥ : Submodule ℂ _)) nz
    · exact (h ▸ Submodule.subset_span hx : x ∈ (φ.P ψ v).map Tv)
end SymplecticTransfer
