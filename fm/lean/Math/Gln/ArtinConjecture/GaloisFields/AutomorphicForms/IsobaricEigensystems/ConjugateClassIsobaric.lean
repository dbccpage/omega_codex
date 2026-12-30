import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.StandardParabolics
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.l1c
open ArtinGalois.RCt
open AutomorphicCohomology (cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology coefficientModule TS principalLevel₂ heckeEigensystemOfHom IsSph)

section gen
variable (τ : ℂ ≃+* ℂ) {𝒢 Γ : Type} [Group 𝒢] [Group Γ]

def mA : MonoidAlgebra ℂ 𝒢 →+* MonoidAlgebra ℂ 𝒢 := MonoidAlgebra.mapRingHom 𝒢 (τ : ℂ →+* ℂ)

theorem mA_monoidAlgebra_single (g : 𝒢) (c : ℂ) : mA τ (MonoidAlgebra.single g c) = MonoidAlgebra.single g (τ c) := by
  simp [mA]

theorem mA_apply_symm_apply (x : MonoidAlgebra ℂ 𝒢) : mA τ (mA τ.symm x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g c => simp [mA_monoidAlgebra_single]

variable {τ}

theorem mA_mem_ideal {K : Subgroup 𝒢} {x : MonoidAlgebra ℂ 𝒢} (h : x ∈ (Level.triv ℂ K).ideal) :
    mA τ x ∈ (Level.triv ℂ K).ideal := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Submodule.subset_span ⟨k, ?_⟩
    simp [mA_monoidAlgebra_single, Level.triv, map_sub, MonoidHom.one_apply]
    exact (map_one τ).symm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem mA_mem_hecke {K : Subgroup 𝒢} {x : MonoidAlgebra ℂ 𝒢} (h : x ∈ (Level.triv ℂ K).hecke) :
    mA τ x ∈ (Level.triv ℂ K).hecke := by
  intro y hy
  have := mA_mem_ideal (τ := τ) (h _ (mA_mem_ideal (τ := τ.symm) hy))
  rwa [map_mul, mA_apply_symm_apply] at this

variable (τ) {σ : Type} {K : Subgroup 𝒢}

def cAct (a : (Level.triv ℂ K).Act (MvPolynomial σ ℂ)) : (Level.triv ℂ K).Act (MvPolynomial σ ℂ) where
  op t := mA τ (a.op (MvPolynomial.map (τ.symm : ℂ →+* ℂ) t))
  mem t := mA_mem_hecke (a.mem _)
  add s t := by
    have := mA_mem_ideal (τ := τ) (a.add (MvPolynomial.map (τ.symm : ℂ →+* ℂ) s) (MvPolynomial.map (τ.symm : ℂ →+* ℂ) t))
    simpa [map_sub, map_add] using this
  mul s t := by
    have := mA_mem_ideal (τ := τ) (a.mul (MvPolynomial.map (τ.symm : ℂ →+* ℂ) s) (MvPolynomial.map (τ.symm : ℂ →+* ℂ) t))
    simpa [map_sub, map_mul] using this
  alg c := by
    have := mA_mem_ideal (τ := τ) (a.alg (τ.symm c))
    simpa [map_sub, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MonoidAlgebra.coe_algebraMap, mA_monoidAlgebra_single] using this

theorem map_map_symm (t : MvPolynomial σ ℂ) :
    MvPolynomial.map (τ.symm : ℂ →+* ℂ) (MvPolynomial.map (τ : ℂ →+* ℂ) t) = t := by
  rw [MvPolynomial.map_map]
  convert MvPolynomial.map_id t
  ext; simp

variable {δ : Type} [Fintype δ] [DecidableEq δ]

def cW (W : Γ →* Matrix δ δ ℂ) : Γ →* Matrix δ δ ℂ := ((τ : ℂ →+* ℂ).mapMatrix).toMonoidHom.comp W

theorem transl_conj (x : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → δ → ℂ) (g : 𝒢) :
    (fun p => τ (ArithmeticGroupCohomology.transl (δ → ℂ) x f g p)) = ArithmeticGroupCohomology.transl (δ → ℂ) (mA τ x) (fun y p => τ (f y p)) g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => funext p; simp
  | add a b ha hb => funext p; simp [map_add, ← ha, ← hb]
  | single h c => funext p; simp [mA_monoidAlgebra_single, ArithmeticGroupCohomology.transl_single]

def conjCoefficientEquiv (a : (Level.triv ℂ K).Act (MvPolynomial σ ℂ)) : ArithmeticGroupCohomology.Fn a (δ → ℂ) ≃+ ArithmeticGroupCohomology.Fn (cAct τ a) (δ → ℂ) where
  toFun f := ⟨fun g p => τ (f.val g p), fun k g => by
    funext p
    have := congrFun (f.2 k g) p
    show τ (f.val (g * k) p) = _
    change f.val (g * k) p = _ at this
    rw [this]
    show τ ((1 : ℂ) * f.val g p) = (1 : ℂ) * τ (f.val g p)
    rw [one_mul, one_mul]⟩
  invFun f := ⟨fun g p => τ.symm (f.val g p), fun k g => by
    funext p
    have := congrFun (f.2 k g) p
    show τ.symm (f.val (g * k) p) = _
    change f.val (g * k) p = _ at this
    rw [this]
    show τ.symm ((1 : ℂ) * f.val g p) = (1 : ℂ) * τ.symm (f.val g p)
    rw [one_mul, one_mul]⟩
  left_inv f := ArithmeticGroupCohomology.Fn.ext fun g => funext fun p => τ.symm_apply_apply _
  right_inv f := ArithmeticGroupCohomology.Fn.ext fun g => funext fun p => τ.apply_symm_apply _
  map_add' f h := ArithmeticGroupCohomology.Fn.ext fun g => funext fun p => map_add τ _ _

theorem coh_conj (a : (Level.triv ℂ K).Act (MvPolynomial σ ℂ)) (W : Γ →* Matrix δ δ ℂ) (ι : Γ →* 𝒢) (k : ℕ) :
    ∃ e : coefficientCohomology a (matRep W) ι k ≃+ coefficientCohomology (cAct τ a) (matRep (cW τ W)) ι k,
      ∀ (t : MvPolynomial σ ℂ) (x : coefficientCohomology a (matRep W) ι k), e (t • x) = MvPolynomial.map (τ : ℂ →+* ℂ) t • e x := by
  refine AutomorphicCohomology.CohomologyRestrictScalars.cohomologyRestrictScalars_holds _ _ _ (MvPolynomial.map (τ : ℂ →+* ℂ)) (coefficientModule a (matRep W) ι) (coefficientModule (cAct τ a) (matRep (cW τ W)) ι)
    (conjCoefficientEquiv τ a) ?_ ?_ k
  · intro g (v : ArithmeticGroupCohomology.Fn a (δ → ℂ))
    refine ArithmeticGroupCohomology.Fn.ext (a := cAct τ a) fun x => funext fun p => ?_
    show τ ((W g *ᵥ v.val ((ι g)⁻¹ * x)) p) = ((cW τ W g) *ᵥ fun q => τ (v.val ((ι g)⁻¹ * x) q)) p
    simp [cW, Matrix.mulVec, dotProduct, map_sum, map_mul]
  · intro r (v : ArithmeticGroupCohomology.Fn a (δ → ℂ))
    refine ArithmeticGroupCohomology.Fn.ext (a := cAct τ a) fun x => ?_
    show (fun p => τ (ArithmeticGroupCohomology.transl (δ → ℂ) (a.op r) v.val x p)) =
      ArithmeticGroupCohomology.transl (δ → ℂ) (mA τ (a.op (MvPolynomial.map (τ.symm : ℂ →+* ℂ) (MvPolynomial.map (τ : ℂ →+* ℂ) r)))) (fun y p => τ (v.val y p)) x
    rw [map_map_symm, transl_conj]
end gen

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem mA_dbl_eq_self (τ : ℂ ≃+* ℂ) {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (Kw : Subgroup H) (d : H) :
    mA τ (ArithmeticGroupCohomology.dbl ℂ j Kw d) = ArithmeticGroupCohomology.dbl ℂ j Kw d := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hf : (MulAction.orbit Kw (d : H ⧸ Kw)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [mA_monoidAlgebra_single, map_one]
  · rw [finsum_mem_eq_zero_of_infinite, map_zero]
    simpa [Function.support, Set.inter_univ] using hf

theorem eval_conj {ι : Type} (τ : ℂ ≃+* ℂ) (g : ι → ℂ) (p : MvPolynomial ι ℂ) :
    τ (MvPolynomial.eval g p) = MvPolynomial.eval₂ (τ : ℂ →+* ℂ) (fun z => τ (g z)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

theorem cAct_sph (τ : ℂ ≃+* ℂ) {S : Finset (Pl E)} {m : Pl E → ℕ} (a : (principalLevel₂ N m).Act (TS S N)) (ha : IsSph a) :
    IsSph (L := principalLevel₂ N m) (cAct τ a) := by
  intro p
  have := mA_mem_ideal (τ := τ) (ha p)
  show mA τ (a.op (MvPolynomial.map (τ.symm : ℂ →+* ℂ) (MvPolynomial.X p))) - _ ∈ _
  rw [MvPolynomial.map_X, ← mA_dbl_eq_self τ, ← map_sub]
  exact this

theorem algR_cW (τ : ℂ ≃+* ℂ) {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (h : IsAlgebraicRepresentationGL W) :
    IsAlgebraicRepresentationGL (cW τ W) := by
  obtain ⟨R, m, P, hP, hW⟩ := h
  let u : (E →+* ℂ) ≃ (E →+* ℂ) :=
    { toFun := fun σ => (τ : ℂ →+* ℂ).comp σ
      invFun := fun σ => (τ.symm : ℂ →+* ℂ).comp σ
      left_inv := fun σ => by ext; simp
      right_inv := fun σ => by ext; simp }
  let Q : ((E →+* ℂ) → GL (Fin N) ℂ) →* ((E →+* ℂ) → GL (Fin N) ℂ) :=
    MonoidHom.pi fun σ => (Matrix.GeneralLinearGroup.map (τ.symm : ℂ →+* ℂ)).comp (Pi.evalMonoidHom _ (u σ))
  refine ⟨((τ : ℂ →+* ℂ).mapMatrix).toMonoidHom.comp (R.comp Q), m,
    fun p q => MvPolynomial.rename (fun z => (u z.1, z.2)) (MvPolynomial.map (τ : ℂ →+* ℂ) (P p q)), fun x p q => ?_, fun γ => ?_⟩
  · have h1 := congrArg τ (hP (Q x) p q)
    have h2 : τ (∏ σ, ((Q x) σ).val.det) = ∏ σ, (x σ).val.det := by
      rw [map_prod]
      refine Fintype.prod_equiv u _ _ fun σ => ?_
      rw [show τ ((Q x σ).val.det) = (τ : ℂ →+* ℂ) ((Q x σ).val.det) from rfl, RingHom.map_det]
      congr 1
      ext i j; simp [Q, Matrix.GeneralLinearGroup.map_apply]
    rw [map_mul, map_pow, h2] at h1
    refine h1.trans ?_
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_map]
    refine (eval_conj τ _ (P p q)).trans ?_
    congr 1
    funext z
    show τ (τ.symm ((x (u z.1)).val z.2.1 z.2.2)) = _
    simp
  · show ((τ : ℂ →+* ℂ).mapMatrix) (W γ) = ((τ : ℂ →+* ℂ).mapMatrix) (R (Q _))
    rw [hW]; congr 2
    funext σ; ext i j
    simp [Q, u, Matrix.GeneralLinearGroup.map_apply]

theorem iso_conj (hD : ParabolicCohomologyVanishing₂ E N 1 ∅) (τ : ℂ ≃+* ℂ) {S : Finset (Pl E)} {m : Pl E → ℕ} (hm : ∀ v ∉ S, m v = 0)
    (a : (principalLevel₂ N m).Act (TS S N)) (ha : IsSph a) {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ)
    (hW : IsAlgebraicRepresentationGL W) {k : ℕ} {x : coefficientCohomology a (matRep W) (rationalToAdelicGL₅ E N) k} (hx : x ≠ 0) (θ : TS S N →ₐ[ℂ] ℂ)
    (he : ∀ t, t • x = algebraMap ℂ (TS S N) (θ t) • x) :
    IsIsobaricSystem N 1 S (fun v j => τ (heckeEigensystemOfHom θ v j)) := by
  by_contra hn
  let θ' : TS S N →ₐ[ℂ] ℂ := MvPolynomial.aeval fun p => τ (θ (MvPolynomial.X p))
  have e1 : heckeEigensystemOfHom θ' = fun v j => τ (heckeEigensystemOfHom θ v j) := by
    funext v j; unfold heckeEigensystemOfHom; split_ifs with h
    · simp [θ']
    · simp
  obtain ⟨e, hs⟩ := coh_conj τ a W (rationalToAdelicGL₅ E N) k
  have key : ∀ t, θ' (MvPolynomial.map (τ : ℂ →+* ℂ) t) = τ (θ t) := fun t => by
    have : (θ' : TS S N →+* ℂ).comp (MvPolynomial.map (τ : ℂ →+* ℂ)) = (τ : ℂ →+* ℂ).comp (θ : TS S N →+* ℂ) :=
      MvPolynomial.ringHom_ext (fun c => by
        simp only [RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        simp) (fun p => by simp [θ'])
    exact RingHom.congr_fun this t
  obtain ⟨t, ht, hk⟩ := hD S m (cAct τ a) δ (cW τ W) θ' k hm (cAct_sph τ a ha) (algR_cW τ W hW) (by rw [e1]; exact hn)
  have h0 := AutomorphicCohomology.ParabolicPrincipalLevel.coh_top AutomorphicCohomology.cohIso_holds (cAct τ a) (cW τ W) (rationalToAdelicGL₅ E N) (standardParabolic E N ∅) (by simp [standardParabolic]) k t hk (e x)
  obtain ⟨s, rfl⟩ : ∃ s, MvPolynomial.map (τ : ℂ →+* ℂ) s = t := ⟨MvPolynomial.map (τ.symm : ℂ →+* ℂ) t, by
    simpa using map_map_symm τ.symm t⟩
  rw [← hs, he, EmbeddingLike.map_eq_zero_iff] at h0
  have hne : θ s ≠ 0 := fun h => ht (RingHom.mem_ker.2 (by rw [key, h, map_zero]))
  refine hx ?_
  have := congrArg (fun y => algebraMap ℂ (TS S N) (θ s)⁻¹ • y) h0
  simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hne] using this

end ArtinGaloisProofs.l1c
