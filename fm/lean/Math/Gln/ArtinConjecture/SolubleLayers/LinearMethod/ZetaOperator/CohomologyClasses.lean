import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.FrameLevels
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (X : Frame Q K 𝒦) (𝒱 : Weight N)

def Frame.toComplexCochain (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) (ℓ : ℂ_[p] →+ ℂ) (η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) : AdelicCochain K N ℂ (AllEmbeddings 𝒦 → 𝒱.d) :=
  fun t a i => ℓ (χ a.det * (η t a ᵥ* X.repTw 𝒱 (fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) a⁻¹) i)

structure Frame.IsSmoothHeckeCharacter (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) (χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ) : Prop where
  global : ∀ x : Kˣ, χ (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1
  smooth : IsLocallyConstant χ₀
  eq : ∀ y, (χ y : ℂ_[p]) = Q.ι (χ₀ y) * ∏ σ : AllEmbeddings 𝒦, embIn ℂ_[p] σ.2 (X.π σ.1 y) ^ integerWeights (χ.comp (X.inc σ.1)) σ.2

variable {𝒱} {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} {χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ} {U U₁ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}
  {η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)} {f f' : Z.Form}

namespace Frame.IsSmoothHeckeCharacter
variable {X} (h : X.IsSmoothHeckeCharacter χ χ₀)
include h

theorem tww_eq_smul_repTw (a : FiniteAdelicGeneralLinear₂ K N) : Cl.twistedWeightRep₂ X 𝒱 χ₀ a = (χ a.det : ℂ_[p])⁻¹ • X.repTw 𝒱 (fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) a := by
  rw [h.eq, ← Cl.algebraicIdeleCharacter_apply, Cl.repTw_eq, smul_smul, mul_inv, inv_mul_cancel_right₀ (Units.ne_zero _)]; rfl

theorem dn_eq (ℓ : Cl.ComplexLinearForm Q.ι) : Cl.dn (Cl.twistedWeightRep₂ X 𝒱 χ₀) ℓ η = X.toComplexCochain 𝒱 χ ℓ.1 η := by
  ext; simp [Cl.dn, Frame.toComplexCochain, h.tww_eq_smul_repTw, vecMul_smul]

variable (𝒱) in
theorem fits (h₁ : IsNeat U₁) (le : ∀ u ∈ U₁, χ₀ u.det = 1) :
    Cl.Fits Q.ι (X.level 𝒱 h₁ 1) (complexTwistedRep X.emb 𝒱 fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) (Cl.twistedWeightRep₂ X 𝒱 χ₀) :=
  ⟨fun γ => by simp [h.tww_eq_smul_repTw, Cl.repTw_iK_eq_map_complexTwistedRep, show χ (iK K N γ).det = 1 from (congrArg χ (GeneralLinearGroup.map_det _ _)).trans (h.global _)],
    fun u => ((Cl.fits_one X 𝒱 h₁).right u).trans (by simp [Cl.twistedWeightRep₂, le u u.2])⟩

variable (𝒱) in
theorem twists {H : RamanujanSelberg.Pl K → Polynomial ℂ_[p]} {H' : RamanujanSelberg.Pl K → Polynomial ℂ}
    (e : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → (H' w).map Q.ι = (H w).comp (.C (χ (idele w ϖ) : ℂ_[p]) * .X)) :
    Cl.Twists Q.ι (Cl.twistedWeightRep₂ X 𝒱 χ₀) H H' := Cl.twists X 𝒱 h.smooth <| by
  filter_upwards [e, Cl.eventually_tame X] with w a b ϖ u
  rw [a ϖ u, h.eq, ← Cl.algebraicIdeleCharacter_apply, Cl.algebraicIdeleCharacter_idele_eq_one X b, mul_one]

end Frame.IsSmoothHeckeCharacter

theorem Frame.exists_isSm_of_isAlg (h : IsTwist p S (toChar χ)) (alg : ∀ v, IsAlg (χ.comp (X.inc v))) : ∃ χ₀, X.IsSmoothHeckeCharacter χ χ₀ := 
  (Cl.exists_isLocallyConstant_eq_div_algebraicIdeleCharacter X h alg).imp fun _ e => ⟨fun x => Units.ext (h.global x), e.1, fun y => by rw [e.2, ← Cl.algebraicIdeleCharacter_apply]; simp⟩

theorem Frame.exact_iff (h : X.IsSmoothHeckeCharacter χ χ₀) (h₁ : IsNeat U₁) (le : ∀ u ∈ U₁, ∃ h : u ∈ U, ϰ ⟨u, h⟩ = 1 ∧ χ₀ u.det = 1)
    (hη : (X.level 𝒱 hU ϰ).IsCo η) : Exact (X.level 𝒱 hU ϰ).IsCo η ↔ ∀ ℓ : ℂ_[p] →+ ℂ, (∀ c x, ℓ (Q.ι c * x) = c * ℓ x) →
      Exact (IsComplexCochain (complexTwistedRep X.emb 𝒱 fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) U₁) (X.toComplexCochain 𝒱 χ ℓ η) := by
  have fin := Cl.finer X 𝒱 (hU := hU) h₁ fun u m => (le u m).imp fun _ => And.left
  refine .trans ⟨fin.exact, fin.of_exact hη⟩ ?_
  simp only [(h.fits 𝒱 h₁ fun u m => (le u m).2.2).exact_iff, h.dn_eq, Subtype.forall]
  rfl

theorem Frame.exists_sum (h : X.IsSmoothHeckeCharacter χ χ₀) {s} (crit : X.IsCrit s 𝒱 χ f f') (h₁ : IsNeat U₁)
    (le : ∀ u ∈ U₁, ∃ h : u ∈ U, ϰ ⟨u, h⟩ = 1 ∧ χ₀ u.det = 1) (hη : IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η) :
    ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (θ : Fin n → AdelicCochain K N ℂ (AllEmbeddings 𝒦 → 𝒱.d)),
      (∀ i, ∃ ℓ : ℂ_[p] →+ ℂ, (∀ c x, ℓ (Q.ι c * x) = c * ℓ x) ∧ θ i = X.toComplexCochain 𝒱 χ ℓ η) ∧
      (∀ i, IsClass (IsComplexCochain (complexTwistedRep X.emb 𝒱 fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) U₁) (eulerAt K f') (θ i)) ∧
      Exact (X.level 𝒱 h₁ 1).IsCo (η - ∑ i, c i • fun t (a : FiniteAdelicGeneralLinear₂ K N) =>
        (χ a.det : ℂ_[p])⁻¹ • (Q.ι ∘ θ i t a ᵥ* X.repTw 𝒱 (fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) a)) := by
  have := X.totallyComplex
  obtain ⟨C⟩ := Cl.nonempty_cuspClassData_of_hasWts X.emb (fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) crit.wt'
  have := C.exists_sum (h.fits 𝒱 h₁ fun u m => (le u m).2.2) (h.twists 𝒱 crit.twist)
    (Cl.class_mono hη fun _ => (Cl.finer X 𝒱 h₁ fun u m => (le u m).imp fun _ => And.left).isCo)
  unfold Cl.rise at this
  simp only [h.tww_eq_smul_repTw, vecMul_smul, h.dn_eq, Subtype.exists, exists_prop] at this
  exact this

theorem Frame.exists_class (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt) (hS : S.Finite) (unr : ∀ v ∉ above p S, f.Unr v) :
    ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (η : _), (X.level 𝒱 hU 1).IsStd p S 1 ∧
      IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η ∧ ¬ Exact (X.level 𝒱 hU 1).IsCo η := Cl.exists_class X wt unr

theorem Frame.sph_class (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt) (std : (X.level 𝒱 hU ϰ).IsStd p S ϰ)
    (hη : IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η) {w} (hw : w ∈ tame p K \ S) {ϖ} (hϖ : RamanujanSelberg.Unif w ϖ) {j} (hj : j ≤ N) :
    Exact (X.level 𝒱 hU ϰ).IsCo (sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) η - Q.ι (eigen w (eulerAt K f w) j) • η) := Cl.sph_class X wt std hη hw hϖ hj

theorem IsCentral.unique {ι : ℂ →+* ℂ_[p]} {z z' : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} (h : IsCentral ι f z) (h' : IsCentral ι f z') : z = z' := 
  DFunLike.ext _ _ fun y => div_eq_one.1 (Cl.char_eq_one (z / z') (fun x => div_eq_one.2 ((h.global x).trans (h'.global x).symm))
    ((h.unif.and h'.unif).mono fun _ e ϖ u => div_eq_one.2 (Units.ext ((e.1 ϖ u).trans (e.2 ϖ u).symm))) y)

theorem IsCentral.norm_eq {ι : ℂ →+* ℂ_[p]} {z : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} (h : IsCentral ι f z) (y) : ‖(z y : ℂ_[p])‖ = 1 := Cl.norm_char z h.global y

theorem IsCentral.twist {z : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} (h : IsCentral Q.ι f z) (hχ : IsTwist p S (toChar χ)) {s} (crit : X.IsCrit s 𝒱 χ f f') :
    IsCentral Q.ι f' (z * χ ^ N) := by
  have e (y) : (z * χ ^ N) y = z y * χ y ^ N := congrArg (z y * ·) (map_pow (MonoidHom.mk' (fun χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ => χ y) fun _ _ => rfl) χ N)
  refine ⟨fun x => by rw [e, h.global, show χ _ = 1 from Units.ext (hχ.global x)]; simp, ?_⟩
  filter_upwards [h.unif, crit.twist] with w a b ϖ u
  rw [← Cl.eigen_map, b ϖ u, Cl.eigen_comp, Cl.eigen_map, e, Units.val_mul, a ϖ u, crit.wt.2.1, crit.wt'.2.1, Units.val_pow_eq_pow_val, mul_comm]

theorem Frame.exists_central (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt) : ∃ z, IsCentral Q.ι f z ∧
    ∀ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (ϰ : U →* ℂ_[p]ˣ), IsLocallyConstant ϰ →
      ∀ η, IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η → ∀ y,
        Exact (X.level 𝒱 hU ϰ).IsCo ((fun t a => η t (a * GeneralLinearGroup.scalar _ y)) - (z y : ℂ_[p]) • η) := Cl.exists_central X wt

end ArtinSoluble.L.Op
