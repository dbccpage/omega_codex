import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ArchimedeanInduction
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Twisting
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part03
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.TwistedParameterFamily
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (nrm)
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)
open ArchimedeanLanglandsParameter (W tw)

theorem nrm_im {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {w' : y.W} {w : x.W} (h : e.Im w' w) (s : ℂ) : nrm s w = nrm s w' := by
  obtain ⟨M, M', l, -, -, -, hI⟩ := LocalCorrespondence.Fin0.exAll WeilDeligneDictionary.Fin1.ovFact x y e
  have hw : (M.θ w : CharactersWithLocalConditions.G) = M'.θ w' := (hI w' w).1 h
  rw [← WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M s w, ← WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M' s w']
  have := (WeilDeligneTheory.E.liesOver_one_of_le₂ l).nrm WeilDeligneTheory.weil s (g := (M'.θ w' : CharactersWithLocalConditions.G)) (M'.θ w').2
  rw [this, hw, inv_one, one_mul, mul_one]

theorem isInd_norm_twist {x : LocalCorrespondence.LF} {ι : Type} [Fintype ι] {y : ι → LocalCorrespondence.LF} {m n : ℕ} (e : ∀ i, LocalCorrespondence.Ext x (y i))
    {V : ∀ i, WD (y i) m} {U : WD x n} (s : ℂ) (h : WD.IsInd e V U) :
    WD.IsInd e (fun i => twistWeilDeligne₂ (V i) s) (twistWeilDeligne₂ U s) := by
  obtain ⟨hn, j, hj, hr⟩ := h
  refine ⟨hn, j, ?_, fun i => ⟨(hr i).1, fun w' w hw => ?_⟩⟩
  · rw [← hj]
    refine iSup_congr fun i => iSup_congr fun w => ?_
    show LinearMap.range ((nrm s w • U.ρ w) * j i).mulVecLin = _
    rw [Matrix.smul_mul]
    have : (nrm s w • (U.ρ w * j i)).mulVecLin = nrm s w • (U.ρ w * j i).mulVecLin := by ext1; simp
    rw [this, LinearMap.range_smul _ _ (LocalCorrespondence.LocalFieldBasicFacts.nrm_ne s w)]
  · show (nrm s w • U.ρ w) * j i = j i * (nrm s w' • (V i).ρ w')
    rw [Matrix.smul_mul, Matrix.mul_smul, (hr i).2 w' w hw, nrm_im (e i) hw s]

theorem isRes_norm_twist {x y : LocalCorrespondence.LF} {n : ℕ} (e : LocalCorrespondence.Ext x y) {V : WD x n} {U : WD y n} (s : ℂ) (h : WD.IsRes e V U) :
    WD.IsRes e (twistWeilDeligne₂ V s) (twistWeilDeligne₂ U s) := by
  obtain ⟨X, hN, hr⟩ := h
  refine ⟨X, hN, fun w' w hw => ?_⟩
  show (nrm s w' • U.ρ w') * X.val = X.val * (nrm s w • V.ρ w)
  rw [Matrix.smul_mul, Matrix.mul_smul, hr w' w hw, nrm_im e hw s]

def twFam {F : Type} [Field F] [NumberField F] {n : ℕ} (x : ℝ) (ψ : AutomorphicRepresentation.Fam F n) : AutomorphicRepresentation.Fam F n :=
  ⟨fun v => twistWeilDeligne₂ (ψ.fin v) (x : ℂ), fun τ => tw x (ψ.inf τ)⟩

section inf
variable {Γ Δ : Subgroup ℍˣ} {V : Type} [AddCommGroup V] [Module ℂ V]

def chi (x : ℝ) (g : Δ) : ℂ := ((‖g.1.val‖ ^ (2 * x) : ℝ) : ℂ)

theorem chi_ne (x : ℝ) (g : Δ) : chi x g ≠ 0 := by
  unfold chi
  have h : 0 < ‖g.1.val‖ := norm_pos_iff.2 g.1.ne_zero
  exact_mod_cast (Real.rpow_pos_of_pos h _).ne'

theorem chi_mul (x : ℝ) (g g' : Δ) : chi x (g * g') = chi x g * chi x g' := by
  unfold chi
  rw [← Complex.ofReal_mul, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  simp [norm_mul]

theorem coind_tw (h : Γ ≤ Δ) (ρ : Representation ℂ Γ V) (x : ℝ) :
    Nonempty ((tw x (Representation.coind (Subgroup.inclusion h) ρ)).Equiv
      (Representation.coind (Subgroup.inclusion h) (tw x ρ))) := by
  have hin : ∀ g : Γ, chi x (Subgroup.inclusion h g) = chi x g := fun g => rfl
  let a : Representation.coindV (Subgroup.inclusion h) ρ →ₗ[ℂ] Representation.coindV (Subgroup.inclusion h) (tw x ρ) :=
    { toFun := fun f => ⟨fun g => chi x g • f.1 g, fun g g' => by
        show chi x (Subgroup.inclusion h g * g') • f.1 _ = (chi x g • ρ g) (chi x g' • f.1 g')
        rw [f.2 g g', chi_mul, hin, LinearMap.smul_apply, map_smul, smul_smul]⟩
      map_add' := fun f f' => by ext g; simp [smul_add]
      map_smul' := fun c f => by ext g; simp [smul_comm c (chi x g)] }
  let b : Representation.coindV (Subgroup.inclusion h) (tw x ρ) →ₗ[ℂ] Representation.coindV (Subgroup.inclusion h) ρ :=
    { toFun := fun f => ⟨fun g => (chi x g)⁻¹ • f.1 g, fun g g' => by
        show (chi x (Subgroup.inclusion h g * g'))⁻¹ • f.1 _ = ρ g ((chi x g')⁻¹ • f.1 g')
        rw [f.2 g g', show tw x ρ g = chi x g • ρ g from rfl, chi_mul, hin, LinearMap.smul_apply, map_smul, smul_smul,
          mul_inv, mul_comm (chi x g)⁻¹, mul_assoc, inv_mul_cancel₀ (chi_ne x g), mul_one]⟩
      map_add' := fun f f' => by ext g; simp [smul_add]
      map_smul' := fun c f => by ext g; simp [smul_comm c (chi x g)⁻¹] }
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofLinearMap a b ?_ ?_) fun g => ?_⟩
  · ext f g
    exact smul_inv_smul₀ (chi_ne x g) _
  · ext f g
    exact inv_smul_smul₀ (chi_ne x g) _
  · ext f g'
    show chi x g' • (chi x g • f.1 (g' * g)) = chi x (g' * g) • f.1 (g' * g)
    rw [smul_smul, chi_mul]

theorem sum_tw {ι : Type} [Fintype ι] {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ ρ' : ∀ i, Representation ℂ Δ (U i)) (x : ℝ) (h : ∀ i, ρ' i = tw x (ρ i)) :
    Representation.directSum ρ' = tw x (Representation.directSum ρ) := by
  obtain rfl : ρ' = fun i => tw x (ρ i) := funext h
  refine MonoidHom.ext fun g => ?_
  refine DirectSum.linearMap_ext _ fun i => ?_
  ext v
  simp [Representation.directSum, tw, DirectSum.lmap_lof]

end inf

theorem equiv_tw {Δ : Subgroup ℍˣ} {V U : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid U] [Module ℂ U]
    {ρ : Representation ℂ Δ V} {ρ' : Representation ℂ Δ U} (x : ℝ) (e : ρ.Equiv ρ') : Nonempty ((tw x ρ).Equiv (tw x ρ')) :=
  ⟨Representation.Equiv.mk e.toLinearEquiv fun g => LinearMap.ext fun v => by
    show e.toLinearEquiv (chi x g • ρ g v) = chi x g • ρ' g (e.toLinearEquiv v)
    rw [map_smul]
    exact congrArg _ (LinearMap.congr_fun (e.isIntertwining' g) v)⟩

theorem equiv_sum {Δ : Subgroup ℍˣ} {ι : Type} {U U' : ι → Type} [∀ i, AddCommMonoid (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommMonoid (U' i)] [∀ i, Module ℂ (U' i)] (ρ : ∀ i, Representation ℂ Δ (U i))
    (ρ' : ∀ i, Representation ℂ Δ (U' i)) (h : ∀ i, Nonempty ((ρ i).Equiv (ρ' i))) :
    Nonempty ((Representation.directSum ρ).Equiv (Representation.directSum ρ')) := by
  let e := fun i => (h i).some
  refine ⟨Representation.Equiv.mk (DFinsupp.mapRange.linearEquiv fun i => (e i).toLinearEquiv) fun g => ?_⟩
  refine LinearMap.ext fun v => DFinsupp.ext fun i => ?_
  exact LinearMap.congr_fun ((e i).isIntertwining' g) (v i)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_twFam {n l : ℕ} {φ : AutomorphicRepresentation.Fam K n} {ψ : AutomorphicRepresentation.Fam F l} (x : ℝ) (h : φ.Ind ψ) :
    (twFam x φ).Ind (twFam x ψ) := by
  refine ⟨fun v _ e he => isInd_norm_twist e (x : ℂ) (h.1 v e he), fun τ t ht hm => ?_⟩
  obtain ⟨e⟩ := h.2 τ t ht hm
  obtain ⟨e1⟩ := equiv_tw x e
  rw [← sum_tw _ (fun w => tw x (Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (ht w))) (φ.inf (t w)))) x
    (fun w => rfl)] at e1
  obtain ⟨e2⟩ := equiv_sum _ _ fun w => coind_tw (ArchimedeanLanglandsParameter.W_le (ht w)) (φ.inf (t w)) x
  exact ⟨e1.trans e2⟩

theorem res_twFam {n : ℕ} {φ : AutomorphicRepresentation.Fam F n} {ψ : AutomorphicRepresentation.Fam K n} (x : ℝ) (h : φ.Res ψ) :
    (twFam x φ).Res (twFam x ψ) := by
  refine ⟨fun v w e he => isRes_norm_twist e (x : ℂ) (h.1 v w e he), fun τ => ?_⟩
  obtain ⟨e⟩ := h.2 τ
  exact equiv_tw x e

end ArtinGaloisProofs.TwistedParameterFamily
