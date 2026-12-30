import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.ArchimedeanExactness.FrobeniusMatching
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.GaloisRepresentations
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.Basic
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.TrivialityCriterion
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.AbsoluteValueCharacter
open CharactersWithLocalConditions (Fld Zb Gal Qb IsFrob Ine)
open WeilDeligneDictionary (IsGaloisRepTransport ptOf)
open LocalCorrespondence (lf)
open AutomorphicRepresentation (Rep Fam)

theorem one_val {A : Matrix (Fin 1) (Fin 1) ℂ} {c : ℂ} (h : A.charpoly.roots = {c}) : A.det = c := by
  have e : A.charpoly = Polynomial.X - Polynomial.C (A 0 0) := by
    simp [Matrix.charpoly, Matrix.charmatrix]
  rw [e, Polynomial.roots_X_sub_C] at h
  rw [Matrix.det_fin_one]
  simpa using h

theorem inv_mul_mem_inertia_of_isFrobenius {k : Fld} [NumberField k] {P : Ideal Zb} [P.IsMaximal] {a b : CharactersWithLocalConditions.G} (ha : IsFrob k P a)
    (hb : IsFrob k P b) : a⁻¹ * b ∈ Ine P ⊓ Gal k := by
  refine Subgroup.mem_inf.2 ⟨CharactersWithLocalConditions.mem_Ine.2 fun x => ?_, (Gal k).mul_mem ((Gal k).inv_mem ha.1) hb.1⟩
  rw [← CharactersWithLocalConditions.smul_mem_iff_of_Dec (CharactersWithLocalConditions.frob_Dec ha), smul_sub, smul_smul, mul_inv_cancel_left]
  have := sub_mem (hb.2 x) (ha.2 x)
  simpa using this

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

theorem loc_val {σ : k ≃+* F} {j : AlgebraicClosure F ≃+* Qb} {r : Gal(AlgebraicClosure F/F) →* GL (Fin 1) ℂ}
    {R : Gal k →* WeilDeligneTheory.Mat 1 ℂ} (hM : IsGaloisRepTransport σ j r R)
    (up : ∀ g : Gal k, ∃ g' : Gal(AlgebraicClosure F/F), ∀ z, j (g' z) = g.1 (j z))
    {φ : Fam F 1} (hφ : φ.Gal r) (v : RamanujanSelberg.Pl F) (M : LocalCorrespondence.LocalFieldModel (lf v)) (h : M.pt = ptOf σ v) (hE : WeilDeligneDictionary.Ext' σ M)
    (g : Gal k) (hw : (g : CharactersWithLocalConditions.G) ∈ (ptOf σ v).W) (hd : WeilDeligneTheory.deg (ptOf σ v).k (ptOf σ v).P g = -1) {c : ℂ}
    (hc : ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 → ((φ.fin v).ρ Φ).charpoly.roots = {c}) : (R g).det = c := by
  have hw' : (g : CharactersWithLocalConditions.G) ∈ M.pt.W := h ▸ hw
  have hd' : WeilDeligneTheory.deg M.pt.k M.pt.P g = -1 := by rw [h]; exact hd
  let Φ : (lf v).W := M.θ.symm ⟨g, hw'⟩
  have eθ : ((M.θ Φ : M.pt.W) : CharactersWithLocalConditions.G) = g := by simp [Φ]
  have dΦ : LocalCorrespondence.LF.deg Φ = -1 := by
    rw [← M.deg Φ, eθ]; exact hd'
  have hk : M.pt.k = k := congrArg WeilDeligneTheory.Pt.k h
  obtain ⟨g', hg'⟩ := up g
  let ι : AlgebraicClosure F →+* (lf v).Kb := M.ι.comp (j : AlgebraicClosure F →+* Qb)
  have hι : ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a) := fun a => by
    let b : k := σ.symm a
    have e1 : j (algebraMap F _ a) = (b : Qb) := by
      have := hM.1 b
      rwa [show σ b = a from σ.apply_symm_apply a] at this
    let a' : M.pt.k := ⟨b, hk ▸ b.2⟩
    have e2 := M.alg a'
    rw [hE a' b rfl, show σ b = a from σ.apply_symm_apply a] at e2
    change M.ι (j _) = _
    rw [e1]
    exact e2
  obtain ⟨-, X, hX⟩ := hφ.1 v ι hι
  have e := hX Φ g' fun z => by
    change M.ι (j (g' z)) = Φ.1.1 (M.ι (j z))
    rw [hg', ← M.eq, eθ]
  have e2 := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at e2
  have hX0 : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
  have e3 := mul_left_cancel₀ hX0 e2
  rw [hM.2 g g' hg', ← e3]
  exact one_val (hc Φ dΦ)
end CompletedLFunctionTheory.AbsoluteValueCharacter
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.AbsoluteValueCharacter
open CharactersWithLocalConditions (Fld Zb Gal Qb IsFrob Ine)
open WeilDeligneDictionary (IsGaloisRepTransport ptOf)
open LocalCorrespondence (lf)
open AutomorphicRepresentation (Rep Fam)
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

theorem two_le' (v : RamanujanSelberg.Pl F) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

theorem norm_mem (P : Ideal Zb) (u : HeightOneSpectrum (𝓞 k)) (h : P.under (𝓞 k) = u.asIdeal) :
    ((Ideal.absNorm u.asIdeal : ℕ) : Zb) ∈ P := by
  have h1 : ((Ideal.absNorm u.asIdeal : ℕ) : 𝓞 k) ∈ P.under (𝓞 k) := by
    rw [h]; exact Ideal.absNorm_mem _
  have h2 := Ideal.mem_comap.1 h1
  simpa using h2

theorem step {σ : k ≃+* F} {j : AlgebraicClosure F ≃+* Qb} {r : Gal(AlgebraicClosure F/F) →* GL (Fin 1) ℂ}
    {R : Gal k →* WeilDeligneTheory.Mat 1 ℂ} (hM : IsGaloisRepTransport σ j r R)
    (up : ∀ g : Gal k, ∃ g' : Gal(AlgebraicClosure F/F), ∀ z, j (g' z) = g.1 (j z))
    {φ : Fam F 1} (hφ : φ.Gal r) {t : ℝ}
    (hG : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 →
      ((φ.fin v).ρ Φ).charpoly.roots = {((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ ((t : ℂ) * I)})
    (E : Fld) (fd : FiniteDimensional ℚ E) (hE : CharactersWithLocalConditions.GalOver k E) (hR : ∀ g : Gal k, (g : CharactersWithLocalConditions.G) ∈ Gal E → R g = 1)
    (g : Gal k) (B₀ : Finset ℕ) (hB₀ : ∀ p ∈ B₀, p.Prime) :
    ∃ q p : ℕ, 2 ≤ q ∧ p.Prime ∧ p ∣ q ∧ p ∉ B₀ ∧ (R g).det = (q : ℂ) ^ (-((t : ℂ) * I)) := by
  have fin := Filter.eventually_cofinite.1 hG
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.off_place (F := k) (fin.toFinset.image (AutomorphicRepresentationsGL.plE σ))
  obtain ⟨P, hP, hPB, hin, φ₀, hφ₀, hg⟩ := (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) k E fd hE g g.2 (B.filter Nat.Prime ∪ B₀) (by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact (Finset.mem_filter.1 h).2
    · exact hB₀ p h)
  have off := hB P hP fun p hp pp => hPB p (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, pp⟩))
  let x := PolarisedDeformation.pt k P hP
  obtain ⟨v, e⟩ := (AutomorphicRepresentationsGL.plE σ).surjective x.v
  have hv : ¬ ¬ _ := fun c => off (Finset.mem_image.2 ⟨v, fin.mem_toFinset.2 c, e⟩)
  have good := not_not.1 hv
  obtain ⟨M, m1, m2⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
  have un : (ptOf σ v).P.under (𝓞 k) = P.under (𝓞 k) := by
    have a1 : (ptOf σ v).P.under (𝓞 k) = (AutomorphicRepresentationsGL.plE σ v).asIdeal := (ptOf σ v).ov
    have a2 : P.under (𝓞 k) = x.v.asIdeal := x.ov
    rw [a1, a2, e]
  have := (ptOf σ v).max
  have := hP
  obtain ⟨s, hs, hsP⟩ := CharactersWithLocalConditions.trans_primes k (ptOf σ v).P P un
  obtain ⟨p1, p2, -⟩ := WeilDeligneTheory.weil.phi x
  have p1' : WeilDeligneTheory.Phi k P ∈ WeilDeligneTheory.WW k ((s • (ptOf σ v).P : Ideal Zb)) := by rw [← hsP]; exact p1
  have p2' : WeilDeligneTheory.deg k ((s • (ptOf σ v).P : Ideal Zb)) (WeilDeligneTheory.Phi k P) = -1 := by rw [← hsP]; exact p2
  obtain ⟨c1, c2⟩ := WeilDeligneTheory.weil.conj (ptOf σ v) s (WeilDeligneTheory.Phi k P) hs
  have mG : WeilDeligneTheory.Phi k P ∈ Gal k := WeilDeligneDictionary.GaloisRepresentationFamily.WW_le_galoisGroup p1
  let g₁ : Gal k := ⟨WeilDeligneTheory.Phi k P, mG⟩
  let S : Gal k := ⟨s, hs⟩
  have val := loc_val hM up hφ v M m1 m2 (S⁻¹ * g₁ * S) (c1.1 p1') (by
    have := c2.symm.trans p2'
    exact this) good
  let χ : Gal k →* ℂ := (Matrix.detMonoidHom).comp R
  have hχ : ∀ y, χ y = (R y).det := fun _ => rfl
  have a1 : χ (S⁻¹ * g₁ * S) = χ g₁ := by
    have : χ S⁻¹ * χ S = 1 := by rw [← map_mul]; simp
    rw [map_mul, map_mul, mul_comm (χ S⁻¹), mul_assoc, this, mul_one]
  have a2 : χ g₁⁻¹ * χ g₁ = 1 := by rw [← map_mul]; simp
  have hF : IsFrob k P (WeilDeligneTheory.Phi k P)⁻¹ := by
    have i : WeilDeligneTheory.deg k P ((WeilDeligneTheory.Phi k P) ^ (-1 : ℤ)) = -1 * WeilDeligneTheory.deg k P (WeilDeligneTheory.Phi k P) := SolubleTowers.FrobeniusMatching.deg_zpow P hP p1 (-1)
    have p2k : WeilDeligneTheory.deg k P (WeilDeligneTheory.Phi k P) = -1 := p2
    have m : (WeilDeligneTheory.Phi k P)⁻¹ ∈ WeilDeligneTheory.WW k P := inv_mem p1
    refine ((WeilDeligneTheory.weil.ker x _ m).2).1 ?_
    have : WeilDeligneTheory.deg k P (WeilDeligneTheory.Phi k P)⁻¹ = 1 := by
      rw [zpow_neg_one, p2k] at i
      simpa using i
    exact this
  have b0 := inv_mul_mem_inertia_of_isFrobenius hφ₀ hF
  let a : Gal k := ⟨φ₀, hφ₀.1⟩
  have b1 : χ (a⁻¹ * g₁⁻¹) = 1 := by
    rw [hχ, hR (a⁻¹ * g₁⁻¹) (hin b0)]; simp
  have b2 : χ (a⁻¹ * g) = 1 := by
    rw [hχ, hR (a⁻¹ * g) hg]; simp
  have b3 : χ g = χ g₁⁻¹ := by
    rw [map_mul] at b1 b2
    have n : χ a⁻¹ ≠ 0 := left_ne_zero_of_mul_eq_one b1
    exact mul_left_cancel₀ n (b2.trans b1.symm)
  have q0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := two_le' v; omega)
  have eN : Ideal.absNorm v.asIdeal = Ideal.absNorm x.v.asIdeal := by
    rw [ArchimedeanWeilGroup.FrobeniusMatchingOnModel.norm_eq σ x.v v e, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have hq : ((Ideal.absNorm v.asIdeal : ℕ) : Zb) ∈ P := by
    rw [eN]
    exact norm_mem P x.v x.ov
  obtain ⟨p, hp, hd, hpP⟩ := ArtinSatoTate.UnramifiedEulerFactors.prime_of_mem hP.isPrime (by have := two_le' v; omega) hq
  refine ⟨_, p, two_le' v, hp, hd, fun hb => hPB p (Finset.mem_union_right _ hb) hpP, ?_⟩
  have c0 : χ g₁ = _ := a1.symm.trans val
  rw [← hχ, b3, cpow_neg, ← c0]
  exact eq_inv_of_mul_eq_one_left a2
end CompletedLFunctionTheory.AbsoluteValueCharacter
namespace CompletedLFunctionTheory
open CompletedLFunctionResults AutomorphicRepresentation LocalCorrespondence
theorem galAbs : GalAbs := by
  intro SL a ε rec hL F _ _ N ρ π φ t hc hR hφ hA
  have := TransferCuspidality.SatakeFamilyIdentities.inf_places (F := F)
  obtain ⟨v, hv⟩ := hA.exists
  obtain rfl : N = 1 := by
    have := hv.1
    simpa [CompletedLFunctionResults.contra] using this.symm
  have hG : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 →
      ((φ.fin v).ρ Φ).charpoly.roots = {((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ ((t : ℂ) * I)} := hA.mono fun v hv Φ hd => by
    rw [(SL a ε rec hL F 1 π φ hR.1 v).2 _ hv Φ hd]
    simp [CompletedLFunctionResults.contra, RamanujanSelberg.q]
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨j, R, hM, hRc, ⟨E, _, hkE, hE⟩, up, down, -, -⟩ := WeilDeligneDictionary.galEx k F σ 1 ρ hc
  have hGal : CharactersWithLocalConditions.GalOver k E := ⟨hkE, fun g hg h hh => by
    have h' : h ∈ CharactersWithLocalConditions.Gal k := CharactersWithLocalConditions.Gal_anti hkE hh
    have e1 : R ⟨h, h'⟩ = 1 := (hE ⟨h, h'⟩).1 hh
    have e2 := (hE (⟨g, hg⟩ * ⟨h, h'⟩ * ⟨g, hg⟩⁻¹)).2 (by rw [map_mul, map_mul, e1, mul_one, ← map_mul]; simp)
    exact e2⟩
  have S := AbsoluteValueCharacter.step hM up hφ hG E NumberField.to_finiteDimensional hGal (fun g hg => (hE g).1 hg)
  have r1 : (R 1).det = 1 := by simp
  obtain ⟨q₁, p₁, a₁, -, -, -, c₁⟩ := S 1 ∅ (by simp)
  obtain ⟨q₂, p₂, a₂, pp, pd, pB, c₂⟩ := S 1 q₁.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have ht : t = 0 := ArtinSatoTate.UnramifiedEulerFactors.t_zero a₁ a₂ pp pd
    (fun hd => pB (Nat.mem_primeFactors.2 ⟨pp, hd, by omega⟩)) (c₁.symm.trans r1) (c₂.symm.trans r1)
  subst ht
  refine MonoidHom.ext fun g' => Units.ext ?_
  obtain ⟨g, hg⟩ := down g'
  obtain ⟨q, p, a, -, -, -, c⟩ := S g ∅ (by simp)
  have e := hM.2 g g' hg
  change (ρ g').val = (1 : Matrix (Fin 1) (Fin 1) ℂ)
  rw [← e]
  simp only [ofReal_zero, zero_mul, neg_zero, cpow_zero, Matrix.det_fin_one] at c
  refine Matrix.ext fun i l => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : l = 0 := Subsingleton.elim _ _
  simpa using c
end CompletedLFunctionTheory
end
end
