import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RankTwoUnitaryDatum
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ClassGroupChebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
section
open scoped Matrix Classical NumberField
open IsDedekindDomain TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting.HeckeLocalTransport
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : HeightOneSpectrum (𝓞 K)}
  {w : HeightOneSpectrum (𝓞 L)}

def gm (e : Fv v ≃+* Fv w) : Gv v 2 ≃* Gv w 2 where
  toFun := Matrix.GeneralLinearGroup.map e.toRingHom
  invFun := Matrix.GeneralLinearGroup.map e.symm.toRingHom
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  map_mul' := map_mul _

lemma gm_val (e : Fv v ≃+* Fv w) (g : Gv v 2) (i j) : (gm e g).val i j = e (g.val i j) := rfl

lemma map_mem_maximalCompact (e : Fv v ≃+* Fv w) (he : ∀ x, Valued.v (e x) = Valued.v x) {g : Gv v 2} (hg : g ∈ Kx v 2) :
    gm e g ∈ Kx w 2 := by
  refine Subgroup.closure_induction (p := fun g _ => gm e g ∈ Kx w 2) (fun g hg => Subgroup.subset_closure ?_)
    (by rw [map_one]; exact one_mem _) (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2)
    (fun _ _ h => by rw [map_inv]; exact inv_mem h) hg
  refine ⟨fun i j => ⟨by rw [gm_val, he]; exact (hg.1 i j).1, ?_⟩, fun i j h => absurd h (lt_irrefl 0)⟩
  rw [← map_inv, gm_val, he]; exact (hg.1 i j).2

lemma map_mem_maximalCompact_iff (e : Fv v ≃+* Fv w) (he : ∀ x, Valued.v (e x) = Valued.v x) (g : Gv v 2) :
    gm e g ∈ Kx w 2 ↔ g ∈ Kx v 2 := by
  refine ⟨fun h => ?_, map_mem_maximalCompact e he⟩
  have := map_mem_maximalCompact e.symm (fun x => by rw [← he, e.apply_symm_apply]) h
  rwa [show gm e.symm (gm e g) = g from (gm e).symm_apply_apply g] at this

lemma reps_map (e : Fv v ≃+* Fv w) (he : ∀ x, Valued.v (e x) = Valued.v x) {t : Gv v 2} {X : Finset (Gv v 2)}
    (hX : IwahoriCharacters.Reps (Kx v 2) t X) : IwahoriCharacters.Reps (Kx w 2) (gm e t) (X.map (gm e).toEquiv.toEmbedding) := by
  have key : ∀ x u, (gm e t)⁻¹ * ((gm e x)⁻¹ * u) * gm e t = gm e (t⁻¹ * (x⁻¹ * (gm e).symm u) * t) := by
    intro x u; simp [map_mul, map_inv]
  refine ⟨fun x' hx' => ?_, fun u hu => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
    exact (map_mem_maximalCompact_iff e he x).2 (hX.1 x hx)
  obtain ⟨x, ⟨hx, hxu⟩, hu'⟩ := hX.2 ((gm e).symm u) (by rw [← map_mem_maximalCompact_iff e he, MulEquiv.apply_symm_apply]; exact hu)
  refine ⟨gm e x, ⟨Finset.mem_map_of_mem _ hx, by rw [key, map_mem_maximalCompact_iff e he]; exact hxu⟩, fun y ⟨hy, hyu⟩ => ?_⟩
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hy
  change (gm e t)⁻¹ * ((gm e x')⁻¹ * u) * gm e t ∈ Kx w 2 at hyu
  rw [key, map_mem_maximalCompact_iff e he] at hyu
  show gm e x' = gm e x
  exact congrArg (gm e) (hu' x' ⟨hx', hyu⟩ : x' = x)

lemma map_diagonalPowerOnSet (e : Fv v ≃+* Fv w) (ϖ : (Fv v)ˣ) (S : Finset (Fin 2)) :
    gm e (diagonalPowerOnSet ϖ S) = diagonalPowerOnSet (Units.map e.toRingHom.toMonoidHom ϖ) S := by
  ext i j
  rw [gm_val]
  simp only [diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem hk (ε : Fv v ≃+* Fv w) (M : Type) [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gv w 2) M)
    (ϖ : (Fv v)ˣ) (hε : ∀ x, Valued.v (ε x) = Valued.v x) (m : M) (hm : m ∈ Iso ρ (Kx w 2) 1) :
    hkR ρ (Kx w 2) (Kx w 2) 1 (diagonalPowerOnSet (Units.map ε.toRingHom.toMonoidHom ϖ) (firstS 2 1)) m =
      hkR (ρ.comp (Matrix.GeneralLinearGroup.map ε.toRingHom)) (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) m := by
  have c1 : ∀ {F : Type} [Field F] [NumberField F] {u : HeightOneSpectrum (𝓞 F)},
      IwahoriCharacters.ChI (Kx u 2) (1 : Gv u 2 → ℂ) := ⟨rfl, fun _ _ _ _ => (mul_one 1).symm⟩
  obtain ⟨X, hX, -⟩ := DoubleCosetRepresentatives₅.reps_exist (le_refl (Kx v 2)) (ParahoricHeckeTheory.fin_idx _ _ (diagonalPowerOnSet ϖ (firstS 2 1)))
    (fun u hu => ⟨u, hu, by simp⟩)
  have hmv : m ∈ Iso (ρ.comp (Matrix.GeneralLinearGroup.map ε.toRingHom)) (Kx v 2) 1 :=
    (IwahoriCharacters.mem_Iso _).2 fun u hu => (IwahoriCharacters.mem_Iso ρ).1 hm (gm ε u) ((map_mem_maximalCompact_iff ε hε u).2 hu)
  rw [← map_diagonalPowerOnSet, IwahoriCharacters.heckeOp_eq_sum_reps _ c1 (fun _ _ _ => rfl) (reps_map ε hε hX) hm,
    IwahoriCharacters.heckeOp_eq_sum_reps _ c1 (fun _ _ _ => rfl) hX hmv, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.one_apply, one_smul]
  show ρ (gm ε x * gm ε _) m = ρ (gm ε (x * _)) m
  rw [← map_mul (gm ε)]
end RankTwoModularityLifting.HeckeLocalTransport
end
end
section
open scoped NumberField
open CharactersWithLocalConditions NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryAdelicDecomposition
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L]
theorem tr_of (F : Fld) [NumberField F] (e : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L = F) : IsTotallyReal F := by
  subst e; infer_instance
theorem fr_of (F : Fld) [NumberField F] [Algebra F L] (e : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L = F) : Module.finrank F L = 2 := by
  subst e
  have e := Subgroup.relIndex_mul_index (Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L))
  rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two, WeilDeligneTheory.gal_index, WeilDeligneTheory.gal_index] at e
  have := Module.finrank_mul_finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) L
  have hp : 0 < Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) := Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_left hp (by rw [this, ← e, mul_comm])
theorem kl_facts (h : IsChainCMExtension K L) : IsTotallyReal K ∧ Module.finrank K L = 2 ∧ UnitarySimilitudeShimura.Unr L :=
  ⟨tr_of K ((PolarisedDeformation.kb.maximalReal_eq_maximalReal L).trans h.kp), fr_of K ((PolarisedDeformation.kb.maximalReal_eq_maximalReal L).trans h.kp), (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L h.fd).1⟩
end UnitaryAdelicDecomposition
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
open NumberField (IsCMField)

noncomputable section
namespace RankTwoModularityLifting
def PlacesUnder (K : Fld) (U : Set (Ideal Zb)) : Set (TameTaylorWilesSystems.Pl K) := {v | ∃ P ∈ U, Ov v P}
structure Cv {K L : Fld} (V : Set (TameTaylorWilesSystems.Pl K)) (S : Finset (TameTaylorWilesSystems.Pl L)) : Prop where
  gd : ∀ w ∈ S, Gd (PolarisedDeformation.kp L) ∅ w
  ap : ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → Apart (PolarisedDeformation.kp L) w w'
  dn : ∀ w ∈ S, ∀ (v : TameTaylorWilesSystems.Pl K) P, Ov w P → Ov v P → v ∈ V
  up : ∀ v ∈ V, ∃ w ∈ S, ∃ P, Ov w P ∧ Ov v P
section
variable {a : ℕ} {K : Fld} [NumberField K] (𝒰 : DefiniteUnitaryDatum₂ a K)
def IsSphericalHeckeEigenform (Φ : 𝒰.Γ → ℂ) (w : TameTaylorWilesSystems.Pl K) (t : ℂ) : Prop := ∀ ϖ, Unif ϖ →
  hkR (tr 𝒰.D w) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) Φ = t • Φ
def Fr (S : Finset (TameTaylorWilesSystems.Pl K)) (w : TameTaylorWilesSystems.Pl K) : Prop := Gd (PolarisedDeformation.kp K) ∅ w ∧ ∀ w' ∈ S, Apart (PolarisedDeformation.kp K) w w'
end
namespace T
def SoftOf : Prop := QuaternionJacquetLanglands.FormsAdmissibleSemisimple → QuaternionJacquetLanglands.FlG → ∀ (K : Fld) [NumberField K] (Q : Quat K), TR K → Soft Q
def D1 : Prop := BaseChangeAndInduction.Glob → QuaternionJacquetLanglands.GL2ToQuaternionTransfer → ∀ (K : Fld) [NumberField K] (Q : Quat K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)), TR K →
  1 < Module.finrank ℚ K → Soft Q → (PlacesUnder K U).Finite → (∀ P ∈ U, ∀ g ∈ Gal K, g • P ∈ U) → TotallyRealModularity.Lev U π →
  ∃ f, f ≠ 0 ∧ IsQuaternionicFormOfLevel Q (PlacesUnder K U) f ∧ ∀ P hP, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π P hP).coeff 1)
def D2 : Prop := BaseChangeAndInduction.Glob → TotallyRealModularity.CentralCharacterFromSatake → QuaternionJacquetLanglands.QuaternionToGL2Transfer → QuaternionJacquetLanglands.One → ∀ (K : Fld) [NumberField K] (Q : Quat K) (U : Set (Ideal Zb)) (f : FiniteAdelicGL2 K → ℂ), TR K →
  1 < Module.finrank ℚ K → Soft Q → (PlacesUnder K U).Finite → (∀ P ∈ U, P.IsMaximal ∧ ∀ g ∈ Gal K, g • P ∈ U) →
  f ≠ 0 → IsQuaternionicFormOfLevel Q (PlacesUnder K U) f →
  (∃ π : Cusp K (Fin 2), TotallyRealModularity.Lev U π ∧ ∀ P hP t, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) t →
    TotallyRealModularity.hp2 π P hP = X ^ 2 - C t * X + C (GaloisComparison.qq K P : ℂ)) ∨
  ∀ P hP t, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) t → t ^ 2 = ((GaloisComparison.qq K P : ℂ) + 1) ^ 2
def Loci : Prop := (ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C) (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P,
  Dec Q C → Ov w P → Ov v P → Gd (PolarisedDeformation.kp L) ∅ w → ∃ ε : Fv v ≃+* Fv w, (∀ x, Valued.v (ε x) = Valued.v x) ∧
    (∀ y : FiniteAdeles₄ K, UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L y w = ε (y v)) ∧ ∀ h : Gv v 2, ∃ z,
      (𝒟.D.i w (Matrix.GeneralLinearGroup.map ε.toRingHom h)).1 = bc K L (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v h) * sc z) ∧
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (ε : Fv v ≃+* Fv w) (M : Type) [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ (Gv w 2) M) (ϖ : (Fv v)ˣ), (∀ x, Valued.v (ε x) = Valued.v x) → ∀ m ∈ Iso ρ (Kx w 2) 1,
      hkR ρ (Kx w 2) (Kx w 2) 1 (diagonalPowerOnSet (Units.map ε.toRingHom.toMonoidHom ϖ) (firstS 2 1)) m =
      hkR (ρ.comp (Matrix.GeneralLinearGroup.map ε.toRingHom)) (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) m
def U1 : Prop := ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C) (V : Set (TameTaylorWilesSystems.Pl K))
  (S : Finset (TameTaylorWilesSystems.Pl L)) (f : FiniteAdelicGL2 K → ℂ), Dec Q C → Cv V S → IsQuaternionicFormOfLevel Q V f → ∃ Φ : U2 C → ℂ,
    (∀ (g : U2 C) d z, g.1 = bc K L d * sc z → Φ g = f d) ∧ Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU C) S (iwahoriLevelType L 2) 1 ∧
    ∀ (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P t, Ov w P → Ov v P → Fr S w → IsHeckeEigenform₃ f v t → IsSphericalHeckeEigenform 𝒟.uc Φ w t
def U2' : Prop := ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (f : FiniteAdelicGL2 K → ℂ), Dec Q C → f ≠ 0 →
  (∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x) → (∀ (g : U2 C) d z, g.1 = bc K L d * sc z → f d = 0) →
  ∀ (v : TameTaylorWilesSystems.Pl K) P t, Ov v P → ¬ PolarisedDeformation.Spl L P → IsHeckeEigenform₃ f v t → t = 0
def U3 : Prop := ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C) (V : Set (TameTaylorWilesSystems.Pl K))
  (S : Finset (TameTaylorWilesSystems.Pl L)) (Φ : U2 C → ℂ), Dec Q C → Cv V S → Φ ≠ 0 → Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU C) S (iwahoriLevelType L 2) 1 →
  (∀ (g c : U2 C) z, c.1 = sc z → Φ (g * c) = Φ g) → ∃ f, f ≠ 0 ∧ IsQuaternionicFormOfLevel Q V f ∧
    ∀ (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P t, Ov w P → Ov v P → Fr S w → IsSphericalHeckeEigenform 𝒟.uc Φ w t → IsHeckeEigenform₃ f v t
def U4 : Prop := ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C) (S : Finset (TameTaylorWilesSystems.Pl L))
  (Φ : U2 C → ℂ) (B : Finset ℕ), Dec Q C → Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU C) S (iwahoriLevelType L 2) 1 →
  (∀ (w : TameTaylorWilesSystems.Pl L) P ϖ, Ov w P → Off B P → Gd (PolarisedDeformation.kp L) ∅ w → Unif ϖ → tr 𝒟.D w (diagonalPowerOnSet ϖ Finset.univ) Φ = Φ) →
  ∀ (g c : U2 C) z, c.1 = sc z → Φ (g * c) = Φ g
def Pick : Prop := ∀ (a l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒰 : DefiniteUnitaryDatum₂ a K)
  (r : 𝒰.X → Rep a (Ol l)) S b (χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ), Adm (PolarisedDeformation.kp K) ∅ S b χ →
  (∀ w, Fr S w → ParahoricCharacterForms 𝒰.D 𝒰.Δ S b χ ≤ Iso (tr 𝒰.D w) (Kx w a) 1) ∧
  (IsGal 𝒰 ι r → (∀ w ∈ S, ∀ P, Ov w P → (l : Zb) ∉ P) → ∀ Φ ∈ ParahoricCharacterForms 𝒰.D 𝒰.Δ S b χ, Φ ≠ 0 →
    ∃ x, 𝒰.OccursAtLevel₃ S b χ x ∧ ∀ w P φ t, Fr S w → Ov w P → (l : Zb) ∉ P → IsFrob K P φ → IsSphericalHeckeEigenform 𝒰 Φ w t →
      ι (gen (r x) φ⁻¹).val.trace = t)
def CgOf : Prop := ∀ (a l : ℕ) [Fact l.Prime] (F L : Fld) [NumberField L] (r s : Rep a (Ol l)) (B : Finset ℕ),
  PolarisedDeformation.CM F L → IsRep (Gal L) r → IsRep (Gal L) s → (∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd F ∅ w → Ov w P → Off B P → IsFrob L P φ →
    (red r φ⁻¹).val.trace = (red s φ⁻¹).val.trace) → HasSameResidualTraces L (red s) r
def BigNotEisensteinNotInduced : Prop := ∀ (l : ℕ) [Fact l.Prime] (F L : Fld) [NumberField F] [NumberField L] (R : Rep 2 (Ol l)) (B : Finset ℕ),
  PolarisedDeformation.CM F L → l ≠ 2 → IsRep (Gal F) R → (∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) →
  Irr (Gal L ⊓ Gal (cyc l)) (red R) →
  (¬ ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd F ∅ w → Ov w P → Off B P → IsFrob L P φ →
    (gen R φ⁻¹).val.trace ^ 2 = ((GaloisComparison.qq L P : Ql l) + 1) ^ 2) ∧
  ¬ ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B P → ¬ loc F P ≤ Gal L → IsFrob F P φ → (red R φ⁻¹).val.trace = 0
def CompositumCMProperties : Prop := ∀ (K E₀ L : Fld) [NumberField K] [NumberField L], L = K ⊔ E₀ → TotallyRealModularity.IsAdmissibleBasePair K E₀ →
  PolarisedDeformation.CM K L ∧ 1 < Module.finrank ℚ K ∧
  (∀ P : Ideal Zb, P.IsMaximal → (PolarisedDeformation.Spl L P ↔ loc K P ≤ Gal E₀) ∧ (PolarisedDeformation.Spl L P →
    GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧ ∀ φ, IsFrob L P φ ↔ IsFrob K P φ)) ∧
  (∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P)) ∧
  ∀ (U : Set (Ideal Zb)) (l₀ : ℕ), TotallyRealModularity.IsAuxiliaryLevelSet l₀ K E₀ U → (PlacesUnder K U).Finite ∧ ∃ S : Finset (TameTaylorWilesSystems.Pl L), Cv (PlacesUnder K U) S ∧
    (∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (R : Rep 2 (Ol l)), TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U → TotallyRealModularity.ModularityLiftingTarget K E₀ U R →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → CharactersWithLocalConditions.Dec P ≤ Gal L) → Triv S (red R) ∧ Tgt S R
end T
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryScalarHecke
variable {K L : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}

theorem sc_comm (s : (FiniteAdeles₄ L)ˣ) (x : FiniteAdelicGL2 L) : sc s * x = x * sc s :=
  Units.ext (Matrix.scalar_commute (s : FiniteAdeles₄ L) (fun _ => Commute.all _ _) x.val).eq

theorem mul_sc (d k : FiniteAdelicGL2 K) (z s : (FiniteAdeles₄ L)ˣ) :
    (bc K L d * sc z) * (bc K L k * sc s) = bc K L (d * k) * sc (z * s) := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (sc z), sc_comm z (bc K L k), mul_assoc, mul_assoc]

theorem inv_sc (k : FiniteAdelicGL2 K) (s : (FiniteAdeles₄ L)ˣ) : (bc K L k * sc s)⁻¹ = bc K L k⁻¹ * sc s⁻¹ := by
  rw [mul_inv_rev, ← map_inv sc s, map_inv (bc K L)]; exact sc_comm _ _

structure Hy (Q : Quat K) (C : AdConj L) : Prop where
  u2 : ∀ (d : FiniteAdelicGL2 K) (z : (FiniteAdeles₄ L)ˣ), bc K L d * sc z ∈ U2 C ↔
    QuaternionJacquetLanglands.bcI K L (Matrix.GeneralLinearGroup.det d) * (z * C.u z) = 1
  rat : ∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (z : Lˣ),
    g.1 = bc K L (Q.u d) * sc (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom z)
  nrm : ∀ d : Q.Dˣ, Q.u d ∈ QuaternionJacquetLanglands.NormDeterminantSubgroup K C → ∃ a : L, algebraMap K L (Q.reducedNorm₂ d) = a * star a
  det : ∀ d : Q.Dˣ, (Q.ι d).det = algebraMap K (FiniteAdeles₄ K) (Q.reducedNorm₂ d)

variable (Q C) in
def Good (Φ : U2 C → ℂ) : Prop :=
  (∀ δ ∈ Q.ΔU C, ∀ x, Φ (δ * x) = Φ x) ∧ ∀ (g c : U2 C) z, c.1 = sc z → Φ (g * c) = Φ g

variable (Q C) in
def HasUnitaryFactorization (x : FiniteAdelicGL2 K) : Prop := ∃ (d₀ : Q.Dˣ) (d : FiniteAdelicGL2 K) (g : U2 C) (z : (FiniteAdeles₄ L)ˣ), x = Q.u d₀ * d ∧ g.1 = bc K L d * sc z

variable (Q C) in
def ext (Φ : U2 C → ℂ) (x : FiniteAdelicGL2 K) : ℂ := if h : HasUnitaryFactorization Q C x then Φ h.choose_spec.choose_spec.choose else 0

theorem adeleMap_algebraMap₃ (a : K) : UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L (algebraMap K (FiniteAdeles₄ K) a) = algebraMap L (FiniteAdeles₄ L) (algebraMap K L a) :=
  FiniteAdeleRing.ext _ fun u => (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2 a

theorem gn (H : Hy Q C) {d₀ d₀' : Q.Dˣ} {d d' : FiniteAdelicGL2 K} {z z' : (FiniteAdeles₄ L)ˣ} (e : Q.u d₀ * d = Q.u d₀' * d')
    (m1 : bc K L d * sc z ∈ U2 C) (m2 : bc K L d' * sc z' ∈ U2 C) : Q.u (d₀'⁻¹ * d₀) ∈ QuaternionJacquetLanglands.NormDeterminantSubgroup K C := by
  have e1 := eq_inv_of_mul_eq_one_left ((H.u2 d z).1 m1)
  have e2 := eq_inv_of_mul_eq_one_left ((H.u2 d' z').1 m2)
  have hd : d' = Q.u (d₀'⁻¹ * d₀) * d := by rw [map_mul, map_inv, mul_assoc, e, inv_mul_cancel_left]
  have e3 : Matrix.GeneralLinearGroup.det (Q.u (d₀'⁻¹ * d₀)) =
      Matrix.GeneralLinearGroup.det d' * (Matrix.GeneralLinearGroup.det d)⁻¹ := by
    have h := congrArg Matrix.GeneralLinearGroup.det hd
    rw [map_mul] at h
    rw [h, mul_inv_cancel_right]
  simp only [QuaternionJacquetLanglands.NormDeterminantSubgroup, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨z * z'⁻¹, ?_⟩
  rw [MonoidHom.mul_apply, MonoidHom.id_apply, e3, map_mul (QuaternionJacquetLanglands.bcI K L), map_inv (QuaternionJacquetLanglands.bcI K L), e1, e2, map_mul C.u, map_inv C.u]
  simp only [mul_inv_rev, inv_inv]
  ac_rfl

theorem wd (H : Hy Q C) {Φ : U2 C → ℂ} (hΦ : Good Q C Φ) {d₀ d₀' : Q.Dˣ} {d d' : FiniteAdelicGL2 K} {g g' : U2 C}
    {z z' : (FiniteAdeles₄ L)ˣ} (e : Q.u d₀ * d = Q.u d₀' * d') (hg : g.1 = bc K L d * sc z)
    (hg' : g'.1 = bc K L d' * sc z') : Φ g = Φ g' := by
  obtain ⟨a, ha⟩ := H.nrm _ (gn H e (hg ▸ g.2) (hg' ▸ g'.2))
  set δ := d₀'⁻¹ * d₀
  have hd : d' = Q.u δ * d := by rw [map_mul, map_inv, mul_assoc, e, inv_mul_cancel_left]
  have a0 : a ≠ 0 := by
    rintro rfl
    have h0 : Q.reducedNorm₂ δ.val = 0 := by simpa using ha
    have := QuaternionJacquetLanglands.UAlg.ntA (F := K)
    have := (Matrix.isUnits_det_units (Q.u δ)).ne_zero
    exact this (by rw [show ((Q.u δ : FiniteAdelicGL2 K) : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ K)) = Q.ι δ from rfl, H.det, h0, map_zero])
  set s := Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom (Units.mk0 a a0)⁻¹
  have hγ : bc K L (Q.u δ) * sc s ∈ U2 C := by
    refine (H.u2 _ _).2 (Units.ext ?_)
    have hc : C.c (algebraMap L (FiniteAdeles₄ L) a⁻¹) = algebraMap L (FiniteAdeles₄ L) (star a⁻¹) := C.ext _
    simp only [Units.val_mul, QuaternionJacquetLanglands.bcI, Units.coe_map, MonoidHom.coe_coe, Matrix.GeneralLinearGroup.val_det_apply,
      AdConj.u, s, Units.val_inv_eq_inv_val, Units.val_mk0, RingHom.toMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, Units.val_one]
    rw [show ((Q.u δ : FiniteAdelicGL2 K) : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ K)) = Q.ι δ from rfl, H.det, adeleMap_algebraMap₃, ha, hc, ← map_mul,
      ← map_mul, ← map_one (algebraMap L (FiniteAdeles₄ L))]
    congr 1
    have : star a ≠ 0 := star_ne_zero.2 a0
    rw [star_inv₀]; field_simp
  let γ : U2 C := ⟨_, hγ⟩
  have γΔ : γ ∈ Q.ΔU C := (H.rat γ).2 ⟨δ, (Units.mk0 a a0)⁻¹, rfl⟩
  have hc : ((γ * g)⁻¹ * g').1 = sc ((s * z)⁻¹ * z') := by
    show ((bc K L (Q.u δ) * sc s) * g.1)⁻¹ * g'.1 = _
    rw [hg, hg', hd, mul_sc, map_mul sc _ z', map_inv sc]
    group
  calc Φ g = Φ (γ * g) := (hΦ.1 γ γΔ g).symm
    _ = Φ (γ * g * ((γ * g)⁻¹ * g')) := (hΦ.2 _ _ _ hc).symm
    _ = Φ g' := by rw [mul_inv_cancel_left]

theorem fval (H : Hy Q C) {Φ : U2 C → ℂ} (hΦ : Good Q C Φ) {x : FiniteAdelicGL2 K} {d₀ : Q.Dˣ} {d : FiniteAdelicGL2 K} {g : U2 C}
    {z : (FiniteAdeles₄ L)ˣ} (hx : x = Q.u d₀ * d) (hg : g.1 = bc K L d * sc z) : ext Q C Φ x = Φ g := by
  have h : HasUnitaryFactorization Q C x := ⟨d₀, d, g, z, hx, hg⟩
  rw [ext, dif_pos h]
  obtain ⟨e, e'⟩ := h.choose_spec.choose_spec.choose_spec.choose_spec
  exact wd H hΦ (e.symm.trans hx) e' hg

theorem ext_neg {Φ : U2 C → ℂ} {x : FiniteAdelicGL2 K} (h : ¬ HasUnitaryFactorization Q C x) : ext Q C Φ x = 0 := dif_neg h

theorem good_rightTranslate {Φ : U2 C → ℂ} (hΦ : Good Q C Φ) (κ : U2 C) : Good Q C fun g => Φ (g * κ) :=
  ⟨fun δ hδ x => by simp only [mul_assoc]; exact hΦ.1 δ hδ _, fun g c z hc => by
    have e : g * c * κ = g * κ * c := by
      rw [mul_assoc, mul_assoc]
      exact congrArg (g * ·) (Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, hc, sc_comm]))
    simp only [e]
    exact hΦ.2 _ c z hc⟩

theorem rt (H : Hy Q C) {Φ : U2 C → ℂ} (hΦ : Good Q C Φ) {k : FiniteAdelicGL2 K} {κ : U2 C} {s : (FiniteAdeles₄ L)ˣ}
    (hκ : κ.1 = bc K L k * sc s) (x : FiniteAdelicGL2 K) : ext Q C Φ (x * k) = ext Q C (fun g => Φ (g * κ)) x := by
  by_cases h : HasUnitaryFactorization Q C x
  · obtain ⟨d₀, d, g, z, hx, hg⟩ := h
    rw [fval H (good_rightTranslate hΦ κ) hx hg, fval H hΦ (d := d * k) (g := g * κ) (z := z * s)
      (by rw [hx, mul_assoc]) (by rw [Subgroup.coe_mul, hg, hκ, mul_sc])]
  · rw [ext_neg h, ext_neg]
    rintro ⟨d₀, d, g, z, hx, hg⟩
    refine h ⟨d₀, d * k⁻¹, g * κ⁻¹, z * s⁻¹, by rw [← mul_assoc, ← hx, mul_inv_cancel_right], ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hg, hκ, inv_sc, mul_sc]

theorem ext_Γ (H : Hy Q C) {Φ : U2 C → ℂ} (hΦ : Good Q C Φ) (e : Q.Dˣ) (x : FiniteAdelicGL2 K) :
    ext Q C Φ (Q.u e * x) = ext Q C Φ x := by
  by_cases h : HasUnitaryFactorization Q C x
  · obtain ⟨d₀, d, g, z, hx, hg⟩ := h
    rw [fval H hΦ hx hg, fval H hΦ (d₀ := e * d₀) (by rw [hx, map_mul, mul_assoc]) hg]
  · rw [ext_neg h, ext_neg]
    rintro ⟨d₀, d, g, z, hx, hg⟩
    exact h ⟨e⁻¹ * d₀, d, g, z, by rw [map_mul, map_inv, mul_assoc, ← hx, inv_mul_cancel_left], hg⟩

theorem baseChange_scalar (t : (FiniteAdeles₄ K)ˣ) : bc K L (sc t) = sc (QuaternionJacquetLanglands.bcI K L t) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : i = j <;> simp [QuaternionJacquetLanglands.bc, QuaternionJacquetLanglands.bcI, Matrix.scalar_apply, Matrix.diagonal, h]

theorem ext_sc (H : Hy Q C) {Φ : U2 C → ℂ} (hΦ : Good Q C Φ) (t : (FiniteAdeles₄ K)ˣ) (x : FiniteAdelicGL2 K) :
    ext Q C Φ (x * sc t) = ext Q C Φ x := by
  have := rt H hΦ (k := sc t) (κ := 1) (s := (QuaternionJacquetLanglands.bcI K L t)⁻¹)
    (by rw [baseChange_scalar, ← map_mul, mul_inv_cancel, map_one]; rfl) x
  simpa only [mul_one] using this

theorem ext_ne (hD : Dec Q C) (H : Hy Q C) {Φ : U2 C → ℂ} (hΦ : Good Q C Φ) (h0 : Φ ≠ 0) : ext Q C Φ ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨d, z, e⟩ := hD.all g
  intro h
  exact hg ((fval H hΦ (d₀ := 1) (x := d) (by simp) e).symm.trans (congrFun h d))

variable (Q C) in
def extensionLinearMap : (U2 C → ℂ) →ₗ[ℂ] (FiniteAdelicGL2 K → ℂ) where
  toFun := ext Q C
  map_add' Φ Ψ := funext fun x => by
    by_cases h : HasUnitaryFactorization Q C x
    · simp [ext, dif_pos h]
    · simp [ext_neg h]
  map_smul' c Φ := funext fun x => by
    by_cases h : HasUnitaryFactorization Q C x
    · simp [ext, dif_pos h]
    · simp [ext_neg h]

end UnitaryScalarHecke
end RankTwoModularityLifting
end
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems

namespace RankTwoModularityLifting
namespace AuxiliaryPlaceSet
variable {K E₀ : Fld}

theorem spl_iff (hk : PolarisedDeformation.kp (K ⊔ E₀) = K) (P : Ideal Zb) :
    PolarisedDeformation.Spl (K ⊔ E₀) P ↔ AutomorphyLiftingStatement.loc K P ≤ Gal E₀ := by
  rw [PolarisedDeformation.Spl, hk, UnitaryFormTowers.Gal_sup]
  exact ⟨fun h => h.trans inf_le_right, fun h => le_inf inf_le_right h⟩

theorem loc_eq {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc K P ≤ Gal E₀) : AutomorphyLiftingStatement.loc (K ⊔ E₀) P = AutomorphyLiftingStatement.loc K P := by
  refine le_antisymm (inf_le_inf_left _ (Gal_anti le_sup_left)) (le_inf inf_le_left ?_)
  rw [UnitaryFormTowers.Gal_sup]; exact le_inf inf_le_right h

theorem residueCard_sup_eq_of_loc_le (fK : FiniteDimensional ℚ K) (fL : FiniteDimensional ℚ (K ⊔ E₀ : Fld)) {P : Ideal Zb}
    (hP : P.IsMaximal) (h : AutomorphyLiftingStatement.loc K P ≤ Gal E₀) : GaloisComparison.qq (K ⊔ E₀) P = GaloisComparison.qq K P :=
  UnitaryFormTowers.residueCard_eq_of_localGroup_eq fL fK hP (loc_eq h)

theorem frob_iff (fK : FiniteDimensional ℚ K) (fL : FiniteDimensional ℚ (K ⊔ E₀ : Fld)) {P : Ideal Zb}
    (hP : P.IsMaximal) (h : AutomorphyLiftingStatement.loc K P ≤ Gal E₀) (φ : G) : IsFrob (K ⊔ E₀) P φ ↔ IsFrob K P φ := by
  have e := residueCard_sup_eq_of_loc_le fK fL hP h
  unfold GaloisComparison.qq at e
  refine ⟨fun f => ⟨Gal_anti le_sup_left f.1, e ▸ f.2⟩, fun f => ⟨?_, e ▸ f.2⟩⟩
  have := LocalLiftingRing.frob_loc fK hP f
  rw [← loc_eq h] at this
  exact this.2

theorem good_empty_iff_split {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (hw : Ov w P) :
    Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P := by
  refine ⟨fun h => (h P hw).2, fun h P' hP' => ⟨fun _ m => absurd m (Finset.notMem_empty _), ?_⟩⟩
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver hw hP'
  exact UnitaryFormTowers.spl_conj h hg

theorem sq_real {m : ℕ} {z : ℂ} (h : z ^ 2 = m) : (starRingEnd ℂ) z = z := by
  rw [Complex.conj_eq_iff_im]
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im] at h1 h2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with r | r
  · rw [r] at h1
    nlinarith [sq_nonneg z.im]
  · exact r

theorem sq_mem {L : Fld} {m : ℕ} {x : Qb} (hx : x ∈ L) (h : x ^ 2 = m) : x ∈ PolarisedDeformation.kp L := by
  refine IntermediateField.mem_inf.2 ⟨hx, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_⟩
  have hc : ∀ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c x = x := fun c ⟨φ, hφ⟩ => φ.injective (by
    rw [hφ, sq_real (m := m) (by rw [← map_pow, h, map_natCast])])
  have : Subgroup.closure {c : G | PolarisedDeformation.GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G x :=
    (Subgroup.closure_le _).2 fun c hc' => MulAction.mem_stabilizer_iff.2 (hc c hc')
  exact MulAction.mem_stabilizer_iff.1 (this hf)

theorem rank (hK : FiniteDimensional ℚ K) {m : ℕ} {x : Qb} (hm : ¬ IsSquare m) (hx : x ∈ K)
    (h : x ^ 2 = m) : 1 < Module.finrank ℚ K := by
  by_contra hc
  have h1 : Module.finrank ℚ K = 1 := le_antisymm (not_lt.1 hc) Module.finrank_pos
  rw [IntermediateField.finrank_eq_one_iff.1 h1] at hx
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  refine hm (Rat.isSquare_natCast_iff.1 ⟨q, (algebraMap ℚ Qb).injective ?_⟩)
  rw [map_mul, ← sq, h, map_natCast]

end AuxiliaryPlaceSet
end RankTwoModularityLifting
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems

namespace RankTwoModularityLifting
namespace AuxiliaryPlaceSet
variable {K E₀ : Fld}

theorem over_of_same_place {L : Fld} {w : TameTaylorWilesSystems.Pl L} {P P' : Ideal Zb} (hw : Ov w P) (s : Same L P P') : Ov w P' := by
  refine ⟨?_, (AutomorphyLiftingStatement.Same.under s).symm.trans hw.2⟩
  obtain ⟨g, -, rfl⟩ := s
  exact LocalLiftingRing.smul_max g hw.1

theorem exists_finset_places_under_primes (L : Fld) [NumberField L] (T : Finset (Ideal Zb)) (hT : ∀ P ∈ T, P.IsMaximal) :
    ∃ S : Finset (TameTaylorWilesSystems.Pl L), ∀ w, w ∈ S ↔ ∃ P ∈ T, Ov w P := by
  let f : T → TameTaylorWilesSystems.Pl L := fun P => (PolarisedDeformation.pt L P.1 (hT P.1 P.2)).v
  have hfin : {w : TameTaylorWilesSystems.Pl L | ∃ P ∈ T, Ov w P}.Finite := (Set.finite_range f).subset
    fun w ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, (UnitaryFormTowers.liesOver_iff_place_eq w (hT P hP)).1 h⟩
  exact ⟨hfin.toFinset, fun w => hfin.mem_toFinset⟩

theorem inU {l₀ : ℕ} {U : Set (Ideal Zb)} (lv : TotallyRealModularity.IsAuxiliaryLevelSet l₀ K E₀ U) {P P' : Ideal Zb} (h : P ∈ U)
    (s : Same K P P') : P' ∈ U := by
  obtain ⟨g, hg, rfl⟩ := s; exact lv.inv P h g hg

theorem exS [NumberField K] [NumberField (K ⊔ E₀ : Fld)] {l₀ : ℕ} {U : Set (Ideal Zb)}
    (lv : TotallyRealModularity.IsAuxiliaryLevelSet l₀ K E₀ U) : (PlacesUnder K U).Finite ∧ ∃ S : Finset (TameTaylorWilesSystems.Pl (K ⊔ E₀ : Fld)),
      (∀ w ∈ S, ∀ P, Ov w P → P ∈ U) ∧ (∀ P ∈ U, ∃ w ∈ S, ∃ P', Ov w P' ∧ Same K P' P) ∧
      ∀ w ∈ S, ∀ w' ∈ S, ∀ P P', Ov w P → Ov w' P' → Same K P P' → w = w' := by
  obtain ⟨B, hB⟩ := lv.fin
  obtain ⟨T, h1, h2, h3⟩ := AutomorphyLiftingStatement.reps (inferInstance : FiniteDimensional ℚ K) (· ∈ U) B fun P hP => ⟨lv.max P hP, hB P hP⟩
  have hT : ∀ P ∈ T, P.IsMaximal := fun P hP => lv.max P (h1 P hP)
  obtain ⟨SK, hSK⟩ := exists_finset_places_under_primes K T hT
  obtain ⟨S, hS⟩ := exists_finset_places_under_primes (K ⊔ E₀ : Fld) T hT
  refine ⟨SK.finite_toSet.subset fun v hv => ?_, S, fun w hw P hP => ?_, fun P hP => ?_,
    fun w hw w' hw' P P' h h' s => ?_⟩
  · obtain ⟨P, hP, hv⟩ := hv
    obtain ⟨P', hP', s⟩ := h3 P hP
    exact (hSK v).2 ⟨P', hP', over_of_same_place hv (UnitaryFormTowers.same_symm s)⟩
  · obtain ⟨P₀, hP₀, h0⟩ := (hS w).1 hw
    exact inU lv (h1 P₀ hP₀) (UnitaryFormTowers.same_mono le_sup_left (UnitaryFormTowers.same_place_of_liesOver h0 hP))
  · obtain ⟨P', hP', s⟩ := h3 P hP
    exact ⟨_, (hS _).2 ⟨P', hP', UnitaryFormTowers.liesOver_place₂ (hT P' hP')⟩, P', UnitaryFormTowers.liesOver_place₂ (hT P' hP'), s⟩
  · obtain ⟨P₀, hP₀, h0⟩ := (hS w).1 hw
    obtain ⟨P₀', hP₀', h0'⟩ := (hS w').1 hw'
    have e : P₀ = P₀' := h2 P₀ hP₀ P₀' hP₀' (UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono le_sup_left (UnitaryFormTowers.same_place_of_liesOver h0 h))
      (UnitaryFormTowers.same_trans s (UnitaryFormTowers.same_mono le_sup_left (UnitaryFormTowers.same_place_of_liesOver h' h0'))))
    subst e
    exact ((UnitaryFormTowers.liesOver_iff_place_eq w (hT P₀ hP₀)).1 h0).symm.trans ((UnitaryFormTowers.liesOver_iff_place_eq w' (hT P₀ hP₀)).1 h0')

section
variable {L : Fld} [NumberField L] {U : Set (Ideal Zb)} {S : Finset (TameTaylorWilesSystems.Pl L)}

theorem apart_iff (hKL : K ≤ L) (hk : PolarisedDeformation.kp L = K) (inv : ∀ P ∈ U, ∀ P', Same K P P' → P' ∈ U)
    (ha : ∀ w ∈ S, ∀ P, Ov w P → P ∈ U) (hb : ∀ P ∈ U, ∃ w ∈ S, ∃ P', Ov w P' ∧ Same K P' P)
    {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (hw : Ov w P) : (∀ w' ∈ S, Apart (PolarisedDeformation.kp L) w w') ↔ P ∉ U := by
  rw [hk]
  refine ⟨fun h hP => ?_, fun h w' hw' P₁ P₂ h1 h2 s => h ?_⟩
  · obtain ⟨w', hw', P', h', s⟩ := hb P hP
    exact h w' hw' P P' hw h' (UnitaryFormTowers.same_symm s)
  · exact inv P₂ (ha w' hw' P₂ h2) P
      (UnitaryFormTowers.same_symm (UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono hKL (UnitaryFormTowers.same_place_of_liesOver hw h1)) s))

theorem cv (hk : PolarisedDeformation.kp L = K) (hs : ∀ w ∈ S, ∀ P, Ov w P → PolarisedDeformation.Spl L P)
    (ha : ∀ w ∈ S, ∀ P, Ov w P → P ∈ U) (hb : ∀ P ∈ U, ∃ w ∈ S, ∃ P', Ov w P' ∧ Same K P' P)
    (hc : ∀ w ∈ S, ∀ w' ∈ S, ∀ P P', Ov w P → Ov w' P' → Same K P P' → w = w') : Cv (PlacesUnder K U) S where
  gd w hw := by
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    exact (good_empty_iff_split hP).2 (hs w hw P hP)
  ap w hw w' hw' ne P P' h h' s := ne (hc w hw w' hw' P P' h h' (hk ▸ s))
  dn w hw v P h hv := ⟨P, ha w hw P h, hv⟩
  up v hv := by
    obtain ⟨P, hP, hv⟩ := hv
    obtain ⟨w, hw, P', h', s⟩ := hb P hP
    exact ⟨w, hw, P', h', over_of_same_place hv (UnitaryFormTowers.same_symm s)⟩

end
end AuxiliaryPlaceSet
end RankTwoModularityLifting
end
section

open scoped NumberField Pointwise Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems

namespace RankTwoModularityLifting
namespace AuxiliaryPlaceSet
variable {K E₀ L : Fld} {l : ℕ} [Fact l.Prime]

theorem hom_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := by simpa using h 1 H.one_mem 1 H.one_mem
  have := h g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem tr_inv {A : Type} [CommRing A] (M : GL (Fin 2) A) :
    M.val.det * (M⁻¹).val.trace = M.val.trace := by
  have h : M.val.det • (M⁻¹).val = M.val.adjugate := by
    calc M.val.det • (M⁻¹).val = (M⁻¹).val * (M.val.det • 1) := by simp
      _ = (M⁻¹).val * (M.val * M.val.adjugate) := by rw [Matrix.mul_adjugate]
      _ = M.val.adjugate := by rw [← mul_assoc, ← Units.val_mul]; simp
  have e := congrArg Matrix.trace h
  rw [Matrix.trace_smul, Matrix.adjugate_fin_two] at e
  simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at e ⊢
  rw [e]; ring

theorem loc_le (hKL : K ≤ L) (P : Ideal Zb) : AutomorphyLiftingStatement.loc L P ≤ AutomorphyLiftingStatement.loc K P :=
  inf_le_inf_left _ (Gal_anti hKL)

theorem pol {U : Set (Ideal Zb)} {R : Rep 2 (Ol l)} (hKL : K ≤ L) (hk : PolarisedDeformation.kp L = K)
    (tg : TotallyRealModularity.ModularityLiftingTarget K E₀ U R) : PolarisedDeformation.Pol (PolarisedDeformation.kp L) L (eps l) (gen R) := by
  intro s hs _ g hg
  rw [hk] at hs
  have hgK := Gal_anti hKL hg
  have hh := AutomorphyLiftingStatement.IsHom.gen tg.rep.1
  have e : (gen R (s * g * s⁻¹)).val.trace = (gen R g).val.trace := by
    rw [hh _ (mul_mem hs hgK) _ (inv_mem hs), hh _ hs _ hgK, hom_inv hh hs]
    exact Matrix.trace_units_conj _ _
  rw [e, hom_inv hh hgK, ← tr_inv (gen R g), show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← mul_assoc,
    tg.det g hgK, one_mul]

theorem box {U : Set (Ideal Zb)} {R : Rep 2 (Ol l)} (fK : FiniteDimensional ℚ K)
    (fL : FiniteDimensional ℚ L) (hKL : K ≤ L) (tg : TotallyRealModularity.ModularityLiftingTarget K E₀ U R) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) : TameTaylorWilesSystems.Box 2 (2 - 1) L P R := by
  obtain ⟨c, M, d, bd⟩ := tg.box P hP hl
  have W := BreuilKisin.deformationRing_hypotheses_holds.L.res 2 l K L P R R ⟨fK, hP, hl⟩ ⟨fL, hP, hl⟩ (loc_le hKL P)
    (tg.rep.mono inf_le_right) (tg.rep.mono (inf_le_right.trans (Gal_anti hKL))) ⟨1, fun h _ => by simp⟩
  exact ⟨W.1 c, M, W.2 M d, bd⟩

theorem uni {R : Rep 2 (Ol l)} {g : G} (h : ((R g).val - 1) ^ 2 = 0) : ((gen R g).val - 1) ^ 2 = 0 := by
  have e : ((gen R g).val - 1) ^ 2 = (algebraMap (Ol l) (Ql l)).mapMatrix (((R g).val - 1) ^ 2) := by
    rw [map_pow, map_sub, map_one]; rfl
  rw [e, h, map_zero]

variable [NumberField L] {U : Set (Ideal Zb)} {S : Finset (TameTaylorWilesSystems.Pl L)} {V : Set (TameTaylorWilesSystems.Pl K)}

theorem triv {R : Rep 2 (Ol l)} (hKL : K ≤ L) (hk : PolarisedDeformation.kp L = K) (c : Cv V S) (lv : TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U)
    (tg : TotallyRealModularity.ModularityLiftingTarget K E₀ U R) (ha : ∀ w ∈ S, ∀ P, Ov w P → P ∈ U) : Triv S (red R) where
  gd := c.gd
  ap := c.ap
  ne w hw P h := lv.ne P (ha w hw P h)
  q w hw P h := (loc_le hKL P).trans (lv.q P (ha w hw P h))
  triv w hw P h g hg := tg.triv P (ha w hw P h) g (loc_le hKL P hg)

theorem tgt {R : Rep 2 (Ol l)} (fK : FiniteDimensional ℚ K) (fL : FiniteDimensional ℚ L) (hKL : K ≤ L)
    (hk : PolarisedDeformation.kp L = K) (tg : TotallyRealModularity.ModularityLiftingTarget K E₀ U R) (ha : ∀ w ∈ S, ∀ P, Ov w P → P ∈ U)
    (hb : ∀ P ∈ U, ∃ w ∈ S, ∃ P', Ov w P' ∧ Same K P' P) : Tgt S R where
  rep := tg.rep.mono (Gal_anti hKL)
  pol := pol hKL hk tg
  unr P hP hl hn g hg := tg.unr P hP (fun hU => by
    obtain ⟨w, hw, P', h', s⟩ := hb P hU
    exact hn w hw P' h' (by rw [hk]; exact s)) hl g ⟨hg.1, Gal_anti hKL hg.2⟩
  box P hP hl := box fK fL hKL tg hP hl
  uni w hw P h := ⟨fun g hg => uni (tg.uni P (ha w hw P h) g ⟨hg.1, Gal_anti hKL hg.2⟩), Or.inl rfl⟩

end AuxiliaryPlaceSet
end RankTwoModularityLifting
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems

namespace RankTwoModularityLifting
open AuxiliaryPlaceSet in
theorem dict : T.CompositumCMProperties := by
  intro K E₀ L _ _ hL bs
  subst hL
  obtain ⟨tr, im, fd, hk⟩ := bs
  have cm : PolarisedDeformation.CM K (K ⊔ E₀) := by
    have := fd.1
    rwa [hk] at this
  have fK : FiniteDimensional ℚ K := tr.1
  have fL : FiniteDimensional ℚ (K ⊔ E₀ : Fld) := cm.fd
  have hKL : K ≤ K ⊔ E₀ := le_sup_left
  obtain ⟨-, -, m, x, hm, hx, h⟩ := fd
  have hxK : x ∈ K := by
    have := sq_mem hx h
    rwa [hk] at this
  refine ⟨cm, rank fK hm hxK h, fun P hP => ⟨spl_iff hk P, fun hs => ?_⟩, fun w P hw => good_empty_iff_split hw,
    fun U l₀ lv => ?_⟩
  · have h' := (spl_iff hk P).1 hs
    exact ⟨residueCard_sup_eq_of_loc_le fK fL hP h', loc_eq h', frob_iff fK fL hP h'⟩
  · obtain ⟨hV, S, ha, hb, hc⟩ := exS lv
    have c : Cv (PlacesUnder K U) S := cv hk (fun w hw P h => (spl_iff hk P).2 (lv.spl P (ha w hw P h))) ha hb hc
    refine ⟨hV, S, c, fun w P hw => and_congr (good_empty_iff_split hw)
      (apart_iff hKL hk (fun P hP P' s => inU lv hP s) ha hb hw), fun l _ R lv' tg _ => ?_⟩
    exact ⟨triv hKL hk c lv' tg ha, tgt fK fL hKL hk tg ha hb⟩

end RankTwoModularityLifting
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Matrix
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 bc localToFiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryDeterminantCharacter
variable {K L : Fld} [NumberField K] [NumberField L] [Algebra K L]
theorem place_over_of_common_prime (halg : ∀ x : K, ((algebraMap K L x : L) : Qb) = x) {v : TameTaylorWilesSystems.Pl K} {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb}
    (hv : Ov v P) (hw : Ov w P) : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap K L) v w := by
  unfold WeilDeligneTheory.F.PlaceLiesOverAlong₂
  rw [← hw.2, ← hv.2, Ideal.under, Ideal.under, Ideal.comap_comap]
  congr 1
  ext x
  exact halg (x : K)
variable {v : TameTaylorWilesSystems.Pl K}
theorem det_localEmbedding (h : Gv v 2) : GeneralLinearGroup.det (localToFiniteAdelicGL2 v h) = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (GeneralLinearGroup.det h)).2 := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  change AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.jM v h.val).det = AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 h.val.det)
  rw [RingHom.map_det]
  by_cases hw : w = v
  · subst hw
    rw [AutomorphicRepresentationsGL.ev_update_self]
    congr 1
    ext a b
    simp [AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_self]
  · rw [AutomorphicRepresentationsGL.ev_update_ne hw, map_one, ← Matrix.det_one (n := Fin 2) (R := AdelicSymplecticBasics.Fv K w)]
    congr 1
    ext a b
    simp [AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_ne hw, Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
theorem norm_det_eq_one_of_mem_maximalCompact {k : Gv v 2} (hk : k ∈ Kx v 2) : ‖(GeneralLinearGroup.det k : Fv v)‖ = 1 := by
  obtain ⟨h1, h2⟩ := UnitaryFormTowers.mem_maximalCompact_iff₃.1 hk
  have d : ∀ g : Gv v 2, (∀ i j, Valued.v (g.val i j) ≤ 1) → Valued.v g.val.det ≤ 1 := fun g hg => by
    rw [Matrix.det_fin_two]
    exact Valuation.map_sub_le _ (by rw [map_mul]; exact mul_le_one' (hg 0 0) (hg 1 1))
      (by rw [map_mul]; exact mul_le_one' (hg 0 1) (hg 1 0))
  have e : Valued.v k.val.det * Valued.v (k⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  have e1 : Valued.v k.val.det = WithZero.exp (0 : ℤ) := by
    rw [WithZero.exp_zero]
    refine le_antisymm (d k h1) ?_
    calc (1 : WithZero (Multiplicative ℤ)) = _ := e.symm
      _ ≤ Valued.v k.val.det * 1 := mul_le_mul' le_rfl (d _ h2)
      _ = _ := mul_one _
  rw [GeneralLinearGroup.val_det_apply, SymplecticTransfer.norm_of_val v e1, zpow_zero]
theorem unif_u (v : TameTaylorWilesSystems.Pl K) : Unif (SymplecticTransfer.unif v) := by
  have h0 : Valued.v ((SymplecticTransfer.unif v : (Fv v)ˣ) : Fv v) ≠ 0 := by simp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v ((SymplecticTransfer.unif v : (Fv v)ˣ) : Fv v) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log h0).symm⟩
  have e := (SymplecticTransfer.norm_of_val v hk).symm.trans (SymplecticTransfer.norm_unif v)
  rw [← _root_.zpow_neg_one] at e
  rw [Unif, hk, zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' e]
theorem det_t (k : Gv v 2) (ϖ : (Fv v)ˣ) :
    GeneralLinearGroup.det (k * diagonalPowerOnSet ϖ (firstS 2 1)) = GeneralLinearGroup.det k * ϖ := by
  rw [map_mul]
  congr 1
  ext
  simp [diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.det_diagonal, Fin.prod_univ_two, firstS]
end UnitaryDeterminantCharacter
end RankTwoModularityLifting
end
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open QuaternionJacquetLanglands (U2 bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)
open DefiniteUnitaryGroup WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory
open Matrix (GeneralLinearGroup)

noncomputable section
namespace RankTwoModularityLifting.HeckeLocalTransport
section places
variable {K L : Fld} [NumberField K] [NumberField L] [Algebra K L]

lemma under_eq (h : ∀ x : K, (algebraMap K L x : Qb) = x) {u : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov u P) :
    P.under (𝓞 K) = Ideal.comap (NumberField.RingOfIntegers.mapRingHom (algebraMap K L)) u.asIdeal := by
  rw [← o.2]
  show _ = Ideal.comap _ (Ideal.comap _ P)
  rw [Ideal.comap_comap]
  exact congrArg (Ideal.comap · P) (RingHom.ext fun a => NumberField.RingOfIntegers.ext (h a).symm)

lemma place_over_of_under_same_prime (h : ∀ x : K, (algebraMap K L x : Qb) = x) {w : TameTaylorWilesSystems.Pl L} {v : TameTaylorWilesSystems.Pl K} {P : Ideal Zb}
    (a : TameTaylorWilesSystems.Ov w P) (b : TameTaylorWilesSystems.Ov v P) : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap K L) v w :=
  (under_eq h a).symm.trans b.2

lemma over_two [IsCMField L] (hK : IsChainCMExtension K L) {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (ow : TameTaylorWilesSystems.Ov w P) {u : TameTaylorWilesSystems.Pl L}
    (hu : und (algebraMap K L) u = und (algebraMap K L) w) : u = w ∨ u = conjPlace L w := by
  obtain ⟨P', o'⟩ := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L hK.fd).2.2.1 u
  have := ow.1.isPrime
  have := o'.1.isPrime
  have e : P.under (𝓞 K) = P'.under (𝓞 K) := by
    rw [under_eq hK.alg ow, under_eq hK.alg o', liesOver_placeBelow₂ (algebraMap K L) u, hu,
      liesOver_placeBelow₂ (algebraMap K L) w]
  obtain ⟨g, hg, e'⟩ := trans_primes K P P' e
  exact ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L hK.fd).2.2.2.1 w u P P' ow o').1 ⟨g, by rw [hK.kp]; exact hg, e'⟩

lemma spl [IsCMField L] (hF : PolarisedDeformation.Fd L) {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (hg : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L) ∅ w) (o : TameTaylorWilesSystems.Ov w P) :
    conjPlace L w ≠ w :=
  ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L hF).2.2.2.2.1 w P o).1 (hg P o).2
end places

section fu
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma adele_update_self {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (a : FiniteAdeles₄ F) (x) : AutomorphicRepresentationsGL.upd v a x v = x :=
  (Function.update_self v x fun w => a w :)
lemma adele_update_of_ne {F : Type} [Field F] [NumberField F] {v u : AdelicSymplecticBasics.Pl F} (h : u ≠ v) (a : FiniteAdeles₄ F) (x) :
    AutomorphicRepresentationsGL.upd v a x u = a u := (Function.update_of_ne h x fun w => a w :)

lemma fu_surjective_of_cPl_ne [IsCMField L] (C : AdConj L) (fix : ∀ y, C.c y = y ↔ y ∈ (FiniteAdeleInclusion₃ K L).range) {w : Pl L}
    (hw : conjPlace L w ≠ w) : Function.Surjective (fu (E := K) w) := fun b => by
  have hy : C.c (AutomorphicRepresentationsGL.upd w 0 b + C.c (AutomorphicRepresentationsGL.upd w 0 b)) = AutomorphicRepresentationsGL.upd w 0 b + C.c (AutomorphicRepresentationsGL.upd w 0 b) := by
    rw [map_add, C.invol, add_comm]
  obtain ⟨x, hx⟩ := (fix _).1 hy
  refine ⟨x (und _ w), ?_⟩
  have e : FiniteAdeleInclusion₃ K L x w = (AutomorphicRepresentationsGL.upd w 0 b + C.c (AutomorphicRepresentationsGL.upd w 0 b)) w := by rw [hx]
  refine e.trans ?_
  have hc : (C.c (AutomorphicRepresentationsGL.upd w 0 b)) w = 0 := by
    rw [c_apply C (cPl_cPl w), adele_update_of_ne hw]
    exact map_zero _
  show (AutomorphicRepresentationsGL.upd w 0 b) w + (C.c (AutomorphicRepresentationsGL.upd w 0 b)) w = b
  rw [hc, adele_update_self, add_zero]

lemma fu_valuation_of_surjective {w : Pl L} (hs : Function.Surjective (fu (E := K) w)) (a) : Valued.v (fu (E := K) w a) = Valued.v a := by
  obtain ⟨e, he0, he⟩ := (ex_algebraMap_fu (E := K) w).val (liesOver_placeBelow₂ _ w)
  obtain ⟨b, hb⟩ := w.valuedAdicCompletion_surjective L (WithZero.exp (-1 : ℤ))
  obtain ⟨c, rfl⟩ := hs b
  rw [he] at hb
  have h0 : Valued.v c ≠ 0 := fun h => by
    rw [h, zero_pow he0] at hb
    exact WithZero.exp_ne_zero hb.symm
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul] at hb
  have h1 : (e : ℤ) * WithZero.log (Valued.v c) = -1 := by simpa using WithZero.exp_injective hb
  have h2 : (e : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ⟨-WithZero.log (Valued.v c), by linarith⟩
  rw [he, show e = 1 by exact_mod_cast h2, pow_one]
end fu
end RankTwoModularityLifting.HeckeLocalTransport
end
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open QuaternionJacquetLanglands (U2 bc IsSplitPlaceEmbedding localToFiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)
open DefiniteUnitaryGroup WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory
open Matrix (GeneralLinearGroup)

noncomputable section
namespace RankTwoModularityLifting.HeckeLocalTransport
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [IsCMField L] [Algebra K L]

lemma scal_of {R : Type} [CommRing R] {X : Matrix (Fin 2) (Fin 2) R} {s : R} (h : X = Matrix.scalar _ s) (a b) :
    X a b = if a = b then X 0 0 else 0 := by
  subst h; simp [Matrix.scalar_apply, Matrix.diagonal_apply]

lemma scalar_glob (M : GL (Fin 2) (FiniteAdeles₄ L)) (hP : ∀ u : Pl L, ∃ s, (SimpleTraceFormula.cp u M).val = Matrix.scalar _ s) :
    ∃ z, M = RankTwoModularityLifting.sc z := by
  have hv : ∀ a b, M.val a b = if a = b then M.val 0 0 else 0 := fun a b => FiniteAdeleRing.ext _ fun u => by
    obtain ⟨s, hs⟩ := hP u
    have := scal_of hs a b
    split_ifs with e
    · exact this.trans (if_pos e)
    · exact this.trans (if_neg e)
  have hM : M.val = Matrix.scalar _ (M.val 0 0) := Matrix.ext fun a b => by
    rw [hv a b]; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  have hu : IsUnit (M.val 0 0) := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
    have e : M.val.det = M.val 0 0 ^ 2 := by
      rw [Matrix.det_fin_two, hv 0 1, hv 1 0, hv 1 1]; simp [sq]
    rw [e] at h
    exact (isUnit_pow_iff two_ne_zero).1 h
  exact ⟨hu.unit, Units.ext hM⟩

lemma component_baseChange_apply (d : GL (Fin 2) (FiniteAdeles₄ K)) (u : Pl L) (a b) :
    (SimpleTraceFormula.cp u (bc K L d)).val a b = fu (E := K) u (d.val a b (und _ u)) := rfl

lemma localEmbedding_apply_self {v : Pl K} (h : TameTaylorWilesSystems.Gv v 2) (a b) : (localToFiniteAdelicGL2 v h).val a b v = h.val a b := adele_update_self ..

lemma jf_apply_of_ne_place {v v' : Pl K} (e : v' ≠ v) (h : TameTaylorWilesSystems.Gv v 2) (a b) :
    (localToFiniteAdelicGL2 v h).val a b v' = (1 : Matrix (Fin 2) (Fin 2) (TameTaylorWilesSystems.Fv v')) a b := by
  refine (adele_update_of_ne e _ _).trans ?_
  by_cases ab : a = b
  · subst ab; simp only [Matrix.one_apply_eq]; rfl
  · simp only [Matrix.one_apply_ne ab]; rfl

lemma cp_bc_jf_of_und_ne {u : Pl L} {v : Pl K} (e : und (algebraMap K L) u ≠ v) (h : TameTaylorWilesSystems.Gv v 2) :
    SimpleTraceFormula.cp u (bc K L (localToFiniteAdelicGL2 v h)) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [component_baseChange_apply, jf_apply_of_ne_place e]
  by_cases ab : a = b
  · subst ab; simp
  · simp [Matrix.one_apply_ne ab]

lemma cp_bc_jf_eq_map_fu {w : Pl L} (h : TameTaylorWilesSystems.Gv (und (algebraMap K L) w) 2) :
    SimpleTraceFormula.cp w (bc K L (localToFiniteAdelicGL2 _ h)) = GeneralLinearGroup.map (fu (E := K) w) h := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [component_baseChange_apply, localEmbedding_apply_self]
  rfl

lemma component_conj_map (C : AdConj L) (w : Pl L) (X : GL (Fin 2) (FiniteAdeles₄ L)) :
    SimpleTraceFormula.cp (conjPlace L w) (GeneralLinearGroup.map C.c.toRingHom X) =
      GeneralLinearGroup.map (cw C rfl) (SimpleTraceFormula.cp w X) :=
  Units.ext (Matrix.ext fun _ _ => c_apply C rfl _)

lemma component_conj_baseChange (C : AdConj L) (fix : ∀ y, C.c y = y ↔ y ∈ (FiniteAdeleInclusion₃ K L).range) (w : Pl L) (d : GL (Fin 2) (FiniteAdeles₄ K)) :
    SimpleTraceFormula.cp (conjPlace L w) (bc K L d) = GeneralLinearGroup.map (cw C rfl) (SimpleTraceFormula.cp w (bc K L d)) := by
  refine Units.ext (Matrix.ext fun a b => Eq.trans ?_ (c_apply C (rfl : conjPlace L w = conjPlace L w) (FiniteAdeleInclusion₃ K L (d.val a b))))
  show FiniteAdeleInclusion₃ K L (d.val a b) (conjPlace L w) = _
  rw [(fix _).2 ⟨_, rfl⟩]

lemma u2_at (C : AdConj L) (g : U2 C) (w : Pl L) : ∃ (S : AutomorphicComparison.GLv (Fin 2) (conjPlace L w)) (s : _), S.val = Matrix.scalar _ s ∧
    SimpleTraceFormula.cp (conjPlace L w) g.1 = S * GeneralLinearGroup.map (cw C rfl) (SimpleTraceFormula.cp w g.1) := by
  have hθ : QuaternionJacquetLanglands.θ C g.1 = g.1 := g.2
  refine ⟨SimpleTraceFormula.cp _ (GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom g.1))⁻¹),
    AutomorphicRepresentationsGL.ev _ (GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom g.1))⁻¹.val, Matrix.ext fun a b => ?_, ?_⟩
  · show AutomorphicRepresentationsGL.ev _ ((Matrix.scalar (Fin 2) _) a b) = _
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · rfl
    · exact map_zero _
  · conv_lhs => rw [← hθ]
    show SimpleTraceFormula.cp _ (GeneralLinearGroup.scalar _ _ * GeneralLinearGroup.map C.c.toRingHom g.1) = _
    rw [map_mul, component_conj_map]

lemma main (C : AdConj L) (fix : ∀ y, C.c y = y ↔ y ∈ (FiniteAdeleInclusion₃ K L).range) {w : Pl L}
    (hsub : ∀ u, und (algebraMap K L) u = und (algebraMap K L) w → u = w ∨ u = conjPlace L w)
    (i : AutomorphicComparison.GLv (Fin 2) w →* U2 C) (hi : IsSplitPlaceEmbedding C w i) (h : TameTaylorWilesSystems.Gv (und (algebraMap K L) w) 2) :
    ∃ z, (i (GeneralLinearGroup.map (fu (E := K) w) h)).1 = bc K L (localToFiniteAdelicGL2 _ h) * RankTwoModularityLifting.sc z := by
  have hi1 := (hi (GeneralLinearGroup.map (fu (E := K) w) h)).1
  have hi2 := (hi (GeneralLinearGroup.map (fu (E := K) w) h)).2
  set A := GeneralLinearGroup.map (fu (E := K) w) h with hA
  have hg1 : SimpleTraceFormula.cp w (i A).1 = A := hi1
  have hd1 : SimpleTraceFormula.cp w (bc K L (localToFiniteAdelicGL2 _ h)) = A := cp_bc_jf_eq_map_fu h
  obtain ⟨z, hz⟩ := scalar_glob ((bc K L (localToFiniteAdelicGL2 _ h))⁻¹ * (i A).1) fun u => by
    by_cases e1 : u = w
    · rw [e1]
      exact ⟨1, by rw [map_mul, map_inv, hg1, hd1, inv_mul_cancel]; simp⟩
    by_cases e2 : u = conjPlace L w
    · rw [e2]
      obtain ⟨S, s, hS, hg2⟩ := u2_at C (i A) w
      rw [map_mul, map_inv, hg2, component_conj_baseChange C fix, hg1, hd1]
      refine ⟨s, ?_⟩
      have hc : S * GeneralLinearGroup.map (cw C rfl) A = GeneralLinearGroup.map (cw C rfl) A * S :=
        Units.ext (by
          rw [Units.val_mul, Units.val_mul, hS]
          exact (Matrix.scalar_commute s (fun _ => Commute.all _ _) _).eq)
      rw [hc, inv_mul_cancel_left, hS]
    · have e3 : SimpleTraceFormula.cp u (i A).1 = 1 := hi2 u e1 e2
      refine ⟨1, ?_⟩
      rw [map_mul, map_inv, e3, cp_bc_jf_of_und_ne fun e => (hsub u e).elim e1 e2]
      simp
  exact ⟨z, by rw [← hz, mul_inv_cancel_left]⟩
end RankTwoModularityLifting.HeckeLocalTransport
end
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open DefiniteUnitaryGroup WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory

noncomputable section
namespace RankTwoModularityLifting
theorem loci : T.Loci := by
  refine ⟨fun K L _ _ _ _ hK Q C 𝒟 w v P hD ow ov hg => ?_,
    fun K L _ _ _ _ v w ε M _ _ ρ ϖ hε m hm => HeckeLocalTransport.hk ε M ρ ϖ hε m hm⟩
  have hw := HeckeLocalTransport.spl hK.fd hg ow
  obtain rfl := placeUnder_eq_of_liesOver₂ (HeckeLocalTransport.place_over_of_under_same_prime hK.alg ow ov)
  have hs := HeckeLocalTransport.fu_surjective_of_cPl_ne (K := K) C hD.fix hw
  refine ⟨RingEquiv.ofBijective (fu (E := K) w) ⟨(fu w).injective, hs⟩, HeckeLocalTransport.fu_valuation_of_surjective hs, fun y => rfl, fun h => ?_⟩
  exact HeckeLocalTransport.main C hD.fix (fun u e => HeckeLocalTransport.over_two hK ow e) (𝒟.D.i w) (𝒟.hi w hg) h
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace NonsplitFrobeniusTraces
variable {a : ℕ} {K : Fld} [NumberField K]

theorem sph (𝒰 : DefiniteUnitaryDatum₂ a K) {S : Finset (TameTaylorWilesSystems.Pl K)} {b : TameTaylorWilesSystems.Pl K → Fin a → ℕ} {χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ}
    (hA : Adm (PolarisedDeformation.kp K) ∅ S b χ) {w : TameTaylorWilesSystems.Pl K} (hw : Fr S w) :
    ParahoricCharacterForms 𝒰.D 𝒰.Δ S b χ ≤ Iso (tr 𝒰.D w) (Kx w a) 1 := by
  intro f hf
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker]
  intro u hu
  have hl := SphericalAtGoodPlaces.i_mem_lev 𝒰.D hA hw.1 hw.2 hu
  rw [LinearMap.sub_apply, Pi.one_apply, one_smul, Module.End.one_apply, sub_eq_zero]
  funext x
  show f (x * 𝒰.D.i w u) = f x
  rw [hf.2 _ hl x, Finset.prod_eq_one, one_mul]
  intro w' hw'
  rw [𝒰.D.po w w' hw.1 (hA.1 w' hw').1 (hw.2 w' hw') u]
  exact SphericalAtGoodPlaces.blockChar_apply_one (hA.1 w' hw').2.2.2

theorem kill {V X : Type} [AddCommGroup V] [Module ℂ V] (F : Finset X) (v : X → V)
    (h : ∀ x ∈ F, v x ≠ 0 → ∃ (A : Module.End ℂ V) (c : ℂ), c ≠ 0 ∧
      A (∑ y ∈ F, v y) = c • ∑ y ∈ F, v y ∧ A (v x) = 0 ∧ ∀ y ∈ F, ∃ e : ℂ, A (v y) = e • v y) :
    ∑ y ∈ F, v y = 0 := by
  have key : ∀ T ⊆ F, ∃ (M : Module.End ℂ V) (c : ℂ), c ≠ 0 ∧ M (∑ y ∈ F, v y) = c • ∑ y ∈ F, v y ∧
      ∀ y ∈ F, ∃ e : ℂ, M (v y) = e • v y ∧ (y ∈ T → e = 0) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, 1, one_ne_zero, by simp, fun y _ => ⟨1, by simp, by simp⟩⟩
    | insert x T hx ih =>
      intro hT
      obtain ⟨M, c, hc, hM, he⟩ := ih ((Finset.subset_insert _ _).trans hT)
      by_cases h0 : v x = 0
      · refine ⟨M, c, hc, hM, fun y hy => ?_⟩
        obtain ⟨e, h1, h2⟩ := he y hy
        rcases eq_or_ne y x with rfl | hne
        · exact ⟨0, by rw [h0]; simp, fun _ => rfl⟩
        · exact ⟨e, h1, fun hy' => h2 ((Finset.mem_insert.1 hy').resolve_left hne)⟩
      · obtain ⟨A, d, hd, hA, hAx, hAe⟩ := h x (hT (Finset.mem_insert_self _ _)) h0
        refine ⟨A * M, d * c, mul_ne_zero hd hc, ?_, fun y hy => ?_⟩
        · rw [Module.End.mul_apply, hM, map_smul, hA, smul_smul, mul_comm]
        · obtain ⟨e, h1, h2⟩ := he y hy
          obtain ⟨e', h3⟩ := hAe y hy
          refine ⟨e' * e, by rw [Module.End.mul_apply, h1, map_smul, h3, smul_smul, mul_comm], fun hy' => ?_⟩
          rcases Finset.mem_insert.1 hy' with rfl | hy'
          · have h4 : e' • v y = 0 := h3 ▸ hAx
            rcases smul_eq_zero.1 h4 with h5 | h5
            · simp [h5]
            · exact absurd h5 h0
          · simp [h2 hy']
  obtain ⟨M, c, hc, hM, he⟩ := key F subset_rfl
  have h1 : M (∑ y ∈ F, v y) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun y hy => by obtain ⟨e, h1, h2⟩ := he y hy; rw [h1, h2 hy, zero_smul]
  rw [hM] at h1
  exact (smul_eq_zero.1 h1).resolve_left hc
end NonsplitFrobeniusTraces
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryScalarDecomposition
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}

lemma sc_eq (hD : Dec Q C) {e : FiniteAdelicGL2 K} {y : (FiniteAdeles₄ L)ˣ} (h : bc K L e = sc y) : ∃ t, e = sc t := by
  have hij : ∀ i j, UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L (e.val i j) = if i = j then (y : FiniteAdeles₄ L) else 0 := fun i j => by
    have := congrArg (fun g : FiniteAdelicGL2 L => g.val i j) h
    simpa [QuaternionJacquetLanglands.bc, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.diagonal_apply] using this
  have he : e.val = Matrix.diagonal fun _ => e.val 0 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.diagonal_apply]
    apply hD.inj
    by_cases hh : i = j <;> simp [hh, hij]
  have hu : IsUnit (e.val 0 0) := by
    have h1 : IsUnit e.val.det := (Matrix.isUnit_iff_isUnit_det _).1 e.isUnit
    rw [he, Matrix.det_diagonal, Fin.prod_univ_two] at h1
    exact isUnit_of_mul_isUnit_left h1
  exact ⟨hu.unit, Units.ext (by
    show e.val = Matrix.scalar (Fin 2) (hu.unit : FiniteAdeles₄ K)
    rw [Matrix.scalar_apply]; exact he)⟩

lemma dec_eq (hD : Dec Q C) {d d' : FiniteAdelicGL2 K} {z z' : (FiniteAdeles₄ L)ˣ} (h : bc K L d * sc z = bc K L d' * sc z') :
    ∃ t, d' = d * sc t := by
  obtain ⟨t, ht⟩ := sc_eq hD (e := d⁻¹ * d') (y := z * z'⁻¹) (by
    rw [map_mul, map_inv, eq_mul_inv_of_mul_eq h.symm, map_mul, map_inv]; group)
  exact ⟨t, by rw [← ht, mul_inv_cancel_left]⟩

omit [IsCMField L] in
lemma mul_dec {g x : FiniteAdelicGL2 L} {a b : FiniteAdelicGL2 K} {u z : (FiniteAdeles₄ L)ˣ} (hg : g = bc K L a * sc u) (hx : x = bc K L b * sc z) :
    g * x = bc K L (a * b) * sc (u * z) := by
  rw [hg, hx, map_mul, map_mul, mul_assoc, ← mul_assoc (sc u), Matrix.GeneralLinearGroup.scalar_commute]
  group

variable (C) in
def chosenBaseChangeFactor (hD : Dec Q C) (g : U2 C) : FiniteAdelicGL2 K := (hD.all g).choose

lemma exists_eq_baseChange_mul_scalar (hD : Dec Q C) (g : U2 C) : ∃ z, g.1 = bc K L (chosenBaseChangeFactor C hD g) * sc z := (hD.all g).choose_spec

lemma val_eq (hD : Dec Q C) {f : FiniteAdelicGL2 K → ℂ} (hf : ∀ t x, f (x * sc t) = f x) {g : U2 C} {d : FiniteAdelicGL2 K} {z : (FiniteAdeles₄ L)ˣ}
    (h : g.1 = bc K L d * sc z) : f (chosenBaseChangeFactor C hD g) = f d := by
  obtain ⟨z', hz'⟩ := exists_eq_baseChange_mul_scalar hD g
  obtain ⟨t, rfl⟩ := dec_eq hD (hz'.symm.trans h)
  exact (hf t _).symm

variable (C) in
def R (hD : Dec Q C) : (FiniteAdelicGL2 K → ℂ) →ₗ[ℂ] (U2 C → ℂ) := LinearMap.funLeft ℂ ℂ (chosenBaseChangeFactor C hD)

lemma R_eq (hD : Dec Q C) {f : FiniteAdelicGL2 K → ℂ} (hf : ∀ t x, f (x * sc t) = f x) {g : U2 C} {d : FiniteAdelicGL2 K} {z : (FiniteAdeles₄ L)ˣ}
    (h : g.1 = bc K L d * sc z) : R C hD f g = f d := val_eq hD hf h

lemma R_mul (hD : Dec Q C) {f : FiniteAdelicGL2 K → ℂ} (hf : ∀ t x, f (x * sc t) = f x) (x y : U2 C) {d : FiniteAdelicGL2 K} {z : (FiniteAdeles₄ L)ˣ}
    (h : y.1 = bc K L d * sc z) : R C hD f (x * y) = f (chosenBaseChangeFactor C hD x * d) := by
  obtain ⟨z', hz'⟩ := exists_eq_baseChange_mul_scalar hD x
  exact R_eq hD hf (by rw [Subgroup.coe_mul]; exact mul_dec hz' h)

lemma R_left (hD : Dec Q C) {f : FiniteAdelicGL2 K → ℂ} (hf : ∀ t x, f (x * sc t) = f x) (hΓ : ∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x)
    (δ : U2 C) (hδ : δ ∈ Q.ΔU C) (x : U2 C) : R C hD f (δ * x) = R C hD f x := by
  obtain ⟨e, z, he⟩ := (hD.rat δ).1 hδ
  obtain ⟨z', hz'⟩ := exists_eq_baseChange_mul_scalar hD x
  rw [R_eq hD hf (by rw [Subgroup.coe_mul]; exact mul_dec he hz'), hΓ _ ⟨e, rfl⟩]
  rfl

end UnitaryScalarDecomposition
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryScalarDecomposition
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}

lemma mem_Iw_of_valuation_lt_one {F : Fld} [NumberField F] {v : TameTaylorWilesSystems.Pl F} {x : Gv v 2} (hx : x ∈ Kx v 2) (h : Valued.v (x.val 1 0) < 1) :
    x ∈ IwahoriSubgroup₃ v 2 := by
  rw [(TameTaylorWilesSystems.finIdx _ v 2 (fun _ => 0) (fun _ => 0) 1).2.1] at hx
  rw [(TameTaylorWilesSystems.finIdx _ v 2 (fun i => i.val) (fun _ => 0) 1).2.1]
  refine ⟨hx.1, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij
  exact h

lemma valuation_lowerLeft_lt_one_of_mem_iwahori {F : Fld} [NumberField F] {v : TameTaylorWilesSystems.Pl F} {x : Gv v 2} (hx : x ∈ IwahoriSubgroup₃ v 2) : Valued.v (x.val 1 0) < 1 :=
  ((TameTaylorWilesSystems.finIdx _ v 2 (fun i => i.val) (fun _ => 0) 1).2.1 x |>.1 hx).2 1 0 (by simp)

lemma ev_eq {F : Fld} [NumberField F] (v : TameTaylorWilesSystems.Pl F) (x : FiniteAdeles₄ F) : AutomorphicRepresentationsGL.ev v x = x v := rfl

omit [IsCMField L] in
lemma entry (d : FiniteAdelicGL2 K) (z : (FiniteAdeles₄ L)ˣ) (w : TameTaylorWilesSystems.Pl L) :
    ((bc K L d * sc z).val 1 0) w = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L (d.val 1 0) w * (z : FiniteAdeles₄ L) w := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal]
  rfl

lemma mem_prod_iwahoriOrMaximalLevel (hL : T.Loci) (hKL : IsChainCMExtension K L) (𝒟 : RankTwoUnitaryDatum Q C) (hD : Dec Q C) {V : Set (TameTaylorWilesSystems.Pl K)}
    {S : Finset (TameTaylorWilesSystems.Pl L)} (hc : Cv V S) {u : U2 C} (hu : u ∈ 𝒟.D.lev S (iwahoriLevelType L 2)) {d : FiniteAdelicGL2 K}
    (hd : d ∈ QuaternionJacquetLanglands.productLevelSubgroup fun v : TameTaylorWilesSystems.Pl K => SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) {z : (FiniteAdeles₄ L)ˣ} (hz : u.1 = bc K L d * sc z)
    (hzv : ∀ w : TameTaylorWilesSystems.Pl L, Valued.v (z.val w) = 1) : d ∈ QuaternionJacquetLanglands.productLevelSubgroup (IwahoriOrMaximalLevel V) := by
  refine Subgroup.mem_iInf.2 fun v => ?_
  have hv := Subgroup.mem_iInf.1 hd v
  rw [Subgroup.mem_comap, Subgroup.mem_inf] at hv ⊢
  refine ⟨?_, hv.2⟩
  have hk : SimpleTraceFormula.cp v d ∈ Kx v 2 := by rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hv.2
  unfold IwahoriOrMaximalLevel; split_ifs with hV
  · obtain ⟨w, hwS, P, hwP, hvP⟩ := hc.up v hV
    obtain ⟨ε, hε, hPh, -⟩ := hL.1 K L hKL Q C 𝒟 w v P hD hwP hvP (hc.gd w hwS)
    refine mem_Iw_of_valuation_lt_one hk ?_
    have h1 := valuation_lowerLeft_lt_one_of_mem_iwahori (x := 𝒟.D.p w u) (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hu).2 w) hwS)
    rw [𝒟.hp] at h1
    change Valued.v (AutomorphicRepresentationsGL.ev w (u.1.val 1 0)) < 1 at h1
    rw [ev_eq, hz, entry, hPh, map_mul, hε, hzv, mul_one] at h1
    change Valued.v (AutomorphicRepresentationsGL.ev v (d.val 1 0)) < 1
    rw [ev_eq]; exact h1
  · exact hk

lemma R_right (hL : T.Loci) (hKL : IsChainCMExtension K L) (𝒟 : RankTwoUnitaryDatum Q C) (hD : Dec Q C) {V : Set (TameTaylorWilesSystems.Pl K)}
    {S : Finset (TameTaylorWilesSystems.Pl L)} (hc : Cv V S) {f : FiniteAdelicGL2 K → ℂ} (hf : IsQuaternionicFormOfLevel Q V f) {u : U2 C}
    (hu : u ∈ 𝒟.D.lev S (iwahoriLevelType L 2)) (x : U2 C) : R C hD f (x * u) = R C hD f x := by
  obtain ⟨d, hd, z, hz, hzv⟩ := hD.int u (Subgroup.mem_inf.1 hu).1
  rw [R_mul hD hf.2 x u hz, hf.1.2 d (mem_prod_iwahoriOrMaximalLevel hL hKL 𝒟 hD hc hu hd hz hzv)]
  rfl

lemma lev_i (𝒟 : RankTwoUnitaryDatum Q C) {V : Set (TameTaylorWilesSystems.Pl K)} {S : Finset (TameTaylorWilesSystems.Pl L)} (hc : Cv V S) {w : TameTaylorWilesSystems.Pl L}
    (hw : Fr S w) {h : Gv w 2} (hh : h ∈ Kx w 2) : 𝒟.D.i w h ∈ 𝒟.D.lev S (iwahoriLevelType L 2) :=
  Subgroup.mem_inf.2 ⟨𝒟.D.iU w hw.1 h hh, Subgroup.mem_iInf.2 fun w' => Subgroup.mem_iInf.2 fun hw' => by
    rw [Subgroup.mem_comap, 𝒟.D.po w w' hw.1 (hc.gd w' hw') (hw.2 w' hw') h]; exact Subgroup.one_mem _⟩

lemma hecke_intertwine {F : Fld} [NumberField F] {v : TameTaylorWilesSystems.Pl F} {M₁ M₂ : Type} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (ρ₁ : Representation ℂ (Gv v 2) M₁) (ρ₂ : Representation ℂ (Gv v 2) M₂)
    (T : M₁ →ₗ[ℂ] M₂) (m : M₁) (h : ∀ x, ρ₂ x (T m) = T (ρ₁ x m)) (g : Gv v 2) :
    hkR ρ₂ (Kx v 2) (Kx v 2) 1 g (T m) = T (hkR ρ₁ (Kx v 2) (Kx v 2) 1 g m) := by
  have : Finite (Kx v 2 ⧸ cap (Kx v 2) (Kx v 2) g) := (TameTaylorWilesSystems.finIdx _ v 2 _ _ g).1
  have := Fintype.ofFinite (Kx v 2 ⧸ cap (Kx v 2) (Kx v 2) g)
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, h]

lemma hecke (hL : T.Loci) (hKL : IsChainCMExtension K L) (𝒟 : RankTwoUnitaryDatum Q C) (hD : Dec Q C) {V : Set (TameTaylorWilesSystems.Pl K)}
    {S : Finset (TameTaylorWilesSystems.Pl L)} (hc : Cv V S) {f : FiniteAdelicGL2 K → ℂ} (hf : IsQuaternionicFormOfLevel Q V f) {w : TameTaylorWilesSystems.Pl L} {v : TameTaylorWilesSystems.Pl K} {P : Ideal Zb}
    {t : ℂ} (hw : Ov w P) (hv : Ov v P) (hF : Fr S w) (ht : IsHeckeEigenform₃ f v t) : IsSphericalHeckeEigenform 𝒟.uc (R C hD f) w t := by
  obtain ⟨ε, hε, -, hi⟩ := hL.1 K L hKL Q C 𝒟 w v P hD hw hv hF.1
  intro ϖ hϖ
  set ϖ' := Units.map ε.symm.toRingHom.toMonoidHom ϖ
  have e1 : Units.map ε.toRingHom.toMonoidHom ϖ' = ϖ := Units.ext (by simp [ϖ'])
  have hu : Unif ϖ' := by
    unfold Unif at hϖ ⊢; rw [← hϖ, ← hε]; simp [ϖ']
  have hm : R C hD f ∈ TameTaylorWilesSystems.Iso (tr 𝒟.D w) (Kx w 2) 1 := by
    simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu'
    funext x
    simp [RankTwoModularityLifting.tr, R_right hL hKL 𝒟 hD hc hf (lev_i 𝒟 hc hF hu') x]
  have := hL.2 _ _ v w ε _ (tr 𝒟.D w) ϖ' hε _ hm
  rw [e1] at this
  refine this.trans ?_
  have hcomm : ∀ h : Gv v 2, ((tr 𝒟.D w).comp (Matrix.GeneralLinearGroup.map ε.toRingHom)) h (R C hD f) =
      R C hD (jr v h f) := fun h => by
    obtain ⟨z, hz⟩ := hi h
    funext x
    exact R_mul hD hf.2 x _ hz
  rw [hecke_intertwine _ _ (R C hD) f hcomm, ht ϖ' hu, map_smul]
  rfl

end UnitaryScalarDecomposition
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryScalarDecomposition
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}

def Inv (Φ : U2 C → ℂ) : Subgroup (U2 C) where
  carrier := {c | ∀ g, Φ (g * c) = Φ g}
  mul_mem' ha hb g := by rw [← mul_assoc, hb, ha]
  one_mem' g := by rw [mul_one]
  inv_mem' {a} ha g := by rw [← ha (g * a⁻¹), inv_mul_cancel_right]

variable (Q C) in
def Gen (𝒟 : RankTwoUnitaryDatum Q C) (S : Finset (TameTaylorWilesSystems.Pl L)) (B : Finset ℕ) : Subgroup (U2 C) := Subgroup.closure
  ((𝒟.D.lev S (iwahoriLevelType L 2) : Set (U2 C)) ∪ {δ | δ ∈ Q.ΔU C ∧ ∃ z, δ.1 = sc z} ∪
    {c | ∃ (w : TameTaylorWilesSystems.Pl L) (P : Ideal Zb) (ϖ : (Fv w)ˣ), Ov w P ∧ Off B P ∧ Gd (PolarisedDeformation.kp L) ∅ w ∧ Unif ϖ ∧ c = 𝒟.D.i w (diagonalPowerOnSet ϖ Finset.univ)})

lemma gen_inv (𝒟 : RankTwoUnitaryDatum Q C) {S : Finset (TameTaylorWilesSystems.Pl L)} {B : Finset ℕ} {Φ : U2 C → ℂ}
    (hΦ : Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU C) S (iwahoriLevelType L 2) 1)
    (hB : ∀ (w : TameTaylorWilesSystems.Pl L) P ϖ, Ov w P → Off B P → Gd (PolarisedDeformation.kp L) ∅ w → Unif ϖ → tr 𝒟.D w (diagonalPowerOnSet ϖ Finset.univ) Φ = Φ) :
    Gen Q C 𝒟 S B ≤ Inv Φ := by
  refine (Subgroup.closure_le _).2 ?_
  rintro c ((hc | ⟨hc, z, hz⟩) | ⟨w, P, ϖ, hw, hP, hg, hϖ, rfl⟩) g
  · rw [hΦ.2 c hc g]; simp [chB]
  · have : g * c = c * g := Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hz, Matrix.GeneralLinearGroup.scalar_commute])
    rw [this, hΦ.1 c hc g]
  · exact congrFun (hB w P ϖ hw hP hg hϖ) g

end UnitaryScalarDecomposition

theorem u4_of_gen (hG : ∀ (K L : Fld) [NumberField K] [NumberField L] [IsCMField L] [Algebra K L], IsChainCMExtension K L →
    ∀ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C) (S : Finset (TameTaylorWilesSystems.Pl L)) (B : Finset ℕ), Dec Q C →
    ∀ (c : U2 C) z, c.1 = sc z → c ∈ UnitaryScalarDecomposition.Gen Q C 𝒟 S B) : T.U4 := by
  intro K L _ _ _ _ hKL Q C 𝒟 S Φ B hD hΦ hB g c z hc
  exact UnitaryScalarDecomposition.gen_inv 𝒟 hΦ hB (hG K L hKL Q C 𝒟 S B hD c z hc) g

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)

noncomputable section
namespace RankTwoModularityLifting

theorem u1 (hL : T.Loci) : T.U1 := by
  intro K L _ _ _ _ hKL Q C 𝒟 V S f hD hc hf
  refine ⟨UnitaryScalarDecomposition.R C hD f, fun g d z h => UnitaryScalarDecomposition.R_eq hD hf.2 h,
    ⟨UnitaryScalarDecomposition.R_left hD hf.2 hf.1.1, fun u hu x => ?_⟩,
    fun w v P t hw hv hF ht => UnitaryScalarDecomposition.hecke hL hKL 𝒟 hD hc hf hw hv hF ht⟩
  rw [UnitaryScalarDecomposition.R_right hL hKL 𝒟 hD hc hf hu x]
  simp [chB]

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems WeilDeligneTheory.F WeilDeligneTheory.A
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc productLevelSubgroup)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryScalarHecke
variable {K L : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}

theorem mem_lev {F L : CharactersWithLocalConditions.Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) {Q : Finset (TameTaylorWilesSystems.Pl L)} {b : TameTaylorWilesSystems.Pl L → Fin a → ℕ} {g : Γ} :
    g ∈ D.lev Q b ↔ g ∈ U ∧ ∀ w ∈ Q, D.p w g ∈ Par w (b w) := by
  simp [Fac.lev, Subgroup.mem_inf, Subgroup.mem_iInf]

theorem mem_productLevel_iff {F : Type} [Field F] [NumberField F] {J : ∀ v : AdelicSymplecticBasics.Pl F, Subgroup (AutomorphicComparison.GLv (Fin 2) v)}
    {g : FiniteAdelicGL2 F} : g ∈ productLevelSubgroup J ↔ ∀ v, SimpleTraceFormula.cp v g ∈ J v ∧ SimpleTraceFormula.cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  simp [productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_inf]

theorem under_prime_of_place_over (hk : IsChainCMExtension K L) {w : TameTaylorWilesSystems.Pl L} {v : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (h : PlaceLiesOverAlong₂ (algebraMap K L) v w)
    (hP : TameTaylorWilesSystems.Ov w P) : TameTaylorWilesSystems.Ov v P := by
  refine ⟨hP.1, ?_⟩
  rw [← h, ← hP.2]
  ext a
  simp only [Ideal.under, Ideal.mem_comap]
  have e : algebraMap (𝓞 K) Zb a = algebraMap (𝓞 L) Zb (NumberField.RingOfIntegers.mapRingHom (algebraMap K L) a) :=
    Subtype.ext (hk.alg a).symm
  rw [e]

theorem par_map {v : TameTaylorWilesSystems.Pl K} {w : TameTaylorWilesSystems.Pl L} {f : Fv v →+* Fv w} (hf : Ex (algebraMap K L) f)
    (h : PlaceLiesOverAlong₂ (algebraMap K L) v w) {b : Fin 2 → ℕ} {x : Gv v 2} (hx : x ∈ Par v b) :
    Matrix.GeneralLinearGroup.map f x ∈ Par w b := by
  obtain ⟨e, e0, he⟩ := hf.val h
  have hx' := ((TameTaylorWilesSystems.finIdx _ v 2 b b 1).2.1 x).1 hx
  refine ((TameTaylorWilesSystems.finIdx _ w 2 b b 1).2.1 _).2 ⟨fun i j => ⟨?_, ?_⟩, fun i j l => ?_⟩
  · rw [show (Matrix.GeneralLinearGroup.map f x).val i j = f (x.val i j) from rfl, he]
    exact pow_le_one' (hx'.1 i j).1 e
  · rw [← map_inv, show (Matrix.GeneralLinearGroup.map f x⁻¹).val i j = f (x⁻¹.val i j) from rfl, he]
    exact pow_le_one' (hx'.1 i j).2 e
  · rw [show (Matrix.GeneralLinearGroup.map f x).val i j = f (x.val i j) from rfl, he]
    exact pow_lt_one' (hx'.2 i j l) e0

theorem component_baseChange_eq_map (w : TameTaylorWilesSystems.Pl L) (k : FiniteAdelicGL2 K) : SimpleTraceFormula.cp w (bc K L k) =
    Matrix.GeneralLinearGroup.map (UnitaryTraceComparison.CMClassFieldTheory.fu (E := K) w) (SimpleTraceFormula.cp (und (algebraMap K L) w) k) :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem component_scalar_apply (w : TameTaylorWilesSystems.Pl L) (y : (FiniteAdeles₄ L)ˣ) (i j : Fin 2) :
    (SimpleTraceFormula.cp w (sc y)).val i j = if i = j then y.val w else 0 := by
  by_cases h : i = j <;> simp [SimpleTraceFormula.cp, Matrix.scalar_apply, Matrix.diagonal, h] <;> rfl

theorem sc_par (w : TameTaylorWilesSystems.Pl L) (b : Fin 2 → ℕ) {z : (FiniteAdeles₄ L)ˣ} (hz : Valued.v (z.val w) = 1) :
    SimpleTraceFormula.cp w (sc z) ∈ Par w b := by
  have hi : Valued.v ((z⁻¹).val w) = 1 := by
    have e : z.val w * (z⁻¹).val w = 1 := congrArg (fun y : FiniteAdeles₄ L => y w) z.mul_inv
    have := congrArg Valued.v e
    rwa [map_mul, hz, one_mul, map_one] at this
  refine ((TameTaylorWilesSystems.finIdx _ w 2 b b 1).2.1 _).2 ⟨fun i j => ⟨?_, ?_⟩, fun i j l => ?_⟩
  · rw [component_scalar_apply]; split_ifs
    · exact hz.le
    · simp
  · rw [← map_inv, ← map_inv, component_scalar_apply]; split_ifs
    · exact hi.le
    · simp
  · rw [component_scalar_apply, if_neg (by rintro rfl; exact lt_irrefl _ l)]; simp

theorem det_le {v : TameTaylorWilesSystems.Pl K} {x : Matrix (Fin 2) (Fin 2) (Fv v)} (h : ∀ i j, Valued.v (x i j) ≤ 1) :
    Valued.v x.det ≤ 1 := by
  rw [Matrix.det_fin_two]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul] <;> exact mul_le_one' (h _ _) (h _ _)

theorem det_v {v : TameTaylorWilesSystems.Pl K} {x : Gv v 2} (hx : x ∈ Kx v 2) : Valued.v x.val.det = 1 := by
  have hx' := ((TameTaylorWilesSystems.finIdx _ v 2 (fun _ => 0) (fun _ => 0) 1).2.1 x).1 hx
  have a := det_le fun i j => (hx'.1 i j).1
  have b := det_le fun i j => (hx'.1 i j).2
  have e : x.val.det * (x⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have e' := congrArg Valued.v e
  rw [map_mul, map_one] at e'
  refine le_antisymm a ?_
  calc (1 : _) = Valued.v x.val.det * Valued.v (x⁻¹).val.det := e'.symm
    _ ≤ Valued.v x.val.det * 1 := mul_le_mul' le_rfl b
    _ = _ := mul_one _

theorem kap (hD : Dec Q C) (H : Hy Q C) (hk : IsChainCMExtension K L) (𝒟 : RankTwoUnitaryDatum Q C) {V : Set (TameTaylorWilesSystems.Pl K)} {S : Finset (TameTaylorWilesSystems.Pl L)}
    (hC : Cv V S) {k : FiniteAdelicGL2 K} (hkk : k ∈ productLevelSubgroup (IwahoriOrMaximalLevel V)) :
    ∃ (κ : U2 C) (s : (FiniteAdeles₄ L)ˣ), κ.1 = bc K L k * sc s ∧ κ ∈ 𝒟.D.lev S (iwahoriLevelType L 2) := by
  have hm := mem_productLevel_iff.1 hkk
  have hx : ∀ v, SimpleTraceFormula.cp v k ∈ Kx v 2 := fun v => by rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact (hm v).2
  have ht : ∀ v : TameTaylorWilesSystems.Pl K, Valued.v ((Matrix.GeneralLinearGroup.det k)⁻¹.val v) = 1 := fun v => by
    have e : (Matrix.GeneralLinearGroup.det k).val v * ((Matrix.GeneralLinearGroup.det k)⁻¹).val v = 1 :=
      congrArg (fun y : FiniteAdeles₄ K => y v) (Matrix.GeneralLinearGroup.det k).mul_inv
    have e' : Valued.v ((Matrix.GeneralLinearGroup.det k).val v) = 1 := by
      have := det_v (hx v)
      rwa [show (SimpleTraceFormula.cp v k).val.det = (Matrix.GeneralLinearGroup.det k).val v from
        (RingHom.map_det (AutomorphicRepresentationsGL.ev v) k.val).symm] at this
    have := congrArg Valued.v e
    rwa [map_mul, e', one_mul, map_one] at this
  obtain ⟨z, hz, e⟩ := hD.unit _ ht
  have hU : bc K L k * sc z ∈ U2 C := (H.u2 _ _).2 (Units.ext (by
    have : UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L (Matrix.GeneralLinearGroup.det k).val * (z.val * C.c z.val) = 1 := by
      rw [← e, ← map_mul, Units.mul_inv, map_one]
    exact this))
  have hp : ∀ (w : TameTaylorWilesSystems.Pl L) (b : Fin 2 → ℕ), SimpleTraceFormula.cp (und (algebraMap K L) w) k ∈ Par _ b →
      SimpleTraceFormula.cp w (bc K L k * sc z) ∈ Par w b := fun w b h => by
    rw [map_mul, component_baseChange_eq_map]
    exact mul_mem (par_map (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu w) (liesOver_placeBelow₂ _ w) h) (sc_par w b (hz w))
  refine ⟨⟨_, hU⟩, z, rfl, (mem_lev _).2 ⟨Subgroup.mem_subgroupOf.2 (mem_productLevel_iff.2 fun w => ?_), fun w hw => ?_⟩⟩
  · have h2 : SimpleTraceFormula.cp w (bc K L k * sc z) ∈ Kx w 2 := hp w _ (hx _)
    rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at h2
    exact ⟨h2, h2⟩
  · obtain ⟨P, hP⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w
    have hv : und (algebraMap K L) w ∈ V := hC.dn w hw _ P hP (under_prime_of_place_over hk (liesOver_placeBelow₂ _ w) hP)
    have h3 := (hm (und (algebraMap K L) w)).1
    rw [IwahoriOrMaximalLevel, if_pos hv] at h3
    rw [𝒟.hp w]
    exact hp w _ h3


theorem ext_lev (hD : Dec Q C) (H : Hy Q C) (hk : IsChainCMExtension K L) (𝒟 : RankTwoUnitaryDatum Q C) {V : Set (TameTaylorWilesSystems.Pl K)} {S : Finset (TameTaylorWilesSystems.Pl L)}
    (hC : Cv V S) {Φ : U2 C → ℂ} (hG : Good Q C Φ) (hΦ : Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU C) S (iwahoriLevelType L 2) 1) {k : FiniteAdelicGL2 K}
    (hkk : k ∈ productLevelSubgroup (IwahoriOrMaximalLevel V)) (x : FiniteAdelicGL2 K) : ext Q C Φ (x * k) = ext Q C Φ x := by
  obtain ⟨κ, s, e, m⟩ := kap hD H hk 𝒟 hC hkk
  rw [rt H hG e x]
  have : (fun g => Φ (g * κ)) = Φ := funext fun g => by
    rw [hΦ.2 κ m g]; simp [chB]
  rw [this]

theorem hecke_apply_intertwiner {v : TameTaylorWilesSystems.Pl K} {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (ρ₁ : Representation ℂ (Gv v 2) M) (ρ₂ : Representation ℂ (Gv v 2) N) (T : N →ₗ[ℂ] M) (g : Gv v 2) (m : N)
    (h : ∀ x, ρ₁ x (T m) = T (ρ₂ x m)) :
    hkR ρ₁ (Kx v 2) (Kx v 2) 1 g (T m) = T (hkR ρ₂ (Kx v 2) (Kx v 2) 1 g m) := by
  have := (TameTaylorWilesSystems.finIdx _ v 2 (fun _ => 0) (fun _ => 0) g).1
  have := Fintype.ofFinite (↥(Kx v 2) ⧸ cap (Kx v 2) (Kx v 2) g)
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, h]

theorem hecke (hL : T.Loci) (hk : IsChainCMExtension K L) (H : Hy Q C) (hD : Dec Q C) (𝒟 : RankTwoUnitaryDatum Q C) {V : Set (TameTaylorWilesSystems.Pl K)}
    {S : Finset (TameTaylorWilesSystems.Pl L)} (hC : Cv V S) {Φ : U2 C → ℂ} (hG : Good Q C Φ)
    (hΦ : Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU C) S (iwahoriLevelType L 2) 1) {w : TameTaylorWilesSystems.Pl L} {v : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} {t : ℂ}
    (hw : TameTaylorWilesSystems.Ov w P) (hv : TameTaylorWilesSystems.Ov v P) (hF : Fr S w) (hT : IsSphericalHeckeEigenform 𝒟.uc Φ w t) : IsHeckeEigenform₃ (ext Q C Φ) v t := by
  obtain ⟨ε, hε, -, hi⟩ := hL.1 K L hk Q C 𝒟 w v P hD hw hv hF.1
  intro ϖ hϖ
  have hiso : Φ ∈ Iso (tr 𝒟.D w) (Kx w 2) 1 := by
    refine (Submodule.mem_iInf _).2 fun u => (Submodule.mem_iInf _).2 fun hu => LinearMap.mem_ker.2 ?_
    have hm : 𝒟.D.i w u ∈ 𝒟.D.lev S (iwahoriLevelType L 2) := (mem_lev _).2 ⟨𝒟.D.iU w hF.1 u hu, fun w' hw' => by
      rw [𝒟.D.po w w' hF.1 (hC.gd w' hw') (hF.2 w' hw') u]; exact one_mem _⟩
    rw [LinearMap.sub_apply, Pi.one_apply, one_smul, Module.End.one_apply, sub_eq_zero]
    funext x
    show Φ (x * 𝒟.D.i w u) = Φ x
    rw [hΦ.2 _ hm x]; simp [chB]
  have e1 := hL.2 K L v w ε (U2 C → ℂ) (tr 𝒟.D w) ϖ hε Φ hiso
  have e2 := hT (Units.map ε.toRingHom.toMonoidHom ϖ) (by
    show Valued.v (ε ϖ.val) = _
    rw [hε]; exact hϖ)
  have e3 := hecke_apply_intertwiner (jr v) ((tr 𝒟.D w).comp (Matrix.GeneralLinearGroup.map ε.toRingHom)) (extensionLinearMap Q C)
    (diagonalPowerOnSet ϖ (firstS 2 1)) Φ fun h => by
      obtain ⟨z, hz⟩ := hi h
      exact funext fun y => rt H hG hz y
  have e4 : hkR (tr 𝒟.D w) (Kx w 2) (Kx w 2) 1
      (diagonalPowerOnSet (Units.map ε.toRingHom.toMonoidHom ϖ) (firstS 2 1)) Φ = t • Φ := e2
  rw [e4] at e1
  show hkR (jr v) (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) (extensionLinearMap Q C Φ) = t • extensionLinearMap Q C Φ
  rw [e3, ← e1, map_smul]

theorem hy (hH : QuaternionJacquetLanglands.AdelicHilbert90) (hA : QuaternionJacquetLanglands.Alg) (hk : IsChainCMExtension K L) (hD : Dec Q C) : Hy Q C := by
  obtain ⟨tr, fr, -⟩ := UnitaryAdelicDecomposition.kl_facts hk
  obtain ⟨-, -, -, -, -, -, hu, -, -, hn⟩ := hH K L C Q hk.alg fr
  obtain ⟨-, hd, -⟩ := hA K Q
  exact ⟨hu, hD.rat, hn, fun d => (hd d.val).2.1⟩

end UnitaryScalarHecke
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
theorem u3 (hL : T.Loci) (hH : QuaternionJacquetLanglands.AdelicHilbert90) (hA : QuaternionJacquetLanglands.Alg) : T.U3 := by
  intro K L _ _ _ _ hk Q C 𝒟 V S Φ hD hC h0 hΦ hZ
  have H := UnitaryScalarHecke.hy hH hA hk hD
  have hG : UnitaryScalarHecke.Good Q C Φ := ⟨hΦ.1, hZ⟩
  refine ⟨UnitaryScalarHecke.ext Q C Φ, UnitaryScalarHecke.ext_ne hD H hG h0, ⟨⟨?_, fun k hk' x => UnitaryScalarHecke.ext_lev hD H hk 𝒟 hC hG hΦ hk' x⟩,
    fun t x => UnitaryScalarHecke.ext_sc H hG t x⟩, fun w v P t hw hv hF hT => UnitaryScalarHecke.hecke hL hk H hD 𝒟 hC hG hΦ hw hv hF hT⟩
  rintro γ ⟨e, rfl⟩ x
  exact UnitaryScalarHecke.ext_Γ H hG e x
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc pw)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)
open Matrix.GeneralLinearGroup (scalar)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace NormOneIdeleGenerators
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}

lemma cheb : ClassCheb :=
  have h := WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements
  WeilDeligneTheory.classCheb h.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.1 WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1

lemma sc_mem {x : (FiniteAdeles₄ L)ˣ} : sc x ∈ U2 C ↔ x ∈ U1 C := by
  have e : QuaternionJacquetLanglands.θ C (sc x) = sc (C.u x)⁻¹ := by
    rw [QuaternionJacquetLanglands.UnitaryQuadraticExtension.th_def, QuaternionJacquetLanglands.UnitaryQuadraticExtension.map_sc, QuaternionJacquetLanglands.UnitaryQuadraticExtension.detInvMul_apply, QuaternionJacquetLanglands.UnitaryQuadraticExtension.det_sc, ← map_mul]
    exact congrArg _ (by rw [sq, mul_inv, inv_mul_cancel_right]; rfl)
  rw [QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_U2, e, mem_U1, mul_eq_one_iff_eq_inv]
  exact ⟨fun h => Units.ext (congrArg (fun g : FiniteAdelicGL2 L => g.val 0 0) h.symm), fun h => by rw [← h]⟩

lemma localProjection_eq_scalar {c : U2 C} {x : (FiniteAdeles₄ L)ˣ} (h : c.1 = sc x) (w : TameTaylorWilesSystems.Pl L) :
    pw C w c = scalar _ (Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom x) := by
  rw [← QuaternionJacquetLanglands.UnitaryQuadraticExtension.map_sc, ← h]; rfl

lemma par_sc {w : TameTaylorWilesSystems.Pl L} (b : Fin 2 → ℕ) {t : (Fv w)ˣ} (h : Valued.v t.val = 1) : scalar _ t ∈ Par w b := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j hij => ?_⟩
  · rw [← map_inv]; by_cases e : i = j <;>
      simp [-map_inv, e, h, Matrix.GeneralLinearGroup.coe_scalar, map_inv₀]
  · have e : i ≠ j := fun e => by simp [e] at hij
    simp [e]

lemma bad (B : Finset ℕ) : ∃ B' : Finset (TameTaylorWilesSystems.Pl L), ∀ w ∉ B', ∀ p ∈ B, p.Prime → (p : 𝓞 L) ∉ w.asIdeal := by
  have : (⋃ p ∈ (B.filter Nat.Prime : Set ℕ), {w : TameTaylorWilesSystems.Pl L | w.asIdeal ∣ Ideal.span {(p : 𝓞 L)}}).Finite :=
    (Finset.finite_toSet _).biUnion fun p hp => Ideal.finite_factors (by
      simpa using (Finset.mem_filter.1 hp).2.ne_zero)
  exact ⟨this.toFinset, fun w hw p hp hp' h => hw (this.mem_toFinset.2 (Set.mem_biUnion
    (Finset.mem_filter.2 ⟨hp, hp'⟩) (Ideal.dvd_span_singleton.2 h)))⟩

lemma off {w u : TameTaylorWilesSystems.Pl L} {a y} (h : IsIdeleSupportedAt w a y) (h1 : u ≠ w) (h2 : u ≠ conjPlace L w) : (y * (C.u y)⁻¹).val u = 1 := by
  have h3 : (C.u y).val u = 1 := by
    have := C.val (y.val - 1) (conjPlace L u)
    have h4 : (y.val - 1) (conjPlace L u) = 0 := sub_eq_zero.2 (h.2 _ fun e => h2 (by rw [← e, cPl_cPl]))
    rw [cPl_cPl, map_sub, map_one, h4, map_zero, map_eq_zero] at this
    exact sub_eq_zero.1 this
  have h5 : (y * (C.u y)⁻¹).val u * (C.u y).val u = y.val u :=
    congrArg (fun z : (FiniteAdeles₄ L)ˣ => z.val u) (inv_mul_cancel_right y (C.u y))
  rwa [h3, mul_one, h.2 u h1] at h5

lemma gen (hKL : IsChainCMExtension K L) (𝒟 : RankTwoUnitaryDatum Q C) (S : Finset (TameTaylorWilesSystems.Pl L)) (B : Finset ℕ) (hD : Dec Q C) {z : (FiniteAdeles₄ L)ˣ}
    (hz : z ∈ U1 C) : z ∈ ((UnitaryScalarDecomposition.Gen Q C 𝒟 S B).map (U2 C).subtype).comap sc := by
  obtain ⟨B', hB⟩ := bad (L := L) B
  obtain ⟨W, -, hW, hg⟩ := lemma61 cheb L C B'
  obtain ⟨a, ha, k, hk, hk', h, hh, rfl⟩ := hg z hz
  have hd := UnitaryDatumConstruction₂.dict L hKL.fd
  refine mul_mem (mul_mem ?_ ((Subgroup.closure_le _).2 ?_ hh)) ?_
  · have h1 : FiniteAdeleRing.unitEmbedding (𝓞 L) L a ∈ U1 C := mem_U1.2 (Units.ext (by
      refine (congrArg (algebraMap L (FiniteAdeles₄ L) a * ·) (C.ext a)).trans ?_
      rw [← map_mul, ha, map_one]; rfl))
    exact ⟨⟨_, sc_mem.2 h1⟩, Subgroup.subset_closure (.inl (.inr
      ⟨(hD.rat _).2 ⟨1, a, by rw [map_one, map_one, one_mul]; rfl⟩, _, rfl⟩)), rfl⟩
  · rintro _ ⟨w, hw, ϖ, y, hϖ, hy, rfl⟩
    obtain ⟨P, hP⟩ := hd.2.2.1 w
    have hs := (hW w hw).1
    have hG : Gd (PolarisedDeformation.kp L) ∅ w := fun P' hP' => ⟨fun _ h => by simp at h, (hd.2.2.2.2.1 w P' hP').2 hs⟩
    have h0 : ϖ ≠ 0 := by rintro rfl; simp at hϖ; exact WithZero.exp_ne_zero hϖ.symm
    refine ⟨⟨_, sc_mem.2 (delta_mem C y)⟩, Subgroup.subset_closure (.inr ⟨w, P, Units.mk0 ϖ h0, hP,
      fun p hp hp' h => hB w (hW w hw).2.1 p hp hp' ((hd.2.2.2.2.2.1 p w P hP).1 h), hG, hϖ, ?_⟩), rfl⟩
    refine QuaternionJacquetLanglands.UnitaryQuadraticExtension.ext_of_pw_eq C (w := w) ?_ fun u h1 h2 => ?_
    · rw [(𝒟.hi w hG _).1, localProjection_eq_scalar rfl, show Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom (y * (C.u y)⁻¹) = Units.mk0 ϖ h0 from
        Units.ext (delta_at C hs hy)]
      exact Units.ext (by simp [diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂])
    · rw [(𝒟.hi w hG _).2 u h1 h2, localProjection_eq_scalar rfl, show Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (y * (C.u y)⁻¹) = 1 from
        Units.ext (off hy h1 h2), map_one]
  · refine ⟨⟨_, sc_mem.2 hk⟩, Subgroup.subset_closure (.inl (.inl ⟨(QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_KU_iff C).2 fun w => ?_,
      Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun _ => ?_⟩)), rfl⟩
    · rw [localProjection_eq_scalar rfl, ← UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact par_sc _ (hk' w)
    · rw [Subgroup.mem_comap, 𝒟.hp, localProjection_eq_scalar rfl]; exact par_sc _ (hk' w)

end NormOneIdeleGenerators

theorem u4 : T.U4 := u4_of_gen fun _ _ _ _ _ _ hKL _ _ 𝒟 S B hD c _ hc => by
  obtain ⟨c', h, e⟩ := NormOneIdeleGenerators.gen hKL 𝒟 S B hD (NormOneIdeleGenerators.sc_mem.1 (hc ▸ c.2))
  exact (Subtype.ext (e.trans hc.symm) : c' = c) ▸ h

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial

set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryGaloisTrace
variable {l : ℕ} [Fact l.Prime]

theorem am_inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective

theorem tr_gen (r : Rep 2 (Ol l)) (g : G) :
    (gen r g).val.trace = algebraMap (Ol l) (Ql l) (r g).val.trace := by
  simp [gen, Matrix.trace, Fin.sum_univ_two]

theorem tr_red (r : Rep 2 (Ol l)) (g : G) :
    (red r g).val.trace = IsLocalRing.residue (Ol l) (r g).val.trace := by
  simp [red, Matrix.trace, Fin.sum_univ_two]

theorem trace_eq_neg_charpoly_coeff_one {R : Type} [CommRing R] [Nontrivial R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace = -M.charpoly.coeff 1 := by
  simpa using M.trace_eq_neg_charpoly_coeff

theorem cg_H {r : Rep 2 (Ol l)} {ρb : Rep 2 (kl l)} {g : G} (ι : Ql l ≃+* ℂ) (H : (Ol l)[X]) {c : ℂ}
    (h1 : ι (gen r g).val.trace = c) (h2 : ((H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom).coeff 1 = -c)
    (h3 : H.map (IsLocalRing.residue (Ol l)) = (ρb g).val.charpoly) :
    (red r g).val.trace = (ρb g).val.trace := by
  rw [coeff_map, coeff_map] at h2
  have h2' : ι (algebraMap (Ol l) (Ql l) (H.coeff 1)) = -c := h2
  have e : (r g).val.trace = -H.coeff 1 := am_inj (ι.injective (by
    rw [← tr_gen, h1, map_neg, map_neg]; linear_combination h2'))
  rw [tr_red, e, trace_eq_neg_charpoly_coeff_one, ← h3, coeff_map, map_neg]

theorem tr_int {r : Rep 2 (Ol l)} {g : G} (ι : Ql l ≃+* ℂ) {n : ℤ} (h : ι (gen r g).val.trace = n) :
    (r g).val.trace = n :=
  am_inj (ι.injective (by rw [← tr_gen, h, map_intCast, map_intCast]))

theorem tr_Z {R : Type} [CommRing R] [Nontrivial R] {M : Matrix (Fin 2) (Fin 2) R} {H : ℤ[X]}
    (h : M.charpoly = H.map (Int.castRingHom R)) : M.trace = ((-H.coeff 1 : ℤ) : R) := by
  rw [trace_eq_neg_charpoly_coeff_one, h, coeff_map]; simp

theorem iso_tr {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep 2 A} (h : Iso H r r') {g : G}
    (hg : g ∈ H) : (r' g).val.trace = (r g).val.trace ∧ (r' g).val.det = (r g).val.det := by
  obtain ⟨X, hX⟩ := h
  rw [hX g hg, Units.val_mul, Units.val_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det _) (Matrix.det _), mul_assoc, ← Matrix.det_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, mul_one]

theorem det_frob {K : Fld} {P : Ideal Zb} {R : Rep 2 (Ol l)} {φ : G}
    (hd : ∀ g ∈ Gal K, eps l g * (gen R g).val.det = 1) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hφ : IsFrob K P φ) : (gen R φ⁻¹).val.det = (GaloisComparison.qq K P : Ql l) := by
  have h1 := hd _ (inv_mem hφ.1)
  have h2 : eps l φ * eps l φ⁻¹ = 1 := by rw [← LocalLiftingRing.B.eps_mul, mul_inv_cancel, LocalLiftingRing.B.eps_one]
  rw [← LocalLiftingRing.B.eps_frob hP hl hφ]
  calc _ = eps l φ * (eps l φ⁻¹ * (gen R φ⁻¹).val.det) := by rw [← mul_assoc, h2, one_mul]
    _ = _ := by rw [h1, mul_one]

theorem large_mono₂ {C C' : ℕ} {L : Fld} (h : C' ≤ C) (hl : PolarisedDeformation.Lrg C l L) : PolarisedDeformation.Lrg C' l L :=
  ⟨lt_of_le_of_lt h hl.1, hl.2⟩

theorem off_l {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) (hB : l ∈ B) : (l : Zb) ∉ P :=
  h l hB Fact.out

theorem off_sub {B B' : Finset ℕ} {P : Ideal Zb} (h : Off B P) (hB : B' ⊆ B) : Off B' P :=
  fun p hp => h p (hB hp)

theorem sphericalHeckeEigenvalue_unique {a : ℕ} {L : Fld} [NumberField L] {𝒰 : DefiniteUnitaryDatum₂ a L} {Φ : 𝒰.Γ → ℂ} {w : TameTaylorWilesSystems.Pl L} {t s : ℂ}
    (h0 : Φ ≠ 0) (h : IsSphericalHeckeEigenform 𝒰 Φ w t) (h' : IsSphericalHeckeEigenform 𝒰 Φ w s) : t = s := by
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w
  exact smul_left_injective ℂ h0 ((h ϖ hϖ).symm.trans (h' ϖ hϖ))

theorem adm_S {K L : Fld} [NumberField L] {V : Set (TameTaylorWilesSystems.Pl K)} {S : Finset (TameTaylorWilesSystems.Pl L)} (h : Cv V S) :
    Adm (PolarisedDeformation.kp L) ∅ S (iwahoriLevelType L 2) (1 : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → Fv w → ℂ) :=
  ⟨fun w hw => ⟨h.gd w hw, fun _ _ h => h, fun i => i.isLt, fun _ => ⟨rfl, fun _ _ _ _ => by simp,
    fun _ _ => rfl⟩⟩, h.ap⟩

theorem placesCover_nil {K L : Fld} : Cv (∅ : Set (TameTaylorWilesSystems.Pl K)) (∅ : Finset (TameTaylorWilesSystems.Pl L)) :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem placesUnder_empty (K : Fld) [NumberField K] : PlacesUnder K ∅ = ∅ := by simp [PlacesUnder]

end UnitaryGaloisTrace
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 bc)
open AutomorphicRepresentationsGL (Cusp)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryGaloisTrace
variable {K L : Fld} [NumberField K] [NumberField L]

theorem phi_ne [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L} {l' : ℕ} [Fact l'.Prime]
    {ι' : Ql l' ≃+* ℂ} {π' : Cusp K (Fin 2)} {Sr : Rep 2 (Ol l')} (hkp : PolarisedDeformation.kp L = K)
    (u2 : ∀ f : FiniteAdelicGL2 K → ℂ, f ≠ 0 → (∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x) →
      (∀ (g : U2 C) d z, g.1 = bc K L d * sc z → f d = 0) →
      ∀ (v : TameTaylorWilesSystems.Pl K) P t, Ov v P → ¬ PolarisedDeformation.Spl L P → IsHeckeEigenform₃ f v t → t = 0)
    (ne2 : ∀ B : Finset ℕ, ¬ ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B P → ¬ loc K P ≤ Gal L → IsFrob K P φ →
      (red Sr φ⁻¹).val.trace = 0)
    {f : FiniteAdelicGL2 K → ℂ} (hf0 : f ≠ 0) (hfΓ : ∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x)
    (hTD : ∀ P hP, IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π' P hP).coeff 1)) (hA : TotallyRealModularity.HeckeCongruentAlmostEverywhere ι' π' (red Sr))
    {Φ : U2 C → ℂ} (hΦ : ∀ (g : U2 C) d z, g.1 = bc K L d * sc z → Φ g = f d) : Φ ≠ 0 := by
  rintro rfl
  obtain ⟨B, hB⟩ := hA
  refine ne2 B fun P φ hP hoff hns hφ => ?_
  obtain ⟨H, h1, h2⟩ := (hB P hP hoff).2 φ hφ
  have t0 := u2 f hf0 hfΓ (fun g d z e => by simpa using (hΦ g d z e).symm) _ P _ (UnitaryFormTowers.liesOver_place₂ hP)
    (by rw [PolarisedDeformation.Spl, hkp]; exact hns) (hTD P hP)
  rw [← h1, coeff_map, coeff_map, neg_eq_zero] at t0
  have e : H.coeff 1 = 0 := am_inj (ι'.injective (by rw [map_zero, map_zero]; exact t0))
  rw [trace_eq_neg_charpoly_coeff_one, ← h2, coeff_map, e, map_zero, neg_zero]

theorem tr0 {l' : ℕ} [Fact l'.Prime] {ι' : Ql l' ≃+* ℂ} {π' : Cusp K (Fin 2)} {Sr ρ : Rep 2 (Ol l')}
    {𝒰 : DefiniteUnitaryDatum₂ 2 L} {Φ : 𝒰.Γ → ℂ} {f : FiniteAdelicGL2 K → ℂ} (hkp : PolarisedDeformation.kp L = K) (hGd : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P)) (hsp : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.Spl L P → GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧
      ∀ φ, IsFrob L P φ ↔ IsFrob K P φ)
    (hx : ∀ (w : TameTaylorWilesSystems.Pl L) P φ t, Fr ∅ w → Ov w P → (l' : Zb) ∉ P → IsFrob L P φ → IsSphericalHeckeEigenform 𝒰 Φ w t →
      ι' (gen ρ φ⁻¹).val.trace = t)
    (hTU : ∀ (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P t, Ov w P → Ov v P → Fr ∅ w → IsHeckeEigenform₃ f v t → IsSphericalHeckeEigenform 𝒰 Φ w t)
    (hTD : ∀ P hP, IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π' P hP).coeff 1)) (hA : TotallyRealModularity.HeckeCongruentAlmostEverywhere ι' π' (red Sr)) :
    ∃ B : Finset ℕ, ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd K ∅ w → Ov w P → Off B P → IsFrob L P φ →
      (red ρ φ⁻¹).val.trace = (red Sr φ⁻¹).val.trace := by
  obtain ⟨B, hB⟩ := hA
  refine ⟨insert l' B, fun w P φ hw hP hoff hφ => ?_⟩
  have hw' : Gd (PolarisedDeformation.kp L) ∅ w := by rw [hkp]; exact hw
  have hF : Fr ∅ w := ⟨hw', by simp⟩
  obtain ⟨H, h1, h2⟩ := (hB P hP.1 (off_sub hoff (Finset.subset_insert _ _))).2 φ
    (((hsp P hP.1 ((hGd w P hP).1 hw')).2.2 φ).1 hφ)
  refine cg_H ι' H (hx w P φ _ hF hP (off_l hoff (Finset.mem_insert_self _ _)) hφ
    (hTU w _ P _ hP (UnitaryFormTowers.liesOver_place₂ hP.1) hF (hTD P hP.1))) ?_ h2
  rw [h1, neg_neg]

theorem live_of_occ_iw {l : ℕ} [Fact l.Prime] {𝒰 : DefiniteUnitaryDatum₂ 2 L} {S : Finset (TameTaylorWilesSystems.Pl L)}
    (hS : Adm (PolarisedDeformation.kp L) ∅ S (iwahoriLevelType L 2) (1 : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → Fv w → ℂ))
    (hl : ∀ w ∈ S, ∀ P, Ov w P → (l : Zb) ∉ P) {x : 𝒰.X} (h : 𝒰.OccursAtLevel₃ S (iwahoriLevelType L 2) 1 x) : 𝒰.OccursAtTameParahoricLevel l x :=
  ⟨S, iwahoriLevelType L 2, 1, hS, hl, h⟩

theorem isSphericalHeckeEigenform_trace_frobenius {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {𝒰 : DefiniteUnitaryDatum₂ 2 L} {r : 𝒰.X → Rep 2 (Ol l)}
    (hr : IsGal 𝒰 ι r) {x : 𝒰.X} (hx : 𝒰.OccursAtTameParahoricLevel l x) {S : Finset (TameTaylorWilesSystems.Pl L)} {Φ : 𝒰.Γ → ℂ}
    (hV : Φ ∈ 𝒰.V x) (h0 : Φ ≠ 0) (hI : ∀ w, Fr S w → Φ ∈ Iso (tr 𝒰.D w) (Kx w 2) 1) :
    ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Fr S w → Ov w P → (l : Zb) ∉ P → IsFrob L P φ →
      IsSphericalHeckeEigenform 𝒰 Φ w (ι (gen (r x) φ⁻¹).val.trace) := fun w P φ hF hP hl hφ ϖ hϖ =>
  have hm : Φ ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w 2) 1 := ⟨hV, hI w hF⟩
  (hr.sph x w P hx hF.1 hP hl ((Submodule.ne_bot_iff _).2 ⟨Φ, hm, h0⟩)).2 ϖ φ hϖ hφ Φ hm

end UnitaryGaloisTrace
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryGaloisTrace
variable {K L : Fld} [NumberField K] [NumberField L]

theorem tr1 {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {ι : Ql l ≃+* ℂ} {ι' : Ql l' ≃+* ℂ} {𝒰 : DefiniteUnitaryDatum₂ 2 L}
    {S : Finset (TameTaylorWilesSystems.Pl L)} {U : Set (Ideal Zb)} {Φ : 𝒰.Γ → ℂ} {ρ' Sr : Rep 2 (Ol l')} {ρ R : Rep 2 (Ol l)}
    (hkp : PolarisedDeformation.kp L = K) (hGd : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P)) (hsp : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.Spl L P → GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧
      ∀ φ, IsFrob L P φ ↔ IsFrob K P φ) (hFrS : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U))
    (hU : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P) (h0 : Φ ≠ 0)
    (e1 : ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Fr S w → Ov w P → (l' : Zb) ∉ P → IsFrob L P φ →
      IsSphericalHeckeEigenform 𝒰 Φ w (ι' (gen ρ' φ⁻¹).val.trace))
    (e2 : ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Fr S w → Ov w P → (l : Zb) ∉ P → IsFrob L P φ →
      IsSphericalHeckeEigenform 𝒰 Φ w (ι (gen ρ φ⁻¹).val.trace))
    (iso : AutomorphyLiftingStatement.Iso (Gal L) (gen Sr) (gen ρ'))
    (cmp : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob K P φ → ∃ H : ℤ[X],
      (Sr φ⁻¹).val.charpoly = H.map (Int.castRingHom _) ∧ (red R φ⁻¹).val.charpoly = H.map (Int.castRingHom _)) :
    ∃ B : Finset ℕ, ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd K ∅ w → Ov w P → Off B P → IsFrob L P φ →
      (red ρ φ⁻¹).val.trace = (red R φ⁻¹).val.trace := by
  obtain ⟨B1, hB1⟩ := cmp
  obtain ⟨B2, hB2⟩ := hU
  refine ⟨insert l (insert l' (B1 ∪ B2)), fun w P φ hw hP hoff hφ => ?_⟩
  have hw' : Gd (PolarisedDeformation.kp L) ∅ w := by rw [hkp]; exact hw
  have hS := (hGd w P hP).1 hw'
  have hF := (hFrS w P hP).2 ⟨hS, fun h => hB2 P h (off_sub hoff fun x hx => by simp [hx])⟩
  obtain ⟨H, h1, h2⟩ := hB1 P hP.1 (off_sub hoff fun x hx => by simp [hx]) φ (((hsp P hP.1 hS).2.2 φ).1 hφ)
  have t1 := sphericalHeckeEigenvalue_unique h0 (e1 w P φ hF hP (off_l hoff (by simp)) hφ) (e2 w P φ hF hP (off_l hoff (by simp)) hφ)
  rw [(iso_tr iso (inv_mem hφ.1)).1, tr_gen, tr_Z h1, map_intCast, map_intCast] at t1
  rw [tr_red, tr_int ι t1.symm, tr_Z h2, map_intCast]

theorem central_character_trivial_at_split_places {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {𝒰 : DefiniteUnitaryDatum₂ 2 L} {r : 𝒰.X → Rep 2 (Ol l)}
    (hD : Det 𝒰 ι r) {x : 𝒰.X} (hx : 𝒰.OccursAtTameParahoricLevel l x) {R : Rep 2 (Ol l)} (iso : AutomorphyLiftingStatement.Iso (Gal L) (gen R) (gen (r x)))
    (hd : ∀ g ∈ Gal L, eps l g * (gen R g).val.det = 1) {S : Finset (TameTaylorWilesSystems.Pl L)} {U : Set (Ideal Zb)}
    {Φ : 𝒰.Γ → ℂ} (hV : Φ ∈ 𝒰.V x) (hI : ∀ w, Fr S w → Φ ∈ Iso (tr 𝒰.D w) (Kx w 2) 1)
    (hGd : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P)) (hFrS : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U)) (hU : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P) :
    ∃ B : Finset ℕ, ∀ (w : TameTaylorWilesSystems.Pl L) P ϖ, Ov w P → Off B P → Gd (PolarisedDeformation.kp L) ∅ w → Unif ϖ →
      tr 𝒰.D w (diagonalPowerOnSet ϖ Finset.univ) Φ = Φ := by
  obtain ⟨B, hB⟩ := hU
  refine ⟨insert l B, fun w P ϖ hP hoff hw hϖ => ?_⟩
  have hF := (hFrS w P hP).2 ⟨(hGd w P hP).1 hw, fun h => hB P h (off_sub hoff (Finset.subset_insert _ _))⟩
  have := hP.1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  have hl := off_l hoff (Finset.mem_insert_self _ _)
  have e := hD x w P ϖ φ hx hw hP hl hϖ hφ Φ ⟨hV, hI w hF⟩
  rw [(iso_tr iso (inv_mem hφ.1)).2, det_frob hd hP.1 hl hφ, ClassFieldsTheory.R.residueCard_eq_absNorm₄ hP.2, map_natCast,
    show (2 * (2 - 1) / 2 : ℕ) = 1 from rfl, pow_one] at e
  have hN : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  exact smul_right_injective _ hN e

theorem eig {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {𝒰 : DefiniteUnitaryDatum₂ 2 L} {S : Finset (TameTaylorWilesSystems.Pl L)} {U : Set (Ideal Zb)}
    {Φ : 𝒰.Γ → ℂ} {ρ R : Rep 2 (Ol l)} {f : FiniteAdelicGL2 K → ℂ} (hsp : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.Spl L P → GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧
      ∀ φ, IsFrob L P φ ↔ IsFrob K P φ) (hFrS : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U))
    (e2 : ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Fr S w → Ov w P → (l : Zb) ∉ P → IsFrob L P φ →
      IsSphericalHeckeEigenform 𝒰 Φ w (ι (gen ρ φ⁻¹).val.trace))
    (iso : AutomorphyLiftingStatement.Iso (Gal L) (gen R) (gen ρ))
    (hu3 : ∀ (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P t, Ov w P → Ov v P → Fr S w → IsSphericalHeckeEigenform 𝒰 Φ w t → IsHeckeEigenform₃ f v t)
    (P : Ideal Zb) (hP : P.IsMaximal) (φ : G) (hU : P ∉ U) (hl : (l : Zb) ∉ P) (hS : PolarisedDeformation.Spl L P)
    (hφ : IsFrob K P φ) : IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (ι (gen R φ⁻¹).val.trace) := by
  have hφL := ((hsp P hP hS).2.2 φ).2 hφ
  have hw := UnitaryFormTowers.liesOver_place₂ (K := L) hP
  have hF := (hFrS _ P hw).2 ⟨hS, hU⟩
  have h := hu3 _ _ P _ hw (UnitaryFormTowers.liesOver_place₂ hP) hF (e2 _ P φ hF hw hl hφL)
  rwa [(iso_tr iso (inv_mem hφL.1)).1] at h

theorem frobenius_heckePolynomial_of_trace {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {U : Set (Ideal Zb)}
    {f : FiniteAdelicGL2 K → ℂ} {π : Cusp K (Fin 2)} (hd : ∀ g ∈ Gal K, eps l g * (gen R g).val.det = 1)
    (hπ : ∀ P hP t, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) t → TotallyRealModularity.hp2 π P hP = X ^ 2 - C t * X + C (GaloisComparison.qq K P : ℂ))
    (P : Ideal Zb) (hP : P.IsMaximal) (hU : P ∉ U) (hl : (l : Zb) ∉ P) (hR : Unram K P R)
    (hE : ∀ φ, IsFrob K P φ → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (ι (gen R φ⁻¹).val.trace)) :
    PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R (TotallyRealModularity.hp2 π P hP) :=
  ⟨hR, fun φ hφ => by
    rw [hπ P hP _ hU (hE φ hφ), Matrix.charpoly_fin_two, det_frob hd hP hl hφ]; simp⟩

theorem not_alt {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {U : Set (Ideal Zb)}
    {f : FiniteAdelicGL2 K → ℂ} (hkp : PolarisedDeformation.kp L = K) (hGd : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P)) (hsp : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.Spl L P → GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧
      ∀ φ, IsFrob L P φ ↔ IsFrob K P φ) (hU : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P)
    (hE : ∀ P hP φ, P ∉ U → (l : Zb) ∉ P → PolarisedDeformation.Spl L P → IsFrob K P φ →
      IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (ι (gen R φ⁻¹).val.trace))
    (ne1 : ∀ B : Finset ℕ, ¬ ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd K ∅ w → Ov w P → Off B P → IsFrob L P φ →
      (gen R φ⁻¹).val.trace ^ 2 = ((GaloisComparison.qq L P : Ql l) + 1) ^ 2)
    (alt : ∀ P hP t, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) t → t ^ 2 = ((GaloisComparison.qq K P : ℂ) + 1) ^ 2) : False := by
  obtain ⟨B, hB⟩ := hU
  refine ne1 (insert l B) fun w P φ hw hP hoff hφ => ?_
  have hS := (hGd w P hP).1 (by rw [hkp]; exact hw)
  have hPU : P ∉ U := fun h => hB P h (off_sub hoff (Finset.subset_insert _ _))
  have h := alt P hP.1 _ hPU (hE P hP.1 φ hPU (off_l hoff (Finset.mem_insert_self _ _)) hS
    (((hsp P hP.1 hS).2.2 φ).1 hφ))
  rw [(hsp P hP.1 hS).1]
  exact ι.injective (by simpa using h)

end UnitaryGaloisTrace
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open NumberField (IsCMField)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryGaloisTrace

theorem rep_mono {l : ℕ} [Fact l.Prime] {H H' : Subgroup G} {ρ : Rep 2 (Ol l)} (h : IsRep H ρ) (hH : H' ≤ H) :
    IsRep H' ρ :=
  ⟨fun a ha b hb => h.1 a (hH ha) b (hH hb), h.2.mono hH⟩

theorem gal_le {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := IntermediateField.fixingSubgroup_le h

end UnitaryGaloisTrace
open UnitaryGaloisTrace

theorem rankTwoLifting_of (hL : IwahoriLevelLifting₂) (hM : IwahoriLevelMonotone) (hQ : QDec) (hG : UnitaryDatumGaloisRepsExist) (d1 : T.D1) (d2 : T.D2) (u1 : T.U1)
    (u2 : T.U2') (u3 : T.U3) (u4 : T.U4) (pk : T.Pick) (cg : T.CgOf) (ne : T.BigNotEisensteinNotInduced) (di : T.CompositumCMProperties)
    (gl : BaseChangeAndInduction.Glob) (cc : TotallyRealModularity.CentralCharacterFromSatake) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (gj : QuaternionJacquetLanglands.QuaternionToGL2Transfer) (one : QuaternionJacquetLanglands.One) : TotallyRealModularity.Lift2 := by
  obtain ⟨C₀, hG⟩ := hG
  obtain ⟨CL, hL⟩ := hL 2
  refine ⟨max CL (max C₀ 3), fun l l' _ _ K E₀ _ ι ι' U π' R Sr ch hπ' hA => ?_⟩
  obtain ⟨bs, ⟨lr, lr'⟩, ⟨lv, lv'⟩, ⟨tg, tg'⟩, cmp, -⟩ := ch
  have hl2 : l ≠ 2 := by have := lt_of_le_of_lt (le_max_of_le_right (le_max_right C₀ 3)) lr.1; omega
  have hl'2 : l' ≠ 2 := by have := lt_of_le_of_lt (le_max_of_le_right (le_max_right C₀ 3)) lr'.1; omega
  have c0 : C₀ ≤ max CL (max C₀ 3) := le_max_of_le_right (le_max_left _ _)
  have cL : CL ≤ max CL (max C₀ 3) := le_max_left _ _
  set L : Fld := K ⊔ E₀ with hLd
  have fd : PolarisedDeformation.Fd L := bs.2.2.1
  have hkp : PolarisedDeformation.kp L = K := bs.2.2.2
  haveI : FiniteDimensional ℚ L := fd.1.fd
  haveI : NumberField L := {}
  haveI : IsCMField L := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds L fd).some
  letI : Algebra K L := (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ E₀)).toRingHom.toAlgebra
  have kl : IsChainCMExtension K L := ⟨fun _ => rfl, fd, hkp⟩
  obtain ⟨hCM, hrk, hsp0, hGd, hDU⟩ := di K E₀ L rfl bs
  have hsp := fun P hP => (hsp0 P hP).2
  have hLK := gal_le hCM.le
  obtain ⟨hfin, S, hCv, hFrS, hTT⟩ := hDU U l lv
  obtain ⟨Q, Cc, 𝒟, hG⟩ := hG K L kl
  obtain ⟨hDec, hSoft⟩ := hQ K L kl Q Cc
  obtain ⟨f', hf0, hDF, hTD⟩ := d1 gl ji K Q ∅ π' bs.1 hrk hSoft (by simp [placesUnder_empty]) (by simp) hπ'
  have hTD' : ∀ P hP, IsHeckeEigenform₃ f' (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π' P hP).coeff 1) := fun P hP => hTD P hP (by simp)
  rw [placesUnder_empty] at hDF
  obtain ⟨Φ', hΦ', hSQ', hTU'⟩ := u1 K L kl Q Cc 𝒟 ∅ ∅ f' hDec placesCover_nil hDF
  have hΦ0 : Φ' ≠ 0 := phi_ne hkp (fun f h0 hΓ hv => u2 K L kl Q Cc f hDec h0 hΓ hv)
    (fun B => (ne l' K L Sr B hCM hl'2 tg'.rep tg'.det tg'.big.1).2) hf0 hDF.1.1 hTD' hA hΦ'
  obtain ⟨r', hr'G, -, hr'C⟩ := hG l' ι' (large_mono₂ c0 lr')
  obtain ⟨hTriv', hTgt'⟩ := hTT l' Sr lv' tg' lr'.2
  obtain ⟨x₀, hOcc0, hx0⟩ := (pk 2 l' L ι' 𝒟.uc r' ∅ (iwahoriLevelType L 2) 1 (by simp [Adm])).2 hr'G (by simp) Φ' hSQ' hΦ0
  obtain ⟨B0, hB0⟩ := tr0 hkp hGd hsp hx0 hTU' hTD' hA
  have Cg0 := cg 2 l' K L (r' x₀) Sr B0 hCM (hr'G.cont x₀ ⟨∅, iwahoriLevelType L 2, 1, by simp [Adm], by simp, hOcc0⟩)
    (rep_mono tg'.rep hLK) hB0
  obtain ⟨x₁, hOcc1, hiso1⟩ := hL l' L ι' 𝒟.uc r' S Sr x₀ two_pos fd.1 (large_mono₂ cL lr') hr'G
    (hr'C (red Sr) tg'.big tg'.cx) tg'.big hTriv' hTgt' (hM 2 L 𝒟.uc ∅ S x₀ (Finset.empty_subset _) hOcc0) Cg0
  obtain ⟨r, hrG, hrD, hrC⟩ := hG l ι (large_mono₂ c0 lr)
  obtain ⟨hTriv, hTgt⟩ := hTT l R lv tg lr.2
  have hAS := adm_S hCv
  have hI := fun {Φ} (h : Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU Cc) S (iwahoriLevelType L 2) 1) w hF => (pk 2 l L ι 𝒟.uc r S (iwahoriLevelType L 2) 1 hAS).1 w hF h
  obtain ⟨Φ₁, ⟨hV1, hSQ1⟩, h01⟩ := (Submodule.ne_bot_iff _).1 hOcc1
  have obj568 : 𝒟.uc.OccursAtTameParahoricLevel l x₁ := live_of_occ_iw hAS hTriv.ne hOcc1
  obtain ⟨B1, hB1⟩ := tr1 hkp hGd hsp hFrS lv.fin h01
    (isSphericalHeckeEigenform_trace_frobenius hr'G (live_of_occ_iw hAS hTriv'.ne hOcc1) hV1 h01 (hI hSQ1)) (isSphericalHeckeEigenform_trace_frobenius hrG obj568 hV1 h01 (hI hSQ1)) hiso1 cmp
  have Cg1 := cg 2 l K L (r x₁) R B1 hCM (hrG.cont x₁ obj568) (rep_mono tg.rep hLK) hB1
  obtain ⟨x₂, hOcc2, hiso2⟩ := hL l L ι 𝒟.uc r S R x₁ two_pos fd.1 (large_mono₂ cL lr) hrG
    (hrC (red R) tg.big tg.cx) tg.big hTriv hTgt hOcc1 Cg1
  obtain ⟨Φ₂, ⟨hV2, hSQ2⟩, h02⟩ := (Submodule.ne_bot_iff _).1 hOcc2
  have obj569 : 𝒟.uc.OccursAtTameParahoricLevel l x₂ := live_of_occ_iw hAS hTriv.ne hOcc2
  obtain ⟨B2, hB2⟩ := central_character_trivial_at_split_places hrD obj569 hiso2 (fun g hg => tg.det g (hLK hg)) hV2 (hI hSQ2) hGd hFrS lv.fin
  obtain ⟨f, hf0, hDFf, hTDf⟩ := u3 K L kl Q Cc 𝒟 (PlacesUnder K U) S Φ₂ hDec hCv h02 hSQ2
    (u4 K L kl Q Cc 𝒟 S Φ₂ B2 hDec hSQ2 hB2)
  have hE := eig hsp hFrS (isSphericalHeckeEigenform_trace_frobenius hrG obj569 hV2 h02 (hI hSQ2)) hiso2 hTDf
  rcases d2 gl cc gj one K Q U f bs.1 hrk hSoft hfin (fun P hP => ⟨lv.max P hP, lv.inv P hP⟩) hf0 hDFf with
    ⟨π, hπU, hπ⟩ | alt
  · exact ⟨π, hπU, fun P hP hU hl hD => frobenius_heckePolynomial_of_trace tg.det hπ P hP hU hl (tg.unr P hP hU hl)
      fun φ hφ => hE P hP φ hU hl ((hsp0 P hP).1.2 fun g hg => hD (Subgroup.mem_inf.1 hg).1) hφ⟩
  · exact (not_alt hkp hGd hsp lv.fin hE (fun B => (ne l K L R B hCM hl2 tg.rep tg.det tg.big.1).1) alt).elim

end RankTwoModularityLifting

end
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Matrix
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 bc localToFiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryDeterminantCharacter
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}
theorem van (hU2 : ∀ (d : FiniteAdelicGL2 K) (z : (FiniteAdeles₄ L)ˣ), bc K L d * GeneralLinearGroup.scalar _ z ∈ U2 C ↔
      QuaternionJacquetLanglands.bcI K L (GeneralLinearGroup.det d) * (z * C.u z) = 1)
    {f : FiniteAdelicGL2 K → ℂ} (hΓ : ∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x)
    (h0 : ∀ (g : U2 C) d z, g.1 = bc K L d * sc z → f d = 0) {g : FiniteAdelicGL2 K} (hg : g ∈ Q.Γ ⊔ QuaternionJacquetLanglands.NormDeterminantSubgroup K C) :
    f g = 0 := by
  have : (QuaternionJacquetLanglands.NormDeterminantSubgroup K C).Normal := Subgroup.Normal.comap (Subgroup.Normal.comap (Subgroup.normal_of_isMulCommutative _) _) _
  have hg' : g ∈ (Q.Γ : Set (FiniteAdelicGL2 K)) * (QuaternionJacquetLanglands.NormDeterminantSubgroup K C : Set (FiniteAdelicGL2 K)) := by rw [← Subgroup.mul_normal]; exact hg
  obtain ⟨γ, hγ, n, hn, rfl⟩ := Set.mem_mul.1 hg'
  rw [hΓ γ hγ]
  obtain ⟨z, hz⟩ := hn
  refine h0 ⟨_, (hU2 n z⁻¹).2 ?_⟩ n z⁻¹ rfl
  rw [← hz, MonoidHom.mul_apply, MonoidHom.id_apply, map_inv, mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel,
    one_mul]
theorem hecke_apply_eq_zero_of_vanishing {v : TameTaylorWilesSystems.Pl K} (f : FiniteAdelicGL2 K → ℂ) (g₀ : FiniteAdelicGL2 K) (ϖ : (Fv v)ˣ)
    (h : ∀ k ∈ Kx v 2, f (g₀ * localToFiniteAdelicGL2 v (k * diagonalPowerOnSet ϖ (firstS 2 1))) = 0) :
    hkR (jr v) (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) f g₀ = 0 := by
  unfold hkR
  refine finsum_induction (p := fun E : Module.End ℂ (FiniteAdelicGL2 K → ℂ) => E f g₀ = 0) (by simp)
    (fun a b ha hb => by simp [ha, hb]) fun c => ?_
  simpa [jr, SymplecticTransfer.rt] using h _ (c.out : Kx v 2).2
theorem characterDet_mul (η : AutomorphicRepresentationsGL.Hecke K) (a b : FiniteAdelicGL2 K) : QuaternionJacquetLanglands.chD η (a * b) = QuaternionJacquetLanglands.chD η a * QuaternionJacquetLanglands.chD η b := by
  unfold QuaternionJacquetLanglands.chD
  rw [← Units.val_mul, ← map_mul, Prod.mk_mul_mk, one_mul, map_mul]
theorem characterDet_localEmbedding (η : AutomorphicRepresentationsGL.Hecke K) {v : TameTaylorWilesSystems.Pl K} (h : Gv v 2) :
    QuaternionJacquetLanglands.chD η (localToFiniteAdelicGL2 v h) = (η.loc v (GeneralLinearGroup.det h) : ℂ) := by
  rw [QuaternionJacquetLanglands.chD, det_localEmbedding, AutomorphicRepresentationsGL.Hecke.loc_apply]
  rfl
theorem core (η : AutomorphicRepresentationsGL.Hecke K) (hη : ∀ d, QuaternionJacquetLanglands.chD η d = if d ∈ Q.Γ ⊔ QuaternionJacquetLanglands.NormDeterminantSubgroup K C then 1 else -1)
    (hU2 : ∀ (d : FiniteAdelicGL2 K) (z : (FiniteAdeles₄ L)ˣ), bc K L d * GeneralLinearGroup.scalar _ z ∈ U2 C ↔
      QuaternionJacquetLanglands.bcI K L (GeneralLinearGroup.det d) * (z * C.u z) = 1)
    {v : TameTaylorWilesSystems.Pl K} (hur : η.Unr v) (hun : (η.loc v (SymplecticTransfer.unif v) : ℂ) = -1) {f : FiniteAdelicGL2 K → ℂ} (hf : f ≠ 0)
    (hΓ : ∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x) (h0 : ∀ (g : U2 C) d z, g.1 = bc K L d * sc z → f d = 0)
    {t : ℂ} (hT : IsHeckeEigenform₃ f v t) : t = 0 := by
  obtain ⟨g₀, hg₀⟩ : ∃ g, f g ≠ 0 := by
    by_contra h
    exact hf (funext fun g => by_contra fun m => h ⟨g, m⟩)
  have e₀ : QuaternionJacquetLanglands.chD η g₀ = -1 := by rw [hη, if_neg fun m => hg₀ (van hU2 hΓ h0 m)]
  have key := congrFun (hT _ (unif_u v)) g₀
  rw [hecke_apply_eq_zero_of_vanishing f g₀ _ fun k hk => van hU2 hΓ h0 (by_contra fun m => ?_)] at key
  · have : t * f g₀ = 0 := by simpa using key.symm
    exact (mul_eq_zero.1 this).resolve_right hg₀
  · have e := hη (g₀ * localToFiniteAdelicGL2 v (k * diagonalPowerOnSet (SymplecticTransfer.unif v) (firstS 2 1)))
    rw [if_neg m, characterDet_mul, characterDet_localEmbedding, e₀, det_t, map_mul, Units.val_mul, hun, hur _ (norm_det_eq_one_of_mem_maximalCompact hk)] at e
    norm_num at e
end UnitaryDeterminantCharacter
theorem u2' (hU : QuaternionJacquetLanglands.QuadraticCharacterUnramified) (hH : QuaternionJacquetLanglands.AdelicHilbert90) : T.U2' := by
  unfold T.U2' ForallCMPairs
  intro K L _ _ _ _ hKL Q C f _ hf hΓ h0 v P t hv hs hT
  obtain ⟨htr, h2, hunr⟩ := UnitaryAdelicDecomposition.kl_facts hKL
  obtain ⟨η, -, hη, hloc⟩ := hU K L C Q hKL.alg h2 hunr
  have hU2 := (hH K L C Q hKL.alg h2).2.2.2.2.2.2.1
  obtain ⟨-, hov, -, -, hspl, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L hKL.fd
  obtain ⟨w, hw⟩ : ∃ w : TameTaylorWilesSystems.Pl L, Ov w P := ⟨_, (hov _ P).2 ⟨hv.1, rfl⟩⟩
  obtain ⟨hur, hun⟩ := (hloc v w (UnitaryDeterminantCharacter.place_over_of_common_prime hKL.alg hv hw)).2 (not_not.1 (mt (hspl w P hw).2 hs)) hunr
  exact UnitaryDeterminantCharacter.core η hη hU2 hur hun hf hΓ h0 hT
end RankTwoModularityLifting
end
end
