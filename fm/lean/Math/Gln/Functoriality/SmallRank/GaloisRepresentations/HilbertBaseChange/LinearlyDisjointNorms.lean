import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Statements
import Mathlib.FieldTheory.LinearDisjoint
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
section
open scoped NumberField
open NumberField Module
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace HilbertGaloisRepresentation.LinearlyDisjointNorms
section gen
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
theorem sup_top (A B : IntermediateField F E) (hB : finrank B E = 2) (hA : ¬ A ≤ B) : A ⊔ B = ⊤ := by
  have le : B ≤ A ⊔ B := le_sup_right
  have d : finrank (↥(A ⊔ B)) E ∣ 2 := hB ▸ IntermediateField.finrank_dvd_of_le_left le
  have n2 : finrank (↥(A ⊔ B)) E ≠ 2 := fun e =>
    hA (le_sup_left.trans (IntermediateField.eq_of_le_of_finrank_eq' le (hB.trans e.symm)).symm.le)
  have h1 : finrank (↥(A ⊔ B)) E = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
    · exact h
    · exact absurd h n2
  exact IntermediateField.eq_of_le_of_finrank_eq' le_top (h1.trans IntermediateField.finrank_top.symm)
theorem norm_algebraMap_eq_of_quadratic_not_le (A B : IntermediateField F E) (hA : finrank F A = 2) (hB : finrank B E = 2) (hAB : ¬ A ≤ B) (x : B) :
    Algebra.norm A (algebraMap B E x) = algebraMap F A (Algebra.norm F x) := by
  have t := sup_top A B hB hAB
  refine IntermediateField.LinearDisjoint.norm_algebraMap (IntermediateField.LinearDisjoint.of_finrank_sup ?_) t x
  rw [t, IntermediateField.finrank_top', hA, ← Module.finrank_mul_finrank F B E, hB, mul_comm]
end gen
section sq2
section sq
variable {F K F' K' : Type} [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F F'] [Algebra K K']
  [Algebra F' K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower F F' K'] [FiniteDimensional F K']
theorem norm_sq (hK : finrank F K = 2) (hK' : finrank F' K' = 2)
    (hd : ¬ Set.range (algebraMap K K') ⊆ Set.range (algebraMap F' K')) (a : F') :
    Algebra.norm K (algebraMap F' K' a) = algebraMap F K (Algebra.norm F a) := by
  have : FiniteDimensional F F' :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom F F' K').toLinearMap (RingHom.injective (algebraMap F' K'))
  let A := (IsScalarTower.toAlgHom F K K').fieldRange
  let B := (IsScalarTower.toAlgHom F F' K').fieldRange
  let eK : K ≃ₐ[F] A := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F K K')
  let eF : F' ≃ₐ[F] B := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F F' K')
  have fA : finrank F A = 2 := eK.toLinearEquiv.finrank_eq.symm.trans hK
  have fB : finrank B K' = 2 := by
    have t1 := Module.finrank_mul_finrank F B K'
    have t2 := Module.finrank_mul_finrank F F' K'
    have t3 : finrank F B = finrank F F' := eF.toLinearEquiv.finrank_eq.symm
    have p : 0 < finrank F F' := Module.finrank_pos
    rw [t3, ← t2, hK'] at t1
    exact Nat.eq_of_mul_eq_mul_left p t1
  have nAB : ¬ A ≤ B := fun le => hd fun y ⟨k, hk⟩ => by
    obtain ⟨b, hb⟩ := le (show y ∈ A from ⟨k, hk⟩)
    exact ⟨b, hb⟩
  have n := norm_algebraMap_eq_of_quadratic_not_le A B fA fB nAB (eF a)
  have e1 : algebraMap B K' (eF a) = algebraMap F' K' a := rfl
  rw [e1, Algebra.norm_eq_of_algEquiv eF a] at n
  have e2 := Algebra.norm_eq_of_ringEquiv eK.toRingEquiv (C := K') (by ext; rfl) (algebraMap F' K' a)
  apply eK.injective
  rw [AlgEquiv.commutes]
  exact (e2.trans n)
end sq
theorem adeleMap_algebraMap₅ {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] (a : E) :
    UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ E K (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a) = algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (algebraMap E K a) :=
  AutomorphicRepresentationsGL.ext_ev fun u => (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2 a
end sq2
end HilbertGaloisRepresentation.LinearlyDisjointNorms
namespace HilbertGaloisRepresentation.A
open CharactersWithLocalConditions
theorem CMQuaternionData.not_le (d d' : CMQuaternionData) : ¬ d.K ≤ d'.F := fun le => by
  letI : Algebra d.K d'.F := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : Algebra.IsAlgebraic d.K d'.F := Algebra.IsAlgebraic.tower_top (K := ℚ) d.K
  haveI : IsTotallyReal d.K := IsTotallyReal.of_algebra d.K d'.F
  obtain ⟨φ⟩ : Nonempty (d.K →+* ℂ) := inferInstance
  exact IsTotallyComplex.complexEmbedding_not_isReal φ (IsTotallyReal.complexEmbedding_isReal φ)
theorem nrm (d d' : CMQuaternionData) (h : d.K ≤ d'.K) (hF : d.F ≤ d'.F) (a : d'.F) :
    letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; letI := (AutomorphicRepresentationsGL.incl hF).toAlgebra
    Algebra.norm d.K (algebraMap d'.F d'.K a) = algebraMap d.F d.K (Algebra.norm d.F a) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; letI := (AutomorphicRepresentationsGL.incl hF).toAlgebra
  letI : Algebra d.F d'.K := (AutomorphicRepresentationsGL.incl (d.le.trans h)).toAlgebra
  haveI : IsScalarTower d.F d.K d'.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower d.F d'.F d'.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional d.F d'.K := Module.Finite.of_restrictScalars_finite ℚ d.F d'.K
  refine LinearlyDisjointNorms.norm_sq d.two d'.two (fun hs => d.not_le d' fun x hx => ?_) a
  obtain ⟨y, hy⟩ := hs ⟨⟨x, hx⟩, rfl⟩
  have := congrArg (fun z : d'.K => (z : Qb)) hy
  exact (show (y : Qb) = x from this) ▸ y.2
theorem finiteAdele_norm_comp_inclusion (d d' : CMQuaternionData) (h : d.K ≤ d'.K) (hF : d.F ≤ d'.F) (t : AutomorphicRepresentationsGL.FiniteAdeles₄ d'.F) :
    letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; letI := (AutomorphicRepresentationsGL.incl hF).toAlgebra
    AutomorphicRepresentationsGL.finiteAdeleNorm₂ d.K (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d'.F d'.K t) = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (AutomorphicRepresentationsGL.finiteAdeleNorm₂ d.F t) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; letI := (AutomorphicRepresentationsGL.incl hF).toAlgebra
  refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
  have c1 : Continuous fun t : AutomorphicRepresentationsGL.FiniteAdeles₄ d'.F => AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.finiteAdeleNorm₂ d.K (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d'.F d'.K t)) := by
    simp only [AutomorphicRepresentationsGL.eval_finiteAdeleNorm]
    exact continuous_finsetProd _ fun w' hw' => (AutomorphicRepresentationsGL.continuous_localNorm hw').comp ((UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu w').1.comp (AutomorphicRepresentationsGL.ev_cont _))
  have c2 : Continuous fun t : AutomorphicRepresentationsGL.FiniteAdeles₄ d'.F => AutomorphicRepresentationsGL.ev w (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (AutomorphicRepresentationsGL.finiteAdeleNorm₂ d.F t)) := by
    show Continuous fun t => UnitaryTraceComparison.CMClassFieldTheory.fu w (AutomorphicRepresentationsGL.ev _ (AutomorphicRepresentationsGL.finiteAdeleNorm₂ d.F t))
    simp only [AutomorphicRepresentationsGL.eval_finiteAdeleNorm]
    exact (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu w).1.comp (continuous_finsetProd _ fun v' hv' => (AutomorphicRepresentationsGL.continuous_localNorm hv').comp (AutomorphicRepresentationsGL.ev_cont _))
  have e := DenseRange.equalizer AutomorphicRepresentationsGL.strongApproximation_finiteAdeles c1 c2 (funext fun a => ?_)
  · exact congrFun e t
  · simp only [Function.comp_apply, LinearlyDisjointNorms.adeleMap_algebraMap₅, AutomorphicRepresentationsGL.finiteAdeleNorm_algebraMap, nrm d d' h hF a]
end HilbertGaloisRepresentation.A
end
end
section
open scoped NumberField Classical
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke Cusp IsLocalCentralCharacter localIdeleEmbedding₂)
open CharactersWithLocalConditions
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace HilbertGaloisRepresentation.LinearlyDisjointNorms
section
variable {F : Type} [Field F] [NumberField F]
theorem jf_scalar₂ (v : Pl F) (z : (Fv F v)ˣ) :
    QuaternionJacquetLanglands.localToFiniteAdelicGL2 v (GeneralLinearGroup.scalar (Fin 2) z) = GeneralLinearGroup.scalar (Fin 2) (localIdeleEmbedding₂ v z).2 := by
  refine Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  by_cases e : w = v
  · subst e
    simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, localIdeleEmbedding₂, GeneralLinearGroup.scalar, diagonal_apply, apply_ite (AutomorphicRepresentationsGL.ev w), AutomorphicRepresentationsGL.ev_update_self, one_apply]
  · simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, localIdeleEmbedding₂, GeneralLinearGroup.scalar, diagonal_apply, apply_ite (AutomorphicRepresentationsGL.ev w), AutomorphicRepresentationsGL.ev_update_ne e, one_apply]
theorem cen_loc {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 F → ℂ)} {ω : Hecke F}
    (hω : ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, f (x * GeneralLinearGroup.scalar _ t) = ω.χ (1, t) * f x)
    {v : Pl F} {ρ : Rp (GLv (Fin 2) v)} (hL : QuaternionJacquetLanglands.Loc σ v ρ) {c : (Fv F v)ˣ →* ℂˣ} (hc : IsLocalCentralCharacter ρ c) : c = ω.loc v := by
  obtain ⟨-, j, j0, jm, ji⟩ := hL
  obtain ⟨y, hy⟩ : ∃ y, j y ≠ 0 := by
    by_contra! hn; exact j0 (LinearMap.ext hn)
  obtain ⟨x, hx⟩ : ∃ x, j y x ≠ 0 := by
    by_contra! hn; exact hy (funext hn)
  refine MonoidHom.ext fun z => Units.ext ?_
  have e := congrFun (ji (GeneralLinearGroup.scalar _ z) y) x
  rw [hc z] at e
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, Pi.smul_apply, smul_eq_mul] at e
  have e2 : SymplecticTransfer.rt (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v (GeneralLinearGroup.scalar _ z)) (j y) x = (ω.χ (localIdeleEmbedding₂ v z) : ℂ) * j y x := by
    rw [jf_scalar₂]; exact hω _ (jm y) _ x
  rw [Hecke.loc_apply]
  exact mul_right_cancel₀ hx (e.trans e2)
theorem unramified_centralCharacter_of_spherical {v : Pl F} {ρ : Rp (GLv (Fin 2) v)} (hs : ρ.Sph) {c : (Fv F v)ˣ →* ℂˣ} (hc : IsLocalCentralCharacter ρ c) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar c := by
  obtain ⟨y, y0, hy⟩ := hs
  intro u hu
  have m : GeneralLinearGroup.scalar (Fin 2) u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
    have : GeneralLinearGroup.scalar (Fin 2) u = SymplecticTransfer.dg fun _ => u := Units.ext rfl
    rw [this]; exact SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun _ => hu
  have e := hy _ m
  rw [hc u] at e
  simp only [LinearMap.smul_apply, Module.End.one_apply] at e
  have : ((c u : ℂˣ) : ℂ) = 1 := by
    have h2 : (((c u : ℂˣ) : ℂ) - 1) • y = 0 := by rw [sub_smul, e, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right y0)
  exact Units.ext this
end
section
variable {F F' : Fld} [NumberField F] [NumberField F']
theorem cc_loc {k : Fld} [NumberField k] {π : Cusp k (Fin 2)} {Ω : Hecke k} (c : π.IsCC Ω) (v : Pl k) :
    IsLocalCentralCharacter (π.loc v) (Ω.loc v) := (LocalCoefficients.locF_holds k 2 π v).2.2.2.2.2.1 Ω c
theorem character_eq_comp_norm_of_satake (I : AutomorphicTensorProduct.In) (hF : F ≤ F') {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 F → ℂ)} {σ' : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 F' → ℂ)}
    {ω : Hecke F} {ω' : Hecke F'} {π : Cusp F (Fin 2)} {π' : Cusp F' (Fin 2)}
    (hω : ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, f (x * GeneralLinearGroup.scalar _ t) = ω.χ (1, t) * f x)
    (hω' : ∀ f ∈ σ', ∀ (t : (FiniteAdeles₄ F')ˣ) x, f (x * GeneralLinearGroup.scalar _ t) = ω'.χ (1, t) * f x)
    (j : ∀ v, QuaternionJacquetLanglands.Loc σ v (π.loc v)) (j' : ∀ v, QuaternionJacquetLanglands.Loc σ' v (π'.loc v))
    (hs : ∀ w, (π.loc (AutomorphicTensorProduct.und hF w)).Sph → (π'.loc w).Sph ∧
      AutomorphicTensorProduct.sat (π'.loc w) = (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und hF w))).map (· ^ AutomorphicTensorProduct.fd hF w)) : ω' = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hF ω := by
  obtain ⟨Ω, cΩ⟩ := π.exists_cc
  obtain ⟨Ω', cΩ'⟩ := π'.exists_cc
  have gl := I.glob
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, gs⟩ := gl F 2 π (Classical.arbitrary _) two_pos
  refine LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar ((BaseChangeAndInduction.eventually_placeUnder (h := hF) gs).mono fun w hw => ?_)
  obtain ⟨s', e⟩ := hs w hw
  have a1 : ω'.loc w = Ω'.loc w := (cen_loc hω' (j' w) (cc_loc cΩ' w)).symm
  have a2 : ω.loc (AutomorphicTensorProduct.und hF w) = Ω.loc (AutomorphicTensorProduct.und hF w) := (cen_loc hω (j _) (cc_loc cΩ _)).symm
  have n1 : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hF ω).loc w = BaseChangeAndInduction.cN hF w (Ω.loc (AutomorphicTensorProduct.und hF w)) := by
    rw [← a2]; exact BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm rfl ω
  have u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (Ω.loc (AutomorphicTensorProduct.und hF w)) := unramified_centralCharacter_of_spherical hw (cc_loc cΩ _)
  have u' : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (Ω'.loc w) := unramified_centralCharacter_of_spherical s' (cc_loc cΩ' _)
  rw [a1, n1]
  refine u'.ext (BaseChangeAndInduction.characterCompNorm_of_unramified rfl u) (Units.ext ?_)
  have p' := PolarisedDeformation.kj.prod_sat gl π' two_pos cΩ' s'
  have p := PolarisedDeformation.kj.prod_sat gl π two_pos cΩ hw
  have q := (LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (BaseChangeAndInduction.pointUnder_le hF w) (c := Ω.loc (AutomorphicTensorProduct.und hF w)) u).2
  have e5 : AutomorphicRepresentationsGL.relativeResidueDegree₂ (BaseChangeAndInduction.ptU hF w).k (WeilDeligneTheory.ptV F' w).k (BaseChangeAndInduction.ptU hF w).P = AutomorphicTensorProduct.fd hF w := BaseChangeAndInduction.inertiaDegree_eq_residueDegree hF w
  rw [e5] at q
  have r : ((Ω'.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = ((Ω.loc (AutomorphicTensorProduct.und hF w) (SymplecticTransfer.unif (AutomorphicTensorProduct.und hF w)) : ℂˣ) : ℂ) ^ AutomorphicTensorProduct.fd hF w := by
    rw [← p', e, Multiset.prod_map_pow, Multiset.map_id', p]
  exact r.trans ((Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val q.symm))
end
end HilbertGaloisRepresentation.LinearlyDisjointNorms
end
end
section
open scoped NumberField Classical
open NumberField Matrix Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace HilbertGaloisRepresentation.LinearlyDisjointNorms
theorem ideleNorm_one_finite {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (u : (FiniteAdeles₄ L)ˣ) :
    AutomorphicRepresentationsGL.nmI K ((1, u) : AutomorphicRepresentationsGL.IdeleGroup₃ L) = (1, Units.map (AutomorphicRepresentationsGL.finiteAdeleNorm₂ K) u) := AutomorphicRepresentationsGL.idele_ext_embeddingComponent (fun τ => by
  rw [AutomorphicRepresentationsGL.embeddingComponent_nmI, AutomorphicRepresentationsGL.embeddingComponent_eq_one_of_fst_eq_one (x := (1, Units.map (AutomorphicRepresentationsGL.finiteAdeleNorm₂ K) u)) rfl]
  exact Finset.prod_eq_one fun σ _ => by rw [AutomorphicRepresentationsGL.embeddingComponent_eq_one_of_fst_eq_one (x := ((1, u) : AutomorphicRepresentationsGL.IdeleGroup₃ L)) rfl]; simp) (AutomorphicRepresentationsGL.relativeIdeleNorm_finite _)
theorem ideleNorm_infinite_snd_eq_one {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (x : (AutomorphicRepresentationsGL.RP L → ℝˣ) × (AutomorphicRepresentationsGL.CP L → ℂˣ)) : (AutomorphicRepresentationsGL.nmI K ((x, 1) : AutomorphicRepresentationsGL.IdeleGroup₃ L)).2 = 1 := by
  rw [AutomorphicRepresentationsGL.relativeIdeleNorm_finite]; exact map_one _
theorem restrict_one_mul_distrib (H : Subgroup G) (f g : G → ℂ) : restrictConjCharacter H 1 (f * g) = restrictConjCharacter H 1 f * restrictConjCharacter H 1 g := funext fun x => by
  by_cases hx : x ∈ H
  · simp only [Pi.mul_apply, restrictConjCharacter_of_mem hx]
  · simp only [Pi.mul_apply, restrictConjCharacter_of_not_mem hx, mul_zero]
theorem restrict_restrict_of_le {H H' : Subgroup G} (l : H ≤ H') (f : G → ℂ) : restrictConjCharacter H 1 (restrictConjCharacter H' 1 f) = restrictConjCharacter H 1 f := funext fun x => by
  by_cases hx : x ∈ H
  · have : (1 : G)⁻¹ * x * 1 ∈ H' := by simpa using l hx
    rw [restrictConjCharacter_of_mem hx, restrictConjCharacter_of_mem hx, restrictConjCharacter_of_mem this]; simp
  · rw [restrictConjCharacter_of_not_mem hx, restrictConjCharacter_of_not_mem hx]
theorem W_le {x y : Pt} (l : x.IsLocalExtension y) : y.W ≤ x.W := fun _ hg => ((LocalCoefficients.Loc.WeilGroupRankOne.weil.sub x y l).1.le hg).1
end HilbertGaloisRepresentation.LinearlyDisjointNorms
namespace HilbertGaloisRepresentation.A
open LinearlyDisjointNorms
variable {d d' : CMQuaternionData}
theorem pair_up (h : d.K ≤ d'.K) (hF : d.F ≤ d'.F) {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)}
    {σ' : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d'.F → ℂ)} {χ : Hecke d.K} {ω : Hecke d.F} {ω' : Hecke d'.F}
    (hp : QuaternionJacquetLanglands.Pair σ χ) (h0 : σ ≠ ⊥)
    (hω : ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ d.F)ˣ) x, f (x * GeneralLinearGroup.scalar _ t) = ω.χ (1, t) * f x)
    (hω' : ∀ f ∈ σ', ∀ (t : (FiniteAdeles₄ d'.F)ˣ) x, f (x * GeneralLinearGroup.scalar _ t) = ω'.χ (1, t) * f x)
    (e : ω' = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hF ω) : QuaternionJacquetLanglands.Pair σ' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  letI := (AutomorphicRepresentationsGL.incl hF).toAlgebra
  have key : ∀ s : (FiniteAdeles₄ d.F)ˣ, (χ.χ (1, Units.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K).toMonoidHom s) : ℂ) * ω.χ (1, s) = 1 := fun s => by
    obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 h0
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by by_contra! hn; exact f0 (funext hn)
    have a := hp.2 f hf s x
    rw [hω f hf, ← mul_assoc] at a
    exact mul_right_cancel₀ hx (a.trans (one_mul _).symm)
  refine ⟨fun x => ?_, fun f hf t x => ?_⟩
  · have : AutomorphicRepresentationsGL.nmI d.K ((x, 1) : AutomorphicRepresentationsGL.IdeleGroup₃ d'.K) = ((AutomorphicRepresentationsGL.nmI d.K ((x, 1) : AutomorphicRepresentationsGL.IdeleGroup₃ d'.K)).1, 1) := Prod.ext rfl (ideleNorm_infinite_snd_eq_one x)
    exact (congrArg χ.χ this).trans (hp.1 _)
  · rw [hω' f hf, e, ← mul_assoc]
    have a1 : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ (1, Units.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d'.F d'.K).toMonoidHom t) =
        χ.χ (1, Units.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K).toMonoidHom (Units.map (AutomorphicRepresentationsGL.finiteAdeleNorm₂ d.F) t)) := by
      refine (congrArg χ.χ (ideleNorm_one_finite _)).trans (congrArg (fun u => χ.χ (1, u)) (Units.ext ?_))
      exact finiteAdele_norm_comp_inclusion d d' h hF t.val
    have a2 : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hF ω).χ (1, t) = ω.χ (1, Units.map (AutomorphicRepresentationsGL.finiteAdeleNorm₂ d.F) t) := congrArg ω.χ (ideleNorm_one_finite _)
    rw [a1, a2, key, one_mul]
theorem tg_heckeCharCompNorm_eq_restrict (h : d.K ≤ d'.K) {π π' χ} (w : TotallyRealFunctoriality.IsWeilRestriction {AutomorphicTensorProduct.cf π two_pos} {AutomorphicTensorProduct.cf π' two_pos}) (P hP) :
    d'.TwistedLanglandsCharacter π' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) P hP = restrictConjCharacter (d'.x P hP).W 1 (d.TwistedLanglandsCharacter π χ P hP) := by
  have l1 : (d.x P hP).IsLocalExtension (d'.x P hP) := ⟨h, rfl⟩
  have l2 : (PolarisedDeformation.pt d'.F P hP).IsLocalExtension (d'.x P hP) := ⟨d'.le, rfl⟩
  have e1 : d'.TwistedLanglandsCharacter π' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) P hP = restrictConjCharacter (d'.x P hP).W 1 (restrictConjCharacter (PolarisedDeformation.pt d'.F P hP).W 1
      (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt d.F P hP) {AutomorphicTensorProduct.cf π two_pos})) * chQ (d'.x P hP) ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc (d'.placeUnder₈ P hP)) :=
    congrArg (fun z => restrictConjCharacter (d'.x P hP).W 1 z * chQ (d'.x P hP) ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc (d'.placeUnder₈ P hP))) (w P hP)
  have e2 : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc (d'.placeUnder₈ P hP) = (χ.loc (d.placeUnder₈ P hP)).comp (LocalCoefficients.BaseChangeRankOne.nmP (d.x P hP) (d'.x P hP) h) :=
    LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc h χ P hP
  have e3 := LocalLanglandsCorrespondence.ga.restrict_reciprocityChar_eq_comp_norm l1 (χ.loc (d.placeUnder₈ P hP)) h
  rw [e1, e2, CMQuaternionData.TwistedLanglandsCharacter, restrict_one_mul_distrib, restrict_restrict_of_le (W_le l1), restrict_restrict_of_le (W_le l2)]
  exact congrArg (restrictConjCharacter (d'.x P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt d.F P hP) {AutomorphicTensorProduct.cf π two_pos}) * ·) e3.symm
theorem upT (I : AutomorphicTensorProduct.In) (X : TotallyRealFunctoriality.X2) (B : QuaternionJacquetLanglands.WeightTwoTotallyRealBaseChangeCuspidal) (J : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (S : QuaternionJacquetLanglands.FormsAdmissibleSemisimple) (_ : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (_ : QuaternionJacquetLanglands.QuaternionFixedVectorGlobalization) : UpT := by
  intro d d' h σ χ π hF T
  obtain ⟨π', hπ', -, wb, sat, -⟩ := B d.F d'.F hF π T.jl.1
  obtain ⟨σ', c', n', j'⟩ := J d'.F d'.Q d'.one_lt π' hπ'
  obtain ⟨-, -, -, s⟩ := S d.F d.Q
  obtain ⟨-, -, -, s'⟩ := S d'.F d'.Q
  obtain ⟨ω, -, -, hω⟩ := (s σ T.cst).2
  obtain ⟨ω', -, -, hω'⟩ := (s' σ' c').2
  have e := character_eq_comp_norm_of_satake I hF hω hω' T.jl.2 j'.2 sat
  have hp : QuaternionJacquetLanglands.Pair σ' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) := pair_up (d := d) (d' := d') h hF T.pair T.cst.2.1 hω hω' e
  have T' : d'.Tr σ' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) π' := ⟨c', hp, n', j'⟩
  refine ⟨σ', LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ, π', T', fun P hP => ?_⟩
  have u : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π two_pos} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact T.jl.1.1
  have u' : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π' two_pos} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact hπ'.1
  exact tg_heckeCharCompNorm_eq_restrict h ((X d.F d'.F hF (Or.inl inferInstance) (Or.inl inferInstance) _ _ u u').1 wb) P hP
end HilbertGaloisRepresentation.A
end
end
