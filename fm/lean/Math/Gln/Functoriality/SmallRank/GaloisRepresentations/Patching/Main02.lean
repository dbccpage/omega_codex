import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.IwahoriEigenvalueStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DensityOfFrobenii
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.AutomorphyCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PairOfSystems
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.MultisetTilings
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
section

open scoped Classical

namespace RankTwoModularityLifting
namespace InvariantSubspaceHom
variable {H E Y : Type} [Group H] [AddCommGroup E] [Module ℂ E] [AddCommGroup Y] [Module ℂ Y]

lemma step (R : Representation ℂ H E) (ρ : Representation ℂ H Y)
    (hirr : ∀ p : Submodule ℂ Y, (∀ g, ∀ y ∈ p, ρ g y ∈ p) → p = ⊥ ∨ p = ⊤)
    (j : Y →ₗ[ℂ] E) (hj : ∀ g y, j (ρ g y) = R g (j y)) (W S : Submodule ℂ E)
    (hW : ∀ g, ∀ x ∈ W, R g x ∈ W) (hS : ∀ g, ∀ x ∈ S, R g x ∈ S) (hd : W ⊓ S = ⊥)
    {w : E} (hw : w ∈ W) (hw0 : w ≠ 0) (hwS : w ∈ S ⊔ LinearMap.range j) :
    ∃ φ : Y →ₗ[ℂ] E, Function.Injective φ ∧ (∀ y, φ y ∈ W) ∧ ∀ g y, φ (ρ g y) = R g (φ y) := by
  have hin : ∀ x, x ∈ W → x ∈ S → x = 0 := fun x a b => by
    have : x ∈ W ⊓ S := ⟨a, b⟩
    rwa [hd, Submodule.mem_bot] at this
  obtain ⟨s, hs, _, ⟨y₀, rfl⟩, e⟩ := Submodule.mem_sup.1 hwS
  have hy₀ : j y₀ ∉ S := fun h => hw0 (hin w hw (e ▸ S.add_mem hs h))
  have hP : ∀ y, j y ∈ W ⊔ S := by
    have := hirr ((W ⊔ S).comap j) (fun g y hy => by
      obtain ⟨a, ha, b, hb, e'⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hy)
      refine Submodule.mem_comap.2 ?_
      rw [hj, ← e', map_add]
      exact Submodule.add_mem_sup (hW g a ha) (hS g b hb))
    rcases this with h | h
    · have : y₀ ∈ (W ⊔ S).comap j := Submodule.mem_comap.2 (by
        rw [show j y₀ = w + -s by rw [← e]; abel]
        exact Submodule.add_mem_sup hw (S.neg_mem hs))
      rw [h, Submodule.mem_bot] at this
      exact absurd (this ▸ (map_zero j).symm ▸ S.zero_mem) hy₀
    · exact fun y => Submodule.mem_comap.1 (h ▸ Submodule.mem_top : y ∈ (W ⊔ S).comap j)
  have hm : Function.Injective (S.mkQ ∘ₗ W.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    exact hin _ x.2 ((Submodule.Quotient.mk_eq_zero S).1 hx)
  have hr : ∀ y, (S.mkQ ∘ₗ j) y ∈ LinearMap.range (S.mkQ ∘ₗ W.subtype) := fun y => by
    obtain ⟨a, ha, b, hb, e'⟩ := Submodule.mem_sup.1 (hP y)
    refine ⟨⟨a, ha⟩, ?_⟩
    show S.mkQ a = S.mkQ (j y)
    rw [← e', map_add, S.mkQ_apply b, (Submodule.Quotient.mk_eq_zero S).2 hb, add_zero]
  set φ : Y →ₗ[ℂ] E := W.subtype ∘ₗ (LinearEquiv.ofInjective _ hm).symm.toLinearMap ∘ₗ
    (S.mkQ ∘ₗ j).codRestrict _ hr with hφ
  have hφW : ∀ y, φ y ∈ W := fun y => Subtype.property _
  have hφS : ∀ y, φ y - j y ∈ S := fun y => by
    refine (Submodule.Quotient.eq S).1 ?_
    have := (LinearEquiv.ofInjective _ hm).apply_symm_apply ((S.mkQ ∘ₗ j).codRestrict _ hr y)
    exact congrArg Subtype.val this
  have heq : ∀ g y, φ (ρ g y) = R g (φ y) := fun g y => by
    refine sub_eq_zero.1 (hin _ (W.sub_mem (hφW _) (hW g _ (hφW y))) ?_)
    have := S.sub_mem (hφS (ρ g y)) (hS g _ (hφS y))
    rw [hj, map_sub] at this
    convert this using 1; abel
  refine ⟨φ, ?_, hφW, heq⟩
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have hk := hirr (LinearMap.ker φ) (fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢; rw [heq, hy, map_zero])
  rcases hk with h | h
  · exact (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_ker.2 hy)
  · have h0 : φ y₀ = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
    exact absurd (by simpa [h0] using S.neg_mem (hφS y₀)) hy₀

theorem hom_of {ι : Type} (R : Representation ℂ H E) (ρ : Representation ℂ H Y)
    (hirr : ∀ p : Submodule ℂ Y, (∀ g, ∀ y ∈ p, ρ g y ∈ p) → p = ⊥ ∨ p = ⊤)
    (j : ι → Y →ₗ[ℂ] E) (hj : ∀ i g y, j i (ρ g y) = R g (j i y)) (W : Submodule ℂ E)
    (hW : ∀ g, ∀ x ∈ W, R g x ∈ W) {w : E} (hw : w ∈ W) (hw0 : w ≠ 0)
    (hwS : w ∈ ⨆ i, LinearMap.range (j i)) :
    ∃ φ : Y →ₗ[ℂ] E, Function.Injective φ ∧ (∀ y, φ y ∈ W) ∧ ∀ g y, φ (ρ g y) = R g (φ y) := by
  obtain ⟨s, hs⟩ := (Submodule.mem_iSup_iff_exists_finset).1 hwS
  clear hwS
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hs; exact absurd hs hw0
  | insert i s _ ih =>
    rw [Finset.iSup_insert, sup_comm] at hs
    by_cases hd : W ⊓ (⨆ i ∈ s, LinearMap.range (j i)) = ⊥
    · refine step R ρ hirr (j i) (hj i) W _ hW (fun g x hx => ?_) hd hw hw0 hs
      have : (⨆ i ∈ s, LinearMap.range (j i)) ≤ (⨆ i ∈ s, LinearMap.range (j i)).comap (R g) :=
        iSup₂_le fun i hi => by
          rintro _ ⟨y, rfl⟩
          exact Submodule.mem_comap.2 (hj i g y ▸ (le_biSup (fun i => LinearMap.range (j i)) hi) ⟨_, rfl⟩)
      exact this hx
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
      exact ih hx.1 hx0 hx.2

end InvariantSubspaceHom
end RankTwoModularityLifting
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open NumberField (IsCMField)

noncomputable section
namespace RankTwoModularityLifting
namespace InvariantSubspaceHom
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : HeightOneSpectrum (𝓞 K)}
  {w : HeightOneSpectrum (𝓞 L)}

def gm (e : Fv v ≃+* Fv w) : Gv v 2 ≃* Gv w 2 where
  toFun := Matrix.GeneralLinearGroup.map e.toRingHom
  invFun := Matrix.GeneralLinearGroup.map e.symm.toRingHom
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  map_mul' := map_mul _

lemma gm_val (e : Fv v ≃+* Fv w) (g : Gv v 2) (i j) : (gm e g).val i j = e (g.val i j) := rfl

lemma map_mem_iwahori₃ (e : Fv v ≃+* Fv w) (he : ∀ x, Valued.v (e x) = Valued.v x) {g : Gv v 2} (hg : g ∈ IwahoriSubgroup₃ v 2) :
    gm e g ∈ IwahoriSubgroup₃ w 2 := by
  have h := ((TameTaylorWilesSystems.finIdx K v 2 (fun i => i.val) (fun _ => 0) 1).2.1 g).1 hg
  refine ((TameTaylorWilesSystems.finIdx L w 2 (fun i => i.val) (fun _ => 0) 1).2.1 _).2 ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [gm_val, he]; exact (h.1 i j).1
  · rw [← map_inv, gm_val, he]; exact (h.1 i j).2
  · rw [gm_val, he]; exact h.2 i j hij

lemma map_mem_iwahori_iff (e : Fv v ≃+* Fv w) (he : ∀ x, Valued.v (e x) = Valued.v x) (g : Gv v 2) :
    gm e g ∈ IwahoriSubgroup₃ w 2 ↔ g ∈ IwahoriSubgroup₃ v 2 := by
  refine ⟨fun h => ?_, map_mem_iwahori₃ e he⟩
  have := map_mem_iwahori₃ e.symm (fun x => by rw [← he, e.apply_symm_apply]) h
  rwa [show gm e.symm (gm e g) = g from (gm e).symm_apply_apply g] at this

lemma reps_map (e : Fv v ≃+* Fv w) (he : ∀ x, Valued.v (e x) = Valued.v x) {t : Gv v 2} {X : Finset (Gv v 2)}
    (hX : IwahoriCharacters.Reps (IwahoriSubgroup₃ v 2) t X) : IwahoriCharacters.Reps (IwahoriSubgroup₃ w 2) (gm e t) (X.map (gm e).toEquiv.toEmbedding) := by
  have key : ∀ x u, (gm e t)⁻¹ * ((gm e x)⁻¹ * u) * gm e t = gm e (t⁻¹ * (x⁻¹ * (gm e).symm u) * t) := by
    intro x u; simp [map_mul, map_inv]
  refine ⟨fun x' hx' => ?_, fun u hu => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
    exact (map_mem_iwahori_iff e he x).2 (hX.1 x hx)
  obtain ⟨x, ⟨hx, hxu⟩, hu'⟩ := hX.2 ((gm e).symm u) (by rw [← map_mem_iwahori_iff e he, MulEquiv.apply_symm_apply]; exact hu)
  refine ⟨gm e x, ⟨Finset.mem_map_of_mem _ hx, by rw [key, map_mem_iwahori_iff e he]; exact hxu⟩, fun y ⟨hy, hyu⟩ => ?_⟩
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hy
  change (gm e t)⁻¹ * ((gm e x')⁻¹ * u) * gm e t ∈ IwahoriSubgroup₃ w 2 at hyu
  rw [key, map_mem_iwahori_iff e he] at hyu
  show gm e x' = gm e x
  exact congrArg (gm e) (hu' x' ⟨hx', hyu⟩ : x' = x)

lemma map_diagonalPowerOnSet₂ (e : Fv v ≃+* Fv w) (ϖ : (Fv v)ˣ) (S : Finset (Fin 2)) :
    gm e (diagonalPowerOnSet ϖ S) = diagonalPowerOnSet (Units.map e.toRingHom.toMonoidHom ϖ) S := by
  ext i j
  rw [gm_val]
  simp only [diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.diagonal_apply]
  split_ifs <;> simp
end
end InvariantSubspaceHom

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace InvariantSubspaceHom
variable {K : Fld} [NumberField K]

def LevelTrivialAt (V : Set (TameTaylorWilesSystems.Pl K)) (v u : TameTaylorWilesSystems.Pl K) : Subgroup (Gv u 2) := if u = v then ⊥ else IwahoriOrMaximalLevel V u

lemma finite_adelic_ext_components {a b : FiniteAdelicGL2 K} (h : ∀ w, SimpleTraceFormula.cp w a = SimpleTraceFormula.cp w b) : a = b :=
  Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => by
    have := congrArg (fun g : Gv w 2 => g.val i j) (h w)
    simpa [SimpleTraceFormula.cp] using this)

lemma mul_jf_comm_of_component_eq_one {k : FiniteAdelicGL2 K} {v : TameTaylorWilesSystems.Pl K} (hk : SimpleTraceFormula.cp v k = 1) (h : Gv v 2) : k * localToFiniteAdelicGL2 v h = localToFiniteAdelicGL2 v h * k := by
  refine finite_adelic_ext_components fun w => ?_
  rw [map_mul, map_mul]
  by_cases e : w = v
  · subst e; rw [hk, LocalEmbeddingTranslation.component_jf_self]; simp
  · rw [LocalEmbeddingTranslation.component_jf_of_ne e]; simp

lemma mem_productLevelSubgroup_levelTrivialAt_iff {V : Set (TameTaylorWilesSystems.Pl K)} {v : TameTaylorWilesSystems.Pl K} {k : FiniteAdelicGL2 K} :
    k ∈ productLevelSubgroup (LevelTrivialAt V v) ↔ k ∈ productLevelSubgroup (IwahoriOrMaximalLevel V) ∧ SimpleTraceFormula.cp v k = 1 := by
  constructor
  · intro hk
    have h1 : SimpleTraceFormula.cp v k = 1 := by
      have := (Subgroup.mem_inf.1 (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk v))).1
      simpa [LevelTrivialAt] using this
    refine ⟨Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_, h1⟩
    by_cases e : u = v
    · subst e; rw [h1]; exact one_mem _
    · have := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
      rwa [LevelTrivialAt, if_neg e] at this
  · rintro ⟨hk, h1⟩
    refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
    by_cases e : u = v
    · subst e; rw [h1]; exact one_mem _
    · have := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
      rwa [LevelTrivialAt, if_neg e]

lemma fix_of {V : Set (TameTaylorWilesSystems.Pl K)} {v : TameTaylorWilesSystems.Pl K} {f : FiniteAdelicGL2 K → ℂ} (hv : v ∈ V)
    (h1 : ∀ k ∈ productLevelSubgroup (LevelTrivialAt V v), ∀ x, f (x * k) = f x) (h2 : ∀ k ∈ IwahoriSubgroup₃ v 2, ∀ x, f (x * localToFiniteAdelicGL2 v k) = f x) :
    ∀ k ∈ productLevelSubgroup (IwahoriOrMaximalLevel V), ∀ x, f (x * k) = f x := by
  intro k hk x
  have hc := Subgroup.mem_inf.1 (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk v))
  have hj : localToFiniteAdelicGL2 v (SimpleTraceFormula.cp v k) ∈ productLevelSubgroup (IwahoriOrMaximalLevel V) := Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 (by
    by_cases e : u = v
    · subst e; rw [LocalEmbeddingTranslation.component_jf_self]; exact Subgroup.mem_inf.2 hc
    · rw [LocalEmbeddingTranslation.component_jf_of_ne e]; exact one_mem _)
  have hk' : k * (localToFiniteAdelicGL2 v (SimpleTraceFormula.cp v k))⁻¹ ∈ productLevelSubgroup (LevelTrivialAt V v) :=
    mem_productLevelSubgroup_levelTrivialAt_iff.2 ⟨mul_mem hk (inv_mem hj), by rw [map_mul, map_inv, LocalEmbeddingTranslation.component_jf_self, mul_inv_cancel]⟩
  have hi : SimpleTraceFormula.cp v k ∈ IwahoriSubgroup₃ v 2 := by
    have := hc.1
    rwa [IwahoriOrMaximalLevel, if_pos hv] at this
  rw [show x * k = x * (k * (localToFiniteAdelicGL2 v (SimpleTraceFormula.cp v k))⁻¹) * localToFiniteAdelicGL2 v (SimpleTraceFormula.cp v k) by group, h2 _ hi, h1 _ hk']

lemma stab (Q : Quat K) {V : Set (TameTaylorWilesSystems.Pl K)} {v : TameTaylorWilesSystems.Pl K} {σ : Submodule ℂ (FiniteAdelicGL2 K → ℂ)}
    (hσ : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) (g : Gv v 2) (x : FiniteAdelicGL2 K → ℂ)
    (hx : x ∈ σ ⊓ FormsOfLevel₃ Q.Γ ℂ (productLevelSubgroup (LevelTrivialAt V v))) : jr v g x ∈ σ ⊓ FormsOfLevel₃ Q.Γ ℂ (productLevelSubgroup (LevelTrivialAt V v)) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨hσ _ _ h1, fun γ hγ z => ?_, fun k hk z => ?_⟩
  · show x (γ * z * localToFiniteAdelicGL2 v g) = x (z * localToFiniteAdelicGL2 v g)
    rw [mul_assoc]; exact h2 γ hγ _
  · show x (z * k * localToFiniteAdelicGL2 v g) = x (z * localToFiniteAdelicGL2 v g)
    rw [mul_assoc, mul_jf_comm_of_component_eq_one (mem_productLevelSubgroup_levelTrivialAt_iff.1 hk).2, ← mul_assoc]; exact h3 k hk _

end InvariantSubspaceHom

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting

theorem d1u : T.D1U := by
  intro hG hJI K _ Q U π v ϖ c y hTR h1 hS hVf hU hL hv hy0 hyI hyU
  have : NumberField.IsTotallyReal K := hTR.2
  obtain ⟨σ, hσ, -, -, hloc⟩ := hJI K Q h1 π hL.1.1
  obtain ⟨f₀, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hS.glob σ (fun v => π.loc v) (IwahoriOrMaximalLevel (PlacesUnder K U)) hσ hloc (LocalEmbeddingTranslation.level_iwahoriOrMaximalLevel hVf) (LocalEmbeddingTranslation.fixes_iwahoriOrMaximalLevel U π hL))
  obtain ⟨hfσ, hfK⟩ := Submodule.mem_inf.1 hf
  have hI : ∀ v, IsIsotypic₂ (localToFiniteAdelicGL2 v) σ (π.loc v) := fun v => hS.isotypic₂ σ v _ hσ (hloc v)
  have hc : ∀ (v : TameTaylorWilesSystems.Pl K) z, (π.loc v).π (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 := fun v z => by
    rw [(LocalHarmonicAnalysis.locAll.1 K 2 π v).2.2.2.2.2.1 _ hL.1.2 z, TotallyRealModularity.ModularityStatementComparison.hecke_one_loc_eq_one]; simp
  have hsp : f₀ ∈ ⨆ i : {j : (π.loc v).Y →ₗ[ℂ] (FiniteAdelicGL2 K → ℂ) // ∀ g y, j ((π.loc v).π g y) = jr v g (j y)},
      LinearMap.range i.1 := by
    refine (Submodule.span_le.2 ?_) (hI v hfσ)
    rintro g ⟨j, -, hj, y, rfl⟩
    exact Submodule.mem_iSup_of_mem ⟨j, hj⟩ ⟨y, rfl⟩
  have hW : f₀ ∈ σ ⊓ FormsOfLevel₃ Q.Γ ℂ (productLevelSubgroup (InvariantSubspaceHom.LevelTrivialAt (PlacesUnder K U) v)) :=
    Submodule.mem_inf.2 ⟨hfσ, hfK.1, fun k hk => hfK.2 k (InvariantSubspaceHom.mem_productLevelSubgroup_levelTrivialAt_iff.1 hk).1⟩
  obtain ⟨j, hji, hjW, hje⟩ := InvariantSubspaceHom.hom_of (jr v) (π.loc v).π (hloc v).1.2.2 _ (fun i => i.2) _
    (InvariantSubspaceHom.stab Q hσ.2.2.1) hW hf0 hsp
  obtain ⟨hfσ', hfJ⟩ := Submodule.mem_inf.1 (hjW y)
  have hIw : ∀ k ∈ IwahoriSubgroup₃ v 2, ∀ x, j y (x * localToFiniteAdelicGL2 v k) = j y x := fun k hk x => by
    have e : (π.loc v).π k y = y := by simpa using TameTaylorWilesSystems.S1.mem_Iso.1 hyI k hk
    have := hje k y
    rw [e] at this
    exact (congrFun this x).symm
  have hK := InvariantSubspaceHom.fix_of hv hfJ.2 hIw
  refine ⟨j y, fun h => hy0 (hji (by rw [map_zero]; exact h)),
    ⟨⟨hfJ.1, hK⟩, LocalEmbeddingTranslation.cc_triv _ hK fun v z x => LocalEmbeddingTranslation.cc_loc v σ _ (hI v) (hc v) hfσ' z x⟩, ?_,
    fun P hP hPU ϖ hϖ => ?_⟩
  · have := (TameTaylorWilesSystems.finIdx K v 2 (fun i => i.val) (fun i => i.val) (diagonalPowerOnSet ϖ (firstS 2 1))).1
    have e := TameTaylorWilesSystems.S1.map_doubleCoset_hecke (RingEquiv.refl ℂ) (π.loc v).π (jr v)
      { toFun := j, map_add' := j.map_add, map_smul' := j.map_smul } hje (IwahoriSubgroup₃ v 2) (IwahoriSubgroup₃ v 2) 1 1
      (fun _ => rfl) (diagonalPowerOnSet ϖ (firstS 2 1)) y
    rw [hyU] at e
    exact e.symm.trans (j.map_smul c y)
  · have hs : (π.loc (TotallyRealModularity.pl K P hP)).Sph := (hL.2.1 P hP hPU).2
    rw [LocalEmbeddingTranslation.hp2_coeff hG π P hP hs]
    exact LocalEmbeddingTranslation.spherical_hecke_eq_satake_sum_smul hG π _ σ (hI _) hs hfσ'
      (fun k hk => funext fun x => hK _ (LocalEmbeddingTranslation.jf_mem_productLevelSubgroup_of_notMem (LocalEmbeddingTranslation.pl_notMem_VU_of_notMem hU hP hPU) hk) x) ϖ hϖ

theorem u1u (hL : T.Loci) : T.U1U := by
  intro K L _ _ _ _ hKL Q C 𝒟 f Φ w v P ϖ c hD hΦ hw hv hG hf hϖ hU
  obtain ⟨ε, hε, -, hi⟩ := hL.1 K L hKL Q C 𝒟 w v P hD hw hv hG
  refine ⟨Units.map ε.toRingHom.toMonoidHom ϖ, ?_, ?_⟩
  · unfold Unif at hϖ ⊢; rw [← hϖ, ← hε]; rfl
  have c1 : ∀ {F : Type} [Field F] [NumberField F] {u : HeightOneSpectrum (𝓞 F)},
      IwahoriCharacters.ChI (IwahoriSubgroup₃ u 2) (1 : Gv u 2 → ℂ) := ⟨rfl, fun _ _ _ _ => (mul_one 1).symm⟩
  obtain ⟨X, hX, -⟩ := DoubleCosetRepresentatives₅.reps_exist (le_refl (IwahoriSubgroup₃ v 2)) (ParahoricHeckeTheory.fin_idx _ _ (diagonalPowerOnSet ϖ (firstS 2 1)))
    (fun u hu => ⟨u, hu, by simp⟩)
  have key : ∀ (g : U2 C) d z, g.1 = bc K L d * sc z → ∀ h,
      tr 𝒟.D w (InvariantSubspaceHom.gm ε h) Φ g = jr v h f d := fun g d z hg h => by
    obtain ⟨z', hz'⟩ := hi h
    exact hΦ _ _ _ (by rw [Subgroup.coe_mul]; exact UnitaryScalarDecomposition.mul_dec hg hz')
  have hm : Φ ∈ Iso (tr 𝒟.D w) (IwahoriSubgroup₃ w 2) 1 := (IwahoriCharacters.mem_Iso _).2 fun u hu => by
    funext g
    obtain ⟨d, z, hg⟩ := hD.all g
    have e := key g d z hg ((InvariantSubspaceHom.gm ε).symm u)
    have hu' : (InvariantSubspaceHom.gm ε).symm u ∈ IwahoriSubgroup₃ v 2 := by
      rw [← InvariantSubspaceHom.map_mem_iwahori_iff ε hε, MulEquiv.apply_symm_apply]; exact hu
    rw [MulEquiv.apply_symm_apply, (IwahoriCharacters.mem_Iso _).1 hf _ hu'] at e
    simpa [hΦ g d z hg] using e
  unfold IsIwahoriHeckeEigenvector
  rw [← InvariantSubspaceHom.map_diagonalPowerOnSet₂, IwahoriCharacters.heckeOp_eq_sum_reps _ c1 (fun _ _ _ => rfl) (InvariantSubspaceHom.reps_map ε hε hX) hm, Finset.sum_map]
  funext g
  obtain ⟨d, z, hg⟩ := hD.all g
  have h2 := congrFun hU d
  rw [IwahoriCharacters.heckeOp_eq_sum_reps _ c1 (fun _ _ _ => rfl) hX hf] at h2
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.one_apply, one_smul] at h2 ⊢
  rw [hΦ g d z hg, ← h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← key g d z hg, map_mul (InvariantSubspaceHom.gm ε)]
  rfl

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.SphericalAtGoodPlaces TameTaylorWilesSystems.CgF TameTaylorWilesSystems.IntegralTwistedLevel TameTaylorWilesSystems.ReducedTraces TameTaylorWilesSystems.IntegralEigenvalues₂ TameTaylorWilesSystems.FormsBaseChangeConditions TameTaylorWilesSystems.HeckeOperatorCongruence TameTaylorWilesSystems.ReductionIsomorphism TameTaylorWilesSystems.CommonEigenvector₂
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace InvariantSubspaceCharacters
section abs
variable {k M X : Type} [Field k] [AddCommGroup M] [Module k M]
def Good (Z : Set M) (W : X → Submodule k M) : Submonoid (Module.End k M) where
  carrier := {A | (∀ F ∈ Z, A F ∈ Z) ∧ ∀ y, ∀ v ∈ W y, A v ∈ W y}
  one_mem' := ⟨fun _ h => h, fun _ _ h => h⟩
  mul_mem' h h' := ⟨fun F hF => h.1 _ (h'.1 F hF), fun y v hv => h.2 y _ (h'.2 y v hv)⟩

theorem kill {Z : Set M} {W : X → Submodule k M} (h0 : (0 : M) ∉ Z)
    (h : ∀ y, ∃ A ∈ Good Z W, ∀ v ∈ W y, A v = 0) {F : M} (hF : F ∈ Z) (hs' : F ∈ ⨆ y, W y) : False := by
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hs'
  clear hs'
  induction s using Finset.induction_on generalizing F with
  | empty => exact h0 ((show F = 0 by simpa using hs) ▸ hF)
  | insert y s _ ih =>
    rw [Finset.iSup_insert] at hs
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hs
    obtain ⟨A, hA, hk⟩ := h y
    refine ih (hA.1 _ hF) ?_
    rw [map_add, hk p hp, zero_add]
    exact (iSup₂_le fun z hz v hv => Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz (hA.2 z v hv)) :
      ⨆ z ∈ s, W z ≤ (⨆ z ∈ s, W z).comap A) hq

theorem ann [IsAlgClosed k] (G : Submonoid (Module.End k M)) (A : Module.End k M) (N : Submodule k M)
    [FiniteDimensional k N] (hN : ∀ v ∈ N, A v ∈ N)
    (h : ∀ c : k, ∀ v ∈ N, v ≠ 0 → A v = c • v → A - c • 1 ∈ G) : ∃ B ∈ G, ∀ v ∈ N, B v = 0 := by
  have hi : IsIntegral k (A.restrict hN) := Algebra.IsIntegral.isIntegral _
  have hp := (IsAlgClosed.splits (minpoly k (A.restrict hN))).eq_prod_roots_of_monic (minpoly.monic hi)
  refine ⟨aeval A (minpoly k (A.restrict hN)), ?_, fun v hv => ?_⟩
  · rw [hp, ← Multiset.prod_toList, map_list_prod]
    refine list_prod_mem fun B hB => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hB
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toList.1 hp)
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot.2 (isRoot_of_mem_roots hc)).exists_hasEigenvector
    have := h c v v.2 (by simpa using hv.2) (congrArg Subtype.val hv.apply_eq_smul)
    simpa [Algebra.algebraMap_eq_smul_one] using this
  · have : ∀ p : k[X], aeval A p v = (aeval (A.restrict hN) p ⟨v, hv⟩ : N) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n c => simp [aeval_monomial, Module.End.pow_restrict n hN]
    rw [this, minpoly.aeval]; rfl
end abs

variable {l : ℕ} [Fact l.Prime]
theorem two (hl : l ≠ 2) {c d : Ql l} {s p : Ol l} (h1 : c + d = s) (h2 : c * c + d * d = p)
    (hs : residue _ s = 2) (hp : residue _ p = 2) : ‖c - 1‖ < 1 := by
  by_contra h
  have h0 : c - 1 ≠ 0 := fun e => h (by simp [e])
  let z : Ol l := ⟨(c - 1)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 h))⟩
  have hz : (c - 1) * (z : Ql l) = 1 := mul_inv_cancel₀ h0
  have e : (2 : Ol l) = 2 * (s - 2) * z + (p - 2 - 2 * (s - 2) - (s - 2) ^ 2) * z ^ 2 := Subtype.ext (by
    have t : ((2 : Ol l) : Ql l) = 2 := rfl
    push_cast
    rw [t, ← h1, ← h2]
    linear_combination (2 * (c + d - 2) * z - 2 * ((c - 1) * z + 1)) * hz)
  have := congrArg (residue (Ol l)) e
  simp [hs, hp, map_ofNat] at this
  exact NonsplitFrobeniusTraces.two_ne hl this

variable {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
def IntegralLiftsOfResidualLine (fb : Γ → ι → kl l) : Set (Γ → ι → Ql l) :=
  {f | ∃ (g : Γ → ι → Ol l) (e : kl l), e ≠ 0 ∧ pf (Ol l).subtype g = f ∧ pf (residue (Ol l)) g = e • fb}

theorem zs0 {fb : Γ → ι → kl l} (h : fb ≠ 0) : 0 ∉ IntegralLiftsOfResidualLine fb := fun ⟨g, e, he, h1, h2⟩ => by
  rw [mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective (h1.trans (mapCoeff_zero _).symm), mapCoeff_zero] at h2
  exact smul_ne_zero he h h2.symm

theorem eigenvalue_integral_and_reduces (w : TameTaylorWilesSystems.Pl L) (V : Subgroup (Gv w a)) (g : Gv w a) [Finite (V ⧸ cap V V g)] {ft : Γ → ι → Ol l}
    (h0 : pf (residue (Ol l)) ft ≠ 0) {t : Ql l}
    (h : hkR (D.tr w (Ql l) ι) V V 1 g (pf (Ol l).subtype ft) = t • pf (Ol l).subtype ft) :
    ∃ t' : Ol l, t' = t ∧ hkR (D.tr w (kl l) ι) V V 1 g (pf (residue (Ol l)) ft) =
      residue _ t' • pf (residue (Ol l)) ft := by
  have hQ := mapCoeff_heckeOperator_character D (Ol l).subtype w V 1 g ft
  have hK := mapCoeff_heckeOperator_character D (residue (Ol l)) w V 1 g ft
  simp only [Pi.one_apply, map_one] at hQ hK
  replace hQ := hQ.trans h
  by_cases ht : ‖t‖ ≤ 1
  · refine ⟨⟨t, mem_padicClosureIntegers_iff_norm_le_one₂.2 ht⟩, rfl, hK.symm.trans ?_⟩
    rw [← pf_smul]
    exact congrArg _ (mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective (hQ.trans (by rw [pf_smul]; rfl)))
  · have t0 : t ≠ 0 := fun e => ht (by simp [e])
    have t1 : ‖t⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 ht)
    let z : Ol l := ⟨t⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 t1.le⟩
    have hz : residue _ z = 0 := by rw [← map_zero (residue (Ol l)), res_eq_iff]; simpa [z] using t1
    have e : ft = z • hkR (D.tr w (Ol l) ι) V V 1 g ft := mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective (by
      rw [pf_smul, hQ, smul_smul]; simp [z, t0])
    exact (h0 (by rw [e, pf_smul, hz, zero_smul])).elim

theorem step (w : TameTaylorWilesSystems.Pl L) (V : Subgroup (Gv w a)) (g : Gv w a) [Finite (V ⧸ cap V V g)] {ψ : Gv w a → Ql l}
    (hψ : ∀ u ∈ V, ‖ψ u - 1‖ < 1) {fb : Γ → ι → kl l} {t : kl l} {c : Ol l} (htc : t ≠ residue _ c)
    (h : hkR (D.tr w (kl l) ι) V V 1 g fb = t • fb) :
    ∀ f ∈ IntegralLiftsOfResidualLine fb, (hkR (D.tr w (Ql l) ι) V V ψ g - (c : Ql l) • 1 : Module.End _ _) f ∈ IntegralLiftsOfResidualLine fb := by
  rintro _ ⟨f, e, he, rfl, h2⟩
  have hn : ∀ u ∈ V, ψ u ∈ Ol l := fun u hu => by
    simpa using add_mem (mem_padicClosureIntegers_iff_norm_le_one₂.2 (hψ u hu).le) (one_mem (Ol l))
  let ψO : Gv w a → Ol l := fun u => if hh : ψ u ∈ Ol l then ⟨_, hh⟩ else 0
  have hO : ∀ u ∈ V, (Ol l).subtype (ψO u) = ψ u := fun u hu => by simp [ψO, hn u hu]
  have hk : ∀ u ∈ V, residue _ (ψO u) = (1 : Gv w a → kl l) u := fun u hu => by
    rw [Pi.one_apply, ← map_one (residue (Ol l)), res_eq_iff]
    simpa [ψO, hn u hu] using hψ u hu
  refine ⟨hkR (D.tr w (Ol l) ι) V V ψO g f - c • f, e * (t - residue _ c),
    mul_ne_zero he (sub_ne_zero.2 htc), ?_, ?_⟩
  · rw [mapCoeff_sub, mapCoeff_heckeOperator_character, heckeOp_congr _ hO, pf_smul]; rfl
  · rw [mapCoeff_sub, mapCoeff_heckeOperator_character, heckeOp_congr _ hk, pf_smul, h2, map_smul, h, smul_smul, smul_smul, ← sub_smul, mul_sub, mul_comm e (residue _ c)]
end InvariantSubspaceCharacters
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.SphericalAtGoodPlaces TameTaylorWilesSystems.CgF TameTaylorWilesSystems.IntegralTwistedLevel TameTaylorWilesSystems.ReducedTraces TameTaylorWilesSystems.IntegralEigenvalues₂ TameTaylorWilesSystems.FormsBaseChangeConditions TameTaylorWilesSystems.HeckeOperatorCongruence TameTaylorWilesSystems.ReductionIsomorphism TameTaylorWilesSystems.CommonEigenvector₂
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace InvariantSubspaceCharacters
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} {D : Fac F L T a Γ U} {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (TameTaylorWilesSystems.Pl L)} {χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l}
abbrev W (Q : Finset (TameTaylorWilesSystems.Pl L)) (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l) (y : 𝒜.X) :=
  𝒜.V y ⊓ D.S Δ (fun g => (τ g).map (↑)) Q (iwahoriLevelType L a) χ
variable (D ι) in
abbrev IwahoriUOperator (w : TameTaylorWilesSystems.Pl L) (ϖ : (Fv w)ˣ) (χ : Fin a → Fv w → Ql l) (j : ℕ) : Module.End (Ql l) (Γ → ι → Ql l) :=
  hkR (D.tr w (Ql l) ι) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (chB w (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS a j))
variable (hQ : Adm F T Q (iwahoriLevelType L a) χ) {w : TameTaylorWilesSystems.Pl L} (hw : w ∈ Q) {ϖ : (Fv w)ˣ}
include hQ hw

theorem fdW (y : 𝒜.X) : FiniteDimensional (Ql l) (W 𝒜 Q χ y) := by
  obtain ⟨d, bs, ⟨-, hsp⟩, -⟩ := span_residue_basis_eq_algebraicForms D _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds 𝒜 hQ
  have : FiniteDimensional (Ql l) (D.S Δ (fun g => (τ g).map (↑)) Q (iwahoriLevelType L a) χ) := by
    rw [← hsp]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le inf_le_right

theorem mem_iwahori_isotypic_of_mem_W {y : 𝒜.X} {f} (hf : f ∈ W 𝒜 Q χ y) :
    f ∈ TameTaylorWilesSystems.Iso (D.tr w (Ql l) ι) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) :=
  S_le_Iso_at D (by simp [𝒜.rep.1]) (fun w hw g h => by simp only [𝒜.inv w hw g h]) hQ hw hf.2

theorem iwahoriUOperator_mem_W (j : ℕ) (y : 𝒜.X) : ∀ f ∈ W 𝒜 Q χ y, IwahoriUOperator D ι w ϖ (χ w) j f ∈ W 𝒜 Q χ y := fun f hf => by
  have := (ParahoricHeckeTheory.finIdx _ w a (fun i => i.val) (fun i => i.val) (diagonalPowerOnSet ϖ (firstS a j))).1
  exact ⟨tr_sub D w _ (𝒜.stab y w (hQ.1 w hw).1) _ _ _ hf.1, TaylorWilesLevels.hkS a F L T Γ U Δ D ι (Ql l) _ Q _ χ w _ _ _ ParahoricHeckeTheory.finIdx
    ⟨by simp [𝒜.rep.1], fun x hx y hy => by simp only [𝒜.rep.2 x hx y hy, map_coe_matrix_mul]⟩
    (fun w hw g h => by simp only [𝒜.inv w hw g h]) hQ (hQ.1 w hw).1
    (fun w' hw' hne => hQ.2 w hw w' hw' hne.symm) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hw h)
    (((ParahoricHeckeTheory.finIdx _ w a _ (fun i => i.val) 1).2.2 (Ql l) a (χ w) (hQ.1 w hw).2.2.2).2.2 ϖ _) f hf.2⟩

theorem joint (hϖ : Unif ϖ) (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1) {y : 𝒜.X} (ha : 1 ≤ a) {c : Ql l} {v} (hv : v ∈ W 𝒜 Q χ y)
    (h0 : v ≠ 0) (hc : IwahoriUOperator D ι w ϖ (χ w) 1 v = c • v) : ∃ f ∈ W 𝒜 Q χ y, f ≠ 0 ∧ ∃ u : ℕ → Ql l,
      u 0 = 1 ∧ u 1 = c ∧ ∀ j ≤ a, u j ≠ 0 ∧ IwahoriUOperator D ι w ϖ (χ w) j f = u j • f := by
  have hn : ∀ j, Antitone fun i : Fin a => if i ∈ firstS a j then (1 : ℤ) else 0 := fun j i i' h => by
    have := Fin.le_def.1 h
    simp only [firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have uc := fun j k f (hf : f ∈ W 𝒜 Q χ y) => (uOperators_commute _ w a (Ql l) _ (D.tr w (Ql l) ι) (χ w) ϖ _ _
    (hQ.1 w hw).2.2.2 hϖ (hn j) (hn k) f (mem_iwahori_isotypic_of_mem_W 𝒜 hQ hw hf)).2
  have cm : ∀ j k, ∀ f ∈ W 𝒜 Q χ y, IwahoriUOperator D ι w ϖ (χ w) j (IwahoriUOperator D ι w ϖ (χ w) k f) =
      IwahoriUOperator D ι w ϖ (χ w) k (IwahoriUOperator D ι w ϖ (χ w) j f) := fun j k f hf =>
    (uc j k f hf).trans (by rw [add_comm]; exact (uc k j f hf).symm)
  let N := W 𝒜 Q χ y ⊓ (IwahoriUOperator D ι w ϖ (χ w) 1).eigenspace c
  have := fdW 𝒜 hQ hw y
  have : FiniteDimensional (Ql l) N := Submodule.finiteDimensional_of_le inf_le_left
  have hN : ∀ j, ∀ f ∈ N, IwahoriUOperator D ι w ϖ (χ w) j f ∈ N := fun j f hf => ⟨iwahoriUOperator_mem_W 𝒜 hQ hw j y f hf.1,
    Module.End.mem_eigenspace_iff.2 (by rw [cm _ _ f hf.1, Module.End.mem_eigenspace_iff.1 hf.2, map_smul])⟩
  obtain ⟨f, hf0, hf⟩ := TaylorWilesLevels.commonEig (Ql l) N (Fin (a + 1)) (fun j => (IwahoriUOperator D ι w ϖ (χ w) j).restrict (hN j))
    (fun j k => LinearMap.ext fun v => Subtype.ext (cm j k v v.2.1))
    (Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2
      ⟨v, ⟨hv, Module.End.mem_eigenspace_iff.2 hc⟩, h0⟩))
  have f0 : (f : Γ → ι → Ql l) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have he : ∀ j, ∃ e : Ql l, j ≤ a → e ≠ 0 ∧ IwahoriUOperator D ι w ϖ (χ w) j f = e • f.1 := fun j => by
    by_cases hj : j ≤ a
    · obtain ⟨e, he⟩ := hf ⟨j, by omega⟩
      have he' : IwahoriUOperator D ι w ϖ (χ w) j f = e • f.1 := congrArg Subtype.val he
      exact ⟨e, fun _ => ⟨fun e0 => f0 (u_ne D _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds h1 𝒜 hQ hw rfl hχ1 hq ϖ _ f.2.1.2
        (he'.trans (by rw [e0, zero_smul]))), he'⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose u hu using he
  refine ⟨f, f.2.1, f0, u, ?_, smul_left_injective _ f0
    ((hu 1 ha).2.symm.trans (Module.End.mem_eigenspace_iff.1 f.2.2)), hu⟩
  obtain ⟨u0, e0⟩ := hu 0 a.zero_le
  have e1 : IwahoriUOperator D ι w ϖ (χ w) 0 (IwahoriUOperator D ι w ϖ (χ w) 0 f) = IwahoriUOperator D ι w ϖ (χ w) 0 f :=
    (uc 0 0 f f.2.1).trans (by congr 3; funext i; simp [firstS])
  rw [e0, map_smul, e0, smul_smul] at e1
  exact mul_left_cancel₀ u0 ((smul_left_injective _ f0 e1).trans (mul_one _).symm)

omit hQ hw
variable {D : Fac F L T 2 Γ U} (𝒜 : Aut D Δ E τ) {χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → Fv w → Ql l}
theorem near (hl : l ≠ 2) (hQ : Adm F T Q (iwahoriLevelType L 2) χ) (hw : w ∈ Q) (hϖ : Unif ϖ)
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1)
    (hd : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ w i y ≠ χ w j y)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1) {P} (hP : Ov w P) {ρ : Rep 2 (kl l)} (hρ : ∀ g ∈ loc L P, ρ g = 1)
    {y : 𝒜.X} (hy : HasSameResidualTraces L ρ (𝒜.r y)) {c : Ql l} {v} (hv : v ∈ W 𝒜 Q χ y)
    (h0 : v ≠ 0) (hc : IwahoriUOperator D ι w ϖ (χ w) 1 v = c • v) : ‖c - 1‖ < 1 := by
  obtain ⟨f, hf, f0, u, u0, u1, hu⟩ := joint 𝒜 hQ hw hϖ hχ1 hq one_le_two hv h0 hc
  have hI : f ∈ 𝒜.V y ⊓ _ := ⟨hf.1, mem_iwahori_isotypic_of_mem_W 𝒜 hQ hw hf⟩
  obtain ⟨X, -, hX⟩ := 𝒜.ps y w P ϖ (fun i => i.val) (fun i => i.2) (χ w) u (hQ.1 w hw).1 hP hϖ (fun _ _ h => h)
    (hQ.1 w hw).2.2.2 (fun i j h => hd i j fun e => h (e ▸ rfl)) ((Submodule.ne_bot_iff _).2 ⟨f, hI, f0⟩) f hI f0 hu
  obtain ⟨g, hg, e, -⟩ := (_root_.TameTaylorWilesSystems.T.rc L w P hP).2.1 ϖ
  obtain ⟨h1, h2, -⟩ := hX g hg e
  have tr : ∀ g, (cj X (gen (𝒜.r y)) g).val.trace = (𝒜.r y g).val.trace := fun g => by
    simp only [cj, Units.val_mul]
    rw [Matrix.trace_units_conj, trace_gen]
  have t2 : ∀ g ∈ loc L P, residue _ (𝒜.r y g).val.trace = 2 := fun g hg => by
    rw [← trace_red, hy g hg.2, hρ g hg]; simp
  have m : cj X (gen (𝒜.r y)) (g * g) = cj X (gen (𝒜.r y)) g * cj X (gen (𝒜.r y)) g := by
    simp only [cj, gen, (𝒜.cont y).1 g hg.2 g hg.2, map_mul]; group
  have z : (cj X (gen (𝒜.r y)) g).val 1 0 = 0 := h1 (by simp)
  have z0 : (cj X (gen (𝒜.r y)) g).val 0 0 = c := by simpa [u0, u1] using h2 0
  refine two hl (d := (cj X (gen (𝒜.r y)) g).val 1 1) ?_ ?_ (t2 g hg) (t2 _ (mul_mem hg hg))
  · rw [← tr, Matrix.trace_fin_two, z0]
  · rw [← tr, m, Units.val_mul, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, z, z0]; ring

theorem main (hl : l ≠ 2) (hQ₁ : Adm F T Q (iwahoriLevelType L 2) (1 : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → Fv w → Ql l))
    (hQ : Adm F T Q (iwahoriLevelType L 2) χ) (hw : w ∈ Q) (hϖ : Unif ϖ)
    (hχ1 : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1)
    (hd : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ w i y ≠ χ w j y)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1) {P} (hP : Ov w P) {R : Rep 2 (Ol l)}
    (hρ : ∀ g ∈ loc L P, red R g = 1) {f} (hf : f ∈ D.S Δ (fun g => (τ g).map (↑)) Q (iwahoriLevelType L 2) 1) (f0 : f ≠ 0)
    {c : Ql l} (hc : hkR (D.tr w (Ql l) ι) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) f = c • f)
    (sep : ∀ y, ¬ HasSameResidualTraces L (red R) (𝒜.r y) → ∃ w' P φ ϖ', Gd F T w' ∧ Ov w' P ∧ (∀ w ∈ Q, Apart F w' w) ∧
      IsFrob L P φ ∧ Unif ϖ' ∧ (red (𝒜.r y) φ⁻¹).val.trace ≠ (red R φ⁻¹).val.trace ∧
      hkR (D.tr w' (Ql l) ι) (Kx w' 2) (Kx w' 2) 1 (diagonalPowerOnSet ϖ' (firstS 2 1)) f = (gen R φ⁻¹).val.trace • f) :
    ‖c - 1‖ < 1 := by
  by_contra hno
  obtain ⟨ft, s, -, hft, fb0, hfb⟩ := scale D _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds 𝒜 hQ₁ hf f0
  obtain ⟨d, bs, ⟨-, hsp⟩, -, hspk⟩ := span_residue_basis_eq_algebraicForms D _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds 𝒜 hQ
  rw [residual_algebraicForms_eq D (σ' := τ) hQ₁ hQ (by simp) (fun w hw j y hy => by
    rw [norm_sub_rev]; exact hχ1 w hw j y hy), ← hspk] at hfb
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfb
  choose kt hkt using fun i => residue_surjective (k i)
  refine kill (W := W 𝒜 Q χ) (zs0 fb0) (fun y => ?_) ⟨∑ i, kt i • bs i, 1, one_ne_zero, rfl, ?_⟩
    (𝒜.span Q _ χ hQ ?_)
  · by_cases hy : HasSameResidualTraces L (red R) (𝒜.r y)
    · have := fdW 𝒜 hQ hw y
      have := (ParahoricHeckeTheory.finIdx _ w 2 (fun i => i.val) (fun i => i.val) (diagonalPowerOnSet ϖ (firstS 2 1))).1
      obtain ⟨c', rfl, hK⟩ := eigenvalue_integral_and_reduces D w _ _ fb0 (t := c) (by rw [hft, map_smul, hc, smul_comm])
      refine ann _ _ _ (iwahoriUOperator_mem_W 𝒜 hQ hw (ϖ := ϖ) 1 y) fun e v hv v0 he => ?_
      have h1 := near 𝒜 hl hQ hw hϖ (hχ1 w hw) hd hq hP hρ hy hv v0 he
      let e' : Ol l := ⟨e, by simpa using add_mem (mem_padicClosureIntegers_iff_norm_le_one₂.2 h1.le) (one_mem (Ol l))⟩
      have h2 : residue _ e' = residue _ 1 := (res_eq_iff e' 1).2 h1
      exact ⟨step D w _ _ (fun u hu => norm_blockChar_sub_one_lt_one (hQ.1 w hw).2.2.2 (hχ1 w hw) hu) (c := e')
        (fun h => hno ((res_eq_iff c' 1).1 (h.trans h2))) hK,
        fun z v hv => sub_mem (iwahoriUOperator_mem_W 𝒜 hQ hw 1 z v hv) (Submodule.smul_mem _ _ hv)⟩
    · obtain ⟨w', P', φ, ϖ', g1, g2, g3, g4, g5, g6, g7⟩ := sep y hy
      have := (ParahoricHeckeTheory.finIdx _ w' 2 (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ' (firstS 2 1))).1
      obtain ⟨c', e, hK⟩ := eigenvalue_integral_and_reduces D w' _ _ fb0 (by rw [hft, map_smul, g7, smul_comm])
      obtain rfl : c' = (R φ⁻¹).val.trace := Subtype.ext (e.trans (trace_gen _ _))
      have hE := fun z v (hv : v ∈ W 𝒜 Q χ z) => eig D 𝒜 hQ z g1 g3 g2 g5 g4 hv
      refine ⟨_, ⟨step D w' _ _ (ψ := 1) (by simp) (c := (𝒜.r y φ⁻¹).val.trace)
        (by simpa only [trace_red] using g6.symm) hK, fun z v hv => sub_mem ?_ (Submodule.smul_mem _ _ hv)⟩,
        fun v hv => sub_eq_zero.2 ((hE y v hv).trans (by rw [trace_gen]; rfl))⟩
      rw [hE z v hv]; exact Submodule.smul_mem _ _ hv
  · rw [← hk, mapCoeff_sum, one_smul]; exact Finset.sum_congr rfl fun i _ => by rw [pf_smul, hkt]
  · rw [← hsp, mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end InvariantSubspaceCharacters
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems TameTaylorWilesSystems.ReducedTraces
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace InvariantSubspaceCharacters
theorem chars {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hP : Ov w P)
    (hl : (l : Zb) ∉ P) (hq : Ideal.absNorm w.asIdeal ≡ 1 [MOD l]) : ∃ χ : Fin 2 → Fv w → Ql l,
    (∀ j, IsTameChar w (χ j)) ∧ (∀ j y, ‖χ j y - 1‖ < 1) ∧ ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := by
  obtain ⟨τ, hτ⟩ := (_root_.TameTaylorWilesSystems.tameGal l 0 (⊥ : Cf l) K P ⟨inferInstance, hP.1, hl⟩ inferInstance).1
  have : NeZero (l : Ql l) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) l
  have z1 := hz.ne_one (Fact.out : l.Prime).one_lt
  obtain ⟨χ, ζ, N, h1, h2, h3, h4⟩ := HeckeEigensystems.exists_chars hP hτ ![1, z] (Fin.forall_fin_two.2 ⟨by simp, by
    simpa using pow_eq_pow_of_modEq hq hz.pow_eq_one, RootOfUnityEvaluation.root_close (K := 1) (by simpa using hz.pow_eq_one)⟩)
  refine ⟨χ, h2, fun j y => (h3 j y).elim fun n e => e ▸ RootOfUnityEvaluation.root_pow_close h1 n, fun i j h =>
    ⟨_, (_root_.TameTaylorWilesSystems.T.rc K w P hP).1 τ hτ.1, ?_⟩⟩
  rw [h4, h4]
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
end InvariantSubspaceCharacters
open DefiniteUnitaryAutomorphy InvariantSubspaceCharacters

theorem uEig : T.UEig := by
  intro l _ K _ ι 𝒰 r S R B Φ w ϖ c hcm hL h hS hR hΦ Φ0 hT hw hϖ hU
  have dv : _root_.PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨T₀, -, -, hC, -⟩ := _root_.PolarisedDeformation.th2.exists_representatives_cover_ell (l := l) (K := K) inferInstance dv ∅ (by simp) (by simp)
  have up : ∀ {w : TameTaylorWilesSystems.Pl K}, Gd (_root_.PolarisedDeformation.kp K) ∅ w → (∀ P, Ov w P → (l : Zb) ∉ P) → Gd (_root_.PolarisedDeformation.kp K) T₀ w :=
    fun hg hl P hP => ⟨(hC P hP.1).2 ⟨Set.notMem_empty _, hl P hP⟩, (hg P hP).2⟩
  have adm : ∀ χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin 2 → Fv w → Ql l, (∀ w j, IsTameChar w (χ w j)) →
      Adm (_root_.PolarisedDeformation.kp K) T₀ S (iwahoriLevelType K 2) χ := fun χ hχ =>
    ⟨fun w hw => ⟨up (hS.gd w hw) (hS.ne w hw), fun _ _ h => h, fun i => i.2, hχ w⟩, hS.ap⟩
  have t1 : ∀ (w : TameTaylorWilesSystems.Pl K) j, IsTameChar w ((1 : ∀ w : TameTaylorWilesSystems.Pl K, Fin 2 → Fv w → Ql l) w j) :=
    fun w j => ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
  have hq := (PairOfPatchingSystems.q_mod hP (hS.ne w hw P hP) (hS.q w hw P hP)).of_dvd (dvd_pow_self l two_ne_zero)
  obtain ⟨χ, c1, c2, c3⟩ := chars hP (hS.ne w hw P hP) hq
  obtain ⟨f, rfl⟩ := (Ψ ι).surjective Φ
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have := fun (w : TameTaylorWilesSystems.Pl K) b g => (_root_.TameTaylorWilesSystems.finIdx _ w 2 b b g).1
  refine main (aut ι 𝒰 r T₀ ⊥ h hL fun P hP ho => ((hC P hP).1 ho).2) (χ := Function.update 1 w χ)
    (by have := hL.1; omega) (adm 1 t1) (adm _ fun w' j => ?_) hw hϖ (fun w' _ j y _ => ?_) (by simpa using c3)
    (by simpa using (CharP.natCast_eq_natCast (kl l) l).2 hq) hP (hS.triv w hw P hP) (f := f) ?_
    (fun e => Φ0 (by rw [e, map_zero])) ((hecke_eigenvector_iff_map ι 𝒰.D T₀ w _ _ _ _ _ f).2 (by rw [one_ι]; simpa [IsIwahoriHeckeEigenvector] using hU))
    fun y hy => ?_
  · by_cases e : w' = w
    · subst e; simpa using c1 j
    · rw [Function.update_of_ne e]; exact t1 w' j
  · by_cases e : w' = w
    · subst e; simpa using c2 j y
    · simp [Function.update_of_ne e]
  · rw [S_eq ι 𝒰.D T₀ (adm 1 t1) _ fun _ => one_map ⊥, mem_O]
    simpa [Pi.one_def] using hΦ
  choose pw hpw hpm using fun w' : TameTaylorWilesSystems.Pl K => exists_prime_mem w'
  by_contra hno
  refine hy (cgOf 2 l _ K _ R (insert l (B ∪ S.image pw)) hcm (h.cont y.1 y.2) hR fun w' P' φ g1 g2 g3 g4 => ?_)
  obtain ⟨ϖ', g5⟩ := IntegralEigenvalues₂.exists_unif w'
  have ap : ∀ v ∈ S, Apart (_root_.PolarisedDeformation.kp K) w' v := fun v hv => apart_of (hpm v) fun hm =>
    g3 (pw v) (by simp [Finset.mem_image_of_mem pw hv]) (hpw v) ((natCast_mem_iff_of_over g2 _).2 hm)
  by_contra hne
  exact hno ⟨w', P', φ, ϖ', up g1 fun P hP hm => g3 l (by simp) Fact.out ((natCast_mem_iff_of_over g2 _).2 ((natCast_mem_iff_of_over hP _).1 hm)),
    g2, ap, g4, g5, hne, (hecke_eigenvector_iff_map ι 𝒰.D T₀ w' _ _ _ _ _ f).2 (by
      rw [one_ι]; exact hT w' P' φ ⟨g1, ap⟩ g2 (fun p hp => g3 p (by simp [hp])) g4 ϖ' g5)⟩

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc localToFiniteAdelicGL2 productLevelSubgroup)
open AutomorphicRepresentationsGL (Cusp)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace SplitFrobeniusTraces
variable {l : ℕ} [Fact l.Prime] {K E₀ L : Fld} [NumberField K] [NumberField L]

theorem mem_U {U : Set (Ideal Zb)} {S : Finset (TameTaylorWilesSystems.Pl L)} (lv : TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U) (c : Cv (PlacesUnder K U) S)
    {w : TameTaylorWilesSystems.Pl L} (hw : w ∈ S) {P : Ideal Zb} (h : Ov w P) : P ∈ U := by
  obtain ⟨P', hP', hv⟩ := c.dn w hw (PolarisedDeformation.pt K P h.1).v P h (UnitaryFormTowers.liesOver_place₂ h.1)
  obtain ⟨s, hs, e⟩ := (TaylorWilesLevels.galConj K).1 _ P' P hv (UnitaryFormTowers.liesOver_place₂ h.1)
  exact e ▸ lv.inv P' hP' s hs

theorem triv_of {U : Set (Ideal Zb)} {S : Finset (TameTaylorWilesSystems.Pl L)} {R : Rep 2 (Ol l)} (lv : TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U)
    (c : Cv (PlacesUnder K U) S) (hLK : K ≤ L) (ht : ∀ P ∈ U, ∀ g ∈ loc K P, red R g = 1) : Triv S (red R) where
  gd := c.gd
  ap := c.ap
  ne _ hw P h := lv.ne P (mem_U lv c hw h)
  q _ hw P h := (AuxiliaryPlaceSet.loc_le hLK P).trans (lv.q P (mem_U lv c hw h))
  triv _ hw P h g hg := ht P (mem_U lv c hw h) g (AuxiliaryPlaceSet.loc_le hLK P hg)

def PlacesAwayFromOrbit (K : Fld) (U : Set (Ideal Zb)) (P₀ : Ideal Zb) : Set (Ideal Zb) := {P | P ∈ U ∧ ¬ Same K P₀ P}

theorem lv_Um_of_lv {U : Set (Ideal Zb)} (lv : TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U) (P₀ : Ideal Zb) : TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ (PlacesAwayFromOrbit K U P₀) where
  max P h := lv.max P h.1
  ne P h := lv.ne P h.1
  fin := let ⟨B, hB⟩ := lv.fin; ⟨B, fun P h => hB P h.1⟩
  inv P h g hg := ⟨lv.inv P h.1 g hg, fun ⟨s, hs, e⟩ => h.2 ⟨g⁻¹ * s, mul_mem (inv_mem hg) hs, by
    rw [mul_smul, ← e, inv_smul_smul]⟩⟩
  spl P h := lv.spl P h.1
  q P h := lv.q P h.1

theorem sph_same {π : Cusp K (Fin 2)} {P P' : Ideal Zb} (s : Same K P P') (h : PolarisedDeformation.Sph π P) : PolarisedDeformation.Sph π P' := by
  obtain ⟨hP, h⟩ := h
  have hP' := (AuxiliaryPlaceSet.over_of_same_place (UnitaryFormTowers.liesOver_place₂ (K := K) hP) s).1
  refine ⟨hP', ?_⟩
  have e : (PolarisedDeformation.pt K P' hP').v = (PolarisedDeformation.pt K P hP).v :=
    HeightOneSpectrum.ext ((UnitaryFormTowers.liesOver_place₂ hP').2.symm.trans (AuxiliaryPlaceSet.over_of_same_place (UnitaryFormTowers.liesOver_place₂ (K := K) hP) s).2)
  rw [e]; exact h

theorem level_placesAwayFromOrbit_of_spherical {U : Set (Ideal Zb)} {π : Cusp K (Fin 2)} {P₀ : Ideal Zb} (h : TotallyRealModularity.Lev U π) (h0 : PolarisedDeformation.Sph π P₀) :
    TotallyRealModularity.Lev (PlacesAwayFromOrbit K U P₀) π :=
  ⟨h.1, fun P hP hU => by
    by_cases hu : P ∈ U
    · exact sph_same (by_contra fun n => hU ⟨hu, n⟩) h0
    · exact h.2.1 P hP hu, fun P hP => h.2.2 P hP.1⟩

theorem tr_all {F : Fld} {ρ σ : Rep 2 (Ol l)} (hCM : PolarisedDeformation.CM F L) (hρ : IsRep (Gal L) ρ) (hσ : IsRep (Gal L) σ)
    (B : Finset ℕ) (h : ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd F ∅ w → Ov w P → Off B P → IsFrob L P φ →
      (gen ρ φ⁻¹).val.trace = (gen σ φ⁻¹).val.trace) {g : G} (hg : g ∈ Gal L) :
    (gen ρ g).val.trace = (gen σ g).val.trace :=
  sub_eq_zero.1 (TaylorWilesLevels.splitDense F L ∅ B _ hCM
    (NonsplitFrobeniusTraces.closed_of (NonsplitFrobeniusTraces.open_Gal hCM.fd) ((NonsplitFrobeniusTraces.cont_tr hρ).sub (NonsplitFrobeniusTraces.cont_tr hσ)) (isClosed_singleton (x := (0 : Ql l))))
    (fun w P φ hw hP hB hφ _ => sub_eq_zero.2 (h w P φ hw hP hB hφ)) hg hg)

theorem triv_tr {ρ R : Rep 2 (Ol l)} {H : Subgroup G} (hH : H ≤ Gal L) (hρ : IsHom (Gal L) ρ) (hR : IsRep (Gal L) R)
    (hI : Irr H (red R)) (ht : ∀ g ∈ Gal L, (gen ρ g).val.trace = (gen R g).val.trace) {g : G} (hg : g ∈ Gal L)
    (h1 : ρ g = 1) : R g = 1 := by
  have hm : R ∈ Lifts H (red R) := ⟨hR.mono hH, fun _ _ => rfl⟩
  have hG : IsHom H (gen R) := (hR.1.gen).mono hH
  have hsp := AutomorphyLiftingStatement.burnside (by norm_num) hG (TaylorWilesLevels.irrGen l 2 H _ R hm hI)
  have h0 : ∀ X : Matrix (Fin 2) (Fin 2) (Ql l), (((gen R g).val - 1) * X).trace = 0 := fun X => by
    have hX : X ∈ Submodule.span (Ql l) ((fun g => (gen R g).val) '' (H : Set G)) := hsp ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hh, rfl⟩ := hx
      have e1 := ht _ (mul_mem hg (hH hh))
      rw [hρ.gen g hg h (hH hh), hR.1.gen g hg h (hH hh), Units.val_mul, Units.val_mul] at e1
      have e2 : (gen ρ g).val = 1 := by simp [gen, h1]
      rw [e2, one_mul, ht h (hH hh)] at e1
      simp only [sub_mul, one_mul, Matrix.trace_sub]
      exact sub_eq_zero.2 e1.symm
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
  have e : (gen R g).val - 1 = 0 := by
    rw [Matrix.ext_iff_trace_mul_left]
    intro X
    rw [Matrix.trace_mul_comm, h0, Matrix.mul_zero, Matrix.trace_zero]
  refine Units.ext (Matrix.ext fun i j => UnitaryGaloisTrace.am_inj ?_)
  have := congrFun (congrFun (sub_eq_zero.1 e) i) j
  simpa [gen, Matrix.one_apply, apply_ite] using this

end SplitFrobeniusTraces
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel bc localToFiniteAdelicGL2 productLevelSubgroup)
open AutomorphicRepresentationsGL (Cusp)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace RankTwoModularityLifting
namespace SplitFrobeniusTraces
variable {l : ℕ} [Fact l.Prime] {K E₀ L : Fld} [NumberField K] [NumberField L]

theorem jf_mem_productLevelSubgroup_of_mem_iwahori {V : Set (TameTaylorWilesSystems.Pl K)} {v : TameTaylorWilesSystems.Pl K} (hv : v ∈ V) {u : Gv v 2} (hu : u ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) :
    localToFiniteAdelicGL2 v u ∈ productLevelSubgroup (IwahoriOrMaximalLevel V) := by
  have hk : u ∈ Kx v 2 := ((TameTaylorWilesSystems.finIdx K v 2 (fun _ => 0) (fun _ => 0) 1).2.1 u).2
    ⟨(((TameTaylorWilesSystems.finIdx K v 2 (fun i => i.val) (fun _ => 0) 1).2.1 u).1 hu).1, fun i j h => absurd h (lt_irrefl _)⟩
  refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
  by_cases h : w = v
  · subst h; rw [LocalEmbeddingTranslation.component_jf_self]
    exact Subgroup.mem_inf.2 ⟨by rw [IwahoriOrMaximalLevel, if_pos hv]; exact hu, by rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hk⟩
  · rw [LocalEmbeddingTranslation.component_jf_of_ne h]; exact one_mem _

theorem iso_of {M : Type} [AddCommGroup M] [Module ℂ M] {v : TameTaylorWilesSystems.Pl K} (ρ : Representation ℂ (Gv v 2) M)
    (J : Subgroup (Gv v 2)) (m : M) (h : ∀ u ∈ J, ρ u m = m) : m ∈ TameTaylorWilesSystems.Iso ρ J 1 :=
  S1.mem_Iso.2 fun u hu => by rw [Pi.one_apply, one_smul]; exact h u hu

theorem df_iso {Q : Quat K} {V : Set (TameTaylorWilesSystems.Pl K)} {v : TameTaylorWilesSystems.Pl K} (hv : v ∈ V) {f : FiniteAdelicGL2 K → ℂ} (hDF : IsQuaternionicFormOfLevel Q V f) :
    f ∈ TameTaylorWilesSystems.Iso (jr v) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 :=
  iso_of (jr v) _ f fun _ hu => funext fun x => hDF.1.2 _ (jf_mem_productLevelSubgroup_of_mem_iwahori hv hu) x

theorem phi_pack [IsCMField L] [Algebra K L] (kl : IsChainCMExtension K L) {Q : Quat K} {Cc : AdConj L} (𝒟 : RankTwoUnitaryDatum Q Cc)
    (hDec : Dec Q Cc) (u1 : T.U1) (u2 : T.U2') {V : Set (TameTaylorWilesSystems.Pl K)} {S : Finset (TameTaylorWilesSystems.Pl L)} {U₁ : Set (Ideal Zb)}
    {f : FiniteAdelicGL2 K → ℂ} {π : Cusp K (Fin 2)} (hCv : Cv V S) (hf0 : f ≠ 0) (hDF : IsQuaternionicFormOfLevel Q V f)
    (hTD : ∀ P hP, P ∉ U₁ → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π P hP).coeff 1))
    (hin : ∃ P hP, P ∉ U₁ ∧ ¬ PolarisedDeformation.Spl L P ∧ (TotallyRealModularity.hp2 π P hP).coeff 1 ≠ 0) :
    ∃ Φ : U2 Cc → ℂ, (∀ (g : U2 Cc) d z, g.1 = bc K L d * sc z → Φ g = f d) ∧ Φ ≠ 0 ∧
      Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU Cc) S (iwahoriLevelType L 2) 1 ∧
      ∀ (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P t, Ov w P → Ov v P → Fr S w → IsHeckeEigenform₃ f v t → IsSphericalHeckeEigenform 𝒟.uc Φ w t := by
  obtain ⟨Φ, hΦ, hSQ, hTU⟩ := u1 K L kl Q Cc 𝒟 V S f hDec hCv hDF
  refine ⟨Φ, hΦ, ?_, hSQ, hTU⟩
  rintro rfl
  obtain ⟨P, hP, hPU, hns, hc⟩ := hin
  exact hc (neg_eq_zero.1 (u2 K L kl Q Cc f hDec hf0 hDF.1.1
    (fun g d z e => by simpa using (hΦ g d z e).symm) _ P _ (UnitaryFormTowers.liesOver_place₂ hP) hns (hTD P hP hPU)))

theorem tuR {ι : Ql l ≃+* ℂ} {𝒰 : DefiniteUnitaryDatum₂ 2 L} {Φ : 𝒰.Γ → ℂ} {S : Finset (TameTaylorWilesSystems.Pl L)} {U₁ U : Set (Ideal Zb)}
    {f : FiniteAdelicGL2 K → ℂ} {π : Cusp K (Fin 2)} {R : Rep 2 (Ol l)} {B B₂ : Finset ℕ}
    (hsp : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.Spl L P → GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧
      ∀ φ, IsFrob L P φ ↔ IsFrob K P φ)
    (hFr : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U₁))
    (hTU : ∀ (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P t, Ov w P → Ov v P → Fr S w → IsHeckeEigenform₃ f v t → IsSphericalHeckeEigenform 𝒰 Φ w t)
    (hTD : ∀ P hP, P ∉ U₁ → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π P hP).coeff 1))
    (hB : ∀ P hP, Off B P → P ∉ U → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R (TotallyRealModularity.hp2 π P hP)) (hB₂ : ∀ P ∈ U, ¬ Off B₂ P) :
    ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Fr S w → Ov w P → Off (B ∪ B₂) P → IsFrob L P φ →
      IsSphericalHeckeEigenform 𝒰 Φ w (ι (gen R φ⁻¹).val.trace) := fun w P φ hF hov hoff hφ => by
  have hP := hov.1
  obtain ⟨hS, hU₁⟩ := (hFr w P hov).1 hF
  have hPU : P ∉ U := fun h => hB₂ P h (UnitaryGaloisTrace.off_sub hoff Finset.subset_union_right)
  have e := (hB P hP (UnitaryGaloisTrace.off_sub hoff Finset.subset_union_left) hPU).2 φ (((hsp P hP hS).2.2 φ).1 hφ)
  have t := hTU w _ P _ hov (UnitaryFormTowers.liesOver_place₂ hP) hF (hTD P hP hU₁)
  have e' : -(TotallyRealModularity.hp2 π P hP).coeff 1 = ι (gen R φ⁻¹).val.trace := by
    rw [← e, coeff_map, UnitaryGaloisTrace.trace_eq_neg_charpoly_coeff_one, map_neg]; rfl
  rwa [e'] at t

section
variable [IsCMField L] [Algebra K L] (kl : IsChainCMExtension K L) (ι : Ql l ≃+* ℂ) {Q : Quat K} {Cc : AdConj L}
  (𝒟 : RankTwoUnitaryDatum Q Cc) (hDec : Dec Q Cc) (hSoft : Soft Q) (tr : TR K) (hrk : 1 < Module.finrank ℚ K)
  (u1 : T.U1) (u2 : T.U2') (pk : T.Pick) (gl : BaseChangeAndInduction.Glob) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer)
  (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) (hkp : PolarisedDeformation.kp L = K) (hLK : K ≤ L)
  (hsp : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.Spl L P → GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧
      ∀ φ, IsFrob L P φ ↔ IsFrob K P φ)
  (hGd : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P))
  (hDU : ∀ U : Set (Ideal Zb), TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U → (PlacesUnder K U).Finite ∧ ∃ S : Finset (TameTaylorWilesSystems.Pl L), Cv (PlacesUnder K U) S ∧
    ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U))
  {r : 𝒟.uc.X → Rep 2 (Ol l)} (hrG : IsGal 𝒟.uc ι r) {U : Set (Ideal Zb)} {π : Cusp K (Fin 2)}
  {R : Rep 2 (Ol l)} (lv : TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U) (hπ : TotallyRealModularity.Lev U π) (hR : IsRep (Gal K) R) {B : Finset ℕ}
  (hB : ∀ P hP, Off B P → P ∉ U → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R (TotallyRealModularity.hp2 π P hP))
  (hin : ∃ P hP, P ∉ U ∧ ¬ PolarisedDeformation.Spl L P ∧ (TotallyRealModularity.hp2 π P hP).coeff 1 ≠ 0)
include kl hDec hSoft tr hrk u1 u2 pk gl ji hCM hkp hLK hsp hGd hDU hrG lv hπ hR hB hin

theorem part_a (d1 : T.D1) (hI : Irr (Gal L ⊓ Gal (cyc l)) (red R)) (hPs : ∀ P ∈ U, PolarisedDeformation.Spl L P) {P : Ideal Zb}
    (hPU : P ∈ U) (hS : PolarisedDeformation.Sph π P) : Unram K P R := by
  have lv1 := lv_Um_of_lv lv P
  obtain ⟨hfin, S, hCv, hFr⟩ := hDU _ lv1
  obtain ⟨f, hf0, hDF, hTD⟩ := d1 gl ji K Q _ π tr hrk hSoft hfin lv1.inv (level_placesAwayFromOrbit_of_spherical hπ hS)
  obtain ⟨P₁, h₁, a, b, c⟩ := hin
  obtain ⟨Φ, -, h0, hSQ, hTU⟩ := phi_pack (U₁ := PlacesAwayFromOrbit K U P) kl 𝒟 hDec u1 u2 hCv hf0 hDF hTD
    ⟨P₁, h₁, fun h => a h.1, b, c⟩
  have hAS := UnitaryGaloisTrace.adm_S hCv
  have hne : ∀ w ∈ S, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' h => lv1.ne P' (mem_U lv1 hCv hw h)
  have hpk := pk 2 l L ι 𝒟.uc r S (iwahoriLevelType L 2) 1 hAS
  obtain ⟨x, hOcc, hx⟩ := hpk.2 hrG hne Φ hSQ h0
  have live := UnitaryGaloisTrace.live_of_occ_iw hAS hne hOcc
  obtain ⟨B₂, hB₂⟩ := lv.fin
  have hT := tuR (ι := ι) (𝒰 := 𝒟.uc) (R := R) hsp hFr hTU hTD hB hB₂
  have hRL := hR.mono (Gal_anti hLK)
  have ht : ∀ g ∈ Gal L, (gen (r x) g).val.trace = (gen R g).val.trace := fun g hg =>
    tr_all hCM (hrG.cont x live) hRL (insert l (B ∪ B₂)) (fun w P' φ hw hP' hoff hφ => by
      have ho : Off (B ∪ B₂) P' := UnitaryGaloisTrace.off_sub hoff (Finset.subset_insert _ _)
      have hF := (hFr w P' hP').2 ⟨(hGd w P' hP').1 hw, fun h =>
        hB₂ P' h.1 (UnitaryGaloisTrace.off_sub ho Finset.subset_union_right)⟩
      exact ι.injective (hx w P' φ _ hF hP' (UnitaryGaloisTrace.off_l hoff (Finset.mem_insert_self _ _)) hφ
        (hT w P' φ hF hP' ho hφ))) hg
  obtain ⟨Φ₂, ⟨hV, hSQ2⟩, h02⟩ := (Submodule.ne_bot_iff _).1 hOcc
  have hP := lv.max P hPU
  have hw := UnitaryFormTowers.liesOver_place₂ (K := L) hP
  have hFw := (hFr _ P hw).2 ⟨hPs P hPU, fun h => h.2 ⟨1, one_mem _, by simp⟩⟩
  have hU := (hrG.sph x _ P live hFw.1 hw (lv.ne P hPU)
    ((Submodule.ne_bot_iff _).2 ⟨Φ₂, ⟨hV, hpk.1 _ hFw hSQ2⟩, h02⟩)).1
  intro g hg
  have hgL := hCM.unr P hP ⟨hg.1, hkp.symm ▸ hg.2⟩
  exact triv_tr inf_le_left (hrG.cont x live).1 hRL hI ht hgL (hU g ⟨hg.1, hgL⟩)

theorem part_b (d1u : T.D1U) (u1u : T.U1U) (ue : T.UEig) (lr : PolarisedDeformation.Lrg 4 l L)
    (ht : ∀ P ∈ U, ∀ g ∈ loc K P, red R g = 1) {P : Ideal Zb} (hPU : P ∈ U) (hP : P.IsMaximal) (c : ℂ) ϖ y
    (hϖ : TameTaylorWilesSystems.Unif ϖ) (hy0 : y ≠ 0) (hy : y ∈ TameTaylorWilesSystems.Iso (π.loc (PolarisedDeformation.pt K P hP).v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (PolarisedDeformation.pt K P hP).v 2) 1)
    (he : IsIwahoriHeckeEigenvector (π.loc (PolarisedDeformation.pt K P hP).v).π ϖ y c) : ∃ c₀ : Ol l, ι (c₀ : Ql l) = c ∧ ‖(c₀ : Ql l) - 1‖ < 1 := by
  obtain ⟨hfin, S, hCv, hFr⟩ := hDU U lv
  have hv : (PolarisedDeformation.pt K P hP).v ∈ PlacesUnder K U := ⟨P, hPU, UnitaryFormTowers.liesOver_place₂ hP⟩
  obtain ⟨f, hf0, hDF, hUE, hTD⟩ := d1u gl ji K Q U π _ ϖ c y tr hrk hSoft hfin lv.inv hπ hv hy0 hy he
  obtain ⟨Φ, hΦ, h0, hSQ, hTU⟩ := phi_pack (U₁ := U) kl 𝒟 hDec u1 u2 hCv hf0 hDF hTD hin
  obtain ⟨w, hwS, P', hw, hv'⟩ := hCv.up _ hv
  have hfI : f ∈ TameTaylorWilesSystems.Iso (jr (PolarisedDeformation.pt K P hP).v) (TameTaylorWilesSystems.IwahoriSubgroup₃ (PolarisedDeformation.pt K P hP).v 2) 1 := df_iso hv hDF
  obtain ⟨ϖ', hϖ', hU'⟩ := u1u K L kl Q Cc 𝒟 f Φ w _ P' ϖ c hDec hΦ hw hv' (hCv.gd w hwS) hfI hϖ hUE
  obtain ⟨B₂, hB₂⟩ := lv.fin
  have h := ue l L ι 𝒟.uc r S R (B ∪ B₂) Φ w ϖ' c hCM lr hrG (triv_of lv hCv hLK ht)
    (hR.mono (Gal_anti hLK)) hSQ h0
    (tuR (ι := ι) (𝒰 := 𝒟.uc) (R := R) hsp hFr hTU hTD hB hB₂) hwS hϖ' hU'
  have hn : ‖ι.symm c‖ ≤ 1 := by
    have e : ι.symm c = (ι.symm c - 1) + 1 := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le (by simp))
  exact ⟨⟨ι.symm c, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 hn⟩, by simp, h⟩

end
end SplitFrobeniusTraces
open SplitFrobeniusTraces

theorem stU_of (hQ : QDec) (hG : UnitaryDatumGaloisRepsExist) (d1 : T.D1) (d1u : T.D1U) (u1 : T.U1) (u1u : T.U1U) (u2 : T.U2')
    (pk : T.Pick) (ue : T.UEig) (di : T.CompositumCMProperties) (gl : BaseChangeAndInduction.Glob) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) : TotallyRealModularity.SteinbergIwahoriEigenvector := by
  obtain ⟨C₀, hG⟩ := hG
  refine ⟨max C₀ 4, fun l _ K E₀ _ ι U π R bs lr lv hπ hR big ht hB hin => ?_⟩
  have c0 : C₀ ≤ max C₀ 4 := le_max_left _ _
  have c4 : 4 ≤ max C₀ 4 := le_max_right _ _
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
  have hCM' : PolarisedDeformation.CM (PolarisedDeformation.kp L) L := hkp.symm ▸ hCM
  have hDU' : ∀ U : Set (Ideal Zb), TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U → (PlacesUnder K U).Finite ∧ ∃ S : Finset (TameTaylorWilesSystems.Pl L), Cv (PlacesUnder K U) S ∧
      ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U) := fun U lv => by
    obtain ⟨a, S, b, c, -⟩ := hDU U l lv
    exact ⟨a, S, b, c⟩
  obtain ⟨Q, Cc, 𝒟, hG⟩ := hG K L kl
  obtain ⟨hDec, hSoft⟩ := hQ K L kl Q Cc
  obtain ⟨r, hrG, -, -⟩ := hG l ι (UnitaryGaloisTrace.large_mono₂ c0 lr)
  obtain ⟨B, hB⟩ := hB
  obtain ⟨P₁, h₁, a, -, b, -, c⟩ := hin
  have hin' : ∃ P hP, P ∉ U ∧ ¬ PolarisedDeformation.Spl L P ∧ (TotallyRealModularity.hp2 π P hP).coeff 1 ≠ 0 :=
    ⟨P₁, h₁, a, fun h => b ((hsp0 P₁ h₁).1.1 h), c⟩
  intro P hPU hP
  exact ⟨fun hS => part_a kl ι 𝒟 hDec hSoft bs.1 hrk u1 u2 pk gl ji hCM' hkp le_sup_left hsp hGd hDU' hrG lv hπ hR
      hB hin' d1 big.1 (fun P hP => (hsp0 P (lv.max P hP)).1.2 (lv.spl P hP)) hPU hS,
    fun c ϖ y hϖ hy0 hy he => part_b kl ι 𝒟 hDec hSoft bs.1 hrk u1 u2 pk gl ji hCM' hkp le_sup_left hsp hGd hDU' hrG
      lv hπ hR hB hin' d1u u1u ue (UnitaryGaloisTrace.large_mono₂ c4 lr) ht hPU hP c ϖ y hϖ hy0 hy he⟩

end RankTwoModularityLifting

end
end
section

namespace RankTwoModularityLifting
theorem stU (h : In) : TotallyRealModularity.SteinbergIwahoriEigenvector :=
  stU_of qDec (uGal h) d1 d1u (u1 loci) (u1u loci) (u2' QuaternionJacquetLanglands.U.quadraticCharacterUnramified_holds QuaternionJacquetLanglands.U.hil) pick uEig dict BaseChangeAndInduction.Main.glob h.ji
theorem inOf (h₁ : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h₂ : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : In :=
  ⟨QuaternionJacquetLanglands.gj, QuaternionJacquetLanglands.ji, HilbertGaloisRepresentation.A.M.auxiliaryStatements_hold, HilbertGaloisRepresentation.A.M.notDet, HilbertGaloisRepresentation.A.M.galU QuaternionJacquetLanglands.gj QuaternionJacquetLanglands.ji h₁, HilbertGaloisRepresentation.A.M.crisU h₂⟩
theorem lift2Main (h₁ : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h₂ : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : TotallyRealModularity.Lift2 := lift2 (inOf h₁ h₂)
theorem stUMain (h₁ : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h₂ : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : TotallyRealModularity.SteinbergIwahoriEigenvector := stU (inOf h₁ h₂)
end RankTwoModularityLifting
end
