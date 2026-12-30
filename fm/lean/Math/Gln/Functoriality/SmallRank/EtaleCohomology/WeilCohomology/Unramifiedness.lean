import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Continuity
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]

theorem FiniteEtaleTraceDatum.nonempty (Λ : Type) [CommRing Λ] {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : UnitarySimilitudeShimura.SmallScheme₃}
    {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : UnitarySimilitudeShimura.IntegralCorrespondence f) : Nonempty (FiniteEtaleTraceDatum Λ c) := by
  have := c.fe.1
  have := c.fe.2
  obtain ⟨P, φ, hφ, -⟩ := exists_push_integral (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (done Λ _)
  obtain ⟨τ, hτ, -⟩ := exists_isTr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) hφ
  exact ⟨⟨P, φ, τ, hφ, hτ⟩⟩

def adicLimitProj (X : UnitarySimilitudeShimura.SmallScheme₃) (i m : ℕ) : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] TorsionEtaleCohomology l X m i :=
  LinearMap.proj m ∘ₗ (IntegralAdicCohomology l X i).subtype

theorem tl_map_pull_galMap_eq_id_of_mem_inertia (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d i : ℕ) (hf : UnitarySimilitudeShimura.SP d f) (hl : (l : Zb) ∉ v.P) (g : G) (hg : g ∈ Ine v.P ⊓ Gal k) :
    (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb)) (Zn l n) i) = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun m => ?_)
  rw [IntegralAdicCohomology.pull_apply]
  cases m with
  | zero =>
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i
    exact Subsingleton.elim _ _
  | succ n =>
    apply (levelCohomologyEquiv _ (n + 1) i).injective
    rw [levelCohomologyEquiv_pull]
    exact levUnr l k w v f d hf hl (ZMod (l ^ (n + 1))) (n + 1) g hg i _

theorem W_unr : ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d i : ℕ), UnitarySimilitudeShimura.SP d f → (l : Zb) ∉ v.P → ∀ g ∈ Ine v.P ⊓ Gal k,
      (W l).gal f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) i g = 1 := by
  intro k _ w v X f d i hf hl g hg
  change (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb)) (Zn l n) i).baseChange ℚ_[l] = _
  rw [tl_map_pull_galMap_eq_id_of_mem_inertia k w v f d i hf hl g hg]
  exact LinearMap.baseChange_id

def adicCorrespondenceOp {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (i : ℕ) :
    IntegralAdicCohomology l (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i →ₗ[ℤ_[l]] IntegralAdicCohomology l (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i :=
  (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (Zn l n) i) ∘ₗ
    (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₁ c.h₁) (Zn l n) i)

theorem adicCorrespondenceOp_apply {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : UnitarySimilitudeShimura.IntegralCorrespondence f)
    (i n : ℕ) (x : IntegralAdicCohomology l (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i) :
    adicLimitProj _ i n (adicCorrespondenceOp c i x) = ConstantSheafCohomology.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (Zn l n) i
      (ConstantSheafCohomology.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₁ c.h₁) (Zn l n) i (x.1 n)) := by
  have := c.fe.1
  have := c.fe.2
  change ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (Zn l n) i) _).1 n = _
  rw [IntegralAdicCohomology.tr_apply, IntegralAdicCohomology.pull_apply]

theorem adicCorrespondenceOp_levelCohomologyEquiv {n : ℕ} {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : UnitarySimilitudeShimura.IntegralCorrespondence f)
    (T : FiniteEtaleTraceDatum (ZMod (l ^ (n + 1))) c) (i : ℕ) (x : IntegralAdicCohomology l (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i) :
    levelCohomologyEquiv _ (n + 1) i (adicLimitProj _ i (n + 1) (adicCorrespondenceOp c i x)) = T.op i (levelCohomologyEquiv _ (n + 1) i (x.1 (n + 1))) := by
  have := c.fe.1
  have := c.fe.2
  rw [adicCorrespondenceOp_apply, levelCohomologyEquiv_tr _ _ _ T.push T.tr, levelCohomologyEquiv_pull]
  rfl

theorem sum_smul_adicCorrespondenceOp_of_count (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d : ℕ) (U : X.Opens) (I : Type) [Fintype I] (c : I → UnitarySimilitudeShimura.IntegralCorrespondence f) (r : I → ℤ)
    (hf : UnitarySimilitudeShimura.SP d f) (hl : (l : Zb) ∉ v.P) (hU : IsAffine (UnitarySimilitudeShimura.bc (U.ι ≫ f) v.toRes))
    (h : ∀ x z z', v.Red x z → ¬ (⊤ ≤ z.1 ⁻¹ᵁ U) → ∑ a, r a * ((c a).cnt v x (· = z') : ℤ) = 0)
    (i : ℕ) (hi : i < d) : ∑ a, r a • (adicCorrespondenceOp (l := l) (c a) i) = 0 := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun m => ?_)
  change adicLimitProj _ i m ((∑ a, r a • (adicCorrespondenceOp (l := l) (c a) i)) x) = 0
  cases m with
  | zero =>
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i
    exact Subsingleton.elim _ _
  | succ n =>
    apply (levelCohomologyEquiv _ (n + 1) i).injective
    have T := fun a => (FiniteEtaleTraceDatum.nonempty (ZMod (l ^ (n + 1))) (c a)).some
    have key := finiteLevel_concentration l k w v f d hf hl (ZMod (l ^ (n + 1))) (n + 1) U I c r hU h T i (by exact_mod_cast hi)
    have key' := LinearMap.congr_fun key (levelCohomologyEquiv _ (n + 1) i (x.1 (n + 1)))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, map_zero, adicCorrespondenceOp_levelCohomologyEquiv _ (T _)] at key' ⊢
    exact key'

theorem sum_smul_weilCohomology_op_eq_zero : ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d : ℕ) (U : X.Opens) (I : Type) [Fintype I] (c : I → UnitarySimilitudeShimura.IntegralCorrespondence f) (n : I → ℤ),
    UnitarySimilitudeShimura.SP d f → (l : Zb) ∉ v.P → IsAffine (UnitarySimilitudeShimura.bc (U.ι ≫ f) v.toRes) →
    (∀ x z z', v.Red x z → ¬ (⊤ ≤ z.1 ⁻¹ᵁ U) → ∑ a, n a * ((c a).cnt v x (· = z') : ℤ) = 0) →
    ∀ i < d, ∑ a, n a • (W l).op (c a) i = 0 := by
  intro k _ w v X f d U I _ c n hf hl hU h i hi
  have e : ∀ a, (W l).op (c a) i = LinearMap.baseChangeHom ℤ_[l] ℚ_[l] _ _ (adicCorrespondenceOp (l := l) (c a) i) := fun a =>
    (LinearMap.baseChange_comp _ _).symm
  simp only [e]
  have := congrArg (LinearMap.baseChangeHom ℤ_[l] ℚ_[l] _ _) (sum_smul_adicCorrespondenceOp_of_count k w v f d U I c n hf hl hU h i hi)
  simp only [map_sum, map_zsmul, map_zero] at this
  exact this
end EtaleCohomologyTheory
