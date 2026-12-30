import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.Curves.MoretBailly.GaloisForm
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.LefschetzTraceFormula
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.LefschetzFiniteLevelAnyRank
open EtaleCohomologyTheory UnitarySimilitudeShimura EtaleCohomologyTheory.Frob
theorem pow_one_le_map {C X : EtaleCohomologyTheory.SmallScheme₂} (c : C ⟶ X) [IsIso c] (z : C) :
    IsLocalRing.maximalIdeal (C.presheaf.stalk z) ^ 1 ≤
      (IsLocalRing.maximalIdeal (X.presheaf.stalk (c z))).map (c.stalkMap z).hom := by
  rw [pow_one]
  intro a ha
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (c.stalkMap z)).2 a
  refine Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hb => ?_)
  exact (IsLocalRing.mem_maximalIdeal _).1 ha (hb.map (c.stalkMap z).hom)
theorem isIso_bcMap {R A : Type} [CommRing R] [CommRing A] {X Y : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp R} {f' : Y ⟶ UnitarySimilitudeShimura.Sp R}
    (φ : R →+* A) (c : X ⟶ Y) (h : c ≫ f' = f) [IsIso c] : IsIso (UnitarySimilitudeShimura.bcMap φ c h) := by
  unfold UnitarySimilitudeShimura.bcMap; infer_instance
variable (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w)
  {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d : ℕ) (hf : UnitarySimilitudeShimura.SP d f) (hl : (l : Zb) ∉ v.P)
include hf hl
theorem lefschetz_formula_finite_level (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (s : UnitarySimilitudeShimura.Pts f v.toRes → UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (φ : G) (hφ : IsFrob k v.P φ)
    (hs : ∀ z, v.Red (s z) z) (hc₂ : IsIso c.c₂) (r : ℕ) (hr : 1 ≤ r) :
    {z | c.cnt v (s z) (fun z' => v.Fr r z' z) ≠ 0}.Finite ∧
    ∀ (Λ : Type) [CommRing Λ] (n : ℕ) [Coef Λ l n] (T : FiniteEtaleTraceDatum Λ c)
      (t : EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) (2 * d) →ₗ[Λ] Λ) (_ : Perfect t) (ι : ℕ → Type) [∀ i, Fintype (ι i)]
      (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) i)
      (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) (2 * d - i)) (σ : Λ),
      (∀ i ≤ 2 * d, ∀ x : EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) i, σ • x ∈ Submodule.span Λ (Set.range (a i))) →
      (∀ i ≤ 2 * d, ∀ j j', t ((b i j).comp (a i j') (𝟙 _) _) = if j = j' then σ else 0) →
      σ ^ (4 * d + 4) * ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * ∑ j, t ((b i j).comp
          (T.op i (puL Λ (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)) i (a i j))) (𝟙 _) _) =
        σ ^ (4 * d + 4) * (σ * ∑ᶠ z, (c.cnt v (s z) (fun z' => v.Fr r z' z) : Λ)) := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := frob_data' v
  have : Fact p.Prime := ⟨hP⟩
  have : IsAlgClosed (UnitarySimilitudeShimura.primeResidueField v.P) := (Van.trait_OP v.P).cl'
  have : IsProper f := EtaleCohomologyTheory.IsProj.isProper hf.2
  have : IsProper (Van.fs v f) := inferInstanceAs (IsProper (pullback.snd _ _))
  have : CompactSpace (UnitarySimilitudeShimura.bc f v.toRes) := QuasiCompact.compactSpace_of_compactSpace (Van.fs v f)
  have : IsIso (UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) := isIso_bcMap _ _ _
  have hN := pow_one_le_map (UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂)
  have hlt : 1 < p ^ (e * r) := Nat.one_lt_pow (Nat.mul_ne_zero he.ne' (by omega)) hP.one_lt
  have hqr : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = p ^ (e * r) := by rw [hq, pow_mul]
  obtain ⟨σ, g, h0, h1, h2, h3⟩ := Van.gal_sq v (f := f) _ (frob_dec' v φ hφ r)
  have h4 : ∀ a, σ a ^ p ^ (e * r) = a := fun a => hqr ▸ frob_inv' v φ hφ r σ h1 a
  have hc : ∀ z, Contr (UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ geometricFrobenius f v.toRes σ p hp (e * r)) (UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) z :=
    contr_of _ _ _ p _ _ 1 hN hlt
  have hγ : (UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ geometricFrobenius f v.toRes σ p hp (e * r)) ≫ Van.fs v f =
      UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ ≫ Van.fs v f := by
    rw [Van.fs, Category.assoc, gFr_snd f _ p hp _ h0 h4, bcMap_snd, bcMap_snd]
  have hfin := fix_finite hγ fun z _ _ => hc _
  have key := fix_iff v c hp hqr h0 h4
  refine ⟨((hfin.image (· ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂)).preimage (ptS_inj v).injOn).subset fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := Van.cnt_pos v hf c _ z (hs z) _ hz
    exact ⟨y, ((key z y).1 hy).1, hy.1⟩
  intro Λ _ n _ T t ht ι _ a b u gen dual
  obtain ⟨P⟩ := Van.exists_pkg v hf hl c T
  obtain ⟨m, hm, hm'⟩ := Van.Pkg.wt v hf hl P
  refine (lefschetz_trace_of_dual_families (Van.bij_η v hf hl) (Van.bij_s v hf hl) (l_ne v hl) (Van.good_s v hf hl) ht hγ P.ps P.τs m hm hc
    (fun i x => T.op i (puL Λ (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)) i x))
    (op_gal P h2 h3 (puL_geometricFrobenius f _ p hp _)) ι a b u gen dual).trans ?_
  rw [finsum_fib hfin (· ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) (ptS_inj v)
    fun y hy => exists_ptS v _ ((Category.assoc _ _ _).trans hy.1)]
  refine congrArg (fun x => u ^ (4 * d + 4) * (u * x)) (finsum_congr fun z => ?_)
  rw [hm' _ z (hs z)]
  exact congrArg (fun S : Set _ => ∑ᶠ y ∈ S, m y) (Set.ext fun y => (key z y).symm)
end DworkFamily.DworkGeometryAllRanks.LefschetzFiniteLevelAnyRank
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace T
def EllAdicLefschetzFormula : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) {X : UnitarySimilitudeShimura.SmallScheme₃}
  (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d : ℕ) (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (s : UnitarySimilitudeShimura.Pts f v.toRes → UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (φ : G),
  UnitarySimilitudeShimura.SP d f → (l : Zb) ∉ v.P → IsFrob k v.P φ → (∀ z, v.Red (s z) z) → IsIso c.c₂ → ∀ r : ℕ, 1 ≤ r →
    {z | c.cnt v (s z) (fun z' => v.Fr r z' z) ≠ 0}.Finite ∧
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i *
      LinearMap.trace ℚ_[l] _ ((EtaleCohomologyTheory.W l).op c i * (EtaleCohomologyTheory.W l).gal f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) i (φ⁻¹ ^ r)) =
    ∑ᶠ z, (c.cnt v (s z) (fun z' => v.Fr r z' z) : ℚ_[l])
def PlaceValuationRingIsTrait : Prop := ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), EtaleCohomologyTheory.Trait p.O (MoretBaillyTheory.AlgClosureRatFunc Qb) ∧
  ∃ e : IsLocalRing.ResidueField p.O ≃+* Qb, ∀ z : p.O, e (IsLocalRing.residue p.O z) = p.π z
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
open EtaleCohomologyTheory
theorem ellAdicLefschetzFormula_holds₂ : DworkFamily.DworkGeometryAllRanks.T.EllAdicLefschetzFormula := by
  intro l _ k _ w v X f d c s φ hf hl hφ hs hc₂ r hr
  have := c.fe.1; have := c.fe.2
  obtain ⟨hfin, H⟩ := LefschetzFiniteLevelAnyRank.lefschetz_formula_finite_level l k w v f d hf hl c s φ hφ hs hc₂ r hr
  refine ⟨hfin, ?_⟩
  have cast : ∀ (R : Type) [CommRing R], ∑ᶠ z, (c.cnt v (s z) (fun z' => v.Fr r z' z) : R) =
      ((∑ᶠ z, c.cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : R) := fun R _ =>
    ((Nat.castAddMonoidHom R).map_finsum hfin).symm
  have T := fun n => (FiniteEtaleTraceDatum.nonempty' (ZMod (l ^ (n + 1))) c).some
  have key := trace_of_levels (l := l) (sp_pullback_snd_spm hf (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
    (wdU (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₁ c.h₁)
      (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)))
    (fun n i => (T n).op i ∘ₗ puL _ (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)) i)
    (fun n i x => wdU_levelCohomologyEquiv _ _ _ (n + 1) i (T n).push (T n).tr x)
    (4 * d + 4) (∑ᶠ z, c.cnt v (s z) (fun z' => v.Fr r z' z)) (fun n t ht ι _ a b σ h₁ h₂ =>
      (H _ (n + 1) (T n) t ht ι a b σ h₁ h₂).trans (by rw [cast]))
  refine Eq.trans ?_ (key.trans (cast _).symm)
  exact Finset.sum_congr rfl fun i _ => congrArg _ (wdU_trace _ _ _ i _ _ rfl rfl)
end DworkFamily.DworkGeometryAllRanks
end
end
