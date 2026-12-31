import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.TranslationTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernelDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Integers
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
open MC (𝕆 Ints)
open scoped MC
variable   {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O]  [ι : Ints p O] {w w' : AllEmbeddings 𝒦 → ℤ}
open ArtinSoluble.L.Op.Cl (algebraicIdeleCharacter)

theorem LocallyAlgebraicSpan.embedding_map_padicInt (f : ℤ_[p] →+* O) (a : ℤ_[p]) : ι.e (f a) = algebraMap ℚ_[p] ℂ_[p] a := by
  have c : Continuous (ι.e.comp f) := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by
    rcases eq_or_ne a 0 with rfl | n; · simp
    rw [PadicInt.unitCoeff_spec n, map_mul, map_pow, map_natCast, norm_mul, norm_mul, PadicInt.norm_units, one_mul, norm_pow, norm_pow,
      ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact mul_le_mul_of_nonneg_right (MC.Val.norm_le p _) (by positivity)
  exact congrFun (PadicInt.denseRange_natCast.equalizer c (h := fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] a) ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.isOpenEmbedding_coe.continuous)
    (funext fun n => by simp)) a

theorem LocallyAlgebraicSpan.algebraMap_adelicNorm_eq_prod_embIn (x : Af K) : algebraMap ℚ_[p] ℂ_[p] (EpsilonCharacter.nm p x) = ∏ σ : AllEmbeddings 𝒦, ArtinSoluble.L.Loc.embIn ℂ_[p] σ.2 (𝔰.X.π σ.1 x) := by
  refine ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on x (isClosed_eq (by fun_prop) (continuous_finset_prod _ fun σ _ =>
    (continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp (σ.2.toLinearMap.continuous_of_finiteDimensional.comp (𝔰.X.cont σ.1)))) fun a => ?_
  have (K : Type) [Field K] [NumberField K] (a : K) : ∏ σ : K →+* ℂ, σ a = (Algebra.norm ℚ a : ℚ) :=
    (Fintype.prod_equiv (RingHom.equivRatAlgHom ..) _ _ fun _ => rfl).trans (Algebra.norm_eq_prod_embeddings ℚ ℂ a).symm
  simp only [← ArtinSoluble.L.Op.Cl.ι_emb]
  rw [← map_prod, 𝔰.X.emb.prod_comp (· a), this, EpsilonCharacter.adelicPadicNorm_algebraMap, map_ratCast, map_ratCast]

structure HasWt (χ : (Af K)ˣ →* O) (w : AllEmbeddings 𝒦 → ℤ) : Prop where
  one : ∀ u, residue O (χ u) = 1
  wt : ∀ᶠ u in 𝓝 1, ι.e (χ u) = algebraicIdeleCharacter 𝔰.X w u

variable {𝔰} in
theorem HasWt.mul {χ χ' : (Af K)ˣ →* O} (a : HasWt 𝔰 χ w) (b : HasWt 𝔰 χ' w') : HasWt 𝔰 (χ * χ') (w + w') :=
  ⟨fun u => by rw [MonoidHom.mul_apply, map_mul, a.1, b.1, one_mul], (a.2.and b.2).mono fun u h => by
    simp only [MonoidHom.mul_apply, ι.e.map_mul, h, ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_eq_prod, Units.coe_prod, Pi.add_apply, LocallyAlgebraicSpan.algHom_add, Finset.prod_mul_distrib]⟩

variable (O) in
theorem exists_hasWt (X : Side p K) (w : P → ℤ) : ∃ χ : (Af K)ˣ →* O, HasWt 𝔰 χ (w ·.1) := by
  have := X.totallyComplex
  let χ : (Af K)ˣ →* ℤ_[p]ˣ := ∏ v, eps p {𝔰.X.pl v} ℤ_[p] ^ w v
  have e {L : Type} [Field L] (f : ℤ_[p] →+* L) u : f (χ u) = ∏ v, f (eps p {𝔰.X.pl v} ℤ_[p] u) ^ w v := by
    rw [MonoidHom.finset_prod_apply, Units.coe_prod, map_prod]
    exact Finset.prod_congr rfl fun v _ => map_zpow (f.toMonoidHom.comp (Units.coeHom _)) (eps p {𝔰.X.pl v} ℤ_[p] u) _
  refine ⟨(ArtinAllFields.padicIntHom p O).toMonoidHom.comp ((Units.coeHom _).comp χ), fun u => (e ((residue O).comp (ArtinAllFields.padicIntHom p O)) u).trans (Finset.prod_eq_one fun v _ => ?_), ?_⟩
  · obtain ⟨c, h⟩ := EpsilonCharacter.dvd_eps (m := 1) (T := {𝔰.X.pl v}) X.odd
      (fun v _ => X.mu.elim fun _ h => ⟨_, (pow_one p).symm ▸ h.map_of_injective (algebraMap K (v.adicCompletion K)).injective⟩) u
    rw [eq_add_of_sub_eq h, pow_one, map_add, map_mul, RingHom.comp_apply, map_natCast, (residue_eq_zero_iff _).2 (ArtinSoluble.PComplete.mem_maximalIdeal p O)]
    simp
  filter_upwards [eventually_all.2 fun v => (EpsilonCharacter.isLocallyConstant_absv.comp_continuous (continuous_part {𝔰.X.pl v})).eventually_eq 1] with u h
  refine (e (ι.e.comp (ArtinAllFields.padicIntHom p O)) u).trans ?_
  simp only [Function.comp, map_one] at h
  rw [ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_apply, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [RingHom.comp_apply, LocallyAlgebraicSpan.embedding_map_padicInt, EpsilonCharacter.eps_eq, h, Rat.cast_one, mul_one, LocallyAlgebraicSpan.algebraMap_adelicNorm_eq_prod_embIn 𝔰, Fintype.prod_sigma, Fintype.prod_eq_single v fun v' n => ?_, ← Finset.prod_zpow]
  · simp only [LocallyAlgebraicSpan.π_eq, ev_part, Set.mem_singleton_iff, if_true]
  · simp only [LocallyAlgebraicSpan.π_eq, ev_part, Set.mem_singleton_iff, 𝔰.X.pl.injective.ne n, if_false, map_one, Finset.prod_const_one]

end ArtinAllFields.EF.Op.EulerCycleRatio
