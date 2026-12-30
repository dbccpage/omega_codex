import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CuspidalPoints
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.StandardCoefficients
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CategoryTheory NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

theorem semi_pow {K L : Type} [Field K] [Field L] (ι : K →+* L) {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W] (e : V →+ W) (he : ∀ (a : K) x, e (a • x) = ι a • e x) (T : Module.End K V)
    (E : Module.End L W) (hE : ∀ x, E (e x) = e (T x)) (a : K) (b : L) (hb : b = ι a) (k : ℕ) (x : V) :
    ((E - b • 1) ^ k) (e x) = e (((T - a • 1) ^ k) x) := by
  subst hb
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ih, hE,
      map_sub, he]

variable {B : Base} {D : Datum B} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem loc_zero {w : RamanujanSelberg.Pl D.K} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (h : IsLoc D w 0 ϖ t) : t = 1 := by
  refine Units.ext (Matrix.ext fun a b => RestrictedProduct.ext _ _ fun w' => ?_)
  have h' : (t.val a b) w' = if a = b then (1 : w'.adicCompletion D.K) else 0 := by
    have := h a b w'
    simpa [ArtinGalois.CohomologicalHeckeSystems.comp] using this
  refine h'.trans ?_
  show _ = ((1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) a b) w'
  rw [Matrix.one_apply]
  split_ifs <;> rfl

theorem cohomologyEnd_eq_one_of_isHecke_one {U : Subgroup (FiniteAdelicGL₁₁ D)} {σ : Representation ℂ (GL (Fin D.N) D.K) M}
    {ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (h : IsDoubleCosetHeckeOperator₃ D U σ 1 ψ) (i : ℕ) : CohomologyEndomorphism₂ D U σ ψ i = 1 := by
  have horb : MulAction.orbit U ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = {((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)} := by
    ext x
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      show (((u : FiniteAdelicGL₁₁ D) * 1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact U.inv_mem u.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  have hψ : ψ = 𝟙 _ := by
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_))
    have e := h F g
    rw [horb, finsum_mem_singleton] at e
    refine e.trans ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (1 : FiniteAdelicGL₁₁ D)
    rw [show Quotient.out ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = 1 * (u : FiniteAdelicGL₁₁ D) from hu, one_mul]
    exact F.2 u u.2 g
  subst hψ
  unfold CohomologyEndomorphism₂
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem mem_GE {U : Subgroup (FiniteAdelicGL₁₁ D)} {σ : Representation ℂ (GL (Fin D.N) D.K) M} {S : Set (RamanujanSelberg.Pl D.K)}
    {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {i : ℕ} {v : HcV D U σ i}
    (h : ∀ w ∉ S, ∀ (j : Fin D.N) (ϖ : (w.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w ϖ → ∀ t, IsLoc D w (j.val + 1) ϖ t →
      ∀ φ, IsDoubleCosetHeckeOperator₃ D U σ t φ → ∃ k : ℕ, ((CohomologyEndomorphism₂ D U σ φ i - ev D w (j.val + 1) (A w) • 1) ^ k) v = 0) :
    v ∈ GeneralisedHeckeEigenspace₂ D U σ S A i := by
  simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf]
  intro w hw j ϖ hϖ t ht φ hφ
  by_cases hj : j.val = 0
  · rw [hj] at ht
    rw [loc_zero ht] at hφ
    refine Submodule.mem_iSup_of_mem 1 ?_
    have hev : ev D w j.val (A w) = 1 := by simp [hj, ev, Multiset.esymm]
    rw [LinearMap.mem_ker, cohomologyEnd_eq_one_of_isHecke_one hφ, hev, pow_one, one_smul, sub_self, LinearMap.zero_apply]
  · have e : j.val - 1 + 1 = j.val := by omega
    obtain ⟨k, hk⟩ := h w hw ⟨j.val - 1, by omega⟩ ϖ hϖ t (by rwa [show j.val - 1 + 1 = j.val from e]) φ hφ
    refine Submodule.mem_iSup_of_mem k ?_
    rw [LinearMap.mem_ker]
    simpa only [e] using hk

end ArtinGaloisProofs.GenEigenspaceTensorSums
