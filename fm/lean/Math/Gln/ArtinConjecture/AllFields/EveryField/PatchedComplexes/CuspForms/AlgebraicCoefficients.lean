import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LocallyAlgebraicDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.AlgebraicCoefficients.HighestWeight
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.AlgebraicCoefficients.EmbeddingExtension
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField.IsTotallyComplex K]

theorem exists_algRep (X : Side p K) (ι : PadicAlgCl p ≃+* ℂ) {m : Pl K → Fin N → ℤ} (mono : ∀ v ∈ wild p K, StrictMono (m v)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ (GA K N) W) (y : W) (pl : (K →+* ℂ) → Pl K),
      IsAlgRep (ι.toRingHom.comp (algebraMap ℚ_[p] _)) m σ y ∧ ArtinGalois.RCt.IsWt (fun τ i => -m (pl τ) i) (σ.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N)) := by
  obtain ⟨E⟩ := AlgebraicCoefficients.nonempty_ext (K := K) ι
  generalize ι.toRingHom.comp (algebraMap ℚ_[p] _) = j at E ⊢
  have anti (v) (w : v ∈ wild p K) : Antitone fun i => -m v i := fun _ _ le => neg_le_neg ((mono v w).monotone le)
  obtain ⟨n, τ, W, _, _, R, y, bij, h, wt⟩ := AlgebraicCoefficients.exists_high fun τ => anti _ (E.mem τ)
  obtain ⟨A, hA⟩ : ∃ A : GA K N →* GaloisLifts.Classicality₂.ClassicalControl.BorelWeil₃.ComplexGLProduct₃ N n, ∀ g i, A g i = E.gl (τ i) g := ⟨MonoidHom.pi fun i => E.gl (τ i), fun _ _ => rfl⟩
  have up (γ) : A (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N γ) = GaloisLifts.Classicality₂.ClassicalControl.BorelWeil₃.up τ γ := funext fun i => (hA _ i).trans (Units.ext (Matrix.ext fun a b => E.hom_alg (τ i) (γ.val a b)))
  have good (v) (w : v ∈ wild p K) : ArtinAllFieldsLemmas.RationalPolynomialFunctions.Good fun i => -m v i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    exact ArtinAllFieldsLemmas.RationalPolynomialFunctions.good_anti _ (anti v w)
  choose! f rat one right left using good
  obtain ⟨ℓ, hℓ⟩ := h.exists_prod bij.1 (fun i => rat _ (E.mem (τ i))) fun i => right _ (E.mem (τ i))
  have top (l) (low : HidaTheory.Low l) : ℓ (R (A l) y) = 1 := (hℓ _).trans <| Finset.prod_eq_one fun i _ => by
    have e (a b) (le : a ≤ b) : (A l i).val a b = (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
      rw [hA, E.gl_val, low a b le]; exact congrFun₂ (E.hom (τ i)).mapMatrix.map_one a b
    rw [← mul_one (A l i), left _ (E.mem _) _ _ fun a b lt => (e a b lt.le).trans (Matrix.one_apply_ne lt.ne), one _ (E.mem _)]
    simp [ArtinAllFieldsLemmas.RationalPolynomialFunctions.chi, e]
  refine ⟨W, _, _, R.comp A, y, E.pl, ⟨h.fin, fun S le b t tri => ?_, fun l g z => h.cyc l fun x => ?_, ⟨ℓ, top⟩, ?_⟩, ?_⟩
  · rw [E.prod_eps le, ← bij.prod_comp]
    refine (h.eig (A b) fun i a c lt => ?_).trans (congrArg (· • y) (Fintype.prod_congr _ _ fun i => Fintype.prod_congr _ _ fun a => ?_)) <;> rw [hA, E.gl_cmp]
    · rw [(tri _ (E.mem _)).1 a c lt, RingHom.map_zero]
    · rw [(tri _ (E.mem _)).2 a]
  · have := AlgebraicCoefficients.zero_of_line bij.1 (h.coef (l ∘ₗ R (A g)) y) (t := fun k => (p ^ k : ℕ))
      (Nat.cast_injective.comp (Nat.pow_right_injective (Fact.out : p.Prime).two_le)) (fun M => ?_) ((A g)⁻¹ * x)
    · simpa using this
    obtain ⟨s, lim, e⟩ := E.exists_line M
    filter_upwards [e, (((continuous_const_mul g).tendsto' 1 g (mul_one g)).comp lim).eventually z] with k e z
    exact ⟨A (s k), (congrArg (fun T : Module.End ℂ W => l (T y)) ((R.comp A).map_mul g (s k))).symm.trans z, fun i => by rw [hA, e]⟩
  · refine h.eq_top bij.1 (ℓ := ℓ) (ne_zero_of_eq_one (by simpa using top 1 fun _ _ _ => rfl)) fun γ => Submodule.subset_span ?_
    choose! D P hP using fun v w => AlgebraicCoefficients.ratPol_eq (rat v w)
    obtain ⟨F, c, e⟩ := E.exists_cont D P
    refine ⟨fun g => F (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N γ * g), c.comp (continuous_const_mul _), fun g => Eq.trans (b := ℓ (R (A (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N γ * g)) y)) ?_ ?_⟩
    · rw [A.map_mul, R.map_mul, up]; rfl
    · rw [hℓ, e, ← bij.prod_comp]
      exact Fintype.prod_congr _ _ fun i => by rw [hA, hP _ (E.mem _)]
  · rwa [MonoidHom.comp_assoc, show A.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N) = _ from MonoidHom.ext up]

end ArtinAllFields.EF.Sh.PatchedCuspForms
