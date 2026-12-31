import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.Semilinear
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
namespace ArtinAllFields.Pat.Ex
open Ch ArtinAllFields.Cx Function
variable {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'}

theorem exists_lift_differentialGraded {M N : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R' N] [DifferentialGrading N] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R' N)
    {η : M →ₛₗ[φ] N} (t : IsTens η) (hom : IsHom 0 η) : ∃ L : OperatorCalculus.Lift φ h.cx k.cx, L.C = OperatorCalculus.tens φ ∧
      ∀ (f : Module.End R M) (g : Module.End R' N), IsHom 0 f → IsHom 0 g → (∀ x, g (η x) = η (f x)) → L.map (h.toHom h f) = k.toHom k g := by
  have c (n : ℤ) : ∀ x, k.part n (η x) = η (h.part n x) := h.induct (fun i x m => by
    rw [h.part_apply n m, k.part_apply n (hom.deg m), add_zero, apply_ite η, map_zero]) (by simp +contextual)
  let θ (i) : h.cx.X i →ₛₗ[φ] k.cx.X i := (η.comp (h.val i)).codRestrict (k.term i) fun x => (add_zero (-i) ▸ hom.deg (h.val_mem x) :)
  have e (i x) : k.val i (θ i x) = η (h.val i x) := rfl
  let a (i) : M →ₗ[R] h.cx.X i := (h.part (-i)).codRestrict (h.term i) (h.part_mem _)
  let b (i) : N →ₗ[R'] k.cx.X i := (k.part (-i)).codRestrict (k.term i) (k.part_mem _)
  have ha (i x) : a i (h.val i x) = x := h.val_injective (h.part_self (h.val_mem x))
  have hb (i x) : b i (k.val i x) = x := k.val_injective (k.part_self (k.val_mem x))
  obtain ⟨L, hL, H⟩ := OperatorCalculus.CoefficientChange.exists_lift θ (fun i j y => by
    by_cases r : i + 1 = j
    · exact k.val_injective (by rw [e, h.val_d r, k.val_d r, e, hom.comm])
    · simp [h.cx.shape i j r, k.cx.shape i j r]) (fun i => Submodule.eq_top_iff'.2 fun x => by
    rw [← hb i x, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (t.span.ge trivial)
    rintro _ ⟨m, rfl⟩
    exact Submodule.subset_span ⟨a i m, k.val_injective (c _ m).symm⟩) fun i P g => by
    obtain ⟨l, hl⟩ := t.lift P (g.comp (a i))
    exact ⟨l ∘ₗ k.val i, fun y => by simp only [LinearMap.comp_apply, e, hl, ha]⟩
  exact ⟨L, hL, fun f g hf hg z => (H _ _).2 fun i y => k.val_injective (by rw [e, h.val_toHom h hf, k.val_toHom k hg, e, z])⟩

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] (X : Side p K) {S : Set (Pl K)}
  {δ : Fin N → (Af K)ˣ →* Rˣ} {δ' : Fin N → (Af K)ˣ →* R'ˣ} {A : Set (Pos K)} (h : IsChar p S δ) (e : ∀ i x, δ' i (part S x) = φ (δ i (part S x)))
include h e

variable (A) in
theorem isChange_ord : IsChange φ.toSemilinearMap (X.ord S δ A R) (X.ord S δ' A R') := by
  let _ := φ.toAlgebra
  refine ⟨rfl, fun _ _ => rfl, fun _ f m => (BorelIwasawa.ps_change X h e).2 ?_, fun _ f m a z => (congrArg φ (m a z)).trans φ.map_zero⟩
  simpa only [← Algebra.algebraMap_eq_smul_one] using! BorelIwasawa.smul_mem_ps X m (1 : R')

theorem isTens_ord (hA : X.IsSupp S A) : IsTens (change φ.toSemilinearMap (X.ord S δ A R) (X.ord S δ' A R')) := by
  let _ := φ.toAlgebra
  obtain ⟨E, hE⟩ := X.exists_baseChange h hA e
  refine (isTens_one φ (.of R (X.ord S δ A R).Ch)).equiv E fun x : (X.ord S δ A R).Ch => ?_
  change E (1 ⊗ₜ x) = _
  induction x using Sys.Ch.ind with
  | of s f m => exact (hE s f m).trans ((isChange_ord X A h e).of m).symm
  | add x y a b => rw [TensorProduct.tmul_add, map_add, a, b, map_add]

theorem exists_ordLift [NeZero N] (hA : X.IsSupp S A) : ∃ L : OperatorCalculus.Lift φ (ordinaryComplex X S δ A) (ordinaryComplex X S δ' A), L.C = OperatorCalculus.tens φ ∧
    (∀ T c c' la, S ⊆ T → IsLev p T → X.IsKernel c → X.IsKernel c' → (∀ s U, φ (c s U) = c' s U) → IsClassFn T la →
      L.map (ordinaryZetaOperator X S δ A T c la) = ordinaryZetaOperator X S δ' A T c' (φ ∘ la)) ∧ ∀ v ∉ S, ∀ k, L.map (ordinaryHeckeOperator X S δ A v k) = ordinaryHeckeOperator X S δ' A v k := by
  have ch := isChange_ord X A h e
  obtain ⟨L, hL, H⟩ := exists_lift_differentialGraded (isDG_ordinaryChains X S δ A) (isDG_ordinaryChains X S δ' A) (isTens_ord X h e hA) (ch.isHom X.valid_sys X.valid_sys)
  refine ⟨L, hL, fun T c c' la le lev hc hc' ec cl => ?_, fun v hv k => ?_⟩
  · obtain rfl : (φ ∘ c ·) = c' := funext₂ ec
    have z := Side.isStdZ lev h.nil hc cl
    have z' := Side.isStdZ (la := φ ∘ la) lev (by simpa using h.nil.map φ) hc' (by
      obtain ⟨a, b, c⟩ := cl; exact ⟨a.comp φ, by simp +contextual [b], by simp +contextual [c]⟩)
    have o : X.IsOrd T (X.ord S δ A R) := (Side.IsPair.sys _ A hA).mono le lev.finite isLv_congruence_group
    have o' : X.IsOrd T (X.ord S δ' A R') := (Side.IsPair.sys _ A hA).mono le lev.finite isLv_congruence_group
    have := z.change o o' ch ch
    rw [show φ ∘ (stdTest : Mat K N N → R) = stdTest from funext fun y => by simp [stdTest, Set.indicator]] at this
    exact H _ _ (z.isHom o) (z'.isHom o') this
  · have a : (X.ord S δ A R).IsMap (X.ord S δ A R) id id _ := X.isMap_hecke h.lev hv hA k
    have b : (X.ord S δ' A R').IsMap (X.ord S δ' A R') id id _ := X.isMap_hecke h.lev hv hA k
    refine H _ _ (a.isHom X.valid_sys X.valid_sys) (b.isHom X.valid_sys X.valid_sys) fun x => ?_
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f m =>
      obtain rfl | ne := eq_or_ne s []
      · simp only [Sys.of_nil, map_zero]
      rw [hecke, hecke, ch.of m, a.map_of m, b.map_of (ch.sub s f m), ch.of (a.sub s ne f m)]
      congr 1; ext g
      simp only [heckeP, comp_apply, Pi.smul_apply, HeckeOperators.heckeT_out, map_zsmul, map_sum]

end ArtinAllFields.Pat.Ex
