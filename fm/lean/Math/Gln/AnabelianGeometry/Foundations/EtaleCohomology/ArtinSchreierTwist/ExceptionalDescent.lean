import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.ExceptionalParameters
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.ExceptionalDescent
open HE FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution InertiaValues ExceptionalParameters
theorem rng {E F M : Type} [Field E] [IsAlgClosed E] [Field F] [Field M] [Algebra M F] (e : E →+* F) (h : ∀ m, algebraMap M F m ∈ e.fieldRange) {x : F} (hx : IsIntegral M x) :
    x ∈ e.fieldRange := by
  choose j hj using h
  let := e.toAlgebra
  let : Algebra M E := RingHom.toAlgebra
    { toFun := j, map_one' := e.injective (by simp [hj]), map_zero' := e.injective (by simp [hj]),
      map_mul' := fun _ _ => e.injective (by simp [hj]), map_add' := fun _ _ => e.injective (by simp [hj]) }
  have : IsScalarTower M E F := .of_algebraMap_eq fun m => (hj m).symm
  exact minpoly.mem_range_of_degree_eq_one E x (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hx.tower_top))
variable {ka k A D : Type} [Field ka] [Finite ka] [Field k] [Algebra ka k] [FiniteDimensional ka k] {l : ℕ} [Fact l.Prime] {d : ℕ}
  [CommRing A] [IsDomain A] [Algebra ka A] [CommRing D] [IsDomain D] [Algebra ka D] [Algebra k D] [IsScalarTower ka k D]
theorem bad (φ : A →ₐ[ka] D) (hg : ∀ S : Subring D, (∀ c, algebraMap k D c ∈ S) → (∀ x, φ x ∈ S) → ∀ x, x ∈ S)
    (e : FractionFieldClosure A →+* FractionFieldClosure D) (he : ∀ x, e (algebraMap A _ x) = algebraMap D _ (φ x)) (r : FractionFieldGaloisGroup D →* FractionFieldGaloisGroup A) (hr : ∀ g x, g (e x) = e (r g x))
    (ρ : FractionFieldGaloisGroup A →* GL (Fin d) (LadicAlgebraicClosure₂ l)) (ψ : AddChar ka (LadicAlgebraicClosure₂ l)) (f : A) (τ : k) {y : FractionFieldClosure D} (hy : y ^ Nat.card ka - y = algebraMap D _ (algebraMap k D τ * φ f))
    {s : ValuationSubring (FractionFieldClosure D)} (hs : ¬ ∀ x : D, algebraMap D (FractionRing D) x ∈ below s) {v : Fin d → LadicAlgebraicClosure₂ l} (hv : v ≠ 0)
    (h : ∀ g c, InertAt g s → g y = y + algebraMap ka _ c → (ψ (-c) • (ρ (r g)).val).mulVec v = v) :
    ∃ V : P ka (FractionRing A), (¬ ∀ x : A, algebraMap A _ x ∈ V.1) ∧ ∃ s' τ', below s' = V.1 ∧ Bad ρ ψ (algebraMap A _ f) s' τ' ∧ minpoly ka τ' = minpoly ka τ := by
  have ek : ∀ c, e (algebraMap ka _ c) = algebraMap ka _ c := fun c => by
    rw [IsScalarTower.algebraMap_apply ka A, he, φ.commutes, ← IsScalarTower.algebraMap_apply]
  let e' : FractionFieldClosure A →ₐ[ka] FractionFieldClosure D := ⟨e, ek⟩
  let j : k →ₐ[ka] FractionFieldClosure D := (IsScalarTower.toAlgHom ka D _).comp (IsScalarTower.toAlgHom ka k D)
  have ik : ∀ c, IsIntegral ka (j c) := fun c => (Algebra.IsIntegral.isIntegral c).map j
  have top : ∀ S : Subfield (FractionFieldClosure D), (∀ c, j c ∈ S) → (∀ x, e (algebraMap A _ x) ∈ S) → ∀ x, algebraMap (FractionRing D) _ x ∈ S := fun S h1 h2 x => by
    obtain ⟨u, w, -, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    have := hg (S.toSubring.comap (algebraMap D (FractionFieldClosure D))) h1 fun x => by have := h2 x; rwa [he] at this
    rw [map_div₀]
    exact div_mem (this u) (this w)
  have su : Function.Surjective e := fun x => rng e (top _ (fun c => rng e (fun m => ⟨_, ek m⟩) (ik c)) fun x => ⟨_, rfl⟩) (Algebra.IsIntegral.isIntegral x)
  have ii : ∀ {x}, IsIntegral ka (e x) → IsIntegral ka x := fun hx => (isIntegral_algHom_iff e' e.injective).1 hx
  have na : ¬ ∀ x : A, algebraMap A (FractionRing A) x ∈ below (s.comap e) := fun n => hs
    (hg (s.toSubring.comap (algebraMap D _)) (fun c => vle s (ik c)) fun x => show algebraMap D _ (φ x) ∈ s from he x ▸ n x)
  obtain ⟨y, rfl⟩ := su y
  obtain ⟨τ', hτ⟩ := su (j τ)
  refine ⟨⟨below (s.comap e), fun c => vle _ (isIntegral_algebraMap (R := ka)), fun n => na fun x => n ▸ trivial⟩, na, s.comap e, τ', rfl,
    ⟨ii (hτ ▸ ik τ), y, v, e.injective ?_, hv, fun g c hi hc => ?_⟩, ?_⟩
  · rw [map_sub, map_pow, hy, map_mul, map_mul, hτ, ← he]; rfl
  · let E := RingEquiv.ofBijective e ⟨e.injective, su⟩
    let G : FractionFieldClosure D ≃+* FractionFieldClosure D := E.symm.trans (g.toRingEquiv.trans E)
    have hG : ∀ x, G (e x) = e (g x) := fun x => congrArg (fun z => e (g z)) (E.symm_apply_apply x)
    let g' : FractionFieldGaloisGroup D := { G with
      commutes' := top (G.toRingHom.eqLocusField (RingHom.id _)) (fun c => by
        obtain ⟨x, hx⟩ := su (j c)
        show G _ = j c
        rw [← hx, hG, inertia_fixes_isIntegral hi (ii (hx ▸ ik c))]) fun x => (hG _).trans (congrArg e (g.commutes _)) }
    have eg : r g' = g := AlgEquiv.ext fun x => e.injective ((hr g' x).symm.trans (hG x))
    rw [← eg] at hi hc ⊢
    have q : (s.comap e).valuation.IsEquiv (s.valuation.comap e) := by
      rw [Valuation.isEquiv_iff_val_le_one]
      intro x
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl
    have := h g' c ⟨su.forall.2 fun a => by rw [hr]; exact hi.1 a, su.forall.2 fun a ha => by
      rw [hr, ← map_sub]; exact q.lt_one_iff_lt_one.1 (hi.2 a ha)⟩ (by rw [hr, hc, map_add, ek])
    conv_rhs => rw [← this]
    rw [Matrix.smul_mulVec, smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one, one_smul]
  · rw [← minpoly.algHom_eq e' e.injective, ← minpoly.algHom_eq j j.injective]; exact congrArg _ hτ
end PadicSections.G.PurityGeneralLinear.ExceptionalDescent
