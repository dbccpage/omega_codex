import Gln.AnabelianGeometry.ReciprocityLaw.EulerProducts
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Subquotient
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions.Partial
open NumberField Filter Topology Matrix Polynomial

def IsInverseFactor (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ᶠ s in comap Complex.re atTop, f s ≠ 0

namespace IsInverseFactor
variable {α : Type*} {f g : ℂ → ℂ} {F : α → ℂ → ℂ}

theorem one : IsInverseFactor fun _ => 1 := ⟨differentiable_const _, by simp⟩

theorem mul (hf : IsInverseFactor f) (hg : IsInverseFactor g) :
    IsInverseFactor fun s => f s * g s :=
  ⟨hf.1.mul hg.1, (hf.2.and hg.2).mono fun _ h => mul_ne_zero h.1 h.2⟩

theorem pow (hf : IsInverseFactor f) (n : ℕ) : IsInverseFactor fun s => f s ^ n :=
  ⟨hf.1.pow n, hf.2.mono fun _ => pow_ne_zero n⟩

theorem multiset_prod (m : Multiset α) (h : ∀ a, IsInverseFactor (F a)) :
    IsInverseFactor fun s => (m.map (F · s)).prod := by
  induction m using Multiset.induction_on with
  | empty => exact one
  | cons a m ih => simpa using (h a).mul ih

theorem prod (m : Finset α) (h : ∀ a, IsInverseFactor (F a)) :
    IsInverseFactor fun s => ∏ a ∈ m, F a s := multiset_prod m.val h

theorem comp_add (hf : IsInverseFactor f) (a : ℂ) : IsInverseFactor fun s => f (s + a) :=
  ⟨hf.1.comp (differentiable_id.add_const a), Tendsto.eventually (f := (· + a))
    (tendsto_comap_iff.2 (tendsto_atTop_add_const_right _ a.re tendsto_comap)) hf.2⟩

theorem comp_sub (hf : IsInverseFactor f) (a : ℂ) : IsInverseFactor fun s => f (s - a) :=
  hf.comp_add (-a)

theorem gammaℝ : IsInverseFactor fun s => (Complex.Gammaℝ s)⁻¹ :=
  ⟨Complex.differentiable_Gammaℝ_inv, (tendsto_comap.eventually (eventually_gt_atTop 0)).mono
    fun _ h => inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h)⟩

theorem gammaℂ : IsInverseFactor fun s => (Complex.Gammaℂ s)⁻¹ := by
  simpa only [← mul_inv, Complex.Gammaℝ_mul_Gammaℝ_add_one] using gammaℝ.mul (gammaℝ.comp_add 1)

theorem one_sub_mul_cpow {q : ℕ} (hq : 1 < q) (a : ℂ) :
    IsInverseFactor fun s => 1 - a * (q : ℂ) ^ (-s) := by
  have h : Tendsto (fun s : ℂ => (q : ℂ) ^ (-s)) (comap Complex.re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hq), Complex.neg_re]
    exact (tendsto_rpow_atBot_of_base_gt_one _ (Nat.one_lt_cast.2 hq)).comp
      (tendsto_neg_atTop_atBot.comp tendsto_comap)
  exact ⟨((differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 (by omega)))).const_mul
    a).const_sub 1, ((h.const_mul a).const_sub 1).eventually_ne (by simp)⟩

end IsInverseFactor

section algebra
open Galois.Subquotient
variable {G k α : Type} [Monoid G] [Field k] [Fintype α] {d : α → ℕ}

theorem isNilpotent_of_sum_trace [CharZero k] {M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) k}
    (h : ∀ p : k[X], ∑ i, (aeval M (p * X) i).trace = 0) : IsNilpotent M := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let B := (reindexAlgEquiv k k e).toAlgHom.comp
    (AlgHom.mk' (blockDiagonal'RingHom (fun i => Fin (d i)) k) blockDiagonal'_smul)
  have hB : Function.Injective B := (reindexAlgEquiv k k e).injective.comp blockDiagonal'_injective
  refine (IsNilpotent.map_iff hB).1 (isNilpotent_of_trace_eq_zero fun p => ?_)
  rw [aeval_algHom_apply, ← h p, ← trace_blockDiagonal']
  exact e.symm.sum_comp fun x => blockDiagonal' (aeval M (p * X)) x x

theorem eq_one_of_charpoly [CharZero k] {R : ∀ i, G →* GL (Fin (d i)) k} {τ : G}
    (h : ∀ g, ∏ i, (R i (g * τ)).val.charpoly = ∏ i, (R i g).val.charpoly) {i : α}
    (hi : AbelianCuspForms.Irreducible (R i)) : R i τ = 1 := by
  let t : MonoidAlgebra k G := .single τ 1 - 1
  have ht (a : MonoidAlgebra k G) : ∑ i, (action (R i) (a * t)).trace = 0 := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [add_mul, map_add, trace_add, Finset.sum_add_distrib, ha, hb, add_zero]
    | single g c =>
      have hg : ∑ i, (R i (g * τ)).val.trace = ∑ i, (R i g).val.trace := by
        simp only [trace_eq_neg_charpoly_nextCoeff, Finset.sum_neg_distrib]
        rw [← Monic.nextCoeff_prod _ _ fun _ _ => charpoly_monic _, h,
          Monic.nextCoeff_prod _ _ fun _ _ => charpoly_monic _]
      simp only [t, mul_sub, mul_one, MonoidAlgebra.single_mul_single, map_sub, action_single,
        trace_sub, trace_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hg, sub_self]
  suffices ∀ x, action (R i) t *ᵥ x = 0 from
    Units.ext (ext_iff_mulVec.2 fun x => by simpa [t, sub_mulVec, sub_eq_zero] using this x)
  intro x
  by_contra hx
  obtain ⟨a, ha⟩ := orbitMap_surjective hi hx x
  rw [orbitMap_apply, mulVec_mulVec, ← map_mul] at ha
  obtain ⟨j, hj⟩ : IsNilpotent (AlgHom.pi (fun i => action (R i)) (a * t)) :=
    isNilpotent_of_sum_trace fun p => by
      rw [aeval_algHom_apply, aeval_mul, aeval_X, ← mul_assoc]
      exact ht _
  have hpow (j : ℕ) : (action (R i) (a * t) ^ j) *ᵥ x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mulVec_mulVec, ha, ih]
  have h₀ : action (R i) (a * t) ^ j = 0 := congrFun hj i
  exact hx (by rw [← hpow j, h₀, zero_mulVec, mulVec_zero])

theorem charpoly_restrict_of_eq_top {n : ℕ} {M : Matrix (Fin n) (Fin n) k}
    {U : Submodule k (Fin n → k)} (hU : U = ⊤) (h : ∀ x ∈ U, M.mulVecLin x ∈ U) :
    (M.mulVecLin.restrict h).charpoly = M.charpoly := by
  rw [← (LinearEquiv.ofTop U hU).charpoly_conj, ← charpoly_mulVecLin]
  rfl

theorem eval_reverse {P : ℂ[X]} (hP : P.Monic) (z : ℂ) :
    P.reverse.eval z = (P.roots.map fun a => 1 - a * z).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP]
  induction P.roots using Multiset.induction_on with
  | empty => simp [reverse]
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, eval_mul, ih]
    simp [reverse]

end algebra

variable {L : Type} [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]
  {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]} (ι : PadicAlgCl ℓ ≃+* ℂ)

variable (L) in
theorem exists_subfield (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω]
    (hΩ : Algebra.IsAlgebraic ℚ Ω) : ∃ (k : IntermediateField ℚ Ω) (_ : NumberField k) (σ : k ≃+* L)
    (θ : Gal(Ω/k) ≃* GaloisGroup L) (J : Ω ≃+* AlgebraicClosure L),
      (∀ a, J (algebraMap k _ a) = algebraMap L _ (σ a)) ∧ ∀ g z, θ g (J z) = J (g z) := by
  obtain ⟨k, ⟨σ⟩⟩ : ∃ k : IntermediateField ℚ Ω, Nonempty (k ≃+* L) :=
    have f : L →ₐ[ℚ] Ω := IsAlgClosed.lift
    ⟨f.fieldRange, ⟨(AlgEquiv.ofInjectiveField f).toRingEquiv.symm⟩⟩
  have : IsAlgClosure k Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨J, hJ⟩ : ∃ J : Ω ≃+* AlgebraicClosure L, ∀ a, J (algebraMap k _ a) = algebraMap L _ (σ a) :=
    ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω _ σ⟩
  refine ⟨k, .of_ringEquiv _ _ σ.symm, σ,
    { toFun g := .ofRingEquiv (f := (J.symm.trans g.toRingEquiv).trans J) <| σ.surjective.forall.2
        fun a => by rw [← hJ]; simpa using g.commutes a
      invFun g := .ofRingEquiv (f := (J.trans g.toRingEquiv).trans J.symm) fun a => by
        rw [RingEquiv.trans_apply, J.symm_apply_eq, RingEquiv.trans_apply, hJ]
        exact g.commutes _
      left_inv g := by ext; simp
      right_inv g := by ext; simp
      map_mul' g h := by ext; simp }, J, hJ, fun g z => by simp⟩

theorem hasEulerPolynomial {v : Place L} (hv : UnramifiedAt ρ v) {σ : GaloisGroup L}
    (hσ : IsFrobenius v σ) : HasEulerPolynomial ρ v (ρ σ).val.charpolyRev := by
  refine ⟨hv, fun σ' hσ' => ?_⟩
  obtain ⟨c, hc⟩ := Galois.InductionPlaces.exists_isInertia hσ hσ'
  have h := hv _ hc
  simp only [map_mul, map_inv] at h
  rw [← mul_inv_eq_one.1 h, ← reverse_charpoly, ← reverse_charpoly, Units.val_mul,
    charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem eulerFactor_eq (v : Place L) {σ : GaloisGroup L} {r : ℕ} {Q : Fin r → (PadicAlgCl ℓ)[X]}
    (h : (matrixOver ρ (PadicAlgCl ℓ) σ).charpoly = ∏ i, Q i) (s : ℂ) :
    eulerFactor ι v (ρ σ).val.charpolyRev s = (∏ i, (((Q i).map ι.toRingHom).roots.map
      fun a => 1 - a * (v.asIdeal.absNorm : ℂ) ^ (-s)).prod)⁻¹ := by
  have hP := (charpoly_monic (ρ σ).val).map (ι.toRingHom.comp (algebraMap ℚ_[ℓ] _))
  have hQ : (ρ σ).val.charpoly.map (ι.toRingHom.comp (algebraMap ℚ_[ℓ] _)) =
      ∏ i, (Q i).map ι.toRingHom := by
    rw [← Polynomial.map_prod, ← h, matrixOver, charpoly_map, Polynomial.map_map]
  have hrev (P : ℚ_[ℓ][X]) (f : ℚ_[ℓ] →+* ℂ) : P.reverse.map f = (P.map f).reverse := by
    rw [reverse, reverse, natDegree_map, reflect_map]
  rw [eulerFactor, ← reverse_charpoly, ← eval_map, hrev, eval_reverse hP, hQ,
    roots_prod _ _ (hQ ▸ hP.ne_zero), Multiset.map_bind, Multiset.prod_bind]
  rfl

theorem hasEntirePartialLFunction_of {P : Place L → ℂ → ℂ} {Γ Λ : ℂ → ℂ} {c : ℝ}
    (hP : ∀ v, IsInverseFactor (P v)) (hΓ : IsInverseFactor fun s => (Γ s)⁻¹)
    (hΛ : Differentiable ℂ Λ)
    (h : ∀ s : ℂ, c < s.re → ∃ z, HasProd (fun v => (P v s)⁻¹) z ∧ Λ s = Γ s * z)
    (good : ∀ᶠ v in cofinite, ∃ Q, HasEulerPolynomial ρ v Q ∧
      ∀ s, eulerFactor ι v Q s = (P v s)⁻¹) : HasEntirePartialLFunction ρ ι := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place L), ∀ v ∉ S, ∃ Q, HasEulerPolynomial ρ v Q ∧
      ∀ s, eulerFactor ι v Q s = (P v s)⁻¹ :=
    ⟨(eventually_cofinite.1 good).toFinset, fun v hv => by simpa using hv⟩
  choose! Q hQ hPQ using hS
  obtain ⟨hd, hne⟩ := hΓ.mul (.prod S hP)
  obtain ⟨c', hc'⟩ := eventually_atTop.1 (eventually_comap.1 hne)
  refine ⟨S, fun s => Λ s * ((Γ s)⁻¹ * ∏ v ∈ S, P v s), ⟨Q, max c c', hQ, fun s hs => ?_⟩, hΛ.mul hd⟩
  obtain ⟨z, hz, hs'⟩ := h s (max_lt_iff.1 hs).1
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 (hc' _ (max_lt_iff.1 hs).2.le s rfl)
  have H := hz.congr_cofinite₀ (g := {v | v ∉ S}.mulIndicator fun v => eulerFactor ι v (Q v) s)
    (s := S) (fun v hv => inv_ne_zero (Finset.prod_ne_zero_iff.1 h₂ v hv))
    fun v hv => by simp [hv, hPQ v hv]
  rw [Finset.prod_eq_one fun v hv => Set.mulIndicator_of_notMem (s := {v | v ∉ S}) (not_not.2 hv) _,
    Finset.prod_inv_distrib, one_div, inv_inv] at H
  beta_reduce
  rw [hs', mul_mul_mul_comm, mul_inv_cancel₀ (by simpa using h₁), one_mul]
  exact hasProd_subtype_iff_mulIndicator.2 H

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions.Partial
