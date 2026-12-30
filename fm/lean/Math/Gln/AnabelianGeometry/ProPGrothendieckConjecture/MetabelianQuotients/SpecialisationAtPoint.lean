import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part05

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open IntermediateField Polynomial
open scoped TensorProduct

theorem exists_specialisation_ne_zero_ne_smul {k A K : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra k K] (a b : A ⊗[k] K) (hb : b ≠ 0) (h : ∀ r s : A, s ≠ 0 → s • a ≠ r • b) :
    ∃ Φ : A ⊗[k] K →ₐ[k] K, Φ b ≠ 0 ∧ ∀ c : k, Φ a ≠ c • Φ b := by
  let B := Module.Basis.ofVectorSpace k K
  let C := Algebra.TensorProduct.basis A B
  have hex : ∀ u : A ⊗[k] K, u ≠ 0 → ∃ i, C.repr u i ≠ 0 := fun u hu => by
    by_contra hc; push Not at hc; exact hu (C.repr.injective (by ext i; simp [hc]))
  obtain ⟨j, hj⟩ := hex b hb
  obtain ⟨i, hi⟩ := hex _ (sub_ne_zero.2 (h (C.repr a j) _ hj))
  obtain ⟨φ, hφ⟩ := exists_algHom_apply_ne_zero_of_finiteType (k := k) (mul_ne_zero hi hj)
  let Φ : A ⊗[k] K →ₐ[k] K := Algebra.TensorProduct.lift ((Algebra.ofId k K).comp φ) (AlgHom.id k K)
    (fun _ _ => Commute.all _ _)
  have key : ∀ (w : A ⊗[k] K) i, B.repr (Φ w) i = φ (C.repr w i) := by
    intro w i
    induction w with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a z =>
      simp [Φ, C, Algebra.ofId_apply, ← Algebra.smul_def, Algebra.TensorProduct.basis_repr_tmul]
  rw [map_mul] at hφ
  refine ⟨Φ, fun h0 => ?_, fun c hc => ?_⟩
  · apply right_ne_zero_of_mul hφ
    rw [← key, h0]; simp
  · apply left_ne_zero_of_mul hφ
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, ← key, hc]
    ring

theorem nonempty_algHom_of_subalgebra_nonconstant {k K' K : Type} [Field k] [IsAlgClosed k] [Field K'] [Algebra k K'] [Field K] [Algebra k K]
    [Algebra k[X] K'] [IsScalarTower k k[X] K'] [Algebra.IsAlgebraic k[X] K'] (B : Subalgebra k K') (hB : adjoin k (B : Set K') = ⊤)
    (hx : algebraMap k[X] K' X ∈ B) (h : B →ₐ[k] K) (hc : ∀ c, h ⟨_, hx⟩ ≠ algebraMap k K c) : Nonempty (K' →ₐ[k] K) := by
  have ht : Transcendental k (h ⟨_, hx⟩) := fun ha => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))
    exact hc c e.symm
  let _ : Algebra k[X] B := (aeval (⟨_, hx⟩ : B)).toRingHom.toAlgebra
  have : IsScalarTower k[X] B K' := IsScalarTower.of_algebraMap_eq fun q => by
    change _ = B.val (aeval _ q)
    rw [← aeval_algHom_apply]
    change _ = aeval (algebraMap k[X] K' X) q
    rw [aeval_algebraMap_apply, aeval_X_left_apply]
  have hi : Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra h0
    have ha : IsAlgebraic k[X] z := (isAlgebraic_algebraMap_iff (A := K') Subtype.val_injective).1 (Algebra.IsAlgebraic.isAlgebraic _)
    refine Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker h) h0 hz ha (eq_bot_iff.2 fun q hq => ?_)
    refine (transcendental_iff.1 ht) q ?_
    rw [aeval_algHom_apply]
    exact hq
  have : IsFractionRing B K' := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 (hB ▸ mem_top : z ∈ adjoin k (B : Set K'))
    rw [Algebra.adjoin_eq] at hr hs
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩
  exact ⟨IsFractionRing.liftAlgHom hi⟩

theorem nonempty_algHom_of_specialization {k K' K U D : Type} [Field k] [IsAlgClosed k] [Field K'] [Algebra k K'] [Field K] [Algebra k K] [Field U] [Algebra k U]
    [CommRing D] [Algebra k D] [Algebra k[X] K'] [IsScalarTower k k[X] K'] [Algebra.IsAlgebraic k[X] K'] (ψ : D →ₐ[k] U)
    (hψ : Function.Injective ψ) (Φ : D →ₐ[k] K) (g : K' →ₐ[k] U) (s : Set K') (hs : adjoin k s = ⊤) (a b : D) (hb : Φ b ≠ 0)
    (h1 : ∀ z ∈ s, ∃ r, ψ r = ψ b * g z) (h2 : ψ a = ψ b * g (algebraMap k[X] K' X)) (hc : ∀ c : k, Φ a ≠ c • Φ b) :
    Nonempty (K' →ₐ[k] K) := by
  have hb0 : b ≠ 0 := fun e => hb (by rw [e, map_zero])
  have hb1 : ψ b ≠ 0 := fun e => hb0 (hψ (by rw [e, map_zero]))
  have := hψ.isDomain ψ.toRingHom
  let L := Localization.Away b
  have hu : ∀ {E : Type} [Field E] [Algebra k E] (χ : D →ₐ[k] E), χ b ≠ 0 → ∀ y : Submonoid.powers b, IsUnit (χ y) := by
    rintro E _ _ χ h ⟨_, n, rfl⟩
    simpa using fun e => (h e).elim
  let ψ' : L →ₐ[k] U := IsLocalization.liftAlgHom (hu ψ hb1)
  let Φ' : L →ₐ[k] K := IsLocalization.liftAlgHom (hu Φ hb)
  have e1 : ∀ r, ψ' (algebraMap D L r) = ψ r := fun r => IsLocalization.lift_eq (g := ψ.toRingHom) (hu ψ hb1) r
  have e2 : ∀ r, Φ' (algebraMap D L r) = Φ r := fun r => IsLocalization.lift_eq (g := Φ.toRingHom) (hu Φ hb) r
  have hi : Function.Injective ψ' := (IsLocalization.lift_injective_iff (g := ψ.toRingHom) (hu ψ hb1)).2 fun x y =>
    ⟨fun e => (e1 x).symm.trans ((congrArg ψ' e).trans (e1 y)), fun e => by rw [hψ e]⟩
  obtain ⟨v, hv⟩ := (IsLocalization.Away.algebraMap_isUnit (S := L) b).exists_right_inv
  have e3 : ∀ r z, ψ r = ψ b * g z → ψ' (algebraMap D L r * v) = g z := fun r z e => by
    rw [map_mul, e1, e, ← e1, mul_right_comm, ← map_mul, hv, map_one, one_mul]
  let B : Subalgebra k K' := ψ'.range.comap g
  let t : B →ₐ[k] L := (AlgEquiv.ofInjective ψ' hi).symm.toAlgHom.comp ((g.comp B.val).codRestrict ψ'.range fun z => z.2)
  have ht : ∀ z, ψ' (t z) = g z := fun z =>
    congrArg Subtype.val ((AlgEquiv.ofInjective ψ' hi).apply_symm_apply ⟨g z, z.2⟩)
  refine nonempty_algHom_of_subalgebra_nonconstant B (top_le_iff.1 (hs ▸ adjoin.mono k _ _ fun z hz => ?_)) ⟨_, e3 _ _ h2⟩ (Φ'.comp t) fun c e => hc c ?_
  · obtain ⟨r, hr⟩ := h1 z hz
    exact ⟨_, e3 _ _ hr⟩
  · rw [AlgHom.comp_apply, hi ((ht _).trans (e3 _ _ h2).symm)] at e
    rw [Algebra.smul_def, ← e, ← e2 b, ← map_mul, mul_assoc, mul_comm v, hv, mul_one, e2]
end ProPGrothendieck.MetabelianQuotients
