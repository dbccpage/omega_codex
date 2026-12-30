import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
noncomputable section
namespace ArtinAllFields.EF.Smo
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
variable {Λ B R U L κ : Type} [CommRing Λ] [CommRing B] [CommRing R] [CommRing U] [CommRing L] [Field κ] [Algebra B κ]

variable (Λ B) in
structure Small [Algebra Λ R] [Algebra Λ U] (f : R →+* U) (res : U →+* κ) (ε : κ →+ R) : Prop where
  alg : ∀ a : Λ, f (algebraMap _ _ a) = algebraMap _ _ a
  onto : Surjective f
  inj : Injective ε
  ker : ∀ r, f r = 0 ↔ ∃ m, ε m = r
  mul : ∀ r m, r * ε m = ε (res (f r) * m)
  cont : ∀ {T : Type} [TopologicalSpace T] (h : T → κ), IsCont B h ↔ IsCont Λ fun t => ε (h t)

theorem cont_of_onto [IsLocalRing Λ] [IsLocalRing B] [Algebra Λ B] (o : Surjective (algebraMap Λ B)) {T M : Type} [TopologicalSpace T] [AddCommGroup M]
    [Module Λ M] [Module B M] [IsScalarTower Λ B M] {h : T → M} : IsCont B h ↔ IsCont Λ h := by
  have := IsLocalHom.of_surjective _ o
  refine ⟨fun ⟨N, fg, m, c⟩ => ⟨N.restrictScalars Λ, fg.restrictScalars_of_surjective o, m, fun n t => ?_⟩, fun c => c.extend (IsCont.jacobson_le _)⟩
  rw [← Ideal.smul_restrictScalars, Ideal.map_pow, ringJacobson_eq_maximalIdeal, map_maximalIdeal_of_surjective _ o, ← ringJacobson_eq_maximalIdeal]
  exact c n t

theorem cont_of_sub [IsCNL Λ] [Algebra Λ R] (C : Subalgebra Λ R) [IsLocalRing C] [IsLocalHom (algebraMap Λ C)] {T : Type} [TopologicalSpace T] {u : T → C}
    (h : IsCont Λ fun t => (u t).1) : IsCont C u := (IsCont.of_injective C.val.toLinearMap Subtype.val_injective h).extend (IsCont.jacobson_le _)

theorem local_of_sq {f : R →+* U} (o : Surjective f) (sq : ∀ a, f a = 0 → a * a = 0) : IsLocalHom f := ⟨fun a u => by
  obtain ⟨b, e⟩ := u.exists_right_inv
  obtain ⟨b, rfl⟩ := o b
  exact .of_mul_eq_one (b * (2 - a * b)) (by linear_combination -sq (a * b - 1) (by simp [e]))⟩

namespace Small
variable [Algebra Λ R] [Algebra Λ U] {f : R →+* U} {res : U →+* κ} {ε : κ →+ R} (h : Small Λ B f res ε)
include h

theorem zero (m) : f (ε m) = 0 := (h.ker _).2 ⟨m, rfl⟩
theorem sq (a) (e : f a = 0) : a * a = 0 := by obtain ⟨m, rfl⟩ := (h.ker a).1 e; simp [h.mul, e]
theorem isLocalHom : IsLocalHom f := local_of_sq h.onto h.sq

theorem exists_sub [IsCNL Λ] [IsLocalRing U] (o : Surjective (algebraMap Λ U)) {N : Submodule Λ R} (fg : N.FG) :
    ∃ C : Subalgebra Λ R, Module.Finite Λ C ∧ IsCNL C ∧ IsLocalHom (algebraMap Λ C) ∧ (∀ x : C, IsUnit (f x) → IsUnit x) ∧ ∀ x ∈ N, x ∈ C := by
  obtain ⟨s, fs, rfl⟩ := Submodule.fg_def.1 fg
  have fin : Module.Finite Λ (Algebra.adjoin Λ s) := Algebra.finite_adjoin_of_finite_of_isIntegral fs fun x _ => by
    obtain ⟨c, e⟩ := o (f x)
    simpa using (IsIntegral.of_pow (R := Λ) (x := x - algebraMap _ R c) two_pos
      (by rw [pow_two, h.sq _ (by simp [h.alg, e])]; exact isIntegral_zero)).add (isIntegral_algebraMap (x := c))
  have le := Algebra.span_le_adjoin Λ s
  generalize Algebra.adjoin Λ s = C at *
  have l := local_of_sq (f := f.comp C.val.toRingHom) (o.forall.2 fun c => ⟨algebraMap _ _ c, h.alg c⟩) fun a e => Subtype.ext (h.sq a e)
  have := (f.comp C.val.toRingHom).domain_isLocalRing
  exact ⟨C, fin, isCNL_of_finite_of_isLocalRing (algebraMap Λ C) (RingHom.finite_algebraMap.2 fin),
    ⟨fun c u => (IsLocalHom.of_surjective _ o).1 c (h.alg c ▸ u.map (f.comp C.val.toRingHom))⟩, l.1, le⟩
end Small

open TrivSqZeroExt in
theorem exists_pushout [Algebra Λ U] [Algebra Λ κ] (res : U →+* κ) (c : ∀ a : Λ, res (algebraMap _ _ a) = algebraMap _ _ a) (l : RingHom.ker (algebraMap Λ U) →ₗ[Λ] κ) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra Λ R) (f : R →ₐ[Λ] U) (ε : κ →ₗ[Λ] R), Injective ε ∧ (∀ r, f r = 0 ↔ ∃ m, ε m = r) ∧
      (∀ r m, r * ε m = ε (res (f r) * m)) ∧ ∀ x, ε (l x) = algebraMap _ _ x.1 := by
  obtain ⟨_, _⟩ : ∃ _ : Module Λᵐᵒᵖ κ, IsCentralScalar Λ κ := by
    let i := Module.compHom κ ((RingHom.id Λ).fromOpposite mul_comm)
    exact ⟨i, ⟨fun _ _ => rfl⟩⟩
  let I : Ideal (TrivSqZeroExt Λ κ) :=
    { carrier := {z | ∃ x, z.snd = -l x ∧ z.fst = x.1}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by simp [a, b, add_comm]⟩
      smul_mem' := fun r z ⟨x, a⟩ => ⟨r.fst • x, by
        have : x.1 • r.snd = 0 := by rw [Algebra.smul_def, ← c, RingHom.mem_ker.1 x.2, map_zero, zero_mul]
        simp [a, op_smul_eq_smul, this]⟩ }
  refine ⟨_ ⧸ I, inferInstance, inferInstance, Ideal.Quotient.liftₐ I ((Algebra.ofId Λ U).comp (fstHom Λ Λ κ)) fun z ⟨x, _, e⟩ => (congrArg (algebraMap Λ U) e).trans x.2,
    (Ideal.Quotient.mkₐ Λ I).toLinearMap ∘ₗ inrHom Λ κ, (injective_iff_map_eq_zero _).2 fun m h => ?_, fun r => ⟨?_, ?_⟩, ?_, fun x => Ideal.Quotient.eq.2 ⟨-x, ?_⟩⟩
  · obtain ⟨x, a, b⟩ := Ideal.Quotient.eq_zero_iff_mem.1 h
    simpa [show x = 0 from Subtype.ext b.symm] using a
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact fun h => ⟨z.snd + l ⟨z.fst, h⟩, Ideal.Quotient.eq.2 ⟨-⟨z.fst, h⟩, by simp⟩⟩
  · rintro ⟨m, rfl⟩; exact (algebraMap Λ U).map_zero
  · rintro ⟨z⟩ m
    exact congrArg (Ideal.Quotient.mk I) (show z * inr m = inr (res (algebraMap _ _ z.fst) * m) by ext <;> simp [c, Algebra.smul_def])
  · simp [algebraMap_eq_inl]

theorem jacobian_of_lift [IsCNL L] [IsCNL U] [IsCNL B] [IsDomain B] [IsFractionRing B κ] {g : L →+* U} (rs : ∀ u, ∃ a, u - g a ∈ maximalIdeal U)
    {φ : U →+* B} (o : Surjective φ)
    (H : ∀ (Λ R : Type) [CommRing Λ] [IsCNL Λ] [CommRing R] [Algebra Λ R] [Algebra Λ U] (j : L →+* Λ) (f : R →+* U) (ε : κ →+ R),
      Surjective (algebraMap Λ U) → (∀ a, algebraMap _ _ (j a) = g a) → Small Λ B f ((algebraMap B κ).comp φ) ε →
      ∃ (s : U →+* R) (N : Submodule Λ R), N.FG ∧ (∀ u, s u ∈ N) ∧ (∀ u, f (s u) = u) ∧ ∀ a, s (g a) = algebraMap _ _ (j a)) : Jacobian g (RingHom.ker φ) := by
  have := RingHom.ker_isPrime φ
  suffices ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] (j : L →+* Λ) (π : Λ →+* U), Surjective π → (∀ a, π (j a) = g a) → ∀ l, Fn (φ.comp π) (RingHom.ker π) l →
      ∃ u ≠ 0, ∃ d, Der (φ.comp π) d ∧ (∀ a, d (j a) = 0) ∧ ∀ x, π x = 0 → d x = u * l x by
    obtain ⟨n, π, s, c⟩ := exists_pres g rs
    exact of_weak o rfl π s c (this _ _ π s c)
  intro Λ _ _ j π oπ c l hl
  let _ := π.toAlgebra
  let _ := (φ.comp π).toAlgebra
  let _ := ((algebraMap B κ).comp (φ.comp π)).toAlgebra
  have : IsScalarTower Λ B κ := .of_algebraMap_eq' rfl
  obtain ⟨R, _, _, f, ε, inj, ker, mul, el⟩ := exists_pushout (Λ := Λ) ((algebraMap B κ).comp φ) (fun _ => rfl)
    ⟨⟨fun x => algebraMap B κ (l x), fun x y => (congrArg _ (hl.add _ x.2 _ y.2)).trans (map_add ..)⟩, fun a x => (congrArg _ (hl.mul a _ x.2)).trans ((algebraMap B κ).map_mul ..)⟩
  obtain ⟨s, N, fg, mN, fs, sg⟩ := H Λ R j f ε.toAddMonoidHom oπ c ⟨f.commutes, oπ.forall.2 fun a => ⟨_, f.commutes a⟩, inj, ker, mul,
    fun h => (cont_of_onto (Λ := Λ) (o.comp oπ)).trans ⟨(·.map ε), .of_injective ε inj⟩⟩
  have fs (u) : f (s u) = u := fs u
  have fa (x) : f (algebraMap Λ R x) = π x := f.commutes x
  choose δ hδ using fun x => (ker (algebraMap Λ R x - s (π x))).1 (by rw [map_sub, fs, fa, sub_self])
  obtain ⟨u, u0, hu⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) (Submodule.FG.span (A := B)
    (Submodule.fg_of_fg_map_injective ε inj (((Submodule.fg_span_singleton 1).sup fg).of_le (Submodule.map_comap_le ε _))))
  choose d hd using fun x => show ∃ b, _ from hu (δ x) <| Submodule.subset_span <| Submodule.mem_comap.2 <| by
    rw [hδ]; exact Submodule.sub_mem_sup (Submodule.mem_span_singleton.2 ⟨x, (Algebra.algebraMap_eq_smul_one x).symm⟩) (mN _)
  have i := IsFractionRing.injective B κ
  refine ⟨u, nonZeroDivisors.ne_zero u0, d, ⟨fun x y => i ?_, fun x y => i ?_⟩, fun a => i ?_, fun x h => i ?_⟩
  · rw [map_add, hd, hd, hd, ← smul_add]
    exact congrArg _ (inj (by simp only [map_add, hδ]; abel))
  · simp only [map_add, map_mul, hd, mul_smul_comm, ← smul_add]
    have a := mul (algebraMap Λ R x) (δ y)
    have b := mul (s (π y)) (δ x)
    simp only [fs, fa, RingHom.comp_apply] at a b ⊢
    exact congrArg _ (inj (by simp only [map_add, ← a, ← b, hδ, map_mul]; ring))
  · rw [hd, show δ (j a) = 0 from inj (by simp [hδ, c, sg]), smul_zero, map_zero]
  · rw [hd, map_mul, Algebra.smul_def]
    exact congrArg _ (inj (.trans (by simp [hδ, h]) (el ⟨x, h⟩).symm))

end ArtinAllFields.EF.Smo
