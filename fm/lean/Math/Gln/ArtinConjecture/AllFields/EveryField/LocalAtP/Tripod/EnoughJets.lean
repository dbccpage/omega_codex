import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Normalisation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.VerticalConstants.Derivations
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function TensorProduct
variable {p : ℕ} [Fact p.Prime] {O U P σ : Type} [CommRing O] [CommRing U] [CommRing P] [Algebra O U] [Algebra O P] {E : Scal O}

theorem exists_factor {κ B : Type} [Field κ] [CommRing B] [Algebra κ B] [Module.Finite κ B] (r : B →ₐ[κ] κ) :
    ∃ (R : ArtinLocalAlgebra κ) (f : B →ₐ[κ] R), (∀ a, R.r (f a) = r a) ∧ ∀ t, f t = 0 → ∃ u, r u ≠ 0 ∧ u * t = 0 := by
  have := RingHom.ker_isPrime r
  have := IsArtinianRing.of_finite κ B
  let f := Algebra.algHom κ B (Localization.AtPrime (RingHom.ker r))
  have := Module.Finite.of_surjective f.toLinearMap (IsArtinianRing.localization_surjective (RingHom.ker r).primeCompl _)
  have u (m : (RingHom.ker r).primeCompl) : IsUnit (r m) := Ne.isUnit m.2
  exact ⟨⟨Localization.AtPrime (RingHom.ker r), IsLocalization.liftAlgHom u⟩, f, IsLocalization.lift_eq (g := r.toRingHom) u,
    fun t z => let ⟨u, e⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker r).primeCompl (Localization.AtPrime (RingHom.ker r)) t).1 z; ⟨u, u.2, e⟩⟩

theorem exists_base_change {κ : Type} [Field κ] [IsDomain P] [Algebra P κ] [FaithfulSMul P κ] [Algebra P U] [Module.Finite P U] (z : U →ₐ[P] κ) {t : U}
    (h : ∀ u, u * t = 0 → z u = 0) : ∃ (R : ArtinLocalAlgebra κ) (f : U →+* R), (∀ a, R.r (f a) = z a) ∧ (∀ a, f (algebraMap P U a) = algebraMap κ R (algebraMap P κ a)) ∧ f t ≠ 0 := by
  have : Module.Flat P κ := let := FractionRing.liftAlgebra P κ; .trans P (FractionRing P) κ
  obtain ⟨R, f, r, k⟩ := exists_factor (Algebra.TensorProduct.lift (.id κ κ) z fun _ _ => .all ..)
  refine ⟨R, f.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, by simp [r],
    fun a => (congrArg f (Algebra.TensorProduct.includeRight.commutes a)).trans (f.commutes (algebraMap P κ a)), fun e => ?_⟩
  obtain ⟨u, n, e⟩ := k (1 ⊗ₜ t) e
  have m (u : κ ⊗[P] U) : (LinearMap.mulRight P t).lTensor κ u = u * 1 ⊗ₜ t := by
    induction u with
    | zero => simp
    | tmul => simp
    | add a b x y => rw [map_add, x, y, add_mul]
  obtain ⟨v, rfl⟩ := (Module.Flat.lTensor_exact κ (LinearMap.mulRight P t).exact_subtype_ker_map u).1 ((m u).trans e)
  apply n; clear n e
  induction v with
  | zero => simp
  | tmul a b => simp [h b b.2]
  | add a b x y => rw [map_add, map_add, x, y, add_zero]

theorem enough_finite [IsDomain P] (j : P →ₐ[O] U) (fin : j.Finite) (z : U →ₐ[O] E.Λ) (inj : Injective (z.comp j)) {t : U} (h : ∀ u, u * t = 0 → z u = 0) :
    ∃ (R : _) (x : Tay E U R), x.pt = z ∧ x.f t ≠ 0 := by
  let := j.toRingHom.toAlgebra
  let := ((algebraMap E.Λ E.κ).comp (z.comp j).toRingHom).toAlgebra
  have : FaithfulSMul P E.κ := (faithfulSMul_iff_algebraMap_injective ..).2 ((FaithfulSMul.algebraMap_injective E.Λ E.κ).comp inj)
  have : Module.Finite P U := fin
  obtain ⟨R, f, r, c, n⟩ := exists_base_change (P := P) (t := t) ⟨(algebraMap E.Λ E.κ).comp z.toRingHom, fun _ => rfl⟩ fun u e => by simp [h u e]
  have c (a) : f (j a) = algebraMap _ _ (z (j a)) := c a
  obtain ⟨s, sp⟩ := fin
  refine ⟨R, ⟨⟨f, fun o => show f _ = _ by rw [← j.commutes, c, j.commutes, z.commutes]; rfl⟩, z, r, ?_⟩, rfl, n⟩
  refine ⟨_, Submodule.fg_span (s.finite_toSet.image f), fun a => show f a ∈ _ from ?_⟩
  obtain ⟨b, -, rfl⟩ := Submodule.mem_span_finset.1 (sp.ge (Submodule.mem_top (x := a)))
  rw [map_sum]
  refine Submodule.sum_mem _ fun i m => show f (j (b i) * i) ∈ _ from ?_
  rw [map_mul, c, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ m))

open Ideal.Quotient in
theorem enough_of_noether [IsDomain P] [IsNoetherianRing U] (j : P →ₐ[O] U) (z : U →ₐ[O] E.Λ) (fin : ((mkₐ O (RingHom.ker z)).comp j).Finite)
    (inj : Injective (z.comp j)) {t : U} (h : ∀ u, u * t = 0 → z u = 0) : ∃ (R : _) (x : Tay E U R), x.pt = z ∧ x.f t ≠ 0 := by
  have q := RingHom.ker_isPrime z
  have g := LocalRingUniversalProperty.germ_bot q
  obtain ⟨k, n⟩ : ∃ k : ℕ, t ∉ sat (RingHom.ker z ^ k) (RingHom.ker z) := by
    simp only [← g.mem_map bot_le, Ideal.map_pow, g.max, ← not_forall, ← Ideal.mem_iInf]
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top, Ideal.mem_bot, g.ker, mem_sat q]
    exact fun ⟨u, n, e⟩ => n (h u e)
  have l : RingHom.ker z ^ (k + 1) ≤ RingHom.ker z := Ideal.pow_le_self k.succ_ne_zero
  have : ((mkₐ O (RingHom.ker z ^ (k + 1))).comp j).Finite := by
    let := j.toRingHom.toAlgebra
    have : Module.Finite P (U ⧸ RingHom.ker z) := fin
    refine RingHom.finite_algebraMap.2 (Module.finite_of_surjective_of_ker_le_nilradical (factorₐ P l) (factor_surjective l) (fun a m => ?_) (IsNoetherian.noetherian _))
    obtain ⟨a, rfl⟩ := mk_surjective a
    exact ⟨k + 1, (map_pow ..).symm.trans (eq_zero_iff_mem.2 (Ideal.pow_mem_pow (eq_zero_iff_mem.1 m) _))⟩
  obtain ⟨R, x, e, n⟩ := enough_finite _ this (liftₐ _ z l) inj (t := Ideal.Quotient.mk _ t) (mk_surjective.forall.2 fun u e => by_contra fun c =>
    n ((mem_sat q).2 ⟨u, c, Ideal.pow_le_pow_right k.le_succ (eq_zero_iff_mem.1 e)⟩))
  exact ⟨R, x.comp (mkₐ O _), by rw [Tay.comp_pt, e]; rfl, n⟩

variable (p) [IsScal p O]
include p
theorem exists_jet_ne_zero_of_isCNL [IsCNL U] (res : VerticalConstants.Res O U) (z : U →ₐ[O] E.Λ) {t : U} (h : ∀ u, u * t = 0 → z u = 0) : ∃ (R : _) (x : Tay E U R), x.pt = z ∧ x.f t ≠ 0 := by
  have := RingHom.ker_isPrime z
  have := ((algebraMap E.Λ E.κ).comp (Ideal.kerLiftAlg z).toRingHom).charZero
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := RingHom.ker z))
  obtain ⟨n, f, fin, inj, m⟩ := (res.map _ (Ideal.Quotient.mkₐ_surjective O (RingHom.ker z))).noether p
  choose x hx using fun i => Ideal.Quotient.mk_surjective (f (.X i))
  obtain ⟨j, hj⟩ := exists_eval (R := O) (maximalIdeal U) x fun i u => m i (hx i ▸ u.map _)
  obtain rfl : f = (Ideal.Quotient.mkₐ O _).comp j := SerAux.alg_ext _ m (by simp [hj, hx])
  exact enough_of_noether j z fin ((Ideal.kerLiftAlg_injective z).comp inj) h

open Ideal.Quotient in
theorem enough_res [IsLocalRing U] (res : VerticalConstants.Res O U) {I : Ideal U} (_ : IsCNL (_ ⧸ I)) (z : U →ₐ[O] E.Λ) (l : I ≤ RingHom.ker z) {t} (n : t ∉ sat I (RingHom.ker z)) :
    ∃ (R : _) (x : Tay E U R), x.pt = z ∧ I ≤ x.ker ∧ x.f t ≠ 0 := by
  obtain ⟨R, x, e, n⟩ := exists_jet_ne_zero_of_isCNL p (res.map _ (mkₐ_surjective O I)) (liftₐ _ z l) (t := Ideal.Quotient.mk _ t) (mk_surjective.forall.2 fun u e => by_contra fun c =>
    n ((mem_sat (RingHom.ker_isPrime z)).2 ⟨u, c, eq_zero_iff_mem.1 e⟩))
  exact ⟨R, x.comp (mkₐ O _), by rw [Tay.comp_pt, e]; rfl, fun a m => (congrArg x.f (eq_zero_iff_mem.2 m)).trans (map_zero _), n⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
