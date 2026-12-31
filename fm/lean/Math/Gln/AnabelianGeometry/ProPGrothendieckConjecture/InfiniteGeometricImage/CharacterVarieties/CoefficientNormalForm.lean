import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule Module Multiplicative
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {D : DerivationFamily p h}
theorem exists_dr_proj_eq_klD : ∃ D : DerivationFamily p h, IsInvariantDerivation D ∧ ∀ i f, D (.proj i) f = onePlusXMulPderiv i f := by
  have k : ∀ i a, onePlusXMulPderiv i (th p a) = C (a i) * th p (h := h) a := fun i a => (DenseRange.piMap fun _ : Fin h => PadicInt.denseRange_natCast (p := p)).induction_on a
    (isClosed_eq ((continuous_onePlusXMulPderiv i).comp continuous_th) ((WithPiTopology.continuous_C.comp (continuous_apply i)).mul continuous_th)) fun n => by
      let S : AddSubmonoid (Fin h → ℤ_[p]) := ⟨⟨{a | onePlusXMulPderiv i (th p a) = C (a i) * th p a}, fun {a b} u v => by simp only [Set.mem_ofPred_eq] at *; rw [groupElement_add, onePlusXMulPderiv_mul, u, v, Pi.add_apply, map_add]; ring⟩, by simp [groupElement_zero, onePlusXMulPderiv]⟩
      rw [show Pi.map (fun _ => Nat.cast) n = ∑ i, n i • (Pi.single i 1 : Fin h → ℤ_[p]) from funext fun j => by simp [Finset.sum_apply, Pi.single_apply]]
      refine S.sum_mem fun j _ => S.nsmul_mem (show onePlusXMulPderiv i _ = _ from ?_) _
      by_cases q : j = i
      · simp [q, groupElement_single_eq_one_add_X, onePlusXMulPderiv]
      · simp [groupElement_single_eq_one_add_X, onePlusXMulPderiv, pderiv_X_of_ne q, Ne.symm q]
  obtain ⟨D, e⟩ : ∃ D : DerivationFamily p h, ∀ x f, D x f = ∑ i, C (x (Pi.single i 1)) * onePlusXMulPderiv i f := ⟨∑ i, (Dual.eval _ _ (Pi.single i 1)).smulRight ((1 + X i : padicIntMvPowerSeries p h) • pderiv (R := ℤ_[p]) i), fun x f => by
    let T : Derivation ℤ_[p] (padicIntMvPowerSeries p h) (padicIntMvPowerSeries p h) →+ padicIntMvPowerSeries p h := ⟨⟨(· f), rfl⟩, fun _ _ => rfl⟩
    rw [LinearMap.sum_apply]
    exact (map_sum T _ _).trans (Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _)⟩
  refine ⟨D, fun x => ⟨(continuous_finsetSum _ fun i _ => (continuous_onePlusXMulPderiv i).const_mul _).congr fun f => (e x f).symm, fun a => ?_⟩, fun i f => by simp [e, Pi.single_apply, apply_ite (C (σ := Fin h))]⟩
  simp only [e, k, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, smul_eq_C_mul]
  conv_rhs => rw [← Finset.univ_sum_single a, map_sum, Finset.univ_sum_single]
  exact congrArg (C · * _) (Finset.sum_congr rfl fun i _ => by rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one])
theorem eq_zero_of_constantCoeff_foldr_eq_zero (e : ∀ i f, D (.proj i) f = onePlusXMulPderiv i f) {f} (z : ∀ l : List _, constantCoeff (l.foldr (D ·) f) = 0) : f = 0 := MvPowerSeries.ext fun d => by
  induction hd : d.degree generalizing d f with
  | zero => rw [(Finsupp.degree_eq_zero_iff d).1 hd]; exact z []
  | succ n ih =>
  obtain ⟨i, m⟩ := Finsupp.ne_iff.1 (show d ≠ 0 by rintro rfl; simp at hd)
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + .single i 1 := ⟨_, (Finsupp.sub_add_single_one_cancel m).symm⟩
  obtain ⟨u, q⟩ := (isUnit_iff_constantCoeff (φ := (1 + X i : padicIntMvPowerSeries p h))).2 (by simp) |>.exists_left_inv
  have k : ∀ l : List _, constantCoeff (l.foldr (D ·) (onePlusXMulPderiv i f)) = 0 := fun l => by rw [← e]; exact (congrArg _ List.foldr_append).symm.trans (z (l ++ [.proj i]))
  have := ih (f := u * onePlusXMulPderiv i f) (fun l => by
    simpa [k] using (Ideal.span_le (I := RingHom.ker constantCoeff)).2 (by rintro _ ⟨l', -, -, rfl⟩; exact k l') (foldr_derivation_mul_sub_mem_ideal_span (D := D) u (onePlusXMulPderiv i f) l)) d (by simpa using hd)
  rw [onePlusXMulPderiv, ← mul_assoc, q, one_mul, coeff_pderiv] at this
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
variable (D) in
def jtL (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := ⟨⟨fun f => l.foldr (D ·) f, foldr_derivation_add l⟩, fun c f => l.rec rfl fun x l i => by simp_all⟩
theorem foldr_th_eq_prod_smul (d : IsInvariantDerivation D) (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) (a) : l.foldr (D ·) (th p a) = (l.map (· a)).prod • th p a := l.rec (by simp) fun x l i => by simp [i, (d x).2, smul_smul, mul_comm]
theorem continuous_addMonoidHom_ext_groupElement {S T : padicIntMvPowerSeries p h →+ ℂ_[p]} (s : Continuous S) (t : Continuous T) (e : ∀ a, S (th p a) = T (th p a)) (f) : S f = T f :=
  (eq_top_of_isClosed_of_groupElement_mem ⟨(S.eqLocus T).toAddSubmonoid, fun c f m => PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => S (c • f) = T (c • f)) c (by
    simp only [smul_eq_C_mul]; exact isClosed_eq (s.comp (WithPiTopology.continuous_C.mul continuous_const)) (t.comp (WithPiTopology.continuous_C.mul continuous_const))) fun n => by
      simp only [Nat.cast_smul_eq_nsmul, map_nsmul, show S f = T f from m]⟩ (isClosed_eq s t) e).ge (mem_top (x := f))
theorem exists_sum_th_mul_eq (n : ℕ) {φ : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h} (c : Continuous φ) (e : ∀ a, φ (th p a) = th p (p ^ n • a)) (f) : ∃ g : (Fin h → ZMod (p ^ n)) → _, ∑ q, th p (fun i => (q i).val) * φ (g q) = f := by
  have : CompactSpace (padicIntMvPowerSeries p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  let L : ((Fin h → ZMod (p ^ n)) → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := ⟨⟨fun g => ∑ q, th p (fun i => (q i).val) * φ (g q), by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum]⟩
  refine (eq_top_of_isClosed_of_groupElement_mem (LinearMap.range L) (isCompact_range (continuous_finsetSum _ fun q _ => (c.comp (continuous_apply q)).const_mul _)).isClosed fun a => ?_).ge (mem_top (x := f))
  choose b hb using fun i => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow n).le (show a i - (PadicInt.toZModPow n (a i)).val ∈ _ by simp [RingHom.mem_ker, -ZMod.natCast_val, ZMod.natCast_zmod_val]))
  refine ⟨Pi.single (fun i => PadicInt.toZModPow n (a i)) (th p b), (Finset.sum_eq_single _ (fun q _ n => by rw [Pi.single_eq_of_ne n, map_zero, mul_zero]) (by simp)).trans ?_⟩
  rw [Pi.single_eq_same, e, ← groupElement_add]
  exact congrArg _ (funext fun i => by simp [← hb, -ZMod.natCast_val])
theorem exists_coefficient_normal_form {J : Type} [Fintype J] (c : J → ℂ_[p]) (f : J → padicIntMvPowerSeries p h) : ∃ (k : ℕ) (β : Fin k → ℂ_[p]) (g : Fin k → padicIntMvPowerSeries p h), (∀ r : Fin k → ℤ_[p], ∑ b, β b * zC p (r b) = 0 → ∀ b, r b = 0) ∧
    ∀ T : padicIntMvPowerSeries p h →+ ℂ_[p], (∀ (r : ℤ_[p]) f, T (r • f) = zC p r * T f) → ∑ j, c j * T (f j) = ∑ b, β b * T (g b) := by
  let := (zC p).toModule
  have : IsTorsionFree ℤ_[p] ℂ_[p] := ⟨fun r u x y e => mul_left_cancel₀ ((map_ne_zero_iff _ padicInt_to_padicComplex_injective).2 u.ne_zero) e⟩
  have : Module.Finite ℤ_[p] (span ℤ_[p] (Set.range c)) := .span_of_finite _ (Set.finite_range _)
  let b := finBasis ℤ_[p] (span ℤ_[p] (Set.range c))
  refine ⟨_, fun i => b i, fun i => ∑ j, b.repr ⟨c j, subset_span ⟨j, rfl⟩⟩ i • f j, fun r e => Fintype.linearIndependent_iff.1 b.linearIndependent r (Subtype.ext ?_), fun T e => ?_⟩
  · rw [coe_sum]; exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans e
  simp only [map_sum, e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => (congrArg (· * _) ?_).trans (Finset.sum_mul _ _ _)
  exact (congrArg Subtype.val (b.sum_repr ⟨c j, subset_span ⟨j, rfl⟩⟩)).symm.trans ((coe_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end ProPGrothendieck.CharacterVariety
