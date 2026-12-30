import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.WeilDeligneFrobenius
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CharacterPeriod
noncomputable section
namespace ArtinSoluble.P.Slope
open scoped TensorProduct
open PadicHodge EichlerShimuraIwahori.CyclotomicPeriodFrobenius EichlerShimuraIwahori.RankOneUnitPeriod
variable {p : ℕ} [hp : Fact p.Prime] {H H' : Subgroup (Γ p)} {α β : LRep p 1} {f : ℕ} {c d : Qp p}

def chr (α : LRep p 1) (g : Γ p) : (Qp p)ˣ := Matrix.GeneralLinearGroup.det (α g)
theorem val_chr (g) : (chr α g : Qp p) = (α g).val 0 0 := Matrix.det_fin_one _

theorem isChar (h : IsRepL H α) : IsChar H (chr α) :=
  ⟨fun a ha b hb => by simp only [chr, h.2.1 a ha b hb, map_mul], continuous_id.matrix_det.comp_continuousOn h.2.2⟩

theorem isCrys (h : Crys H α) : IsCrys H (ofChar (chr α)) :=
  ⟨1, α, ⟨.singleton _ _, fun g _ => by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, ofChar, twist, val_chr]⟩, h⟩

theorem norm_eq (ra : IsRepL H α) (rb : IsRepL H β) (ha : HasUnitPeriodEigenvalue H α f c) (hb : HasUnitPeriodEigenvalue H β f d) (l : H' ≤ H)
    (o : IsOpen (H' : Set (Γ p))) (h : ¬ Generic H' (ofChar (chr α / chr β))) : ‖c‖ * ‖(p : Qp p)‖ ^ f = ‖d‖ := by
  obtain ⟨b, b0, bφ, bσ⟩ := exists_period (LinearMap.ringLmapEquivSelf (Qp p) (Qp p) (Qp p))
    (χ := fun g => epsL g * (chr α / chr β) g⁻¹) (fun g u => by
      rw [mul_smul]; exact LinearMap.ext fun x => congrArg ((epsL g : Qp p) * ·) (u.map_smul ((chr α / chr β) g⁻¹ : Qp p) x)) (not_not.1 h)
  obtain ⟨m, hm⟩ := SemistableCompatibility.LocalGlobalCompatOfFlag.exists_residueDegree_of_isOpen EichlerShimuraIwahori.rDw o
  obtain ⟨u, uσ, uφ⟩ := hasUnitPeriodEigenvalue_pow ha m
  obtain ⟨w, wσ, wφ⟩ := hasUnitPeriodEigenvalue_pow hb m
  have inv : ∀ {α}, IsRepL H α → ∀ g ∈ H, chr α g⁻¹ = (chr α g)⁻¹ := fun {α} r g hg =>
    (MonoidHom.mk' (fun g : H => chr α g) fun a b => (isChar r).1 _ a.2 _ b.2).map_inv ⟨g, hg⟩
  obtain ⟨x, hx⟩ := w.isUnit.dvd (a := b * u.1 * cyclotomicPeriodBcris)
  have xφ := (EichlerShimuraIwahori.fixPhi p H' m o hm).1 x fun g hg => w.isUnit.mul_left_cancel <| by
    have h1 := congrArg (algClosureTensorMap (σB g)) hx
    rw [map_mul, map_mul, map_mul, lt_sig] at h1
    have h2 : (epsL g * (chr α / chr β) g⁻¹ : Qp p) * (α g).val 0 0 = epsL g * (β g).val 0 0 := by
      simp [← val_chr, inv ra g (l hg), inv rb g (l hg)]; field_simp
    replace h2 := congrArg (algebraMap _ (Qp p ⊗[ℤ_[p]] Bcris p)) h2
    rw [map_mul, map_mul _ _ ((β g).val 0 0)] at h2
    have alg : ∀ {R : Type} [CommRing R] {b u t w x b' u' w' x' k a c e : R}, b * u * t = w * x → b' * u' * (e * t) = w' * x' →
        k * a = e * c → k * b' = b → a * u' = u → c * w' = w → w * x' = w * x := by
      rintro R _ b u t w x b' u' w' x' k a c e h0 h1 h2 rfl rfl rfl
      linear_combination h0 - c * h1 - b' * u' * t * h2
    exact alg hx h1 h2 ((Algebra.smul_def ..).symm.trans (bσ g hg)) (uσ g (l hg)) (wσ g (l hg))
  have tφ : ∀ n : ℕ, (coeffTensorMap (Qp p) (φB (p := p)))^[n] cyclotomicPeriodBcris = cyclotomicPeriodBcris * algebraMap (Qp p) _ (p ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, lt_phi, iter_mul, iter_alg, ih, pow_succ, map_mul]; ring
  have e := congrArg (coeffTensorMap (Qp p) (φB (p := p)))^[f * m] hx
  rw [iter_mul, iter_mul, iter_mul, uφ, wφ, tφ, (Function.IsPeriodicPt.const_mul xφ f).eq,
    Function.iterate_fixed (f := coeffTensorMap (Qp p) (φB (p := p))) bφ] at e
  have : c ^ m * p ^ (f * m) = d ^ m := smul_left_injective (Qp p) (m := b * u.1 * cyclotomicPeriodBcris)
    (mt lt_unit.mul_left_eq_zero.1 (mt u.mul_left_eq_zero.1 b0)) (by
      simp only [Algebra.smul_def, map_mul]; linear_combination e - algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) (d ^ m) * hx)
  exact (pow_left_inj₀ (by positivity) (by positivity) hm.1.ne').1 (by simpa [mul_pow, pow_mul] using congrArg norm this)

theorem alwaysGeneric {A : Type} [AddCommGroup A] [Fintype A] {deg : Γ p → A} (sj : Function.Surjective deg)
    (mul : ∀ s t, deg (s * t) = deg s + deg t) (h0 : ∀ s ∈ H, deg s = 0) {a b : A → ℤ} (ca : Crys H α) (cb : Crys H β)
    (ha : ∀ s, HasHT H α s {a (deg s)}) (hb : ∀ s, HasHT H β s {b (deg s)}) (ne : ∑ τ, (a τ + 1 - b τ) ≠ 0) :
    AlwaysGeneric H (ofChar (chr α / chr β)) := fun H' l o => by_contra fun h => by
  obtain ⟨f, hf⟩ := SemistableCompatibility.LocalGlobalCompatOfFlag.exists_residueDegree_of_isOpen EichlerShimuraIwahori.rDw ca.1.1
  obtain ⟨K, _, rfl⟩ := (PadicHodge.trans p).fixed H ca.1.1
  let r : Γ p → K →ₐ[ℚ_[p]] Qp p := fun γ => γ.toAlgHom.comp K.val
  have rs : Function.Surjective r := fun τ => ⟨.ofBijective (τ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _),
    AlgHom.ext (τ.liftNormal_commutes (Qp p))⟩
  obtain ⟨D, rfl⟩ := (Function.factorsThrough_iff (f := r) deg).1 fun s t e => by
    rw [← mul_inv_cancel_left s t, mul, h0 (s⁻¹ * t) fun x => s.symm_apply_eq.2 (AlgHom.congr_fun e x).symm, add_zero]
  have key : ∀ {α : LRep p 1}, Crys K.fixingSubgroup α → ∃ c, EichlerShimuraIwahori.HasFrobeniusMatrix K.fixingSubgroup α f (Matrix.scalar _ c) := fun h => by
    obtain ⟨M, hM⟩ := (EichlerShimuraIwahori.laws_holds p).ex _ _ _ f hf h
    exact ⟨M 0 0, by convert hM; ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩
  obtain ⟨c, hc⟩ := key ca
  obtain ⟨d, hd⟩ := key cb
  have e := EichlerShimuraIwahori.slope1T p K β f d (fun τ => b (D τ)) hf cb hd hb
  have p0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (NeZero.ne _)
  rw [← norm_eq ca.1 cb.1 (hasFrobeniusMatrix_scalar_iff.1 hc) (hasFrobeniusMatrix_scalar_iff.1 hd) l o h, mul_pow, EichlerShimuraIwahori.slope1T p K α f c (fun τ => a (D τ)) hf ca hc ha,
    ← pow_mul, ← zpow_natCast, ← zpow_add₀ p0.ne', zpow_right_inj₀ p0 (by
      rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap']; exact Padic.norm_p_lt_one.ne),
    Nat.cast_mul, ← mul_add, mul_right_inj' (Nat.cast_ne_zero.2 hf.1.ne')] at e
  have mean : ∀ k : A → ℤ, ∑ τ, k (D τ) = 0 → ∑ n, k n = 0 := fun k hk => by
    have : ∑ n, ∑ τ, k (n + D τ) = 0 := Fintype.sum_eq_zero _ (sj.forall.2 fun s =>
      (Fintype.sum_bijective (s.toAlgHom.comp ·) (Finite.injective_iff_bijective.1 fun _ _ e =>
        AlgHom.ext fun x => s.injective (AlgHom.congr_fun e x)) _ _ (rs.forall.2 fun t => congrArg k (mul s t).symm)).trans hk)
    rw [Finset.sum_comm] at this
    simpa [fun m => show ∑ n, k (n + m) = _ from Equiv.sum_comp (.addRight m) k, Module.finrank_pos.ne'] using this
  exact ne (mean _ (by simp [Finset.sum_add_distrib, e]))

end ArtinSoluble.P.Slope
