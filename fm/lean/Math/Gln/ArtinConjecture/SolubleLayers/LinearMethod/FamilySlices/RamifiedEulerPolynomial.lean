import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.ToralPlaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.DeepGammaFactors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.NormRelationExpansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.PrincipalUnitPowers
noncomputable section
namespace ArtinSoluble.L.Cut
open Filter Topology Polynomial Ultra Fam
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A]

structure IsSumLim (ι : ℂ →+* ℂ_[p]) (L : LimitField p) (π : ℕ → Z.Form) (q : Marked p) (v : ℕ → QPlace) (t f : ℕ → GQ) {N : ℕ}
    (γ : ℕ → Fin N → GQ → ℂ_[p]) : Prop where
  prime : Place.ofSeq p v ∈ q.w.prime L
  conj : ∃ g ∈ L, ofSeq p t = g * q.τ * g⁻¹ ∧ ofSeq p f = g * q.φ * g⁻¹
  sum : ∀ᶠ m in NatHyperfilter, t m ∈ (v m).I ∧ Z.IsFrob (π m).G (v m) (f m) ∧ (π m).IsSumAt ι (v m) (γ m) ∧
    ∃ n, ∀ j, ∀ g ∈ (v m).I ⊓ (π m).G, γ m j g ^ p ^ n = 1

theorem IsSumLim.isTau {ι π q v t f N γ} (h : IsSumLim (N := N) ι L π q v t f γ) (hq : q.IsOver L) : (Place.ofSeq p v).IsTau L (ofSeq p t) := by
  obtain ⟨g, hg, e, -⟩ := h.conj
  obtain ⟨a, ha, ea⟩ := h.prime
  have ep {x} (h : x ∈ q.w.I) : eps p x = 1 := Place.eps_eq_one_of_mem_I hq.moving.not_mem_pPlaces h
  refine ⟨⟨Z.ofSeq_mem_I (h.sum.mono fun _ => And.left), e ▸ L.toSubgroup.mul_mem (mul_mem hg hq.isTau.1.2) (inv_mem hg)⟩, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = a * y * a⁻¹ := ⟨a⁻¹ * x * a, by group⟩
  rw [← ea] at hx ⊢
  have m := Place.conj_mem_I_smul.1 hx.1
  rw [Place.tame_smul, e, q.w.tame_conj _ (ep hq.isTau.1.1), q.w.tame_conj _ (ep m), Units.mul_left_dvd, Units.dvd_mul_left]
  exact hq.isTau.2 y ⟨m, (L.toSubgroup.mul_mem_cancel_left ha).1 ((L.toSubgroup.mul_mem_cancel_right (inv_mem ha)).1 hx.2)⟩

theorem exists_cofactor {σ : Type} (s : Finset σ) {P : ℕ → ℂ_[p][X]} {P₀ : (Ultra ℂ_[p])[X]} (h : ∀ i, HasLim (fun m => (P m).coeff i) (P₀.coeff i))
    (a : ℕ → σ → ℂ_[p]) (b : ∀ j, ∀ᶠ m in NatHyperfilter, ‖a m j‖ ≤ 1) : ∃ Q : (Ultra ℂ_[p])[X], (∀ i, ‖Q.coeff i‖ ≤ 1) ∧
      ∀ i, HasLim (fun m => (P m * ∏ j ∈ s, (1 - C (a m j) * X)).coeff i) ((P₀ * Q).coeff i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, fun i => by rw [coeff_one]; split_ifs <;> simp, by simpa using h⟩
  | cons j s n ih =>
    obtain ⟨Q, le, lim⟩ := ih
    obtain ⟨z, hz⟩ := exists_hasLim (b j)
    have k {R : Type} [CommRing R] (z : R) (Q : R[X]) (i) : ((1 - C z * X) * Q).coeff i = Q.coeff i - z * (X * Q).coeff i := by
      rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul]
    refine ⟨(1 - C z * X) * Q, fun i => ?_, fun i => ?_⟩
    · rw [k, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le i) ?_)
      rw [norm_neg, norm_mul]
      exact mul_le_one₀ (hz.norm_le (b j)) (norm_nonneg _) (by cases i <;> simp [le])
    · simp only [Finset.prod_cons, mul_left_comm (P _), mul_left_comm P₀, k]
      refine (lim i).sub (hz.mul ?_)
      cases i with
      | zero => simpa only [coeff_X_mul_zero, map_zero] using HasLim.const (0 : ℂ_[p])
      | succ i => simpa only [coeff_X_mul] using lim i

end ArtinSoluble.L.Cut
