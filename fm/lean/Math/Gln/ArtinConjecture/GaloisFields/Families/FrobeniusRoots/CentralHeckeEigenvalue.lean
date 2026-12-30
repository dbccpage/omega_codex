import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Defs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Induction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.SatakeNormalisation

set_option autoImplicit false

open scoped Classical NumberField
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

theorem norm_prod_const (s : Multiset ℂ) {r : ℝ} (h : ∀ z ∈ s, ‖z‖ = r) : ‖s.prod‖ = r ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s),
      ih fun z hz => h z (Multiset.mem_cons_of_mem hz), Multiset.card_cons, pow_succ']

theorem esymm_top (s : Multiset ℂ) : s.esymm s.card = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem cen_abs {F : Type} [Field F] [NumberField F] {n : ℕ} (v : RamanujanSelberg.Pl F) {ψ : RamanujanSelberg.G F n → ℂ} {b : Multiset ℂ}
    (hbd : ∃ C, ∀ g, ‖ψ g‖ ≤ C) (hne : ψ ≠ 0) (hs : RamanujanSelberg.Sat v ψ b) : ‖b.prod‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.WeakTransferDataEquality.exists_unif v
  obtain ⟨hcard, hk, heig⟩ := hs
  set c := b.prod
  set z := RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)
  have hz : ∀ g, ψ (g * z) = c * ψ g := fun g => by
    have := heig ϖ hϖ n le_rfl g
    rw [ArtinGaloisProofs.WeakTransferDataEquality.hecke_top hk] at this
    rw [this, Nat.sub_self, mul_zero, pow_zero, one_mul, ← hcard, esymm_top]
  have hzm : ∀ m : ℕ, ∀ g, ψ (g * z ^ m) = c ^ m * ψ g := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro g; rw [pow_succ, ← mul_assoc, hz, ih, pow_succ, mul_comm (c ^ m) c, mul_assoc]
  have hzi : ∀ m : ℕ, ∀ g, ψ g = c ^ m * ψ (g * z⁻¹ ^ m) := fun m g => by
    rw [← hzm m, mul_assoc, inv_pow, inv_mul_cancel, mul_one]
  obtain ⟨C, hC⟩ := hbd
  obtain ⟨g0, hg0⟩ : ∃ g, ψ g ≠ 0 := by
    by_contra h; exact hne (funext fun g => by_contra fun hg => h ⟨g, hg⟩)
  have hpos : 0 < ‖ψ g0‖ := norm_pos_iff.2 hg0
  have hCpos : 0 < C := lt_of_lt_of_le hpos (hC g0)
  have hle : ‖c‖ ≤ 1 := by
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖ψ g0‖) h
    have := hC (g0 * z ^ m)
    rw [hzm, norm_mul, norm_pow] at this
    rw [div_lt_iff₀ hpos] at hm
    linarith
  have hge : 1 ≤ ‖c‖ := by
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hpos hCpos) h
    have e := congrArg norm (hzi m g0)
    rw [norm_mul, norm_pow] at e
    have h2 : ‖c‖ ^ m * ‖ψ (g0 * z⁻¹ ^ m)‖ ≤ ‖c‖ ^ m * C :=
      mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)
    rw [lt_div_iff₀ hCpos] at hm
    linarith
  exact le_antisymm hle hge

theorem unitAt : UnitAt := by
  intro F _ _ Sm v a hsat habs
  obtain ⟨b, hb, ha⟩ := hsat
  have hsph : ∀ i, ArtinGalois.Aut.Sph (Sm.f i).φ := fun i => by
    obtain ⟨ψ, hψ, hne, -⟩ := hb i
    by_contra h
    have hbot : ArtinGalois.Aut.SatakeSpan (Sm.f i).φ = ⊥ := by
      unfold ArtinGalois.Aut.SatakeSpan
      simp [h]
    rw [hbot, Submodule.mem_bot] at hψ
    exact hne hψ
  refine ⟨fun i => ?_, hsph⟩
  obtain ⟨ψ, hψ, hne, hs⟩ := hb i
  have hprod := cen_abs v (ArtinGaloisProofs.B3span.bounded_of_mem_spanOfForm hψ) hne hs
  have hq : 1 < RamanujanSelberg.q v := ArtinGaloisProofs.StepWeightsRepresentation.q_gt_one v
  have hq0 : 0 < RamanujanSelberg.q v := zero_lt_one.trans hq
  have hmem : ∀ z ∈ b i, ‖z‖ = RamanujanSelberg.q v ^ Sm.x i := fun z hz => by
    have hm : z * ((RamanujanSelberg.q v ^ (-Sm.x i) : ℝ) : ℂ) ∈ a := by
      rw [ha]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩
    have h1 := habs _ hm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _),
      Real.rpow_neg hq0.le] at h1
    have hx : 0 < RamanujanSelberg.q v ^ Sm.x i := Real.rpow_pos_of_pos hq0 _
    field_simp at h1
    exact h1
  rw [norm_prod_const _ hmem, hs.1] at hprod
  have hn : (Sm.f i).n ≠ 0 := (Sm.f i).pos.ne'
  have h1 := (pow_eq_one_iff_of_nonneg (Real.rpow_nonneg hq0.le _) hn).1 hprod
  have := Real.logb_rpow hq0 hq.ne' (x := Sm.x i)
  rw [h1, Real.logb_one] at this
  exact this.symm

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
