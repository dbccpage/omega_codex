import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeResidue
set_option autoImplicit false
open scoped Classical
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.JG
noncomputable section
namespace ArtinGaloisProofs.ResidualConjugacy

theorem jac_norm {p : ℕ} [Fact p.Prime] {E : Cf p} {o : OE E} (h : o ∈ Ring.jacobson (OE E)) : ‖(o : Ql p)‖ < 1 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at h; exact LocalLiftingRing.mem_lam.1 h

theorem pow_norm {p : ℕ} [Fact p.Prime] {E : Cf p} (ϖ : OE E) (hϖ : ∀ o : OE E, ‖(o : Ql p)‖ < 1 → ϖ ∣ o) (N : ℕ) :
    ∀ o ∈ Ring.jacobson (OE E) ^ N, ‖(o : Ql p)‖ ≤ ‖(ϖ : Ql p)‖ ^ N := by
  have h1 : Ring.jacobson (OE E) ≤ Ideal.span {ϖ} := fun o ho => Ideal.mem_span_singleton.2 (hϖ o (jac_norm ho))
  intro o ho
  have := Ideal.pow_right_mono h1 N ho
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  obtain ⟨y, rfl⟩ := this
  have hy : ‖(y : Ql p)‖ ≤ 1 := y.2.2
  push_cast
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hy

theorem gal_le {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem norm_ultralimit_entry_sub_le (U : At) (g : ℕ → G) (hg : g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F))
    (ht : ArtinSoluble.ulim g ∈ Gal (U.Δ.d2.k ⊔ U.Δ.d9.F)) (j : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b,
      ‖(((U.r₀ (ArtinSoluble.ulim g)).val a b : OE U.S.E) : Ql U.B.p) - (((U.r₀ (g n)).val a b : OE U.S.E) : Ql U.B.p)‖ ≤
        ((U.B.p : ℝ)⁻¹) ^ j := by
  set t := ArtinSoluble.ulim g with htdef
  obtain ⟨-, ⟨ϖ, h1, h2⟩, -⟩ := LocalLiftingRing.oEx U.B.p U.S.E U.S.fd
  have hp : (0:ℝ) < ((U.B.p : ℝ)⁻¹) ^ j := by
    have : (0:ℝ) < (U.B.p : ℝ) := by exact_mod_cast (Fact.out : U.B.p.Prime).pos
    positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp h1
  obtain ⟨V, hV, hVr⟩ := U.hAt.l0.cont N
  have hF : U.S.F = U.Δ.d9.F := U.hAt.F
  have htF : t ∈ Gal U.S.F := by rw [hF]; exact gal_le le_sup_right ht
  have htE : t ∈ Gal U.Δ.d2.E := gal_le (le_sup_left.trans le_sup_left) (gal_le le_sup_left ht)
  have htδ : t U.S.δ = U.S.δ := by
    rw [U.hAt.δ]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 htE _ (IntermediateField.mem_adjoin_simple_self _ _)
  have e1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), t⁻¹ * g n ∈ V := by
    have h3 : Tendsto (fun n => t⁻¹ * g n) (hyperfilter ℕ : Filter ℕ) (nhds (t⁻¹ * t)) :=
      (ArtinSoluble.tendsto_ultralimit g).const_mul t⁻¹
    rw [inv_mul_cancel] at h3
    exact h3 hV
  filter_upwards [e1, hg] with n hn hgn
  have hb : t⁻¹ * g n ∈ Gal U.S.F := mul_mem (inv_mem htF) (gal_le le_sup_left hgn)
  have hhom := U.hAt.l0.hom t htF (t⁻¹ * g n) hb
  rw [mul_inv_cancel_left, chi, if_pos htδ, th, if_pos rfl] at hhom
  have hm := hVr (t⁻¹ * g n) hn hb
  intro a b
  have hX : ((U.r₀ (g n)).val a b - (U.r₀ t).val a b) ∈ Ring.jacobson (OE U.S.E) ^ N := by
    have : (U.r₀ (g n)).val a b - (U.r₀ t).val a b = ((U.r₀ t).val * ((U.r₀ (t⁻¹ * g n)).val - 1)) a b := by
      rw [hhom, Units.val_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    rw [this, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hm k b)
  rw [← norm_neg, neg_sub]
  have e2 : (((U.r₀ (g n)).val a b : OE U.S.E) : Ql U.B.p) - (((U.r₀ t).val a b : OE U.S.E) : Ql U.B.p) =
      (((U.r₀ (g n)).val a b - (U.r₀ t).val a b : OE U.S.E) : Ql U.B.p) := by push_cast; rfl
  rw [e2]
  exact (pow_norm ϖ h2 N _ hX).trans hN.le

end ArtinGaloisProofs.ResidualConjugacy
