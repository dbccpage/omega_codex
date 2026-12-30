import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.GradedModule
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section fin
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem finite_integers_quotient_prime_pow (m : ℕ) : Finite (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ m}) := by
  obtain ⟨hfin, ⟨ϖ, h1, h2⟩, hnoeth, -, -⟩ := LocalLiftingRing.oEx p S.E S.fd
  have hker : RingHom.ker (rs S.E) = IsLocalRing.maximalIdeal (OE S.E) := by
    ext o; rw [RingHom.mem_ker, LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃, LocalLiftingRing.mem_lam]
  have : Finite (OE S.E ⧸ IsLocalRing.maximalIdeal (OE S.E)) := by
    rw [← hker]; exact Finite.of_equiv _ (RingHom.quotientKerEquivRange (rs S.E)).symm.toEquiv
  have hfg : (IsLocalRing.maximalIdeal (OE S.E)).FG := (isNoetherianRing_iff.1 hnoeth).noetherian _
  have hp0 : (0 : ℝ) < ‖((p : OE S.E) : Ql p)‖ ^ m := by
    refine pow_pos (norm_pos_iff.2 ?_) _
    simpa using (LocalLiftingRing.l_ne (l := p))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp0 h1
  have hle : IsLocalRing.maximalIdeal (OE S.E) ^ n ≤ Ideal.span {(p : OE S.E) ^ m} := by
    have h3 : IsLocalRing.maximalIdeal (OE S.E) ≤ Ideal.span {ϖ} := fun o ho =>
      Ideal.mem_span_singleton.2 (h2 o (LocalLiftingRing.mem_lam.1 ho))
    refine (Ideal.pow_right_mono h3 n).trans ?_
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    refine LocalLiftingRing.dvd_of_norm ?_ ?_
    · simpa using pow_ne_zero m (LocalLiftingRing.l_ne (l := p))
    · simpa [norm_pow] using hn.le
  have := Ideal.finite_quotient_pow hfg n
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

theorem finM (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟)) : Finite (GradedQuotientModule S 𝔟) := by
  have := LocalLiftingRing.noethO S.fd
  have : IsNoetherian (OE S.E) (S.B.R ⧸ 𝔟) := isNoetherian_of_isNoetherianRing_of_finite _ _
  let N' : Submodule (OE S.E) (S.B.R ⧸ 𝔟) :=
    Submodule.map (Ideal.Quotient.mkₐ (OE S.E) 𝔟).toLinearMap (S.𝔞.restrictScalars (OE S.E))
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian N'
  have hgen : ∀ y ∈ s, ∃ a ∈ S.𝔞, Ideal.Quotient.mk 𝔟 a = y := by
    intro y hy
    have : y ∈ N' := hs ▸ Submodule.subset_span hy
    obtain ⟨a, ha, e⟩ := this
    exact ⟨a, ha, e⟩
  choose! av hav1 hav2 using hgen
  have := finite_integers_quotient_prime_pow S S.m
  let g : (s → OE S.E ⧸ Ideal.span {(p : OE S.E) ^ S.m}) → GradedQuotientModule S 𝔟 := fun v =>
    ∑ y : s, (algebraMap (OE S.E) S.B.R (v y).out) • Submodule.Quotient.mk ⟨av y, hav1 y y.2⟩
  refine Finite.of_surjective g fun x => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hmem : Ideal.Quotient.mk 𝔟 a ∈ N' := ⟨a, ha, rfl⟩
  rw [← hs] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 hmem
  refine ⟨fun y => Ideal.Quotient.mk _ (c y), ?_⟩
  simp only [g]
  have key : ∀ y : s, (algebraMap (OE S.E) S.B.R (Ideal.Quotient.mk (Ideal.span {(p : OE S.E) ^ S.m}) (c y)).out) •
      (Submodule.Quotient.mk ⟨av y, hav1 y y.2⟩ : GradedQuotientModule S 𝔟) =
      (algebraMap (OE S.E) S.B.R (c y)) • Submodule.Quotient.mk ⟨av y, hav1 y y.2⟩ := by
    intro y
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1
      (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {(p : OE S.E) ^ S.m}) (c y))))
    rw [sub_eq_iff_eq_add.1 ht.symm, map_add, add_smul, add_eq_right]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show _ ∈ FiltrationIdeal₂ S 𝔟 S.m
    simp only [SetLike.val_smul, smul_eq_mul, map_mul, map_pow, map_natCast]
    refine Ideal.mem_sup_right (mem_powMulIdeal_iff.2 ⟨algebraMap (OE S.E) S.B.R t * av y, Ideal.mul_mem_left _ _ (hav1 y y.2), by
      rw [Submodule.subtype_apply, Submodule.coe_smul, smul_eq_mul]; ring⟩)
  simp only [key]
  have h𝔟 : a - ∑ y : s, algebraMap (OE S.E) S.B.R (c y) * av y ∈ 𝔟 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hc]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, hav2 y y.2, Algebra.smul_def]; rfl
  have e1 : ∑ y : s, (algebraMap (OE S.E) S.B.R (c y)) •
      (Submodule.Quotient.mk ⟨av y, hav1 y y.2⟩ : GradedQuotientModule S 𝔟) =
      Submodule.Quotient.mk (∑ y : s, (algebraMap (OE S.E) S.B.R (c y)) • (⟨av y, hav1 y y.2⟩ : S.𝔞)) := by
    simp only [← Submodule.mkQ_apply]
    rw [map_sum]; exact Finset.sum_congr rfl fun y _ => (map_smul _ _ _).symm
  rw [e1, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  show _ ∈ FiltrationIdeal₂ S 𝔟 S.m
  refine Ideal.mem_sup_left ?_
  convert h𝔟 using 1
  simp [Algebra.smul_def]

end fin
end ArtinGaloisProofs.LiftingIterationStep
