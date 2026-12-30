import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Laurent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.MeasureCoefficientBound.WeakSum
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology IsLocalRing
open scoped ArtinAllFields.EF.Op.Weak

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] (E : Edge p G)
  (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  (i : ArtinSoluble.L.Fam.LaurentCoefficients.Idx G)

theorem co_T_pow {R S : Type} [CommRing R] [CommRing S] {I : Ideal R} {T : R} [IsLocalRing S] {j : S →+* R}
    (K : Bdry.Coord I T j) (M : ℕ) (a : R) : ∀ n < (M : ℤ), K.co n (T ^ M * a) = 0 := by
  induction M with
  | zero => exact fun n h => K.co_neg h _
  | succ M ih =>
    intro n h
    rw [pow_succ', mul_assoc, ← sub_add_cancel n 1, K.co_T_mul, ih _ (by omega)]

theorem laurentCoeff_mem_maximalIdeal_pow_near_zero (k : ℕ) : ∃ e j : ℕ, ∀ x ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I A) (E.T A) e j,
    ArtinSoluble.L.Fam.LaurentCoefficients.cf A E i x ∈ maximalIdeal A ^ k := by
  obtain ⟨N, hN⟩ := ArtinSoluble.L.Fam.LaurentCoefficients.exists_cf_mem_maximalIdeal_pow A E i k
  have hc := ArtinAllFields.EF.Op.Weak.continuous_map (Λ := A) (Λ' := A) E.isHom_top (RingHom.id A)
  have ht := hc.tendsto 0
  rw [map_zero] at ht
  obtain ⟨⟨e, j⟩, -, hej⟩ := (ArtinAllFields.EF.Op.Weak.hasBasis_zero.tendsto_iff ArtinAllFields.EF.Op.Weak.hasBasis_zero).1 ht
    (N, i.n.toNat + 1) trivial
  refine ⟨e, j, fun x hx => hN x ?_⟩
  obtain ⟨r, hr⟩ := hej x hx
  set K := E.top.coord A rfl
  have h1 := K.coeff_mem hr i.n
  rw [map_sub] at h1
  have h2 : K.coeff i.n (algebraMap _ _ ((E.top.T A) ^ (i.n.toNat + 1) * r)) = 0 := by
    have := K.coeff_term i.n ((E.top.T A) ^ (i.n.toNat + 1) * r) 0
    rw [pow_zero, mul_one] at this
    rw [this, Nat.cast_zero, add_zero]
    exact co_T_pow K _ r i.n (by omega)
  rwa [h2, sub_zero] at h1

omit hp in
include hG in
theorem finite_quot (U : OpenSubgroup G) : Finite (G ⧸ U.toSubgroup) :=
  Subgroup.quotient_finite_of_isOpen _ U.isOpen

theorem isCts_laurentCoeff : IsCts (ArtinSoluble.L.Fam.LaurentCoefficients.cf A E i) := by
  intro e
  refine ⟨(ArtinSoluble.L.Fam.LaurentCoefficients.eventually_cf_mem_maximalIdeal_pow A E i e).exists, fun x => ?_⟩
  obtain ⟨U, hU⟩ := (ArtinSoluble.L.Fam.LaurentCoefficients.cf_sub_riemannSum_mem A E i x e).exists
  refine ⟨U, fun a ha => ?_⟩
  have := finite_quot U
  let _ : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  have hz : Iwasawa.proj U a = 0 := by
    have := (Iwasawa.ker_proj (p := p) (A := A) U).ge ha
    exact this
  simpa [hz] using hU a

omit hG in
theorem z2_dvd (K : ℕ) : ∃ e : ℕ, ∀ a ∈ maximalIdeal (Z2 p) ^ e, (p : Z2 p) ^ K ∣ a := by
  open Vec.CoefficientExtension₂ in
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Z2 p)
  have hp0 : (p : Z2 p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp0 hϖ
  refine ⟨n * K, fun a ha => ?_⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at ha
  exact ((hn.pow_pow (n := K)).dvd.trans (by rw [← pow_mul, mul_comm])).trans ha

end ThetaMeasures.MeasureCoefficientBound.WeakSum
