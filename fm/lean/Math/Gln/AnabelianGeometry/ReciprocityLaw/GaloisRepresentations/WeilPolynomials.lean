import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField Filter Topology Matrix Polynomial

variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]

namespace Weil

theorem mem_roots_charpoly_iff {k : Type} [Field k] (A : Matrix (Fin N) (Fin N) k) (z : k) :
    z ∈ A.charpoly.roots ↔ ∃ x ≠ 0, A *ᵥ x = z • x := by
  rw [mem_roots A.charpoly_monic.ne_zero, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, diagonal_const_mulVec]

omit [NumberField K] in
theorem mem_roots_of_isQuotientMap {d : ℕ} {r : IntegralRep.Rep K ℓ N} {U : IntegralRep.Rep K ℓ d}
    {V π} (h : r.IsQuotientMap V U π) {σ : GaloisGroup K} {z : PadicAlgCl ℓ}
    (hz : z ∈ (U.mat σ).charpoly.roots) : z ∈ (r.mat σ).charpoly.roots := by
  rw [mem_roots_charpoly_iff] at hz ⊢
  by_contra! hr
  let f : V →ₗ[PadicAlgCl ℓ] V := ((r.mat σ).mulVecLin - z • LinearMap.id).restrict
    fun x hx => V.sub_mem (h.stable σ x hx) (V.smul_mem z hx)
  have hf : Function.Surjective f := LinearMap.surjective_of_injective <|
    (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext <| by_contra fun h0 =>
      hr x h0 (sub_eq_zero.1 (congrArg Subtype.val hx))
  let g := (U.mat σ).mulVecLin - z • LinearMap.id
  have hg : Function.Injective g := LinearMap.injective_iff_surjective.2 fun y => by
    obtain ⟨x, hx, rfl⟩ : y ∈ V.map π := h.onto ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := hf ⟨x, hx⟩
    obtain rfl : r.mat σ *ᵥ u.1 - z • u.1 = x := congrArg Subtype.val hu
    exact ⟨π u, by simp [g, h.comm σ u u.2]⟩
  obtain ⟨y, h0, hy⟩ := hz
  exact h0 (hg (by simp [g, hy]))

omit [NumberField K] in
theorem exists_mem_roots_factor {r : IntegralRep.Rep K ℓ N} (c : r.Series) {σ : GaloisGroup K}
    {z : PadicAlgCl ℓ} (hz : z ∈ (r.mat σ).charpoly.roots) :
    ∃ i, z ∈ ((c.factor i).mat σ).charpoly.roots := by
  simp only [mem_roots_charpoly_iff] at hz ⊢
  obtain ⟨x, h0, hx⟩ := hz
  obtain ⟨j, hj⟩ : ∃ j, x ∈ c.V j := ⟨Fin.last _, c.last ▸ Submodule.mem_top⟩
  induction j using Fin.induction with
  | zero => simp [c.first, h0] at hj
  | succ i ih =>
    obtain ⟨π, hπ, hker⟩ := c.quotient i
    by_cases h : π x = 0
    · exact ih (hker ▸ ⟨hj, h⟩)
    · exact ⟨i, π x, h, by rw [← hπ.comm σ x hj, hx, map_smul]⟩

theorem norm_of_isWeilInteger {q w : ℕ} {z : PadicAlgCl ℓ} (h : IntegralRep.IsWeilInteger q w z)
    (ι : PadicAlgCl ℓ →+* ℂ) : ‖ι z‖ = √(q : ℝ) ^ w := by
  rw [h.2 (ι z) (mem_aroots.2 ⟨minpoly.ne_zero h.1.tower_top, minpoly.aeval_algHom ℚ ι.toRatAlgHom z⟩),
    Real.rpow_div_two_eq_sqrt _ q.cast_nonneg, Real.rpow_natCast]

theorem aroots_eq_map (P : ℤ[X]) (ι : PadicAlgCl ℓ →+* ℂ) :
    P.aroots ℂ = (P.map (Int.castRingHom _)).roots.map ι := by
  rw [← (IsAlgClosed.splits _).roots_map, Polynomial.map_map, aroots_def,
    RingHom.ext_int (algebraMap ℤ ℂ) (ι.comp (Int.castRingHom _))]

theorem abs_nextCoeff_le {q : ℕ} {P : ℤ[X]} (h : IsWeilPolynomial q P) :
    |(P.nextCoeff : ℝ)| ≤ P.natDegree * √(q : ℝ) := by
  have hsum := (IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))).nextCoeff_eq_neg_sum_roots_of_monic
    (h.1.map _)
  rw [nextCoeff_map (RingHom.injective_int _), eq_intCast] at hsum
  rw [← Complex.norm_intCast, hsum, norm_neg]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr rfl h.2, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
    IsAlgClosed.card_roots_eq_natDegree, h.1.natDegree_map]

theorem naturalDensityOne_mono (hD : Step.Density) {S T : Set (Place K)} (hS : NaturalDensityOne S)
    (h : ∀ᶠ v in cofinite, v ∈ S → v ∈ T) : NaturalDensityOne T := by
  refine hD.natural K K S T hS (h.mono fun w hw ⟨v, hv, hvw⟩ => hw ?_)
  obtain rfl : v = w := IsDedekindDomain.HeightOneSpectrum.ext hvw.over
  exact hv

theorem nonempty_of_naturalDensityOne {S : Set (Place K)} (hS : NaturalDensityOne S) :
    S.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  simp [NaturalDensityOne] at hS

def HasWeilPolynomial (r : IntegralRep.Rep K ℓ N) (v : Place K) : Prop :=
  ∃ P, IsWeilPolynomial v.asIdeal.absNorm P ∧
    ∀ σ, IntegralRep.IsFrobenius v σ → (r.mat σ).charpoly = P.map (Int.castRingHom _)

theorem hasExponent (hD : Step.Density) {r : IntegralRep.Rep K ℓ N}
    (h : NaturalDensityOne {v | HasWeilPolynomial r v}) : r.HasExponent (1 / 2) := by
  refine ⟨N, naturalDensityOne_mono hD h (.of_forall fun v ⟨P, hP, hv⟩ σ hσ => ?_)⟩
  have hN : P.natDegree = N := by
    rw [← hP.1.natDegree_map (Int.castRingHom (PadicAlgCl ℓ)), ← hv σ hσ,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨-P.nextCoeff, ?_, ?_⟩
  · rw [trace_eq_neg_charpoly_nextCoeff, hv σ hσ, nextCoeff_map (RingHom.injective_int _),
      eq_intCast, Int.cast_neg]
  · rw [Int.cast_neg, abs_neg, ← Real.sqrt_eq_rpow, ← hN]
    exact abs_nextCoeff_le hP

theorem weight_eq_one (hB : IntegralRep.Basics K ℓ) {r : IntegralRep.Rep K ℓ N} {c : r.Series}
    {w : Fin c.r → ℕ} (hw : IntegralRep.IsPure c w) {v : Place K} (hv : r.IsGood v)
    (h : HasWeilPolynomial r v) (i : Fin c.r) : w i = 1 := by
  obtain ⟨ι⟩ := hB.embedding
  obtain ⟨σ, hσ⟩ := hB.frobenius v
  obtain ⟨P, hP, hPσ⟩ := h
  obtain ⟨π, hπ, -⟩ := c.quotient i
  obtain ⟨z, hz⟩ : ∃ z, z ∈ ((c.factor i).mat σ).charpoly.roots := by
    rw [← Multiset.card_pos_iff_exists_mem, IsAlgClosed.card_roots_eq_natDegree,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact (c.irreducible i).1
  have hq : 1 < √(v.asIdeal.absNorm : ℝ) := Real.lt_sqrt_of_sq_lt <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  refine (pow_right_inj₀ (zero_lt_one.trans hq) hq.ne').1 <|
    (norm_of_isWeilInteger (hw.weight i v σ hv hσ z hz) ι).symm.trans ?_
  rw [pow_one]
  refine hP.2 _ ?_
  rw [aroots_eq_map P ι, ← hPσ σ hσ]
  exact Multiset.mem_map_of_mem _ (mem_roots_of_isQuotientMap hπ hz)

theorem eventually_hasWeilPolynomial (h4 : IntegralRep.Main) (hD : Step.Density)
    {r : IntegralRep.Rep K ℓ N} (h : NaturalDensityOne {v | HasWeilPolynomial r v}) :
    ∀ᶠ v in cofinite, HasWeilPolynomial r v := by
  have hB := (h4 K ℓ).basics
  have hgood : ∀ᶠ v in cofinite, r.IsGood v := hB.good r
  obtain ⟨ι⟩ := hB.embedding
  obtain ⟨c⟩ := hB.series r
  obtain ⟨w, hw⟩ := (h4 K ℓ).purity N r ⟨_, hasExponent hD h⟩ c
  obtain ⟨v₀, hv₀, h₀⟩ : {v | r.IsGood v ∧ HasWeilPolynomial r v}.Nonempty :=
    nonempty_of_naturalDensityOne (naturalDensityOne_mono hD h (hgood.mono fun _ => And.intro))
  filter_upwards [hgood] with v hv
  obtain ⟨P, hP⟩ := hw.integral v hv
  obtain ⟨σ, hσ⟩ := hB.frobenius v
  refine ⟨P, ⟨monic_of_injective (RingHom.injective_int _) (hP σ hσ ▸ (r.mat σ).charpoly_monic), ?_⟩,
    hP⟩
  rw [aroots_eq_map P ι, ← hP σ hσ, Multiset.forall_mem_map_iff]
  intro z hz
  obtain ⟨i, hi⟩ := exists_mem_roots_factor c hz
  rw [norm_of_isWeilInteger (hw.weight i v σ hv hσ z hi) ι, weight_eq_one hB hw hv₀ h₀, pow_one,
    IntegralRep.norm]

theorem weilOfWeightOne {r : IntegralRep.Rep K ℓ N} (h : ∀ᶠ v in cofinite, HasWeilPolynomial r v) :
    AbelianCuspForms.WeilOfWeightOne r.toHom := by
  obtain ⟨P, hP⟩ := Filter.skolem.1 h
  refine ⟨ℚ, inferInstance, inferInstance, Rat.castHom _, fun v => (P v).map (Int.castRingHom _), ?_⟩
  filter_upwards [hP, r.unramified] with v hv hu
  refine ⟨fun 𝔓 h₁ h₂ σ => ⟨hu 𝔓 ⟨h₁, h₂⟩ σ, fun hσ => ?_⟩, fun c z hz => ?_⟩
  · rw [Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)]
    exact hv.2 σ ⟨𝔓, ⟨h₁, h₂⟩, hσ⟩
  · rw [Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)] at hz
    exact hv.1.2 z hz

end Weil

theorem abelianOfWeil (h4 : IntegralRep.Main) (h14 : AbelianIffWeil) (hD : Step.Density) :
    Step.AbelianOfWeil := by
  intro K _ _ ℓ N _ ρ S hu hS hP
  let r : IntegralRep.Rep K ℓ N := ⟨extend ρ, hu.mono fun v hv 𝔓 h𝔓 σ hσ =>
    Units.ext (by simp [matrixOver, hv σ ⟨𝔓, h𝔓.1, h𝔓.2, hσ⟩])⟩
  refine (h14 K ℓ N (extend ρ)).2 <| Weil.weilOfWeightOne (r := r) <|
    Weil.eventually_hasWeilPolynomial h4 hD <| Weil.naturalDensityOne_mono hD hS ?_
  filter_upwards [hP] with v hv hvS
  obtain ⟨P, hP, hρ⟩ := hv hvS
  refine ⟨P, hP, fun σ ⟨𝔓, h𝔓, hσ⟩ => (charpoly_map (ρ σ).val (algebraMap _ _)).trans ?_⟩
  rw [hρ σ ⟨𝔓, h𝔓.1, h𝔓.2, hσ⟩, Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
