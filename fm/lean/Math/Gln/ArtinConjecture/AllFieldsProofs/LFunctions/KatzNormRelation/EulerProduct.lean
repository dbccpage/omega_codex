import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.Statement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.PartialIdeles
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.UniformiserValueBounds
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Euler
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzNormEulerProduct

variable {K : Type} [Field K] [NumberField K]

theorem multipliable_inv_one_sub {J : Type} {c : J → ℂ} (h : Summable fun v => ‖c v‖) :
    Multipliable fun v => (1 - c v)⁻¹ := by
  have small : ∀ᶠ v in cofinite, ‖c v‖ ≤ 1 / 2 := h.tendsto_cofinite_zero.eventually (eventually_le_nhds (by norm_num))
  have hf : Summable fun v => ‖(1 - c v)⁻¹ - 1‖ := by
    refine .of_norm_bounded_eventually (h.mul_left 2) (small.mono fun v hv => ?_)
    have lo : 1 / 2 ≤ ‖1 - c v‖ := by
      have := norm_sub_norm_le (1 : ℂ) (c v)
      rw [norm_one] at this; linarith
    have ne : 1 - c v ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [norm_norm, show (1 - c v)⁻¹ - 1 = c v * (1 - c v)⁻¹ by field_simp; ring, norm_mul, norm_inv, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) lo
  simpa using multipliable_one_add_of_summable hf

theorem tprod_split (f : FinitePlaceType K → ℂ) (S : Set (FinitePlaceType K)) {w : FinitePlaceType K} (hw : w ∉ S)
    (h : Multipliable fun v : {v : FinitePlaceType K // v ∉ insert w S} => f v) :
    ∏' v : {v : FinitePlaceType K // v ∉ S}, f v = f w * ∏' v : {v : FinitePlaceType K // v ∉ insert w S}, f v := by
  have h1 := (hasProd_subtype_iff_mulIndicator (f := f) (s := {v | v ∉ insert w S})).1 h.hasProd
  have h2 : HasProd (({w} : Set (FinitePlaceType K)).mulIndicator f) (f w) := by
    convert hasProd_single (L := SummationFilter.unconditional (FinitePlaceType K)) w
      (f := ({w} : Set (FinitePlaceType K)).mulIndicator f) fun v ne => Set.mulIndicator_of_notMem (s := {w}) ne f using 1
    simp
  have := h2.mul h1
  refine HasProd.tprod_eq ((hasProd_subtype_iff_mulIndicator (f := f) (s := {v | v ∉ S})).2 ?_)
  convert this using 1
  funext v
  by_cases e : v = w
  · subst e; simp [hw]
  · by_cases m : v ∈ S <;> simp [e, m]

variable {p : ℕ} [Fact p.Prime]

theorem frob_comp {S : Set (FinitePlaceType K)} {w : FinitePlaceType K} (π : Gal K (insert w S) →* Gal K S)
    (hπ : ∀ y, π (cls K _ y) = cls K S y) (χ : Gal K S →* ℂ_[p]ˣ) (v : FinitePlaceType K) :
    frob (insert w S) (χ.comp π) v = frob S χ v := by
  simp only [frob, MonoidHom.comp_apply, hπ]

theorem smAt_insert_comp (ι : ℂ →+* ℂ_[p]) {S : Set (FinitePlaceType K)} {w : FinitePlaceType K} (π : Gal K (insert w S) →* Gal K S)
    (hπ : ∀ y, π (cls K _ y) = cls K S y) (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (v : FinitePlaceType K) :
    smoothCharacterAt ι (insert w S) (χ.comp π) k v = smoothCharacterAt ι S χ k v := by
  funext x
  simp only [smoothCharacterAt, sm, MonoidHom.comp_apply, hπ]

end ArtinAllFieldsLemmas.KatzNormEulerProduct

open ArtinAllFieldsLemmas.KatzNormEulerProduct in
theorem ArtinAllFieldsProofs.Z.A.headEuler_holds : ArtinAllFieldsProofs.Z.A.HeadEuler := by
  unfold ArtinAllFieldsProofs.Z.A.HeadEuler
  intro p _ ι E _ _ ιE _ K _ _ _ S hS w hw π hπ y hy χ k hc hcrit
  have hπ' : ∀ y, π.toMonoidHom (cls K (insert w S) y) = cls K S y := hπ
  obtain ⟨D, C, C1, hb⟩ := exists_value_bound ι hS.finite (prime_mem ι E ιE hS) hc hcrit.1
  refine ⟨⟨?_, hcrit.2⟩, (hb w hw y hy).1, ?_⟩
  · obtain ⟨n, hn⟩ := hcrit.1
    refine ⟨n, fun z hz => ?_⟩
    rw [MonoidHom.comp_apply, hπ']
    exact hn z hz
  refine (tendsto_comap.eventually (eventually_gt_atTop ((D : ℝ) + C + 2))).mono fun s hs => ?_
  let a : FinitePlaceType K → ℂ := fun v => ArtinAllFieldsProofs.Z.inv ι (frob S χ v) * (nrm K v : ℂ) ^ (-s)
  have N2 (v : FinitePlaceType K) : (2 : ℝ) ≤ nrm K v := by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have bound (v : FinitePlaceType K) (hv : v ∉ S) : ‖a v‖ ≤ C * ((nrm K v : ℝ) ^ (s.re - D))⁻¹ := by
    obtain ⟨z, hz⟩ := exists_unif v
    rw [norm_mul, frob_eq χ hv hz, Complex.norm_natCast_cpow_of_pos (Nat.cast_pos.1 (zero_lt_two.trans_le (N2 v))),
      ← Real.rpow_neg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (hb v hv z hz).2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_two.trans_le (N2 v))]
    simp [Complex.neg_re]; ring_nf; simp
  have hsum : Summable fun v : {v : FinitePlaceType K // v ∉ S} => ‖a v‖ := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => bound v.1 v.2) ?_
    exact ((ArtinSoluble.C.Zeta.HeckeSeries₂.summable_ideal K (s := s.re - D) (by linarith)).comp_injective
      (i := fun v : {v : FinitePlaceType K // v ∉ S} => v.1.asIdeal) fun u v e => Subtype.ext (HeightOneSpectrum.ext e)).mul_left C
  have hmul : Multipliable fun v : {v : FinitePlaceType K // v ∉ insert w S} => (1 - a v)⁻¹ := by
    refine multipliable_inv_one_sub ?_
    exact hsum.comp_injective (i := fun v : {v : FinitePlaceType K // v ∉ insert w S} => (⟨v.1, fun m => v.2 (Or.inr m)⟩ : {v : FinitePlaceType K // v ∉ S}))
      fun u v e => Subtype.ext (congrArg (fun x : {v : FinitePlaceType K // v ∉ S} => x.1) e)
  have lt1 : ‖a w‖ < 1 := by
    refine (bound w hw).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos (zero_lt_two.trans_le (N2 w)) _)]
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, C ≤ n ∧ (n : ℝ) ≤ s.re - D :=
      ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans C1)]⟩
    calc C < (2 : ℝ) ^ n := hn1.trans_lt (by exact_mod_cast Nat.lt_two_pow_self (n := n))
      _ ≤ (nrm K w : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (N2 w) n
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (N2 w)) hn2
  have ne : 1 - a w ≠ 0 := fun e => by
    rw [← sub_eq_zero.1 e, norm_one] at lt1
    exact lt_irrefl _ lt1
  have eqw : ArtinAllFieldsProofs.Z.inv ι (χ (cls K S y)) = ArtinAllFieldsProofs.Z.inv ι (frob S χ w) := by rw [frob_eq χ hw hy]
  have eL : PartialLFunction₂ ι (insert w S) (χ.comp π.toMonoidHom) s = ∏' v : {v : FinitePlaceType K // v ∉ insert w S}, (1 - a v)⁻¹ :=
    tprod_congr fun v => by rw [frob_comp _ hπ']
  have eS : PartialLFunction₂ ι S χ s = ∏' v : {v : FinitePlaceType K // v ∉ S}, (1 - a v)⁻¹ := rfl
  simp only [bracket, smAt_insert_comp ι π.toMonoidHom hπ', eL, eS]
  rw [tprod_split (fun v => (1 - a v)⁻¹) S hw hmul, eqw]
  show _ = (1 - a w) * _
  rw [← mul_assoc, mul_inv_cancel_left₀ ne]
