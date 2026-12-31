import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionPlaces.ResidueFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace ComapCoprimePartFixed

open AffineCurveCorrespondences

variable {K : Type} [Field K]

theorem comap_top (F : IntermediateField K (HE.Cl K)) :
    (⊤ : ValuationSubring (HE.Cl K)).comap (algebraMap F (HE.Cl K)) = ⊤ := by
  ext x; simp

theorem comap_ne_top (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    w.comap (algebraMap F (HE.Cl K)) ≠ ⊤ := by
  have : Algebra.IsIntegral K (HE.Cl K) := inferInstance
  have : Algebra.IsIntegral F (HE.Cl K) := Algebra.IsIntegral.tower_top K
  exact comap_ne_top_of_isIntegral w hw

theorem val_keep (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) (hg : ∀ a, g a ∈ w ↔ a ∈ w) (x : HE.Cl K)
    (hx : w.valuation x < 1) : w.valuation (g x) < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have h1 : g x ≠ 0 := by simpa using h0
  rw [valuation_lt_one_iff_inv_not_mem _ h0] at hx
  rw [valuation_lt_one_iff_inv_not_mem _ h1, ← map_inv₀, hg]
  exact hx

theorem inert_nn (p l : ℕ) (X : Cv K) {w : ValuationSubring (HE.Cl K)} (hw : Gd X.F X.S w) {i : HE.GK K}
    (hi : i ∈ X.G) (hI : HE.InertAt i w) : i ∈ GeometricProLKernelSet p l X :=
  fun _ _ _ _ hU _ => hU w hw i hi hI

theorem fr_mul_inert (p : ℕ) {g i : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hg : HE.Fr p g w n)
    (hi : HE.InertAt i w) : HE.Fr p (g * i) w n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.2.1, hi.1]
  · rw [AlgEquiv.mul_apply]
    have he : g (i a) - a ^ p ^ n = g (i a - a) + (g a - a ^ p ^ n) := by rw [map_sub]; ring
    rw [he]
    exact Valuation.map_add_lt _ (val_keep g w hg.2.1 _ (hi.2 a ha)) (hg.2.2 a ha)

theorem mem_act (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (a : HE.Cl K) :
    a ∈ HE.act σ w ↔ σ⁻¹ a ∈ w := Iff.rfl

theorem val_act (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (x : HE.Cl K) :
    (HE.act σ w).valuation x < 1 ↔ w.valuation (σ⁻¹ x) < 1 :=
  valuation_comap_ringHom_lt_one_iff _ w x

theorem inert_conj (σ : HE.GK K) {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hi : HE.InertAt i w) :
    HE.InertAt (σ * i * σ⁻¹) (HE.act σ w) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply, hi.1]
  · rw [val_act, map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply]
    exact hi.2 _ ha

theorem fr_conj (p : ℕ) (σ : HE.GK K) {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hg : HE.Fr p g w n) :
    HE.Fr p (σ * g * σ⁻¹) (HE.act σ w) n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply, hg.2.1]
  · rw [val_act, map_sub, map_pow, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply]
    exact hg.2.2 _ ha

theorem frob_exists (p : ℕ) [Fact p.Prime] {ka : Type} [Field ka] [Finite ka] [CharP K p] [Algebra ka K]
    (hK : B.IsFunField ka K) (X : Cv K) (a : ℕ) (hX : X.IsAdmissibleCurve p a)
    (hcj : ∀ w₁ w₂ : ValuationSubring (HE.Cl K), w₁.comap (algebraMap X.F (HE.Cl K)) = w₂.comap (algebraMap X.F (HE.Cl K)) →
      ∃ h ∈ X.G, HE.act h w₁ = w₂)
    (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) : ∃ g ∈ X.G, ∃ n, HE.Fr p g w n := by
  have hv := comap_ne_top X.F w hw
  obtain ⟨hfin, w₀, hw₀, g₀, hg1, hg2⟩ := exists_place_over_and_frobenius_element p hK X hX.1 _ hv
  haveI := hfin
  obtain ⟨k, hk⟩ := card_constants_intermediateField p X.F a hX.2.2.1 hX.2.2.2.1 (w.comap (algebraMap X.F (HE.Cl K)))
  have hk1 : 1 ≤ a * k := by
    rcases Nat.eq_zero_or_pos (a * k) with h0 | h0
    · have : 1 < Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap X.F (HE.Cl K)))) := Finite.one_lt_card
      rw [hk, h0, pow_zero] at this; omega
    · exact h0
  obtain ⟨h, hh, hact⟩ := hcj w₀ w hw₀
  refine ⟨h * g₀.1 * h⁻¹, X.G.mul_mem (X.G.mul_mem hh g₀.2) (X.G.inv_mem hh), a * k, ?_⟩
  rw [← hact]
  apply fr_conj
  refine ⟨hk1, hg1, fun b hb => ?_⟩
  rw [← hk]
  exact hg2 b hb

theorem deg_one (p : ℕ) [Fact p.Prime] (Y : Cv K) (a : ℕ) (ha : 1 ≤ a) {w : ValuationSubring (HE.Cl K)} {g : HE.GK K}
    (hg : g ∈ Y.G) (hFr : HE.Fr p g w a) (d : ℕ) (h1 : 1 ≤ d)
    (hd : Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap Y.F (HE.Cl K)))) = p ^ (a * d)) : d = 1 := by
  classical
  set v := w.comap (algebraMap Y.F (HE.Cl K))
  have hp := (Fact.out : p.Prime)
  have hpos : 0 < Nat.card (IsLocalRing.ResidueField v) := by rw [hd]; exact pow_pos hp.pos _
  have : Finite (IsLocalRing.ResidueField v) := (Nat.card_pos_iff.1 hpos).2
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField v)
  have hroot : ∀ r : IsLocalRing.ResidueField v, r ^ p ^ a = r := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx : (x : Y.F) ∈ v := x.2
    have hfix : g ((x : Y.F) : HE.Cl K) = ((x : Y.F) : HE.Cl K) := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (x : Y.F).2
    have h2 := hFr.2.2 ((x : Y.F) : HE.Cl K) hx
    rw [hfix] at h2
    have h3 : v.valuation ((x : Y.F) - (x : Y.F) ^ p ^ a) < 1 := by
      rw [valuation_comap_ringHom_lt_one_iff]
      simpa using h2
    have h4 : x - x ^ p ^ a ∈ IsLocalRing.maximalIdeal v := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using h3
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact h4
  have hq : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  have hne : (Polynomial.X ^ p ^ a - Polynomial.X : Polynomial (IsLocalRing.ResidueField v)) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ hq
  have hsub : (Finset.univ : Finset (IsLocalRing.ResidueField v)) ⊆
      (Polynomial.X ^ p ^ a - Polynomial.X : Polynomial (IsLocalRing.ResidueField v)).roots.toFinset := by
    intro r _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [hroot r]
  have hcard : Nat.card (IsLocalRing.ResidueField v) ≤ p ^ a := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    refine (Polynomial.card_roots' _).trans ?_
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), Polynomial.natDegree_X_pow]
  rw [hd] at hcard
  have : a * d ≤ a := (Nat.pow_le_pow_iff_right hp.one_lt).1 (by simpa using hcard)
  have : d ≤ 1 := by
    by_contra hc
    have : a * 2 ≤ a * d := Nat.mul_le_mul_left a (by omega)
    omega
  omega

theorem fin_order (X : Cv K) (hX : FiniteDimensional K X.F) {M : Type} [CommGroup M] (τ : X.G →* M)
    (hτ : IsOpen (τ.ker : Set X.G)) : ∃ n, 1 ≤ n ∧ ∀ g, τ g ^ n = 1 := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace X.G :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed X.F).isCompact
  have : Finite (X.G ⧸ τ.ker) := Subgroup.quotient_finite_of_isOpen τ.ker hτ
  refine ⟨τ.ker.index, Nat.one_le_iff_ne_zero.2 (Subgroup.index_ne_zero_of_finite), fun g => ?_⟩
  rw [← map_pow]
  exact Subgroup.pow_index_mem τ.ker g

theorem coprime_part (p : ℕ) (hp : p.Prime) (k : Type) [Field k] [CharP k p] (M : ℕ) (hM : 1 ≤ M) :
    ∃ m, 1 ≤ m ∧ Nat.Coprime p m ∧ ∀ c : k, c ^ M = 1 → c ^ m = 1 := by
  refine ⟨ordCompl[p] M, ?_, Nat.coprime_ordCompl hp (by omega), fun c hc => ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.pos_of_ne_zero (by
      intro h0; have := Nat.ordProj_mul_ordCompl_eq_self M p; rw [h0, mul_zero] at this; omega)).ne'
  · haveI : Fact p.Prime := ⟨hp⟩
    have h1 : (c ^ ordCompl[p] M) ^ p ^ (M.factorization p) = 1 := by
      rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]; exact hc
    apply iterateFrobenius_inj k p (M.factorization p)
    rw [iterateFrobenius_def, iterateFrobenius_def, h1, one_pow]

theorem pow_fix (m : ℕ) {k : Type} [Monoid k] (c : k) (hc : c ^ m = 1) (n : ℕ) (hn : n ≡ 1 [MOD m]) :
    c ^ n = c := by
  have key : ∀ t, c ^ t = c ^ (t % m) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t m, pow_add, pow_mul, hc, one_pow, one_mul]
  rw [key n, hn, ← key 1, pow_one]

end ComapCoprimePartFixed
end G
end PadicSections
