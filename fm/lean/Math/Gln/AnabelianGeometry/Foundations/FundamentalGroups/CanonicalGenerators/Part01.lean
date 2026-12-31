import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.ProcyclicQuotient
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.WildTriviality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Powers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.ValuationDichotomy

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalInertiaGenerator

open B FrattiniFrame

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def endo (σ : towerGaloisGroup₂ k L A l S) : AddMonoid.End (twT k L A l S) := σ.toRingEquiv.toAddEquiv.toAddMonoidHom

theorem endo_apply (σ : towerGaloisGroup₂ k L A l S) (y : twT k L A l S) : endo σ y = σ y := rfl

theorem endo_pow (σ : towerGaloisGroup₂ k L A l S) (n : ℕ) (y : twT k L A l S) :
    (endo σ ^ n) y = (σ ^ n) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]; rfl

theorem fix_of_mk {J : ℕ} {a g : towerGaloisGroup₂ k L A l S}
    (h : QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) a = QuotientGroup.mk' _ g)
    {y : twT k L A l S} (hy : y ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J)) :
    a y = g y := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at h
  have := (IntermediateField.mem_fixedField_iff _ y).1 hy _ h
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
  have h2 := congrArg a this
  rw [AlgEquiv.apply_symm_apply] at h2
  exact h2.symm

theorem maps_fixed {J : ℕ} (σ : towerGaloisGroup₂ k L A l S) {y : twT k L A l S}
    (hy : y ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J)) :
    σ y ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) := by
  rw [IntermediateField.mem_fixedField_iff] at hy ⊢
  intro g hg
  have h1 : σ⁻¹ * g * σ ∈ frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J := by
    have := (frattiniSeries_normal (towerGaloisGroup₂ k L A l S) l J).conj_mem g hg σ⁻¹
    simpa using this
  have := hy _ h1
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
  calc g (σ y) = σ (σ⁻¹ (g (σ y))) := by rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    _ = σ y := by rw [this]

theorem exists_mk_eq_mk_pow_of_canonicalGenerator (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z) (W : towerPlace k L A l S)
    {c : towerGaloisGroup₂ k L A l S} (hc : twCan z W c) (b J : ℕ) {si : towerGaloisGroup₂ k L A l S}
    (hsi : IsCanonicalGeneratorAtLevel l b (z b) W si) :
    ∃ β : ℕ, QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) si =
      QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) c ^ (1 + l ^ b * β) := by
  obtain ⟨hk0, hL, -, -, hl, hlk⟩ := id hb
  have hl0 : l ≠ 0 := hl.ne_zero
  have := (galois_towerGroup_isProL k L A l S hb).1
  have hcl := (canonical_inertia_generators k L A l S hb z hz W).2 c hc
  have hsiC : si ∈ (Subgroup.zpowers c).topologicalClosure := by rw [← hcl]; exact hsi.1
  obtain ⟨n0, hn0⟩ := FrattiniPowerClosed.mk_mem (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) (FrattiniPowerClosed.isClosed_frattini_term _ l J)
    (pow_pos hl.pos J) (FrattiniPowerClosed.pow_pow_mem_frattini _ l J c) hsiC
  have hcJ : QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) c ^ (l ^ J) = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact FrattiniPowerClosed.pow_pow_mem_frattini _ l J c
  obtain ⟨n, hn⟩ : ∃ n, n0 + l ^ J = n + 1 := ⟨n0 + l ^ J - 1, by
    have := Nat.one_le_pow J l hl.pos; omega⟩
  have hmk : QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) si =
      QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) (c ^ (n + 1)) := by
    rw [map_pow, hn0, ← hn, pow_add, hcJ, mul_one]
  have hfix : ∀ y ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J),
      si y = (c ^ (n + 1)) y := fun y hy => fix_of_mk hmk hy
  have hV := UniformizerRootLayer.below_eq hb W
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k L hL).2.1 (UniformizerRootLayer.below hb W)
  have hzb0 : z b ≠ 0 := (hz b).1.ne_zero (pow_ne_zero _ hl0)
  have key : ∀ y ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J), y ≠ 0 →
      ∀ m : ℤ, W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-m)) = 1 →
      (z b) ^ m = (z b) ^ (m * ((n + 1 : ℕ) : ℤ)) := by
    intro y hyM hy m hv
    have h1 := hsi.2 _ hV t ht m y hy hv
    have h2 := StabilizerPowerConstants.valuation_pow_smul_div_sub_pow_lt_one W c hc.1 hy (StabilizerPowerConstants.const_unit W hzb0 m)
      (StabilizerPowerConstants.const_fix c (z b) m) (hc.2 _ hV t ht b m y hy hv) (n + 1)
    rw [hfix y hyM] at h1
    have h3 := valuation_sub_lt_one_trans₃ W.1 (valuation_sub_lt_one_symm₃ W.1 h1) h2
    rw [← zpow_natCast, ← zpow_mul, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀] at h3
    exact const_eq_of_valuation_sub_lt_one₇ W.1 (fun c => W.2.2 c) h3
  by_cases hR : ∃ y0 ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J), y0 ≠ 0 ∧
      W.1.valuation y0 ^ (l ^ b) = W.1.valuation (algebraMap L (twT k L A l S) t)
  · obtain ⟨y0, hy0M, hy00, hy0v⟩ := hR
    have ht0 : W.1.valuation (algebraMap L (twT k L A l S) t) ≠ 0 := by
      rw [← hy0v]; exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hy00)
    have hv : W.1.valuation (y0 ^ (l ^ b) * algebraMap L _ t ^ (-(1 : ℤ))) = 1 := by
      rw [map_mul, map_pow, map_zpow₀, hy0v, zpow_neg, zpow_one, mul_inv_cancel₀ ht0]
    have h4 := key y0 hy0M hy00 1 hv
    rw [one_mul, zpow_one, zpow_natCast] at h4
    have hof : IsOfFinOrder (z b) :=
      isOfFinOrder_iff_pow_eq_one.2 ⟨l ^ b, pow_pos hl.pos b, (hz b).1.pow_eq_one⟩
    have h4' : z b ^ 1 = z b ^ (n + 1) := by rw [pow_one]; exact h4
    have h5 := (hof.pow_eq_pow_iff_modEq (n := 1) (m := n + 1)).1 h4'
    rw [← (hz b).1.eq_orderOf] at h5
    obtain ⟨β, hβ⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n + 1)).1 h5
    refine ⟨β, ?_⟩
    rw [hmk, map_pow]
    congr 1
    omega
  · refine ⟨0, ?_⟩
    have hw := WildInertiaLayer.wild W.1 (endo (c ^ n))
      (IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J)).toSubalgebra.toSubring.toAddSubgroup
      (fun y hy => maps_fixed (c ^ n) hy) ?_ (l ^ J) ?_ ?_
    · have hmem : c ^ n ∈ (IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J)).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have := hw x hx
        rwa [endo_apply] at this
      rw [InfiniteGalois.fixingSubgroup_fixedField ⟨frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J, FrattiniPowerClosed.isClosed_frattini_term _ l J⟩] at hmem
      have hmem' : c ^ n ∈ frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J := hmem
      have h1 : QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) (c ^ n) = 1 := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hmem'
      rw [hmk, pow_succ, map_mul, h1, one_mul]
      simp
    · intro y hy hy0
      rw [endo_apply]
      rcases LayerCanonicalDichotomy.valuation_pow_dichotomy hb W _ hV ht _ b hy hy0 with ⟨m, hm⟩ | hR'
      · have hk := key y hy hy0 m hm
        have h2 := StabilizerPowerConstants.valuation_pow_smul_div_sub_pow_lt_one W c hc.1 hy0 (StabilizerPowerConstants.const_unit W hzb0 m)
          (StabilizerPowerConstants.const_fix c (z b) m) (hc.2 _ hV t ht b m y hy0 hm) n
        have hz1 : (z b) ^ (m * (n : ℤ)) = 1 := by
          have e : m * ((n + 1 : ℕ) : ℤ) = m * (n : ℤ) + m := by push_cast; ring
          rw [e, zpow_add₀ hzb0] at hk
          have := hk.symm
          rwa [mul_eq_right₀ (zpow_ne_zero _ hzb0)] at this
        have hζ : (algebraMap L (twT k L A l S) (algebraMap k L (z b)) ^ m) ^ n = 1 := by
          rw [← zpow_natCast, ← zpow_mul, ← map_zpow₀, ← map_zpow₀, hz1, map_one, map_one]
        rw [hζ] at h2
        have hvy : W.1.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
        have e2 : (c ^ n) y - y = y * ((c ^ n) y / y - 1) := by field_simp
        rw [e2, map_mul]
        calc _ < W.1.valuation y * 1 := mul_lt_mul_of_pos_left h2 (zero_lt_iff.2 hvy)
          _ = _ := mul_one _
      · exact absurd hR' hR
    · have e : ((l ^ J : ℕ) : twT k L A l S) =
          ((algebraMap L (twT k L A l S)).comp (algebraMap k L)) ((l ^ J : ℕ) : k) := by simp
      rw [e]
      exact valuation_const_eq_one₅ _ W.1 (fun c => W.2.2 c) (by push_cast; exact pow_ne_zero _ hlk)
    · intro y hy
      rw [endo_pow, ← pow_mul]
      exact (IntermediateField.mem_fixedField_iff _ y).1 hy _ (by
        rw [pow_mul]; exact FrattiniPowerClosed.pow_pow_mem_frattini _ l J _)

open Classical in
def cw (z : ℕ → k) (W : towerPlace k L A l S) : towerGaloisGroup₂ k L A l S :=
  if h : ∃ c, twCan z W c then h.choose else 1

theorem twCan_cw (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z) (W : towerPlace k L A l S) :
    twCan z W (cw z W) := by
  have h : ∃ c, twCan z W c := (canonical_inertia_generators k L A l S hb z hz W).1.exists
  rw [cw, dif_pos h]; exact h.choose_spec

theorem canonicalGenerator_mk_iff_exists_pow (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z) (W : towerPlace k L A l S)
    (b J : ℕ) (x : towerGaloisGroup₂ k L A l S ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) :
    (∃ si, IsCanonicalGeneratorAtLevel l b (z b) W si ∧ x = QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) si) ↔
      ∃ β : ℕ, x = QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) (cw z W) ^ (1 + l ^ b * β) := by
  constructor
  · rintro ⟨si, hsi, rfl⟩
    exact exists_mk_eq_mk_pow_of_canonicalGenerator hb hz W (twCan_cw hb hz W) b J hsi
  · rintro ⟨β, rfl⟩
    exact ⟨_, StabilizerPowerConstants.canonicalGenerator_pow_one_add_pow_mul hz hb.2.2.2.2.1.ne_zero (twCan_cw hb hz W) b β, by rw [map_pow]⟩

variable (k L A) in
theorem dat_can (hb : twBase k L A l) (m b j : ℕ) {n s : ℕ} {Q : Type} [Group Q]
    (S : Fin n → HPlace k L) (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) {z : ℕ → k}
    (hz : twRoots k l z) (P : Fin s → HPlace k L) (i : ℕ)
    (x : (dat k L A l m b j S nuS (z b) P).Gp) :
    x ∈ (dat k L A l m b j S nuS (z b) P).can i ↔
      ∃ V, labAt S P i = some V ∧ ∃ W : towerPlace k L A l (labelledPlaces S P),
        W.1.comap (algebraMap L _) = V.1 ∧ ∃ β : ℕ,
          x = QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) (cw z W) ^ (1 + l ^ b * β) := by
  show (∃ V, labAt S P i = some V ∧ ∃ W : towerPlace k L A l (labelledPlaces S P),
      W.1.comap (algebraMap L _) = V.1 ∧ ∃ si, IsCanonicalGeneratorAtLevel l b (z b) W si ∧
        x = QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) si) ↔ _
  constructor
  · rintro ⟨V, hV, W, hW, h⟩
    exact ⟨V, hV, W, hW, (canonicalGenerator_mk_iff_exists_pow hb hz W b (max j m) x).1 h⟩
  · rintro ⟨V, hV, W, hW, h⟩
    exact ⟨V, hV, W, hW, (canonicalGenerator_mk_iff_exists_pow hb hz W b (max j m) x).2 h⟩

end CanonicalInertiaGenerator
end G
end PadicSections
