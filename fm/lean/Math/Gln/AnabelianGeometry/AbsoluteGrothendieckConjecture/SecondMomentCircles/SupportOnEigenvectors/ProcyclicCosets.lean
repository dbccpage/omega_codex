import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F]

open scoped Classical in
def quotientDiscreteLog (N : Subgroup F) [N.Normal] (x : F) (m : ℕ) (q : F ⧸ N) : ZMod m :=
  if h : ∃ k : ℤ, (QuotientGroup.mk x : F ⧸ N) ^ k = q then ((Classical.choose h : ℤ) : ZMod m)
  else 0

theorem c_log_spec (N : Subgroup F) [N.Normal] (x : F) {m : ℕ}
    (hm : m ∣ orderOf (QuotientGroup.mk x : F ⧸ N)) {q : F ⧸ N} {k : ℤ}
    (hk : (QuotientGroup.mk x : F ⧸ N) ^ k = q) : quotientDiscreteLog N x m q = (k : ZMod m) := by
  have h : ∃ k : ℤ, (QuotientGroup.mk x : F ⧸ N) ^ k = q := ⟨k, hk⟩
  unfold quotientDiscreteLog
  rw [dif_pos h, ZMod.intCast_eq_intCast_iff]
  have hc := Classical.choose_spec h
  have h1 : Classical.choose h ≡ k [ZMOD (orderOf (QuotientGroup.mk x : F ⧸ N) : ℤ)] :=
    zpow_eq_zpow_iff_modEq.1 (hc.trans hk.symm)
  exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hm) h1

theorem exists_zpow_mk_eq_of_mem_closure (N : Subgroup F) [N.Normal] (x : F) {y : F}
    (hy : y ∈ Subgroup.closure ({x} ∪ (N : Set F))) :
    ∃ k : ℤ, (QuotientGroup.mk x : F ⧸ N) ^ k = QuotientGroup.mk y := by
  have hle : Subgroup.closure ({x} ∪ (N : Set F)) ≤
      (Subgroup.zpowers (QuotientGroup.mk x : F ⧸ N)).comap (QuotientGroup.mk' N) := by
    rw [Subgroup.closure_le]
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Subgroup.mem_zpowers _
    · show QuotientGroup.mk' N z ∈ Subgroup.zpowers (QuotientGroup.mk x : F ⧸ N)
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz]
      exact one_mem _
  exact Subgroup.mem_zpowers_iff.1 (hle hy)

def quotientDiscreteLogHom (N : Subgroup F) [N.Normal] (x : F) (m : ℕ)
    (hm : m ∣ orderOf (QuotientGroup.mk x : F ⧸ N)) :
    Subgroup.closure ({x} ∪ (N : Set F)) →* Multiplicative (ZMod m) where
  toFun y := Multiplicative.ofAdd (quotientDiscreteLog N x m (QuotientGroup.mk (y : F)))
  map_one' := by
    have h0 : (QuotientGroup.mk x : F ⧸ N) ^ (0 : ℤ) = QuotientGroup.mk (1 : F) := by
      rw [zpow_zero, QuotientGroup.mk_one]
    show Multiplicative.ofAdd (quotientDiscreteLog N x m (QuotientGroup.mk (1 : F))) = 1
    rw [c_log_spec N x hm h0, Int.cast_zero, ofAdd_zero]
  map_mul' y₁ y₂ := by
    obtain ⟨k₁, h₁⟩ := exists_zpow_mk_eq_of_mem_closure N x y₁.2
    obtain ⟨k₂, h₂⟩ := exists_zpow_mk_eq_of_mem_closure N x y₂.2
    have h12 : (QuotientGroup.mk x : F ⧸ N) ^ (k₁ + k₂) = QuotientGroup.mk ((y₁ * y₂ : _) : F) := by
      rw [zpow_add, h₁, h₂]; rfl
    show Multiplicative.ofAdd (quotientDiscreteLog N x m (QuotientGroup.mk ((y₁ * y₂ : _) : F))) =
      Multiplicative.ofAdd (quotientDiscreteLog N x m (QuotientGroup.mk (y₁ : F))) *
        Multiplicative.ofAdd (quotientDiscreteLog N x m (QuotientGroup.mk (y₂ : F)))
    rw [c_log_spec N x hm h12, c_log_spec N x hm h₁, c_log_spec N x hm h₂,
      Int.cast_add, ofAdd_add]

theorem c_hom_apply (N : Subgroup F) [N.Normal] (x : F) (m : ℕ)
    (hm : m ∣ orderOf (QuotientGroup.mk x : F ⧸ N)) (y : Subgroup.closure ({x} ∪ (N : Set F))) :
    quotientDiscreteLogHom N x m hm y = Multiplicative.ofAdd (quotientDiscreteLog N x m (QuotientGroup.mk (y : F))) := rfl

theorem c_hom_lc [TopologicalSpace F] [IsTopologicalGroup F] (N : Subgroup F) [N.Normal]
    (hNo : IsOpen (N : Set F)) (x : F) (m : ℕ) (hm : m ∣ orderOf (QuotientGroup.mk x : F ⧸ N)) :
    IsLocallyConstant (quotientDiscreteLogHom N x m hm) := by
  have : DiscreteTopology (F ⧸ N) := QuotientGroup.discreteTopology hNo
  have hq : IsLocallyConstant
      (fun y : Subgroup.closure ({x} ∪ (N : Set F)) => (QuotientGroup.mk (y : F) : F ⧸ N)) :=
    (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  exact hq.comp (fun q => Multiplicative.ofAdd (quotientDiscreteLog N x m q))

theorem levelSubgroup_closure_subset_and_coset_notMem {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (hP : ProP p F) (N : Subgroup F) (hNo : IsOpen (N : Set F))
    (hNn : N.Normal) (x : F) (hx : x ∉ N) (hAb : HasAbelianisationCoordinates p (Subgroup.closure ({x} ∪ (N : Set F)))) :
    (∃ a : ℕ, NN p a (Subgroup.closure ({x} ∪ (N : Set F))) ⊆ N) ∧
      ∀ z, x⁻¹ * z ∈ N → z ∉ NN p 1 (Subgroup.closure ({x} ∪ (N : Set F))) := by
  have := hNn
  have hp : p.Prime := Fact.out
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  obtain ⟨n, hn⟩ := hP N hNo hNn
  have hdvd : orderOf (QuotientGroup.mk x : F ⧸ N) ∣ p ^ n := by
    rw [← hn]
    exact orderOf_dvd_natCard _
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exfalso
      rw [h0, pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at ha
      exact hx ha
    · exact h0
  have hmA : p ^ a ∣ orderOf (QuotientGroup.mk x : F ⧸ N) := ha ▸ dvd_refl _
  have hm1 : p ^ 1 ∣ orderOf (QuotientGroup.mk x : F ⧸ N) := ha ▸ pow_dvd_pow p ha1
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro y hy
    have hyV : y ∈ Subgroup.closure ({x} ∪ (N : Set F)) := hy.1
    have ht := hAb.2 a (quotientDiscreteLogHom N x (p ^ a) hmA) (c_hom_lc N hNo x _ hmA) ⟨y, hyV⟩ hy
    rw [c_hom_apply] at ht
    obtain ⟨k, hk⟩ := exists_zpow_mk_eq_of_mem_closure N x hyV
    rw [c_log_spec N x hmA hk] at ht
    have h0 : ((k : ℤ) : ZMod (p ^ a)) = 0 := by simpa using ht
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← ha, orderOf_dvd_iff_zpow_eq_one, hk,
      QuotientGroup.eq_one_iff] at h0
    exact h0
  · intro z hz hzN
    have hzV : z ∈ Subgroup.closure ({x} ∪ (N : Set F)) := hzN.1
    have ht := hAb.2 1 (quotientDiscreteLogHom N x (p ^ 1) hm1) (c_hom_lc N hNo x _ hm1) ⟨z, hzV⟩ hzN
    rw [c_hom_apply] at ht
    have hk : (QuotientGroup.mk x : F ⧸ N) ^ (1 : ℤ) = QuotientGroup.mk z := by
      rw [zpow_one]
      exact QuotientGroup.eq.2 hz
    rw [c_log_spec N x hm1 hk] at ht
    have h0 : ((1 : ℤ) : ZMod (p ^ 1)) = 0 := by simpa using ht
    have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.one_lt⟩
    simp at h0

end Group
end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
