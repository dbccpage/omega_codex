import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ProcyclicPadicCharacters

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {l : ℕ} [Fact l.Prime]

def characterModPow (ψ : G →* Multiplicative ℤ_[l]) (m : ℕ) : G →* Multiplicative (ZMod (l ^ m)) :=
  (AddMonoidHom.toMultiplicative
    ((PadicInt.toZModPow m : ℤ_[l] →+* ZMod (l ^ m)) : ℤ_[l] →+ ZMod (l ^ m))).comp ψ

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem characterModPow_apply (ψ : G →* Multiplicative ℤ_[l]) (m : ℕ) (g : G) :
    Multiplicative.toAdd (characterModPow ψ m g) = PadicInt.toZModPow m (Multiplicative.toAdd (ψ g)) := rfl

omit [Fact l.Prime] in
theorem coset {N : Subgroup G} (hN : IsOpen (N : Set G)) {si σ : G}
    (hσ : σ ∈ (Subgroup.zpowers si).topologicalClosure) : ∃ i : ℤ, (si ^ i)⁻¹ * σ ∈ N := by
  have hU : IsOpen {x : G | x⁻¹ * σ ∈ N} :=
    hN.preimage ((continuous_inv).mul continuous_const)
  have hσU : σ ∈ {x : G | x⁻¹ * σ ∈ N} := by simp [N.one_mem]
  have hσ' : σ ∈ closure (Subgroup.zpowers si : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hσ
  obtain ⟨x, hxU, hxz⟩ := mem_closure_iff.1 hσ' _ hU hσU
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hxz
  exact ⟨i, hxU⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem val_coset (ψ : G →* Multiplicative ℤ_[l]) (m : ℕ) {si σ : G} (i : ℤ)
    (h : (si ^ i)⁻¹ * σ ∈ (characterModPow ψ m).ker) :
    PadicInt.toZModPow m (Multiplicative.toAdd (ψ σ)) =
      (i : ZMod (l ^ m)) * PadicInt.toZModPow m (Multiplicative.toAdd (ψ si)) := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  rw [← characterModPow_apply, ← h, characterModPow_apply, map_zpow, toAdd_zpow, map_zsmul, zsmul_eq_mul]

theorem inj (ψ : G →* Multiplicative ℤ_[l]) (hψ : ∀ m, IsOpen ((characterModPow ψ m).ker : Set G)) {si : G}
    (hu : IsUnit (Multiplicative.toAdd (ψ si)))
    (hsep : ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, IsOpen (N : Set G) ∧ g ∉ N ∧
      ∃ a : ℕ, si ^ (l ^ a) ∈ N)
    {σ : G} (hσ : σ ∈ (Subgroup.zpowers si).topologicalClosure)
    (h0 : Multiplicative.toAdd (ψ σ) = 0) : σ = 1 := by
  by_contra hne
  obtain ⟨N, hN, hσN, a, ha⟩ := hsep σ hne
  obtain ⟨i, hi⟩ := coset (N := N ⊓ (characterModPow ψ a).ker) (by rw [Subgroup.coe_inf]; exact hN.inter (hψ a)) hσ
  have hv := val_coset ψ a i hi.2
  rw [h0, map_zero] at hv
  have hua : IsUnit (PadicInt.toZModPow a (Multiplicative.toAdd (ψ si))) := hu.map _
  have hi0 : (i : ZMod (l ^ a)) = 0 := by
    rcases hua with ⟨u, hu'⟩
    have := hv.symm
    rw [← hu'] at this
    simpa using congrArg (· * ((u⁻¹ : (ZMod (l ^ a))ˣ) : ZMod (l ^ a))) this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi0
  obtain ⟨q, hq⟩ := hi0
  have hsi : si ^ i ∈ N := by
    rw [hq, zpow_mul]
    exact N.zpow_mem (by exact_mod_cast ha) q
  apply hσN
  have : σ = si ^ i * ((si ^ i)⁻¹ * σ) := by group
  rw [this]
  exact N.mul_mem hsi hi.1

theorem rel (ψ ψ' : G →* Multiplicative ℤ_[l]) (hψ : ∀ m, IsOpen ((characterModPow ψ m).ker : Set G))
    (hψ' : ∀ m, IsOpen ((characterModPow ψ' m).ker : Set G)) {si σ : G}
    (hσ : σ ∈ (Subgroup.zpowers si).topologicalClosure) :
    Multiplicative.toAdd (ψ σ) * Multiplicative.toAdd (ψ' si) =
      Multiplicative.toAdd (ψ' σ) * Multiplicative.toAdd (ψ si) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  obtain ⟨i, hi⟩ := coset (N := (characterModPow ψ m).ker ⊓ (characterModPow ψ' m).ker) (by rw [Subgroup.coe_inf]; exact (hψ m).inter (hψ' m)) hσ
  rw [map_mul, map_mul, val_coset ψ m i hi.1, val_coset ψ' m i hi.2]
  ring

theorem unit_of_gen (ψ : G →* Multiplicative ℤ_[l]) (hψ : ∀ m, IsOpen ((characterModPow ψ m).ker : Set G))
    {si σ : G} (hu : IsUnit (Multiplicative.toAdd (ψ si)))
    (hsi : si ∈ (Subgroup.zpowers σ).topologicalClosure) :
    IsUnit (Multiplicative.toAdd (ψ σ)) := by
  obtain ⟨k, hk⟩ := coset (hψ 1) hsi
  have hv := val_coset ψ 1 k hk
  have hu1 : IsUnit (PadicInt.toZModPow 1 (Multiplicative.toAdd (ψ si))) := hu.map _
  rw [hv] at hu1
  have hs1 : IsUnit (PadicInt.toZModPow 1 (Multiplicative.toAdd (ψ σ))) := isUnit_of_mul_isUnit_right hu1
  by_contra hnu
  have hmem : Multiplicative.toAdd (ψ σ) ∈ IsLocalRing.maximalIdeal ℤ_[l] := hnu
  rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (l : ℤ_[l]), ← PadicInt.ker_toZModPow,
    RingHom.mem_ker] at hmem
  rw [hmem] at hs1
  have : Nontrivial (ZMod (l ^ 1)) := ZMod.nontrivial_iff.2 (by
    rw [pow_one]; exact (Fact.out : l.Prime).one_lt.ne')
  exact not_isUnit_zero hs1

theorem gen_of_unit (ψ : G →* Multiplicative ℤ_[l]) (hψ : ∀ m, IsOpen ((characterModPow ψ m).ker : Set G))
    {si : G} (hu : IsUnit (Multiplicative.toAdd (ψ si)))
    (hbasis : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ N : Subgroup G, N.Normal ∧
      IsOpen (N : Set G) ∧ (N : Set G) ⊆ U ∧ ∃ a : ℕ, si ^ (l ^ a) ∈ N)
    {σ : G} (hσ : σ ∈ (Subgroup.zpowers si).topologicalClosure)
    (hσu : IsUnit (Multiplicative.toAdd (ψ σ))) :
    si ∈ (Subgroup.zpowers σ).topologicalClosure := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
  intro U hU hsiU
  obtain ⟨N, hNn, hNo, hNU, a, ha⟩ := hbasis {x | si * x ∈ U}
    (hU.preimage (continuous_const.mul continuous_id)) (by simpa using hsiU)
  obtain ⟨b, hb⟩ := coset (N := N ⊓ (characterModPow ψ a).ker) (by rw [Subgroup.coe_inf]; exact hNo.inter (hψ a)) hσ
  have hv := val_coset ψ a b hb.2
  have hua : IsUnit (PadicInt.toZModPow a (Multiplicative.toAdd (ψ σ))) := hσu.map _
  rw [hv] at hua
  have hbu : IsUnit (b : ZMod (l ^ a)) := isUnit_of_mul_isUnit_left hua
  obtain ⟨w, hw⟩ := hbu
  set k : ℕ := ((w⁻¹ : (ZMod (l ^ a))ˣ) : ZMod (l ^ a)).val with hk
  have hbk : ((b * k : ℤ) : ZMod (l ^ a)) = 1 := by
    push_cast
    rw [hk, ZMod.natCast_zmod_val, ← hw, Units.mul_inv]
  have hbk' : ((1 : ℤ) : ZMod (l ^ a)) = ((b * k : ℤ) : ZMod (l ^ a)) := by rw [hbk]; simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hbk'
  obtain ⟨q, hq⟩ := hbk'
  refine ⟨σ ^ k, ?_, Subgroup.npow_mem_zpowers σ k⟩
  have hNσ : (QuotientGroup.mk (si ^ b) : G ⧸ N) = QuotientGroup.mk σ :=
    QuotientGroup.eq.2 hb.1
  have hNs : (QuotientGroup.mk (si ^ (l ^ a)) : G ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ha
  have key : (QuotientGroup.mk (σ ^ k) : G ⧸ N) = QuotientGroup.mk si := by
    have e1 : b * (k : ℤ) = 1 + ((l ^ a : ℕ) : ℤ) * q := by rw [← hq]; ring
    rw [QuotientGroup.mk_pow, ← hNσ, ← QuotientGroup.mk_pow, ← zpow_natCast, ← zpow_mul, e1,
      zpow_add, zpow_one, zpow_mul, QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
      zpow_natCast, hNs, one_zpow, mul_one]
  have hin : si⁻¹ * σ ^ k ∈ N := QuotientGroup.eq.1 key.symm
  have := hNU hin
  simpa using this

end ProcyclicPadicCharacters
end G
end PadicSections
