import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.StabilityStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem levelFrameFirstProperty_of_actionPair (hA : CompatibleActionPairExists) (hS : ActionPairPreservesSpan) (hE : CharacterPowerHasEigenform) : LevelFrameFirstProperty := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 Δ'
  obtain ⟨ρY, ρZ, hPa⟩ := hA p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N hLv hDp 𝓕 h𝓕
  have hPa' := hPa
  obtain ⟨-, hZN, -, hZAu, -, hZAc, -⟩ := hPa'
  have hDp0 := hDp
  obtain ⟨hNn, ⟨χ, hχN, hχ1, hχo, hχOr⟩, -⟩ := hDp
  haveI := hNn
  have hp : p.Prime := Fact.out
  have hl : l.Prime := Fact.out
  obtain ⟨J', hJ'⟩ := hLv
  obtain ⟨a, ha⟩ := ((hOK.2.1).2 J').2.1
  have hSe : Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') = 𝒯.d.ker := by simp [Sab]
  have hidx : (N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))).index = l ^ a := by
    rw [hSe, hJ']; exact ha
  have hcard : Nat.card (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) = l ^ a := hidx
  haveI : Finite (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hl.ne_zero)
  letI : Fintype (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := Fintype.ofFinite _
  have hpow : ∀ g : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')), ((g ^ l ^ a : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) : 𝒯.Pg) ∈ N := by
    intro g
    have := Subgroup.pow_index_mem (N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) g
    rw [hidx] at this
    exact Subgroup.mem_subgroupOf.mp this
  have hkZ : N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ≤ ρZ.ker := fun x hx =>
    MonoidHom.mem_ker.mpr (hZN x (Subgroup.mem_subgroupOf.mp hx))
  have hco : ∀ ψ : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* kˣ, (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')), (g : 𝒯.Pg) ∈ N → ψ g = 1) →
      ∀ m : ℕ, Nat.Coprime (orderOf ψ) (p ^ m) := by
    intro ψ hψ m
    have h1 : ψ ^ l ^ a = 1 := by
      ext g
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
      rw [← map_pow, hψ _ (hpow g)]
    have hd : orderOf ψ ∣ l ^ a := orderOf_dvd_of_pow_eq_one h1
    refine Nat.Coprime.coprime_dvd_left hd (Nat.Coprime.pow _ _ ?_)
    exact (Nat.coprime_primes hl hp).mpr hlp
  have hEi : ∀ i, ∃ a : ℕ, ¬ l ∣ a ∧ ∃ ω ∈ Sl p Δ' 𝓕.T 𝓕.π', ω ≠ 0 ∧
      ∀ g, Δ'.sh (ρZ g) ω = algebraMap k Ω ((χ i g : kˣ) : k) ^ a • ω := fun i =>
    hE p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N ⟨J', hJ'⟩ hDp0 𝓕 h𝓕 ρY ρZ hPa Δ' (χ i) (hχN i) (hχ1 i) (hχOr i)
  choose e he using hEi
  have hk : ∀ i, N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ≤ (χ i ^ e i).ker := fun i x hx =>
    MonoidHom.mem_ker.mpr (by rw [MonoidHom.pow_apply, hχN i x (Subgroup.mem_subgroupOf.mp hx), one_pow])
  have hoe : ∀ i, orderOf (χ i ^ e i) = orderOf (χ i) := by
    intro i
    apply Nat.Coprime.orderOf_pow
    have h1 : χ i ^ l ^ a = 1 := by
      ext g
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
      rw [← map_pow, hχN i _ (hpow g)]
    exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h1)
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hl).mpr (he i).1))
  have hkN : ∀ i (g : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))), (g : 𝒯.Pg) ∈ N → (χ i ^ e i) g = 1 := fun i g hg => by
    rw [MonoidHom.pow_apply, hχN i g hg, one_pow]
  refine ⟨↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')), inferInstance, inferInstance,
    QuotientGroup.lift _ ρZ hkZ, ?_, ?_, ?_,
    fun i => (Units.map (algebraMap k Ω).toMonoidHom).comp (QuotientGroup.lift _ (χ i ^ e i) (hk i)), ?_, ?_⟩
  · rw [Fintype.card_eq_nat_card, hcard]
    intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)).symm
  · intro q
    refine QuotientGroup.induction_on q (fun g => ?_)
    rw [QuotientGroup.lift_mk]
    exact hZAu g
  · intro q
    refine QuotientGroup.induction_on q (fun g => ?_)
    intro ω hω
    rw [QuotientGroup.lift_mk]
    exact hS p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N ⟨J', hJ'⟩ hDp0 𝓕 h𝓕 ρY ρZ hPa Δ' g ω hω
  · intro i j m h
    have h2 : χ i ^ e i = (χ j ^ e j) ^ p ^ m := by
      ext g
      have := congrArg (fun f : (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) →* Ωˣ =>
        ((f (g : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) : Ωˣ) : Ω)) h
      simp only [MonoidHom.comp_apply, QuotientGroup.lift_mk, MonoidHom.pow_apply, Units.coe_map,
        Units.val_pow_eq_pow_val] at this
      apply (algebraMap k Ω).injective
      simpa [MonoidHom.pow_apply, Units.val_pow_eq_pow_val] using this
    apply hχo
    rw [← hoe i, ← hoe j, h2, Nat.Coprime.orderOf_pow (hco _ (hkN j) m)]
  · intro i
    obtain ⟨-, ω, hω, h0, hg⟩ := he i
    refine ⟨ω, hω, h0, fun q => ?_⟩
    refine QuotientGroup.induction_on q (fun g => ?_)
    rw [QuotientGroup.lift_mk, hg g]
    simp [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]

end PadicSections.G.Mv
