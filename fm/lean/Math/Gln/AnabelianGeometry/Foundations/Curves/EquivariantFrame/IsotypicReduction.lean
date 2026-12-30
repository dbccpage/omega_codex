import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.CharacterSum

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem characterPowerHasEigenform_of (hAu0 : CurveAutomorphismProperties) (hS : ActionPairPreservesSpan) (hZ : RamanujanPartNonzero) : CharacterPowerHasEigenform := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
  have hp : p.Prime := Fact.out
  have hl : l.Prime := Fact.out
  haveI := hDp.1
  obtain ⟨J', hJ'⟩ := hLv
  obtain ⟨a, ha⟩ := ((hOK.2.1).2 J').2.1
  have hSe : Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') = 𝒯.d.ker := by simp [Sab]
  have hidx : (N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))).index = l ^ a := by
    rw [hSe, hJ']; exact ha
  have hcard : Nat.card (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) = l ^ a := hidx
  haveI : Finite (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hl.ne_zero)
  letI : Fintype (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := Fintype.ofFinite _
  have hcardF : Fintype.card (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) = l ^ a := by rw [Fintype.card_eq_nat_card, hcard]
  have hZN := hPa.2.1
  have hZAu := hPa.2.2.2.1
  have hkZ : N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ≤ ρZ.ker := fun x hx =>
    MonoidHom.mem_ker.mpr (hZN x (Subgroup.mem_subgroupOf.mp hx))
  have hkχ : N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ≤ χ.ker := fun x hx =>
    MonoidHom.mem_ker.mpr (hχN x (Subgroup.mem_subgroupOf.mp hx))
  let q : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := QuotientGroup.mk' _
  let ρQ := QuotientGroup.lift _ ρZ hkZ
  let χQ : (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) →* Ωˣ := (Units.map (algebraMap k Ω).toMonoidHom).comp (QuotientGroup.lift _ χ hkχ)
  have hρQ : ∀ g, ρQ (q g) = ρZ g := fun g => QuotientGroup.lift_mk _ _ _
  have hχQ : ∀ g, ((χQ (q g) : Ωˣ) : Ω) = algebraMap k Ω ((χ g : kˣ) : k) := fun g => by
    simp [χQ, q]
  have hAuQ : ∀ x, ρQ x ∈ RationalAutomorphisms k 𝓕.Zm.C := fun x =>
    QuotientGroup.induction_on x (fun g => by rw [show ρQ (g : (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')))) = ρZ g from hρQ g]; exact hZAu g)
  have hCh : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hQ0 : ((Fintype.card (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) : ℕ) : Ω) ≠ 0 := by
    rw [hcardF, Ne, CharP.cast_eq_zero_iff Ω p]
    intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)).symm
  have hχQpow : χQ ^ l ^ a = 1 := by
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.pow_apply, ← map_pow, ← hcardF, pow_card_eq_one, map_one, MonoidHom.one_apply]
  obtain ⟨s, hs, hord⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one hχQpow)
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · exfalso
      apply hχ1
      rw [h0, pow_zero, orderOf_eq_one_iff] at hord
      ext g
      have := hχQ g
      rw [hord, MonoidHom.one_apply, Units.val_one] at this
      exact (algebraMap k Ω).injective (by rw [MonoidHom.one_apply, Units.val_one, map_one]; exact this.symm)
    · exact h0
  have hC : 𝓕.Zm.C.IsCurveModel := h𝓕.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1.1
  obtain ⟨ω, hω, hω0, hεω⟩ := hZ p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N ⟨J', hJ'⟩ hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN
    hχ1 hOr (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) q (QuotientGroup.mk'_surjective _)
    (fun g => by rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf])
    ρQ hρQ χQ hχQ s hs1 hord
  let A : (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) → (𝓕.Zm.C.F →ₗ[Ω] 𝓕.Zm.C.F) := fun x =>
    { toFun := Δ'.sh (ρQ x)
      map_add' := fun u v => by simp [CoordinateDerivation₂.sh, add_mul]
      map_smul' := fun c u => by simp [CoordinateDerivation₂.sh] }
  have hA1 : ∀ v, A 1 v = v := fun v => by simp [A, CoordinateDerivation₂.sh, Δ'.h₁]
  have hAmul : ∀ x y v, A (x * y) v = A x (A y v) := fun x y v => by
    show Δ'.sh (ρQ (x * y)) v = Δ'.sh (ρQ x) (Δ'.sh (ρQ y) v)
    rw [map_mul]
    exact (hAu0 p k k Ω hp hU2 𝓕.Zm.C hC Δ' (ρQ y) (hAuQ y)).2.2.1 (ρQ x) (hAuQ x) v
  have hSQ : ∀ x, ∀ v ∈ Sl p Δ' 𝓕.T 𝓕.π', A x v ∈ Sl p Δ' 𝓕.T 𝓕.π' := by
    intro x
    refine QuotientGroup.induction_on x (fun g => ?_)
    intro v hv
    show Δ'.sh (ρQ (g : (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))))) v ∈ _
    rw [show ρQ (g : (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')))) = ρZ g from hρQ g]
    exact hS p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N ⟨J', hJ'⟩ hDp 𝓕 h𝓕 ρY ρZ hPa Δ' g v hv
  obtain ⟨b, hb, w, hw, hw0, hweig⟩ := fixedVectorYieldsEigenvector_of Ω 𝓕.Zm.C.F (↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ⧸ N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) A hA1 hAmul l s χQ hQ0 hs1 hord
    (Sl p Δ' 𝓕.T 𝓕.π') hSQ ω hω hω0 hεω
  refine ⟨b, hb, w, hw, hw0, fun g => ?_⟩
  have := hweig (q g)
  rw [hχQ g] at this
  simpa [A, hρQ] using this

end PadicSections.G.Mv
