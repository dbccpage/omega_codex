import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
open MulAction Subgroup

section
variable {G : Type} [Group G] (H : Subgroup G) (g : G)
  {ι : Type} (τ : ι → G) (μ : ι → ℕ)

theorem conj_zpow_mem (hμ : ∀ e (a : ℕ), τ e * g ^ a * (τ e)⁻¹ ∈ H ↔ μ e ∣ a) (e : ι) (q : ℤ) :
    τ e * g ^ ((μ e : ℤ) * q) * (τ e)⁻¹ ∈ H := by
  rw [zpow_mul, zpow_natCast, ← conj_zpow]
  exact H.zpow_mem ((hμ e _).2 dvd_rfl) q

theorem orbit_zpowers_mk_eq_iff_double_coset (hpos : ∀ e, 0 < μ e)
    (hμ : ∀ e (a : ℕ), τ e * g ^ a * (τ e)⁻¹ ∈ H ↔ μ e ∣ a) (e : ι) (t : G) :
    (∃ v ∈ H, ∃ a : ℕ, t = v * τ e * g ^ a) ↔
      (Quotient.mk (orbitRel (zpowers g) (G ⧸ H)) ((t⁻¹ : G) : G ⧸ H)) =
        Quotient.mk (orbitRel (zpowers g) (G ⧸ H)) (((τ e)⁻¹ : G) : G ⧸ H) := by
  rw [Quotient.eq]
  change _ ↔ ((t⁻¹ : G) : G ⧸ H) ∈ orbit (zpowers g) ((((τ e)⁻¹ : G)) : G ⧸ H)
  constructor
  · rintro ⟨v, hv, a, rfl⟩
    refine ⟨⟨(g ^ a)⁻¹, (zpowers g).inv_mem ((zpowers g).pow_mem (mem_zpowers g) a)⟩, ?_⟩
    change (((g ^ a)⁻¹ * (τ e)⁻¹ : G) : G ⧸ H) = _
    rw [QuotientGroup.eq]
    have : ((g ^ a)⁻¹ * (τ e)⁻¹)⁻¹ * (v * τ e * g ^ a)⁻¹ = v⁻¹ := by group
    rw [this]; exact H.inv_mem hv
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    change ((g ^ k * (τ e)⁻¹ : G) : G ⧸ H) = _ at hk
    rw [QuotientGroup.eq] at hk
    have h1 : t * g ^ k * (τ e)⁻¹ ∈ H := by
      have := H.inv_mem hk
      have e1 : ((g ^ k * (τ e)⁻¹)⁻¹ * t⁻¹)⁻¹ = t * g ^ k * (τ e)⁻¹ := by group
      rwa [e1] at this
    have hm : (0 : ℤ) < μ e := by exact_mod_cast hpos e
    set a : ℕ := ((-k) % (μ e : ℤ)).toNat with ha
    have ha' : (a : ℤ) = (-k) % (μ e : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
    have hq : -k = (μ e : ℤ) * ((-k) / (μ e : ℤ)) + a := by
      rw [ha']; exact (Int.mul_ediv_add_emod _ _).symm
    refine ⟨t * (g ^ a)⁻¹ * (τ e)⁻¹, ?_, a, by group⟩
    have h2 := conj_zpow_mem H g τ μ hμ e ((-k) / (μ e : ℤ))
    have e2 : t * (g ^ a)⁻¹ * (τ e)⁻¹ =
        (t * g ^ k * (τ e)⁻¹) * (τ e * g ^ ((μ e : ℤ) * ((-k) / (μ e : ℤ))) * (τ e)⁻¹) := by
      have : (μ e : ℤ) * ((-k) / (μ e : ℤ)) = -k - a := by omega
      rw [this, zpow_sub, zpow_neg, zpow_natCast]; group
    rw [e2]; exact H.mul_mem h1 h2
end

theorem transfer_eq_prod_double_coset_reps {G A : Type} [Group G] [CommGroup A] (H : Subgroup G) [H.FiniteIndex]
    (ϕ : H →* A) (g : G) {ι : Type} [Fintype ι] (τ : ι → G) (μ : ι → ℕ) (y : ι → H)
    (hy : ∀ e, (y e : G) = τ e * g ^ μ e * (τ e)⁻¹) (hpos : ∀ e, 0 < μ e)
    (hμ : ∀ e (a : ℕ), τ e * g ^ a * (τ e)⁻¹ ∈ H ↔ μ e ∣ a)
    (hu : ∀ t : G, ∃! e, ∃ v ∈ H, ∃ a : ℕ, t = v * τ e * g ^ a) :
    MonoidHom.transfer ϕ g = ∏ e, ϕ (y e) := by
  classical
  haveI : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  letI : Fintype (Quotient (orbitRel (zpowers g) (G ⧸ H))) := Fintype.ofFinite _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  symm
  refine Fintype.prod_bijective
    (fun e => Quotient.mk (orbitRel (zpowers g) (G ⧸ H)) (((τ e)⁻¹ : G) : G ⧸ H)) ⟨?_, ?_⟩ _ _ ?_
  · intro e e' hee
    obtain ⟨e0, _, h0⟩ := hu (τ e')
    have h1 := h0 e' ⟨1, H.one_mem, 0, by simp⟩
    have h2 := h0 e ((orbit_zpowers_mk_eq_iff_double_coset H g τ μ hpos hμ e (τ e')).2 hee.symm)
    rw [h1, h2]
  · intro q
    induction q using Quotient.inductionOn with
    | _ q =>
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨e, he, _⟩ := hu w⁻¹
      refine ⟨e, ?_⟩
      have := (orbit_zpowers_mk_eq_iff_double_coset H g τ μ hpos hμ e w⁻¹).1 he
      rw [inv_inv] at this
      exact this.symm
  · intro e
    set q := Quotient.mk (orbitRel (zpowers g) (G ⧸ H)) (((τ e)⁻¹ : G) : G ⧸ H) with hq
    set w : G := q.out.out with hw
    have hw1 : ((w : G) : G ⧸ H) = q.out := QuotientGroup.out_eq' _
    have hw2 : Quotient.mk (orbitRel (zpowers g) (G ⧸ H)) ((w : G) : G ⧸ H) = q := by
      rw [hw1]; exact Quotient.out_eq q
    rw [hq, Quotient.eq] at hw2
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (hw2 : ((w : G) : G ⧸ H) ∈ orbit (zpowers g) ((((τ e)⁻¹ : G)) : G ⧸ H))
    change ((g ^ k * (τ e)⁻¹ : G) : G ⧸ H) = _ at hk
    have hv : τ e * (g ^ k)⁻¹ * w ∈ H := by
      have := QuotientGroup.eq.1 hk
      have e1 : (g ^ k * (τ e)⁻¹)⁻¹ * w = τ e * (g ^ k)⁻¹ * w := by group
      rwa [e1] at this
    have hP : Function.minimalPeriod (g • ·) q.out = μ e := by
      have hiff : ∀ a : ℕ, Function.minimalPeriod (g • ·) q.out ∣ a ↔ μ e ∣ a := by
        intro a
        rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, ← hμ e a, ← hw1, ← hk]
        change ((g ^ a * (g ^ k * (τ e)⁻¹) : G) : G ⧸ H) = _ ↔ _
        rw [QuotientGroup.eq]
        have e1 : (g ^ a * (g ^ k * (τ e)⁻¹))⁻¹ * (g ^ k * (τ e)⁻¹) = (τ e * g ^ a * (τ e)⁻¹)⁻¹ := by
          group
        rw [e1, H.inv_mem_iff]
      exact Nat.dvd_antisymm ((hiff _).2 dvd_rfl) ((hiff _).1 dvd_rfl)
    have hel : (⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out⟩ : H) =
        (⟨_, hv⟩ : H)⁻¹ * y e * ⟨_, hv⟩ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hy e, hP]
      rw [← hw]
      group
    rw [hel, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
