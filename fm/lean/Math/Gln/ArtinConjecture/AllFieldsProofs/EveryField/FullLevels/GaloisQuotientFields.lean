import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.BoundedPSubgroups
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal


section QuotientGaloisHelpers
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem isPrimeSet_pPlaces₂ (K : Subgroup (𝔾 p)) : IsPrimeSet K (pPlaces p) := by
  refine ⟨fun g _ w hw => ?_, ?_⟩
  · simp only [pPlaces, Set.mem_ofPred_eq] at hw ⊢
    rw [Place.Aux.char_smul]
    exact hw
  · refine Set.Subsingleton.finite ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    exact hw.trans hw'.symm

def multiplicativeOnKer {G M : Type*} [Group G] [Monoid M] (H : Subgroup G) (f : G → M)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) : Subgroup G where
  carrier := {g | g ∈ H ∧ f g = 1}
  one_mem' := ⟨H.one_mem, h1⟩
  mul_mem' := by
    rintro a b ⟨ha, fa⟩ ⟨hb, fb⟩
    exact ⟨H.mul_mem ha hb, by rw [hmul a ha b hb, fa, fb, one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, fa⟩
    refine ⟨H.inv_mem ha, ?_⟩
    have h := hmul a⁻¹ (H.inv_mem ha) a ha
    rw [inv_mul_cancel, h1, fa, mul_one] at h
    exact h.symm

theorem mem_multiplicativeOnKer {G M : Type*} [Group G] [Monoid M] (H : Subgroup G) (f : G → M)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) (g : G) :
    g ∈ multiplicativeOnKer H f hmul h1 ↔ g ∈ H ∧ f g = 1 := Iff.rfl

def multiplicativeOnUnitHom {G M : Type*} [Group G] [Monoid M] (H : Subgroup G) (f : G → M)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) : H →* Mˣ where
  toFun g := ⟨f g, f (g : G)⁻¹, by rw [← hmul _ g.2 _ (H.inv_mem g.2), mul_inv_cancel, h1],
    by rw [← hmul _ (H.inv_mem g.2) _ g.2, inv_mul_cancel, h1]⟩
  map_one' := Units.ext h1
  map_mul' a b := Units.ext (hmul _ a.2 _ b.2)

theorem multiplicativeOnUnitHom_val {G M : Type*} [Group G] [Monoid M] (H : Subgroup G) (f : G → M)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) (g : H) :
    ((multiplicativeOnUnitHom H f hmul h1 g : Mˣ) : M) = f g := rfl

theorem multiplicativeOnKer_subgroupOf {G M : Type*} [Group G] [Monoid M] (H : Subgroup G) (f : G → M)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) :
    (multiplicativeOnKer H f hmul h1).subgroupOf H = (multiplicativeOnUnitHom H f hmul h1).ker := by
  ext g
  rw [Subgroup.mem_subgroupOf, mem_multiplicativeOnKer, MonoidHom.mem_ker, Units.ext_iff, multiplicativeOnUnitHom_val, Units.val_one]
  exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩

theorem multiplicativeOnKer_relIndex {G M : Type*} [Group G] [Monoid M] (H : Subgroup G) (f : G → M)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) :
    (multiplicativeOnKer H f hmul h1).relIndex H = Nat.card (multiplicativeOnUnitHom H f hmul h1).range := by
  rw [Subgroup.relIndex, multiplicativeOnKer_subgroupOf, Subgroup.index_ker]

theorem pow_succ_eq_self_of_idempotent {M : Type*} [Monoid M] {x : M} (hx : x * x = x) : ∀ k : ℕ, x ^ (k + 1) = x
  | 0 => pow_one x
  | k + 1 => by rw [pow_succ, pow_succ_eq_self_of_idempotent hx k, hx]

theorem eq_one_of_idem_of_pow_prime_pow {M : Type*} [Monoid M] {x : M} (hx : x * x = x) {t : ℕ} (ht : x ^ p ^ t = 1) : x = 1 := by
  have hpos : p ^ t ≠ 0 := (pow_pos (Fact.out : p.Prime).pos t).ne'
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hpos
  rw [hk, pow_succ_eq_self_of_idempotent hx k] at ht
  exact ht

omit [Fact p.Prime] in
theorem multiplicativeOnKer_isOpen {M : Type*} [Monoid M] (H : OpenSubgroup (𝔾 p)) (f : 𝔾 p → M)
    (hmul : ∀ g ∈ H.toSubgroup, ∀ h ∈ H.toSubgroup, f (g * h) = f g * f h) (h1 : f 1 = 1)
    (hlc : IsLocallyConstant (fun g : H.toSubgroup => f g)) :
    IsOpen ((multiplicativeOnKer H.toSubgroup f hmul h1 : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
  have hset : ((multiplicativeOnKer H.toSubgroup f hmul h1 : Subgroup (𝔾 p)) : Set (𝔾 p)) =
      Subtype.val '' ((fun g : H.toSubgroup => f g) ⁻¹' {1}) := by
    ext g
    constructor
    · rintro ⟨hg, fg⟩
      exact ⟨⟨g, hg⟩, fg, rfl⟩
    · rintro ⟨⟨g, hg⟩, fg, rfl⟩
      exact ⟨hg, fg⟩
  rw [hset]
  exact H.isOpen.isOpenMap_subtype_val _ (hlc.isOpen_fiber 1)

theorem multiplicativeOnKer_galPExt {M : Type*} [Monoid M] (H : OpenSubgroup (𝔾 p)) (f : 𝔾 p → M)
    (hmul : ∀ g ∈ H.toSubgroup, ∀ h ∈ H.toSubgroup, f (g * h) = f g * f h) (h1 : f 1 = 1)
    (hopen : IsOpen ((multiplicativeOnKer H.toSubgroup f hmul h1 : Subgroup (𝔾 p)) : Set (𝔾 p)))
    (hpow : ∀ g ∈ H.toSubgroup, ∃ t : ℕ, f g ^ p ^ t = 1) :
    IsGalPExt p H.toSubgroup (multiplicativeOnKer H.toSubgroup f hmul h1) := by
  have : (multiplicativeOnKer H.toSubgroup f hmul h1).FiniteIndex := LocEuler.finiteIndex hopen
  have hidx : ((multiplicativeOnKer H.toSubgroup f hmul h1).subgroupOf H.toSubgroup).index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  rw [multiplicativeOnKer_subgroupOf, Subgroup.index_ker] at hidx
  have : Finite (multiplicativeOnUnitHom H.toSubgroup f hmul h1).range := Nat.finite_of_card_ne_zero hidx
  have hp : IsPGroup p (multiplicativeOnUnitHom H.toSubgroup f hmul h1).range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨t, ht⟩ := hpow g g.2
    refine ⟨t, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, OneMemClass.coe_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, multiplicativeOnUnitHom_val, Units.val_one]; exact ht)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  refine ⟨hopen, fun g hg => hg.1, ?_, ⟨k, fun h hh => ?_⟩⟩
  · intro h hh u hu
    refine ⟨H.toSubgroup.mul_mem (H.toSubgroup.mul_mem hh hu.1) (H.toSubgroup.inv_mem hh), ?_⟩
    rw [hmul _ (H.toSubgroup.mul_mem hh hu.1) _ (H.toSubgroup.inv_mem hh), hmul _ hh _ hu.1, hu.2, mul_one,
      ← hmul _ hh _ (H.toSubgroup.inv_mem hh), mul_inv_cancel, h1]
  · have hx := pow_card_eq_one' (x := (⟨multiplicativeOnUnitHom H.toSubgroup f hmul h1 ⟨h, hh⟩, ⟨h, hh⟩, rfl⟩ :
      (multiplicativeOnUnitHom H.toSubgroup f hmul h1).range))
    rw [hk] at hx
    have hx' := congrArg (fun y : (multiplicativeOnUnitHom H.toSubgroup f hmul h1).range => ((y : Mˣ) : M)) hx
    simp only [Subgroup.coe_pow, OneMemClass.coe_one, Units.val_pow_eq_pow_val, Units.val_one] at hx'
    refine ⟨H.toSubgroup.pow_mem hh _, ?_⟩
    have e : f (h ^ p ^ k) = ((multiplicativeOnUnitHom H.toSubgroup f hmul h1 (⟨h, hh⟩ ^ p ^ k) : Mˣ) : M) := by
      rw [multiplicativeOnUnitHom_val, Subgroup.coe_pow]
    rw [e, map_pow, Units.val_pow_eq_pow_val]
    exact hx'

end QuotientGaloisHelpers

section QGalStages
variable {p : ℕ} [Fact p.Prime]

theorem exists_unramOutside_ker_of_rep (H : OpenSubgroup (𝔾 p)) (s : Finset (𝔾 p)) (hsH : ∀ g ∈ s, g ∈ H)
    (hgen : ∀ L : LimitField p, IsGalPExt p (H : Subgroup (𝔾 p)) (L : Subgroup (𝔾 p)) → UnramOutside (↑H) (↑L) (pPlaces p) →
      Subgroup.closure (↑s : Set (𝔾 p)) ⊔ ↑L = ↑H)
    {m B : ℕ} (hB : ∀ (κ : Type) [Field κ] [CharP κ p] (G : Subgroup (Matrix (Fin m) (Fin m) κ)ˣ), IsPGroup p G →
      (∃ t : Finset (Matrix (Fin m) (Fin m) κ)ˣ, t.card ≤ s.card ∧
        Subgroup.closure (t : Set (Matrix (Fin m) (Fin m) κ)ˣ) = G) → Finite G ∧ Nat.card G ≤ B)
    (κ : Type) [Field κ] [CharP κ p] (χ : 𝔾 p → Matrix (Fin m) (Fin m) κ)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, χ (g * h) = χ g * χ h) (hlc : IsLocallyConstant (fun g : H.toSubgroup => χ g))
    (hpow : ∀ g ∈ H, ∃ t : ℕ, χ g ^ p ^ t = 1) (hunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ H → χ g = 1) :
    ∃ U : LimitField p, U ∈ {L : LimitField p | IsGalPExt p (H : Subgroup (𝔾 p)) (L : Subgroup (𝔾 p)) ∧ UnramOutside (↑H) (↑L) (pPlaces p) ∧
      Subgroup.relIndex (L : Subgroup (𝔾 p)) (H : Subgroup (𝔾 p)) ≤ B} ∧ ∀ g ∈ U, χ g = 1 := by
  classical
  have hidem : χ 1 * χ 1 = χ 1 := by
    have h := hmul 1 H.one_mem 1 H.one_mem
    rw [mul_one] at h
    exact h.symm
  obtain ⟨t1, ht1⟩ := hpow 1 H.one_mem
  have h1 : χ 1 = 1 := eq_one_of_idem_of_pow_prime_pow hidem ht1
  have hopen := multiplicativeOnKer_isOpen H χ hmul h1 hlc
  have hgal := multiplicativeOnKer_galPExt H χ hmul h1 hopen hpow
  have hun : UnramOutside H.toSubgroup (multiplicativeOnKer H.toSubgroup χ hmul h1) (pPlaces p) := by
    intro w hw g hg
    rw [Subgroup.mem_inf] at hg
    exact ⟨hg.2, hunr w hw g hg.1 hg.2⟩
  let U : LimitField p := ⟨multiplicativeOnKer H.toSubgroup χ hmul h1, hopen⟩
  refine ⟨U, ⟨hgal, hun, ?_⟩, fun g hg => hg.2⟩
  show (multiplicativeOnKer H.toSubgroup χ hmul h1).relIndex H.toSubgroup ≤ B
  rw [multiplicativeOnKer_relIndex]
  have hcl : Subgroup.closure (↑s : Set (𝔾 p)) ⊔ multiplicativeOnKer H.toSubgroup χ hmul h1 = H.toSubgroup := hgen U hgal hun
  set φ := multiplicativeOnUnitHom H.toSubgroup χ hmul h1 with hφ
  let s' : Finset (Matrix (Fin m) (Fin m) κ)ˣ := s.image (fun g => if hg : g ∈ H.toSubgroup then φ ⟨g, hg⟩ else 1)
  have hrange : Subgroup.closure (s' : Set (Matrix (Fin m) (Fin m) κ)ˣ) = φ.range := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      split_ifs with hg
      · exact ⟨_, rfl⟩
      · exact φ.range.one_mem
    · rintro _ ⟨g, rfl⟩
      let Q : Subgroup (𝔾 p) := ((Subgroup.closure (s' : Set (Matrix (Fin m) (Fin m) κ)ˣ)).comap φ).map
        H.toSubgroup.subtype
      have hQ : Subgroup.closure (↑s : Set (𝔾 p)) ⊔ multiplicativeOnKer H.toSubgroup χ hmul h1 ≤ Q := by
        refine sup_le ?_ ?_
        · rw [Subgroup.closure_le]
          intro x hx
          have hxH : x ∈ H.toSubgroup := hsH x hx
          refine Subgroup.mem_map.mpr ⟨⟨x, hxH⟩, ?_, rfl⟩
          rw [Subgroup.mem_comap]
          apply Subgroup.subset_closure
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨x, hx, dif_pos hxH⟩
        · intro x hx
          refine Subgroup.mem_map.mpr ⟨⟨x, hx.1⟩, ?_, rfl⟩
          rw [Subgroup.mem_comap]
          have : φ ⟨x, hx.1⟩ = 1 := Units.ext hx.2
          rw [this]
          exact Subgroup.one_mem _
      have hgQ : (g : 𝔾 p) ∈ Q := hQ (by rw [hcl]; exact g.2)
      obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp hgQ
      have hyg' : y = g := Subtype.ext hyg
      rw [← hyg']
      exact hy
  have hp : IsPGroup p φ.range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨t, ht⟩ := hpow g g.2
    refine ⟨t, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, OneMemClass.coe_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, hφ, multiplicativeOnUnitHom_val, Units.val_one]; exact ht)
  exact (hB κ φ.range hp ⟨s', Finset.card_image_le, hrange⟩).2

theorem exists_unramOutside_ker_of_exponent_p_class (H : OpenSubgroup (𝔾 p)) (ψ : 𝔾 p → ZMod p)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, ψ (g * h) = ψ g + ψ h) (hlc : IsLocallyConstant (fun g : H.toSubgroup => ψ g))
    (hunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ H → ψ g = 0) :
    ∃ U : LimitField p, U ∈ {L : LimitField p | IsGalPExt p (H : Subgroup (𝔾 p)) (L : Subgroup (𝔾 p)) ∧ UnramOutside (↑H) (↑L) (pPlaces p) ∧
      Subgroup.relIndex (L : Subgroup (𝔾 p)) (H : Subgroup (𝔾 p)) ≤ p} ∧ ∀ g ∈ U, ψ g = 0 := by
  let f : 𝔾 p → Multiplicative (ZMod p) := fun g => Multiplicative.ofAdd (ψ g)
  have fmul : ∀ g ∈ H.toSubgroup, ∀ h ∈ H.toSubgroup, f (g * h) = f g * f h := by
    intro g hg h hh
    simp only [f, hmul g hg h hh, ofAdd_add]
  have h0 : ψ 1 = 0 := by
    have h := hmul 1 H.one_mem 1 H.one_mem
    rw [mul_one] at h
    linear_combination -h
  have h1 : f 1 = 1 := by simp only [f, h0, ofAdd_zero]
  have hlc' : IsLocallyConstant (fun g : H.toSubgroup => f g) := hlc.comp Multiplicative.ofAdd
  have hpow : ∀ g ∈ H.toSubgroup, ∃ t : ℕ, f g ^ p ^ t = 1 := by
    intro g _
    refine ⟨1, ?_⟩
    show Multiplicative.ofAdd (ψ g) ^ p ^ 1 = 1
    rw [pow_one, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have hopen := multiplicativeOnKer_isOpen H f fmul h1 hlc'
  have hgal := multiplicativeOnKer_galPExt H f fmul h1 hopen hpow
  have hun : UnramOutside H.toSubgroup (multiplicativeOnKer H.toSubgroup f fmul h1) (pPlaces p) := by
    intro w hw g hg
    rw [Subgroup.mem_inf] at hg
    refine ⟨hg.2, ?_⟩
    show Multiplicative.ofAdd (ψ g) = 1
    rw [hunr w hw g hg.1 hg.2, ofAdd_zero]
  let U : LimitField p := ⟨multiplicativeOnKer H.toSubgroup f fmul h1, hopen⟩
  refine ⟨U, ⟨hgal, hun, ?_⟩, fun g hg => ?_⟩
  · show (multiplicativeOnKer H.toSubgroup f fmul h1).relIndex H.toSubgroup ≤ p
    rw [multiplicativeOnKer_relIndex]
    calc Nat.card (multiplicativeOnUnitHom H.toSubgroup f fmul h1).range
        ≤ Nat.card (Multiplicative (ZMod p)) :=
          Nat.card_le_card_of_injective (fun x => ((x : (Multiplicative (ZMod p))ˣ) : Multiplicative (ZMod p)))
            (fun x y hxy => Subtype.ext (Units.ext hxy))
      _ = p := Nat.card_zmod p
  · have h2 : Multiplicative.ofAdd (ψ g) = 1 := hg.2
    exact Multiplicative.ofAdd.injective (h2.trans ofAdd_zero.symm)

end QGalStages

variable {p : ℕ} [Fact p.Prime] (D : Setting p) (n : ℕ)

theorem exists_kTwo : ∃ M₁ M₂ : Subgroup (𝔾 p), IsTrivialisingSubgroupPair D n M₁ M₂ := by
  classical
  obtain ⟨s, hsL, hgen⟩ := ArtinSoluble.exists_generators (K := D.L) (isPrimeSet_pPlaces₂ _)
  let Bf : ℕ → ℕ := fun m => Classical.choose (exists_card_bound p m s.card)
  have hBf : ∀ m, ∀ (κ : Type) [Field κ] [CharP κ p] (G : Subgroup (Matrix (Fin m) (Fin m) κ)ˣ), IsPGroup p G →
      (∃ t : Finset (Matrix (Fin m) (Fin m) κ)ˣ, t.card ≤ s.card ∧
        Subgroup.closure (t : Set (Matrix (Fin m) (Fin m) κ)ˣ) = G) → Finite G ∧ Nat.card G ≤ Bf m :=
    fun m => Classical.choose_spec (exists_card_bound p m s.card)
  let B : ℕ := ∑ m ∈ Finset.range (2 * (n + 1) ^ 2 + 1), Bf m
  have hfin1 := ArtinSoluble.finite_pExt (K := D.L) (isPrimeSet_pPlaces₂ _) B
  let K1 : Subgroup (𝔾 p) := ⨅ U ∈ hfin1.toFinset, (U : Subgroup (𝔾 p))
  have hKOneOpen : IsOpen (K1 : Set (𝔾 p)) := by
    simp only [K1, Subgroup.coe_iInf]
    exact isOpen_biInter_finset (fun U _ => U.isOpen)
  have hK1 : ∀ m, m ≤ 2 * (n + 1) ^ 2 → ∀ (κ : Type) [Field κ] [CharP κ p] (χ : 𝔾 p → Matrix (Fin m) (Fin m) κ),
      (∀ g ∈ D.L, ∀ h ∈ D.L, χ (g * h) = χ g * χ h) → IsLocallyConstant (fun g : D.L.toSubgroup => χ g) →
      (∀ g ∈ D.L, ∃ t : ℕ, χ g ^ p ^ t = 1) → (∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → χ g = 1) →
      ∀ g ∈ K1, χ g = 1 := by
    intro m hm κ _ _ χ hmul hlc hpow hunr g hg
    have hB : ∀ (κ : Type) [Field κ] [CharP κ p] (G : Subgroup (Matrix (Fin m) (Fin m) κ)ˣ), IsPGroup p G →
        (∃ t : Finset (Matrix (Fin m) (Fin m) κ)ˣ, t.card ≤ s.card ∧
          Subgroup.closure (t : Set (Matrix (Fin m) (Fin m) κ)ˣ) = G) → Finite G ∧ Nat.card G ≤ B := by
      intro κ' _ _ G hG ht
      obtain ⟨hfG, hcG⟩ := hBf m κ' G hG ht
      refine ⟨hfG, hcG.trans ?_⟩
      exact Finset.single_le_sum (f := Bf) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    obtain ⟨U, hU, hUχ⟩ := exists_unramOutside_ker_of_rep D.L s hsL hgen hB κ χ hmul hlc hpow hunr
    have hgU : g ∈ (U : Subgroup (𝔾 p)) :=
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg U) (hfin1.mem_toFinset.mpr hU)
    exact hUχ g hgU
  obtain ⟨N1, hN1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hKOneOpen.inter D.L.isOpen)
    ⟨K1.one_mem, D.L.one_mem⟩
  let H1 : LimitField p := N1.toOpenSubgroup
  have hfin2 := ArtinSoluble.finite_pExt (K := H1) (isPrimeSet_pPlaces₂ _) p
  let K2 : Subgroup (𝔾 p) := ⨅ U ∈ hfin2.toFinset, (U : Subgroup (𝔾 p))
  have hKTwoOpen : IsOpen (K2 : Set (𝔾 p)) := by
    simp only [K2, Subgroup.coe_iInf]
    exact isOpen_biInter_finset (fun U _ => U.isOpen)
  obtain ⟨N2, hN2⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hKTwoOpen.inter H1.isOpen)
    ⟨K2.one_mem, H1.one_mem⟩
  refine ⟨H1.toSubgroup, N2.toOpenSubgroup.toSubgroup, ?_⟩
  have hH1 : ∀ g ∈ H1.toSubgroup, g ∈ K1 ∧ g ∈ D.L := fun g hg => hN1 hg
  exact {
    le₁ := fun g hg => (hH1 g hg).2
    le₂ := fun g hg => (hN2 hg).2
    normal₁ := fun g _ h hh => N1.isNormal'.conj_mem h hh g
    normal₂ := fun g _ h hh => N2.isNormal'.conj_mem h hh g
    isOpen := N2.isOpen'
    mu := by
      intro g hg
      have hK : g ∈ D.K.K := (hH1 g hg).2.2
      exact (dvd_pow_self (p : ℤ_[p]) D.a_pos.ne').trans (D.K_mu g hK)
    reps := fun m hm κ _ _ χ hmul hlc hpow hunr g hg => hK1 m hm κ χ hmul hlc hpow hunr g (hH1 g hg).1
    chars := by
      intro ψ hmul hlc hunr g hg
      obtain ⟨U, hU, hUψ⟩ := exists_unramOutside_ker_of_exponent_p_class H1 ψ hmul hlc hunr
      have hgK2 : g ∈ K2 := (hN2 hg).1
      exact hUψ g (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hgK2 U) (hfin2.mem_toFinset.mpr hU)) }

end ArtinAllFieldsProofs.EventuallyFullOrder
