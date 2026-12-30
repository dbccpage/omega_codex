import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.CharacterFields
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionExistence
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.rk_l3
open ArtinSoluble
open scoped Pointwise
open DworkFamily.St (Fld Qb AbsGaloisRat Gal DecompositionGroupAt Ine Zb)
open ArtinGalois.Data (CycExt Ground LocChar)

def PowMemGaloisModInertia (v : QPlace) (f : GQ) (L : Fld) (n : ℕ) : Prop := ∃ y ∈ Gal L, (f ^ n)⁻¹ * y ∈ v.I

theorem powMemGaloisModInertia_zero (v : QPlace) (f : GQ) (L : Fld) : PowMemGaloisModInertia v f L 0 :=
  ⟨1, one_mem _, by simp⟩

def IsDeg (v : QPlace) (f : GQ) (L : Fld) (d : ℕ) : Prop := ∀ n, PowMemGaloisModInertia v f L n ↔ d ∣ n

theorem pow_coset {v : QPlace} {a b : GQ} (ha : a ∈ v.D) (h : a⁻¹ * b ∈ v.I) (k : ℕ) :
    (a ^ k)⁻¹ * b ^ k ∈ v.I := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := QPlace.conj_mem_I (inv_mem ha) ih
    have e : (a ^ (k + 1))⁻¹ * b ^ (k + 1) = a⁻¹ * ((a ^ k)⁻¹ * b ^ k) * a⁻¹⁻¹ * (a⁻¹ * b) := by
      rw [pow_succ a, pow_succ b]; group
    rw [e]
    exact mul_mem h2 h

theorem step {p : ℕ} [Fact p.Prime] {F KM Ω : Fld} (hΩ : ArtinGalois.Data.OmegaP (p := p) F KM Ω) {v : QPlace} {f : GQ}
    (hf : v.IsFrob f) {L : Fld} (hL : FiniteDimensional ℚ L) (hFL : F ≤ L) (hLΩ : L ≤ Ω) {l : ℕ} (hl : l.Prime)
    {d : ℕ} (hd : IsDeg v f L d) :
    ∃ L', CycExt l L L' ∧ L' ≤ Ω ∧ ∀ n, PowMemGaloisModInertia v f L' n → d * l ∣ n := by
  have := Fact.mk hl
  have hPm := v.isMaximal
  obtain ⟨χ, hχ, hχI, φ, hφ, hφ1⟩ := ArtinGaloisProofs.UnramifiedCharacterFieldExistence.exists_unrChar hL v.char_prime
    (P := v.ideal) ⟨v.isMaximal, v.char_mem⟩ hl.pos
  obtain ⟨ψ, hψ, ⟨F1, hLF1, hF1Ω, hF1, hψc⟩, ⟨g0, hg0, hg0'⟩, hψP⟩ :=
    ((hΩ.2.2.2.2.2 L hFL hLΩ hL).2 l hl {v.ideal} (fun _ => χ)
      (fun P hP => by rw [Finset.mem_singleton] at hP; subst hP; exact ⟨v.isMaximal, hχ⟩)
      (fun P hP P' hP' _ => by rw [Finset.mem_singleton] at hP hP'; rw [hP, hP']))
  have hψ1 : ψ 1 = 0 := by simpa using hψ 1 (one_mem _) 1 (one_mem _)
  let Ψ : Gal L →* Multiplicative (ZMod l) :=
    { toFun := fun g => Multiplicative.ofAdd (ψ g.1)
      map_one' := by simp [hψ1]
      map_mul' := fun a b => by
        rw [Subgroup.coe_mul, hψ _ a.2 _ b.2]; rfl }
  obtain ⟨L', hc, hG, hle⟩ := cyc_of_hom Ψ hF1 (fun g hg => by
    show Multiplicative.ofAdd (ψ g.1) = 1
    have := hψc 1 (one_mem _) g hg
    rw [one_mul, hψ1] at this
    rw [this]; rfl)
  have hcard : Nat.card Ψ.range = l := by
    have h1 : Nat.card Ψ.range ∣ l := by
      have := Subgroup.card_subgroup_dvd_card Ψ.range
      rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
    rcases (Nat.dvd_prime hl).1 h1 with h | h
    · exfalso
      rw [Subgroup.card_eq_one] at h
      have : Ψ ⟨g0, hg0⟩ ∈ Ψ.range := ⟨_, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      exact hg0' (Multiplicative.ofAdd.injective this)
    · exact h
  refine ⟨L', hcard ▸ hc, hle.trans (sup_le hLΩ hF1Ω), fun n hn => ?_⟩
  obtain ⟨y, hy, hyI⟩ := (hd d).2 dvd_rfl
  have hfD : f ∈ v.D := hf.mem_D
  have hyD : y ∈ v.D := by
    simpa using mul_mem (pow_mem hfD d) (v.I_le_D hyI)
  have decD : ∀ {x : GQ}, x ∈ v.D → x ∈ DecompositionGroupAt v.ideal := fun {x} hx => v.D_eq.le hx
  have key : ∀ (k : ℕ) (z : GQ), z ∈ Gal L → (f ^ (d * k))⁻¹ * z ∈ v.I → χ z = k • χ y := by
    intro k z hz hzI
    have h1 : (f ^ (d * k))⁻¹ * y ^ k ∈ v.I := by
      rw [pow_mul]; exact pow_coset (pow_mem hfD d) hyI k
    have hi : (y ^ k)⁻¹ * z ∈ v.I := by
      simpa [mul_assoc] using mul_mem (inv_mem h1) hzI
    have hiL : (y ^ k)⁻¹ * z ∈ Gal L := mul_mem (inv_mem (pow_mem hy k)) hz
    have hykD : y ^ k ∈ DecompositionGroupAt v.ideal ⊓ Gal L := ⟨decD (pow_mem hyD k), pow_mem hy k⟩
    have hpow : ∀ j : ℕ, χ (y ^ j) = j • χ y := fun j => by
      induction j with
      | zero => simpa using hχ.1 1 (one_mem _) 1 (one_mem _)
      | succ j ih =>
        rw [pow_succ, hχ.1 _ ⟨decD (pow_mem hyD j), pow_mem hy j⟩ _ ⟨decD hyD, hy⟩, ih, succ_nsmul]
    have := hχ.1 _ hykD ((y ^ k)⁻¹ * z) ⟨decD (v.I_le_D hi), hiL⟩
    rw [mul_inv_cancel_left] at this
    rw [this, hpow, hχI _ ⟨hi, hiL⟩, add_zero]
  have hy0 : χ y ≠ 0 := by
    obtain ⟨hadd, N, hN, hloc⟩ := hχ
    intro h0
    have := hN
    let U : Subgroup GQ := (Gal (L ⊔ N)).normalCore
    have ho : IsOpen (Gal (L ⊔ N) : Set GQ) := open_of_fd (inferInstance : FiniteDimensional ℚ (L ⊔ N : Fld))
    have := Subgroup.quotient_finite_of_isOpen _ ho
    have := Subgroup.finiteIndex_of_finite_quotient (H := (Gal (L ⊔ N) : Subgroup GQ))
    have hUo : IsOpen (U : Set GQ) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ ho))
    have hφD : φ ∈ v.D := v.D_eq.ge hφ.1
    obtain ⟨j, i, hi, e⟩ := QPlace.IsFrob.generates hf (U := U) hUo hφD
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, QuotientGroup.eq] at e
    have hu : φ⁻¹ * (f ^ j * i) ∈ Gal (L ⊔ N) := Subgroup.normalCore_le _ e
    have hzL : f ^ j * i ∈ Gal L := by
      simpa using mul_mem hφ.2 (gal_anti le_sup_left hu)
    obtain ⟨k, rfl⟩ := (hd j).1 ⟨_, hzL, by simpa using hi⟩
    have hz0 := key k _ hzL (by simpa using hi)
    rw [h0, smul_zero] at hz0
    have := hloc φ hφ (φ⁻¹ * (f ^ (d * k) * i))
      ⟨(DecompositionGroupAt v.ideal ⊓ Gal L).mul_mem ((DecompositionGroupAt v.ideal ⊓ Gal L).inv_mem hφ)
        ⟨decD (v.D.mul_mem (pow_mem hfD _) (v.I_le_D hi)), hzL⟩, gal_anti le_sup_right hu⟩
    rw [mul_inv_cancel_left, hz0, hφ1] at this
    exact zero_ne_one this
  obtain ⟨z, hz, hzI⟩ := hn
  obtain ⟨hzL, hzψ⟩ := (hG z).1 hz
  obtain ⟨k, rfl⟩ := (hd n).1 ⟨z, hzL, hzI⟩
  have hzD : z ∈ v.D := by
    simpa using mul_mem (pow_mem hfD (d * k)) (v.I_le_D hzI)
  have h0 : ψ z = 0 := Multiplicative.ofAdd.injective hzψ
  rw [hψP _ (Finset.mem_singleton_self _) z ⟨decD hzD, hzL⟩, key k z hzL hzI, nsmul_eq_mul] at h0
  have hk : (k : ZMod l) = 0 := (mul_eq_zero.1 h0).resolve_right hy0
  exact mul_dvd_mul_left d ((ZMod.natCast_eq_zero_iff k l).1 hk)

theorem inert_tower {p : ℕ} [Fact p.Prime] {F KM Ω : Fld} (hΩ : ArtinGalois.Data.OmegaP (p := p) F KM Ω) {v : QPlace}
    {f : GQ} (hf : v.IsFrob f) (hdeg : ∀ L : Fld, FiniteDimensional ℚ L → ∃ d, IsDeg v f L d) :
    ∀ n : ℕ, 0 < n → ∀ (L : Fld) (d : ℕ), FiniteDimensional ℚ L → F ≤ L → L ≤ Ω → IsDeg v f L d →
      ∃ L' : Fld, FiniteDimensional ℚ L' ∧ L ≤ L' ∧ L' ≤ Ω ∧ ∀ j, PowMemGaloisModInertia v f L' j → d * n ∣ j := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro _ L d hL _ hLΩ hd; exact ⟨L, hL, le_rfl, hLΩ, fun j hj => by simpa using (hd j).1 hj⟩
  | prime l hl =>
    intro _ L d hL hFL hLΩ hd
    obtain ⟨L', hc, hΩ', h⟩ := step hΩ hf hL hFL hLΩ hl hd
    exact ⟨L', hc.2.1, hc.1, hΩ', h⟩
  | mul a b iha ihb =>
    intro h0 L d hL hFL hLΩ hd
    obtain ⟨L1, f1, h1, o1, d1⟩ := iha (Nat.pos_of_mul_pos_right h0) L d hL hFL hLΩ hd
    obtain ⟨e, he⟩ := hdeg L1 f1
    obtain ⟨L2, f2, h2, o2, d2⟩ := ihb (Nat.pos_of_mul_pos_left h0) L1 e f1 (hFL.trans h1) o1 he
    refine ⟨L2, f2, h1.trans h2, o2, fun j hj => ?_⟩
    rw [← mul_assoc]
    exact (mul_dvd_mul_right (d1 e ((he e).2 dvd_rfl)) b).trans (d2 j hj)

end ArtinGaloisProofs.rk_l3
