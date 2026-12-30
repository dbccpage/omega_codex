import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.PlaceRepresentatives
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology
noncomputable section
namespace ArtinGaloisProofs.B3pre2

theorem twistedHom_map_one_of_char_one {n : ℕ} {A : Type} [CommRing A] {η : AbsGaloisRat → ℤˣ} {H : Subgroup AbsGaloisRat} {r : AbsGaloisRat → GL (Fin n) A}
    (hr : IsTwistedGroupHom η H r) (h1 : η 1 = 1) : r 1 = 1 := by
  have := hr 1 (one_mem _) 1 (one_mem _)
  simp only [mul_one, h1, th, if_true] at this
  exact (mul_eq_left.1 this.symm)

theorem ghom_map_inv {n : ℕ} {A : Type} [CommRing A] {η : AbsGaloisRat → ℤˣ} {H : Subgroup AbsGaloisRat} {r : AbsGaloisRat → GL (Fin n) A}
    (hr : IsTwistedGroupHom η H r) (h1 : η 1 = 1) {σ : AbsGaloisRat} (hσ : σ ∈ H) (hη : η σ = 1) : r σ⁻¹ = (r σ)⁻¹ := by
  have := hr σ hσ σ⁻¹ (inv_mem hσ)
  simp only [mul_inv_cancel, hη, th, if_true, twistedHom_map_one_of_char_one hr h1] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem twistedHom_map_conj {n : ℕ} {A : Type} [CommRing A] {η : AbsGaloisRat → ℤˣ} {H : Subgroup AbsGaloisRat} {r : AbsGaloisRat → GL (Fin n) A}
    (hr : IsTwistedGroupHom η H r) (h1 : η 1 = 1) {σ h : AbsGaloisRat} (hσ : σ ∈ H) (hh : h ∈ H) (hησ : η σ = 1) (hηh : η h = 1) :
    r (σ * h * σ⁻¹) = r σ * r h * (r σ)⁻¹ := by
  rw [mul_assoc, hr σ hσ (h * σ⁻¹) (mul_mem hh (inv_mem hσ)), hr h hh σ⁻¹ (inv_mem hσ), ghom_map_inv hr h1 hσ hησ]
  simp only [hησ, hηh, th, if_true, mul_assoc]

theorem ghom_conj_eq_one {n : ℕ} {A : Type} [CommRing A] {η : AbsGaloisRat → ℤˣ} {H : Subgroup AbsGaloisRat} {r : AbsGaloisRat → GL (Fin n) A}
    (hr : IsTwistedGroupHom η H r) (h1 : η 1 = 1) {σ h : AbsGaloisRat} (hσ : σ ∈ H) (hh : h ∈ H) (hrh : r h = 1) (hηh : η h = 1) :
    r (σ * h * σ⁻¹) = 1 := by
  rw [mul_assoc, hr σ hσ (h * σ⁻¹) (mul_mem hh (inv_mem hσ)), hr h hh σ⁻¹ (inv_mem hσ), hrh, hηh]
  have := hr σ hσ σ⁻¹ (inv_mem hσ)
  rw [mul_inv_cancel, twistedHom_map_one_of_char_one hr h1] at this
  simp only [th, if_true, one_mul] at this ⊢
  exact this.symm

theorem conj_mem_inertia_of_mem_smul₃ {σ g : AbsGaloisRat} {P : Ideal Zb} (hg : g ∈ Ine (σ • P)) : σ⁻¹ * g * σ ∈ Ine P := by
  intro x
  have h : g • (σ • x) - σ • x ∈ σ • P := hg (σ • x)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, inv_smul_smul] at h
  show (σ⁻¹ * g * σ) • x - x ∈ P
  rwa [mul_smul, mul_smul]

theorem dec_conj {σ g : AbsGaloisRat} {P : Ideal Zb} (hg : g ∈ DecompositionGroupAt (σ • P)) : σ⁻¹ * g * σ ∈ DecompositionGroupAt P := by
  show (σ⁻¹ * g * σ) • P = P
  have h : g • σ • P = σ • P := hg
  rw [mul_smul, mul_smul, h, inv_smul_smul]

theorem two_primes {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (hne : l ≠ l') {P : Ideal Zb} (hP : P ≠ ⊤)
    (h1 : (l : Zb) ∈ P) (h2 : (l' : Zb) ∈ P) : False := by
  have hc : IsCoprime (l : ℤ) (l' : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 hne)
  obtain ⟨a, b, hab⟩ := hc
  apply hP
  rw [Ideal.eq_top_iff_one]
  have : ((a * l + b * l' : ℤ) : Zb) = 1 := by rw [hab]; simp
  rw [← this]; push_cast
  exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

theorem castRank_eq_one_iff {p' m n : ℕ} [Fact p'.Prime] (h : m = n) (r : Rep p' n) (g : AbsGaloisRat) : castRepDimension h r g = 1 ↔ r g = 1 := by
  subst h; rfl

theorem finite_image_castRank_iff {p' m n : ℕ} [Fact p'.Prime] (h : m = n) (r : Rep p' n) (S : Set AbsGaloisRat) :
    (castRepDimension h r '' S).Finite ↔ (r '' S).Finite := by
  subst h; rfl

theorem kill {p : ℕ} [Fact p.Prime] {n : ℕ} {E : LocalLiftingRing.Cf p} (fd : FiniteDimensional ℚ_[p] E) {F : Fld}
    {r : AbsGaloisRat → GL (Fin n) (LocalLiftingRing.OE E)} (hc : LocalLiftingRing.Cont (Gal F) (Ring.jacobson (LocalLiftingRing.OE E)) r) {S : Set AbsGaloisRat}
    (hS : (r '' (S ∩ (Gal F : Set AbsGaloisRat))).Finite) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ Normal ℚ K ∧ ∀ g ∈ S, g ∈ Gal F → g ∈ Gal K → r g = 1 := by
  have := LocalLiftingRing.noethO fd
  set J := Ring.jacobson (LocalLiftingRing.OE E)
  have hJ : J ≠ ⊤ := by rw [show J = _ from jacobson_integers_eq_maximalIdeal E]; exact IsLocalRing.maximalIdeal.isMaximal _ |>.ne_top
  have hK : ⨅ i : ℕ, J ^ i = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ
  have hN : ∀ v : GL (Fin n) (LocalLiftingRing.OE E), v ≠ 1 → ∃ N : ℕ, ¬ ∀ i j, (v.val - 1) i j ∈ J ^ N := by
    intro v hv
    by_contra hcon
    push Not at hcon
    apply hv
    refine Units.ext (Matrix.ext fun i j => ?_)
    have : (v.val - 1) i j ∈ ⨅ i : ℕ, J ^ i := Ideal.mem_iInf.2 fun N => hcon N i j
    rw [hK, Ideal.mem_bot, Matrix.sub_apply, sub_eq_zero] at this
    simpa using this
  choose Nf hNf using hN
  let Nv : GL (Fin n) (LocalLiftingRing.OE E) → ℕ := fun v => if h : v ≠ 1 then Nf v h else 0
  let N := hS.toFinset.sup Nv
  obtain ⟨U, hU, hUg⟩ := hc N
  obtain ⟨K, hKf, hKn, hKU⟩ := nhds_ex hU
  refine ⟨K, hKf, hKn, fun g hgS hgF hgK => ?_⟩
  by_contra hne
  have hmem : r g ∈ hS.toFinset := (Set.Finite.mem_toFinset hS).2 ⟨g, ⟨hgS, hgF⟩, rfl⟩
  have hle : Nv (r g) ≤ N := Finset.le_sup hmem
  have hv : Nv (r g) = Nf (r g) hne := dif_pos hne
  apply hNf (r g) hne
  intro i j
  have := hUg g (hKU hgK) hgF i j
  exact Ideal.pow_le_pow_right (hv ▸ hle) this

end ArtinGaloisProofs.B3pre2
