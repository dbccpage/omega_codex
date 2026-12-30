import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.SignedPermutations
noncomputable section
namespace ArtinSoluble.R
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem Setting.Layer.exists_exponent (L : D.Layer) : ∃ k : ℕ, ∀ a : L.Gal, a ^ (2 * p ^ k) = 1 := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (Setting.Layer.isPGroup_ker (le_top : L ≤ ⊤))
  refine ⟨k, fun a => ?_⟩
  have : a ^ 2 ∈ (Setting.Layer.res (le_top : L ≤ ⊤)).ker := by
    obtain ⟨g, rfl⟩ := L.toGal_surjective a
    rw [MonoidHom.mem_ker, ← map_pow, res_toGal, toGal_eq_one]
    exact D.mem_Kω.2 ⟨(g ^ 2).2, by simp [Int.units_sq]⟩
  rw [pow_mul, ← hk]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, this⟩ : (Setting.Layer.res (le_top : L ≤ ⊤)).ker)))

variable (D) in
structure Relabel where
  lam : ℤ_[p]ˣ
  sgn : D.Probe ⊕ D.Probe → ℤˣ
  shift : D.Probe ⊕ D.Probe → D.GK

namespace Relabel
variable (j : Relabel D) {L B : D.Layer}

theorem exists_exp (k : ℕ) : ∃ m : ℕ, Odd m ∧ (p : ℤ_[p]) ^ k ∣ j.lam - m := by
  have h := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k j.lam.1)
  rcases Nat.even_or_odd (j.lam.1.appr k) with e | e
  · exact ⟨_ + p ^ k, e.add_odd D.p_odd.pow, by push_cast; rw [← sub_sub]; exact dvd_sub h dvd_rfl⟩
  · exact ⟨_, e, h⟩

theorem zpow_congr {G : Type} [Group G] {a : G} {k : ℕ} {m m' : ℤ} (ha : a ^ p ^ k = 1)
    (h : (p : ℤ_[p]) ^ k ∣ j.lam - m) (h' : (p : ℤ_[p]) ^ k ∣ j.lam - m') : a ^ m = a ^ m' := by
  obtain ⟨c, hc⟩ : (p ^ k : ℤ) ∣ m - m' := (PadicInt.pow_p_dvd_int_iff _ _).1 (by simpa using dvd_sub h' h)
  rw [← mul_inv_eq_one, ← zpow_sub, hc, zpow_mul]; norm_cast; simp [ha]

theorem zpow_congr_odd {G : Type} [Group G] {a : G} {k : ℕ} {m m' : ℤ} (ha : a ^ (2 * p ^ k) = 1) (o : Odd m) (o' : Odd m')
    (h : (p : ℤ_[p]) ^ k ∣ j.lam - m) (h' : (p : ℤ_[p]) ^ k ∣ j.lam - m') : a ^ m = a ^ m' := by
  have h1 : (p ^ k : ℤ) ∣ m - m' := (PadicInt.pow_p_dvd_int_iff _ _).1 (by simpa using dvd_sub h' h)
  have cop : IsCoprime (2 : ℤ) (p ^ k) := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 D.p_odd)).pow_right
  obtain ⟨c, hc⟩ := cop.mul_dvd (o.sub_odd o').two_dvd h1
  rw [← mul_inv_eq_one, ← zpow_sub, hc, zpow_mul]; norm_cast; simp [ha]

theorem exists_toGal_eq_zpow (g : D.GK) : ∃ h : D.GK, ∀ (L : D.Layer) (k : ℕ) (m : ℤ), L.toGal g ^ (2 * p ^ k) = 1 → Odd m →
    (p : ℤ_[p]) ^ k ∣ j.lam - m → L.toGal h = L.toGal g ^ m := by
  choose n o hn using j.exists_exp
  obtain ⟨h, hh⟩ := exists_clusterPt_of_compactSpace (map (fun k => g ^ n k) atTop)
  refine ⟨h, fun L k m hk om hm => ?_⟩
  have : ∀ᶠ x : D.GK in 𝓝 h, (h : 𝔾 p)⁻¹ * x ∈ L.U :=
    (L.U.isOpen.preimage (f := fun x : D.GK => (h : 𝔾 p)⁻¹ * x) (by fun_prop)).mem_nhds (by simp)
  obtain ⟨i, hi, e⟩ := frequently_atTop.1 (MapClusterPt.frequently hh this) k
  rw [L.toGal_eq.2 e, map_pow, ← zpow_natCast]
  exact j.zpow_congr_odd hk (by simpa using o i) om ((pow_dvd_pow _ hi).trans (by simpa using hn i)) hm

def pw (g : D.GK) : D.GK := (j.exists_toGal_eq_zpow g).choose

theorem toGal_pw_eq_zpow_of_odd {g : D.GK} {k : ℕ} {m : ℤ} (hk : L.toGal g ^ (2 * p ^ k) = 1) (o : Odd m)
    (hm : (p : ℤ_[p]) ^ k ∣ j.lam - m) : L.toGal (j.pw g) = L.toGal g ^ m := (j.exists_toGal_eq_zpow g).choose_spec L k m hk o hm

theorem toGal_pw_eq_zpow_of_pow_eq_one {g : D.GK} {k : ℕ} {m : ℤ} (hk : L.toGal g ^ p ^ k = 1)
    (hm : (p : ℤ_[p]) ^ k ∣ j.lam - m) : L.toGal (j.pw g) = L.toGal g ^ m := by
  obtain ⟨n, o, hn⟩ := j.exists_exp k
  rw [j.toGal_pw_eq_zpow_of_odd (k := k) (m := n) (by rw [pow_mul', hk, one_pow]) (by simpa) (by simpa)]
  exact j.zpow_congr hk (by simpa) hm

variable (L) in
def exp : ℕ := (j.exists_exp (L.exists_exponent.choose + 1)).choose

variable (L) in
theorem exp_spec : ∃ k : ℕ, (∀ a : L.Gal, a ^ (2 * p ^ k) = 1) ∧ Odd (j.exp L) ∧ (p : ℤ_[p]) ^ k ∣ j.lam - j.exp L ∧
    (j.exp L).Coprime (2 * p ^ k) := by
  obtain ⟨o, h⟩ : Odd (j.exp L) ∧ (p : ℤ_[p]) ^ _ ∣ j.lam - j.exp L := (j.exists_exp (L.exists_exponent.choose + 1)).choose_spec
  refine ⟨_, L.exists_exponent.choose_spec, o, (pow_dvd_pow _ (Nat.le_succ _)).trans h,
    .mul_right (Nat.coprime_two_right.2 o) (.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun d => ?_).symm)⟩
  have := dvd_add ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h) (Nat.cast_dvd_cast d)
  exact PadicInt.prime_p.not_unit (isUnit_of_dvd_unit this (by simp))

theorem toGal_pw_eq_pow_exp (g : D.GK) : L.toGal (j.pw g) = L.toGal g ^ j.exp L := by
  obtain ⟨k, hk, o, h, -⟩ := j.exp_spec L
  exact_mod_cast j.toGal_pw_eq_zpow_of_odd (m := j.exp L) (hk _) (by simpa) (by simpa)

variable (L) in
theorem bijective_pow : Function.Bijective fun a : L.Gal => a ^ j.exp L := by
  obtain ⟨k, hk, -, -, h⟩ := j.exp_spec L
  refine Finite.surjective_iff_bijective.1 fun a => ?_
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (h.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (hk a)))
  exact ⟨a ^ m, by rwa [pow_right_comm] at hm⟩

variable (L) in
def fibre (i : D.Probe ⊕ D.Probe) : Equiv.Perm L.Gal :=
  (Equiv.ofBijective _ (j.bijective_pow L)).trans (Equiv.mulRight (L.toGal (j.shift i)))

theorem fibre_apply (i) (a : L.Gal) : j.fibre L i a = a ^ j.exp L * L.toGal (j.shift i) := rfl

theorem fibre_toGal (i) (g : D.GK) : j.fibre L i (L.toGal g) = L.toGal (j.pw g * j.shift i) := by
  rw [map_mul, toGal_pw_eq_pow_exp, fibre_apply]

theorem res_fibre (h : L ≤ B) (i) (a : L.Gal) : Setting.Layer.res h (j.fibre L i a) = j.fibre B i (Setting.Layer.res h a) := by
  obtain ⟨g, rfl⟩ := L.toGal_surjective a
  simp only [fibre_toGal, Setting.Layer.res_toGal]

theorem fibre_mul (h : L.Abelian) (i) (a b : L.Gal) : j.fibre L i (a * b) = a ^ j.exp L * j.fibre L i b := by
  rw [fibre_apply, fibre_apply, Commute.mul_pow (h.mul_comm a b), mul_assoc]

variable {M : Type} [AddCommGroup M]

def fn (v : D.Probe ⊕ D.Probe → D.GK → M) : D.Probe ⊕ D.Probe → D.GK → M :=
  fun i g => j.sgn i • v i (j.pw g * j.shift i)

variable (L) (Q : Finset D.Probe) (R : Type) [CommRing R]

def perm : Equiv.Perm (L.Places Q ⊕ L.Places Q) :=
  Equiv.Perm.sumCongr (Equiv.prodCongrRight fun q => j.fibre L (.inl q)) (Equiv.prodCongrRight fun q => j.fibre L (.inr q))

def signs (x : L.Places Q ⊕ L.Places Q) : ℤˣ := j.sgn (x.map (·.1.1) (·.1.1))

def equiv : (L.Places Q ⊕ L.Places Q → R) ≃ₗ[R] L.Places Q ⊕ L.Places Q → R :=
  SignedPerm.equiv R (j.perm L Q) (j.signs L Q)

@[simp] theorem equiv_inl (v) (z : L.Places Q) :
    j.equiv L Q R v (.inl z) = j.sgn (.inl z.1) • v (.inl (z.1, j.fibre L (.inl z.1) z.2)) := rfl
@[simp] theorem equiv_inr (v) (z : L.Places Q) :
    j.equiv L Q R v (.inr z) = j.sgn (.inr z.1) • v (.inr (z.1, j.fibre L (.inr z.1) z.2)) := rfl

end Relabel
end ArtinSoluble.R
