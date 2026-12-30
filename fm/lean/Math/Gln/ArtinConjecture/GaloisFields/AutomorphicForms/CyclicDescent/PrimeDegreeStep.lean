import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.TwistsAndInvariance

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

structure St (E : Fld) (G : Subgroup AbsGaloisRat) (l : ℕ) (L L' : Fld) [NumberField L] (η : Gal L →* ℂˣ) (σ : AbsGaloisRat) : Prop where
  le : L ≤ L'
  pl : l.Prime
  odd : Odd l
  cyc : ArtinGalois.Data.CycExt l L L'
  tc : IsTotallyComplex L
  mem : σ ∈ Gal L
  nmem : σ ∉ Gal L'
  ker : ∀ g : Gal L, η g = 1 ↔ g.1 ∈ Gal L'
  pow : η ^ l = 1
  hE : ∀ a b : AbsGaloisRat, a * b ∈ Gal E ↔ (a ∈ Gal E ↔ b ∈ Gal E)
  LE : Gal L ≤ Gal E
  pG : ∀ g ∈ G, ∀ x ∈ L, g x ∈ L
  pG' : ∀ g ∈ G, ∀ x ∈ L', g x ∈ L'
  comm : ∀ g ∈ G, ∀ x ∈ Gal L, g * x * g⁻¹ * x⁻¹ ∈ Gal L'
  cop : ∃ m : ℕ, m.Coprime l ∧ ∀ h ∈ G, h ^ m ∈ Gal L
  hc : ∃ c ∈ G, c ∉ Gal E

def Inv {L : Fld} [NumberField L] {n : ℕ} (E : Fld) (G : Subgroup AbsGaloisRat) (φ : RamanujanSelberg.G L n → ℂ) : Prop :=
  ∀ g ∈ G, HasConjugateParameters E g φ φ

variable {E : Fld} {G : Subgroup AbsGaloisRat} {l : ℕ} {L L' : Fld} [NumberField L] [NumberField L'] {η : Gal L →* ℂˣ}
  {σ : AbsGaloisRat} {n : ℕ}

omit [NumberField L] in
theorem character_zpow_add (χ : Gal L →* ℂˣ) (a b : ℤ) : χ ^ (a + b) = χ ^ a * χ ^ b := MonoidHom.ext fun g => zpow_add (χ g) a b
omit [NumberField L] in
theorem character_zpow_neg (χ : Gal L →* ℂˣ) (a : ℤ) : χ ^ (-a) = (χ ^ a)⁻¹ := MonoidHom.ext fun g => zpow_neg (χ g) a
omit [NumberField L] in
theorem character_zpow_mul (χ : Gal L →* ℂˣ) (a b : ℤ) : χ ^ (a * b) = (χ ^ a) ^ b := MonoidHom.ext fun g => zpow_mul (χ g) a b
omit [NumberField L] in
theorem character_zpow_zero (χ : Gal L →* ℂˣ) : χ ^ (0 : ℤ) = 1 := MonoidHom.ext fun g => zpow_zero (χ g)
omit [NumberField L] in
theorem character_zpow_one (χ : Gal L →* ℂˣ) : χ ^ (1 : ℤ) = χ := MonoidHom.ext fun g => zpow_one (χ g)
omit [NumberField L] in
theorem character_zpow_natCast (χ : Gal L →* ℂˣ) (a : ℕ) : χ ^ (a : ℤ) = χ ^ a := MonoidHom.ext fun g => zpow_natCast (χ g) a

theorem tt_zpow {χ : Gal L →* ℂˣ} {φ : RamanujanSelberg.G L n → ℂ} (t : HasTwistedParameters χ φ φ) (b : ℤ) : HasTwistedParameters (χ ^ b) φ φ := by
  induction b using Int.induction_on with
  | zero => exact (tt_one (character_zpow_zero χ)).2 (Eventually.of_forall fun _ => rfl)
  | succ i ih => rw [character_zpow_add, character_zpow_one]; exact tt_comp ih t
  | pred i ih => rw [sub_eq_add_neg, character_zpow_add, character_zpow_neg χ 1, character_zpow_one]; exact tt_comp ih (tt_symm t)

theorem St.zpow_one' (S : St E G l L L' η σ) {k : ℤ} (h : (l : ℤ) ∣ k) : η ^ k = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [character_zpow_mul, character_zpow_natCast, S.pow]
  exact MonoidHom.ext fun g => one_zpow t

theorem St.zpow_top (S : St E G l L L' η σ) (k : ℤ) (g : Gal L) (h : g.1 ∈ Gal L') : (η ^ k) g = 1 := by
  show (η g) ^ k = 1
  rw [(S.ker g).2 h, one_zpow]

theorem St.free (S : St E G l L L' η σ) (hB : CyclicBaseChangeHypothesis) (hn : 0 < n) {φ : RamanujanSelberg.G L n → ℂ} {ψ : RamanujanSelberg.G L' n → ℂ} (c : IsAlmostSphericalCuspForm φ)
    (c' : IsAlmostSphericalCuspForm ψ) (b : HasBaseChangeParameters φ ψ) {k : ℤ} (t : HasTwistedParameters (η ^ k) φ φ) : (l : ℤ) ∣ k := by
  by_contra hk
  obtain ⟨x, y, e⟩ := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 S.pl)).2 hk
  have := S.tc
  have h := ((hB L L' S.le l σ η S.pl S.cyc S.mem S.nmem S.ker n hn).1 φ c).1 ⟨ψ, baseChange_of_bb c c' b⟩
  refine h (tw_of_tt c c ?_)
  have e' : η = (η ^ k) ^ y := by
    conv_lhs => rw [← character_zpow_one η, ← e, character_zpow_add, S.zpow_one' (dvd_mul_left (l : ℤ) x), mul_comm y k, character_zpow_mul]
    exact MonoidHom.ext fun g => one_mul _
  rw [e']
  exact tt_zpow t y

theorem St.twist (S : St E G l L L' η σ) (hT : InTw) (k : ℤ) {φ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ) :
    ∃ ψ, IsAlmostSphericalCuspForm ψ ∧ HasTwistedParameters (η ^ k) φ ψ := by
  refine tt_ex hT ?_ c
  have ho : IsOpen (((Gal L').subgroupOf (Gal L) : Subgroup (Gal L)) : Set (Gal L)) :=
    (IntermediateField.fixingSubgroup_isOpen L').preimage continuous_subtype_val
  exact Subgroup.isOpen_mono (fun g hg => S.zpow_top k g hg) ho

theorem St.fibre (S : St E G l L L' η σ) (hB : CyclicBaseChangeHypothesis) (hn : 0 < n) {φ φ₁ : RamanujanSelberg.G L n → ℂ} {ψ : RamanujanSelberg.G L' n → ℂ} (c : IsAlmostSphericalCuspForm φ)
    (c₁ : IsAlmostSphericalCuspForm φ₁) (c' : IsAlmostSphericalCuspForm ψ) (b : HasBaseChangeParameters φ ψ) (b₁ : HasBaseChangeParameters φ₁ ψ) : ∃ k : ℤ, HasTwistedParameters (η ^ k) φ φ₁ := by
  have := S.tc
  obtain ⟨i, h⟩ := (hB L L' S.le l σ η S.pl S.cyc S.mem S.nmem S.ker n hn).2.2.1 φ φ₁ ψ (baseChange_of_bb c c' b)
    (baseChange_of_bb c₁ c' b₁)
  exact ⟨i, by rw [character_zpow_natCast]; exact tt_of_tw c c₁ h⟩

def sg (E : Fld) (g : AbsGaloisRat) : ℤ := if g ∈ Gal E then 1 else -1

theorem St.key (S : St E G l L L' η σ) {g : AbsGaloisRat} (hg : g ∈ G) {φ φ₁ ψ ψ₁ : RamanujanSelberg.G L n → ℂ} {k : ℤ}
    (a : HasConjugateParameters E g φ ψ) (t : HasTwistedParameters (η ^ k) φ φ₁) (a₁ : HasConjugateParameters E g φ₁ ψ₁) : HasTwistedParameters (η ^ (sg E g * k)) ψ ψ₁ := by
  have hχ : ∀ (f : Gal L) (h : g⁻¹ * f.1 * g ∈ Gal L), (η ^ k) ⟨_, h⟩ = (η ^ k) f := fun f h => by
    have h1 := S.comm g⁻¹ (inv_mem hg) f.1 f.2
    rw [inv_inv] at h1
    have : (η ^ k) ((⟨_, h⟩ : Gal L) * f⁻¹) = 1 := S.zpow_top k _ h1
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  have e := ac_tt (S.pG g hg) hχ a t a₁
  unfold sg
  split_ifs with hgE
  · rw [if_pos hgE] at e; simpa using e
  · rw [if_neg hgE] at e; rw [neg_one_mul, character_zpow_neg]; exact e

theorem St.even (S : St E G l L L' η σ) (hB : CyclicBaseChangeHypothesis) (hT : InTw) (hn : 0 < n) {φ : RamanujanSelberg.G L n → ℂ} {φ' : RamanujanSelberg.G L' n → ℂ}
    (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm φ') (b : HasBaseChangeParameters φ φ') {h : AbsGaloisRat} (hh : h ∈ G) (hhE : h ∈ Gal E) (i : HasConjugateParameters E h φ' φ') : HasConjugateParameters E h φ φ := by
  obtain ⟨ψ₁, c₁, a₁⟩ := ac_ex hT (E := E) (S.pG h hh) c
  obtain ⟨a, ha⟩ := S.fibre hB hn c c₁ c' b (hasBaseChangeParameters_conjugate S.le (S.pG h hh) (S.pG' h hh) a₁ i b)
  have it : ∀ j : ℕ, ∃ ξ, IsAlmostSphericalCuspForm ξ ∧ HasTwistedParameters (η ^ ((j : ℤ) * a)) φ ξ ∧ HasConjugateParameters E (h ^ j) φ ξ := by
    intro j
    induction j with
    | zero => exact ⟨φ, c, (tt_one (by rw [Nat.cast_zero, zero_mul, character_zpow_zero])).2 (Eventually.of_forall fun _ => rfl),
        ac_triv (by simp) (by simp) φ⟩
    | succ j ih =>
      obtain ⟨ξ, cx, tx, ax⟩ := ih
      obtain ⟨ψ, cp, ap⟩ := ac_ex hT (E := E) (S.pG h hh) cx
      refine ⟨ψ, cp, ?_, ?_⟩
      · have e := tt_comp ha (S.key hh a₁ tx ap)
        rw [sg, if_pos hhE, one_mul, ← character_zpow_add] at e
        convert e using 2
        push_cast; ring
      · rw [pow_succ']
        exact ac_comp S.hE (S.pG _ (pow_mem hh j)) ax ap
  obtain ⟨m, hm, hpow⟩ := S.cop
  obtain ⟨ξ, -, tx, ax⟩ := it m
  have e : Eqv ξ φ := ac_det (S.pG _ (pow_mem hh m)) ax (ac_triv (hpow h hh) (S.LE (hpow h hh)) φ)
  have hd := S.free hB hn c c' b (tt_eqv_right tx e)
  have hla : (l : ℤ) ∣ a := (Int.natCast_dvd.2 (hm.symm.dvd_of_dvd_mul_left
    (by simpa [Int.natAbs_mul] using Int.natCast_dvd.1 hd)))
  exact ac_eqv_right (S.pG h hh) a₁ ((tt_one (S.zpow_one' hla)).1 ha).symm

theorem St.uniq (S : St E G l L L' η σ) (hB : CyclicBaseChangeHypothesis) (hn : 0 < n) {φ₁ φ₂ : RamanujanSelberg.G L n → ℂ} {φ' : RamanujanSelberg.G L' n → ℂ}
    (c₁ : IsAlmostSphericalCuspForm φ₁) (c₂ : IsAlmostSphericalCuspForm φ₂) (c' : IsAlmostSphericalCuspForm φ') (b₁ : HasBaseChangeParameters φ₁ φ') (b₂ : HasBaseChangeParameters φ₂ φ') (i₁ : Inv E G φ₁) (i₂ : Inv E G φ₂) :
    Eqv φ₁ φ₂ := by
  obtain ⟨k, hk⟩ := S.fibre hB hn c₁ c₂ c' b₁ b₂
  obtain ⟨c, hc, hcE⟩ := S.hc
  have h := S.key hc (i₁ c hc) hk (i₂ c hc)
  rw [sg, if_neg hcE] at h
  have h2 := tt_comp hk (tt_symm h)
  rw [← character_zpow_neg, ← character_zpow_add] at h2
  have hd := S.free hB hn c₁ c' b₁ h2
  have hl : (l : ℤ) ∣ 2 * k := by convert hd using 1; ring
  refine (tt_one (S.zpow_one' ?_)).1 hk
  rcases (Nat.prime_iff_prime_int.1 S.pl).dvd_mul.1 hl with h2 | h2
  · have : l ≤ 2 := Nat.le_of_dvd two_pos (by exact_mod_cast h2)
    have := S.pl.two_le
    obtain ⟨r, hr⟩ := S.odd
    omega
  · exact h2

theorem St.desc (S : St E G l L L' η σ) (hB : CyclicBaseChangeHypothesis) (hT : InTw) (hn : 0 < n) {φ' : RamanujanSelberg.G L' n → ℂ} (c' : IsAlmostSphericalCuspForm φ')
    (i' : Inv E G φ') (hσ : IsGaloisConjugateForm σ φ' φ') :
    ∃ φ : RamanujanSelberg.G L n → ℂ, IsAlmostSphericalCuspForm φ ∧ HasBaseChangeParameters φ φ' ∧ Inv E G φ ∧
      ∀ δ, δ ∈ Gal E → (∀ x ∈ L, δ x ∈ L) → (∀ x ∈ L', δ x ∈ L') →
        (∀ g ∈ G, (g * δ)⁻¹ * (δ * g) ∈ Gal L) → HasConjugateParameters E δ φ' φ' → HasConjugateParameters E δ φ φ := by
  have := S.tc
  obtain ⟨φ, hb⟩ := (hB L L' S.le l σ η S.pl S.cyc S.mem S.nmem S.ker n hn).2.1 φ' c' hσ
  have c : IsAlmostSphericalCuspForm φ := ⟨hb.1, hb.2.2.1⟩
  have b := bb_of_baseChange S.le hb
  obtain ⟨g₀, hg₀, hgE⟩ := S.hc
  obtain ⟨ψ, cψ, aψ⟩ := ac_ex hT (E := E) (S.pG g₀ hg₀) c
  obtain ⟨a, ha⟩ := S.fibre hB hn c cψ c' b (hasBaseChangeParameters_conjugate S.le (S.pG _ hg₀) (S.pG' _ hg₀) aψ (i' _ hg₀) b)
  obtain ⟨r, hr⟩ := S.odd
  set j : ℤ := a * (r + 1) with hj
  obtain ⟨φ₁, c₁, t₁⟩ := S.twist hT j c
  have b₁ : HasBaseChangeParameters φ₁ φ' := hasBaseChangeParameters_twist S.le (S.zpow_top j) b t₁
  obtain ⟨ψ₁, cψ₁, aψ₁⟩ := ac_ex hT (E := E) (S.pG g₀ hg₀) c₁
  have h := S.key hg₀ aψ t₁ aψ₁
  rw [sg, if_neg hgE] at h
  have h2 := tt_comp (tt_symm t₁) (tt_comp ha h)
  rw [← character_zpow_neg, ← character_zpow_add, ← character_zpow_add] at h2
  have e : Eqv φ₁ ψ₁ := by
    refine (tt_one (S.zpow_one' ⟨-a, ?_⟩)).1 h2
    rw [hj, hr]; push_cast; ring
  have fc : HasConjugateParameters E g₀ φ₁ φ₁ := ac_eqv_right (S.pG _ hg₀) aψ₁ e.symm
  have inv : Inv E G φ₁ := fun g hg => by
    by_cases hE : g ∈ Gal E
    · exact S.even hB hT hn c₁ c' b₁ hg hE (i' g hg)
    · have hh : g₀⁻¹ * g ∈ Gal E := (S.hE _ _).2
        ⟨fun x => absurd (inv_inv g₀ ▸ inv_mem x) hgE, fun x => absurd x hE⟩
      have hm := mul_mem (inv_mem hg₀) hg
      have := ac_comp S.hE (S.pG _ hm) (S.even hB hT hn c₁ c' b₁ hm hh (i' _ hm)) fc
      rwa [mul_inv_cancel_left] at this
  refine ⟨φ₁, c₁, b₁, inv, fun δ hδE p p' hcomm aδ => ?_⟩
  obtain ⟨χ, cχ, aχ⟩ := ac_ex hT (E := E) p c₁
  have iχ : Inv E G χ := fun g hg => by
    obtain ⟨ξ, -, aξ⟩ := ac_ex hT (E := E) (S.pG g hg) cχ
    have a1 : HasConjugateParameters E (g * δ) φ₁ ξ := ac_comp S.hE p aχ aξ
    have a2 : HasConjugateParameters E (δ * g) φ₁ χ := ac_comp S.hE (S.pG g hg) (inv g hg) aχ
    have hd := hcomm g hg
    have a3 : HasConjugateParameters E (δ * g) φ₁ ξ := by
      have x := ac_comp S.hE (g := g * δ) (fun z hz => ?_) (ac_triv hd (S.LE hd) φ₁) a1
      · rwa [mul_inv_cancel_left] at x
      · rwa [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hd z hz]
    exact ac_eqv_right (S.pG g hg) aξ (ac_det (fun z hz => show δ (g z) ∈ L from p _ (S.pG g hg z hz)) a3 a2)
  exact ac_eqv_right p aχ (S.uniq hB hn cχ c₁ c' (hasBaseChangeParameters_conjugate S.le p p' aχ aδ b₁) b₁ iχ inv)

end ArtinGaloisProofs.InvariantCyclicDescent
