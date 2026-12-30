import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Multiplicative MulAut
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsFreeQuotient)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p}
theorem exists_complement_conj_twist (pg : T1.G.TamePartOfMap) (cm : T1.G.ComplementsStatement₂) {c : MulAut X.P} {J : Subgroup X.P} {S O O' : OpenSubgroup X.P} (cJ : IsClosed (J : Set X.P)) (kJ : StabilisesSubgroupJointly c ⊥ J) (ts : IsTameStep p c S.toSubgroup O.toSubgroup) (on : SetSubgroupPairCondition (J : Set X.P) S.toSubgroup ⊤)
    (le : O' ≤ O) (lq : IsOpenNormalOfPrimePowerIndex p (O'.toSubgroup.subgroupOf O.toSubgroup)) (kO' : StabilisesSubgroupJointly c S.toSubgroup O'.toSubgroup) (onO : ∀ u ∈ O.toSubgroup, ∃ d ∈ J, d ∈ O.toSubgroup ∧ u * d⁻¹ ∈ O'.toSubgroup) :
    ∃ S' ≤ S, ∃ g ∈ J, g ∈ O.toSubgroup ∧ IsTameStep p (conj g * c) S'.toSubgroup O'.toSubgroup ∧ SetSubgroupPairCondition (J : Set X.P) S'.toSubgroup ⊤ := by
  obtain ⟨S', lS, g0, g0O, -, e2, ts'⟩ := cm p X c S O ts O' le lq kO'
  obtain ⟨g1, g1J, g1O, h1⟩ := onO g0 g0O
  have bt : ∀ {H : Subgroup X.P} {d : X.P}, d ∈ H → ∀ s ∈ (⊥ : Subgroup X.P), s * d * s⁻¹ ∈ H := fun hd s hs => by rw [Subgroup.mem_bot.1 hs]; simpa using hd
  have key : ∀ H : Subgroup X.P, g0 * g1⁻¹ ∈ H → (∀ d ∈ H, (conj g0 * c) d ∈ H) → StabilisesSubgroupJointly (conj g1 * c) ⊥ H := fun H m k d hd => ⟨by
    have e : (conj g1 * c) d = (g0 * g1⁻¹)⁻¹ * (conj g0 * c) d * (g0 * g1⁻¹) := by
      simp only [MulAut.mul_apply, MulAut.conj_apply]; group
    rw [e]
    exact mul_mem (mul_mem (inv_mem m) (k d hd)) m, bt hd⟩
  obtain ⟨g, pq, hH, -⟩ := pg p X c g1 ts.1
  have O'S' : O'.toSubgroup ≤ S'.toSubgroup := ts'.2.2.2.1
  have k1 := (hH S'.toSubgroup S'.isClosed).1 (key _ (O'S' h1) fun d hd => (ts'.2.1 d hd).1)
  have k2 := (hH O'.toSubgroup O'.isClosed).1 (key _ h1 fun d hd => (ts'.2.2.1 d hd).1)
  refine ⟨S', lS, g, (hH J cJ).2 kJ g1J, (hH O.toSubgroup O.isClosed).2 (fun d hd => ⟨(ts.2.2.1 d hd).1, bt hd⟩) g1O,
    ⟨pq, k1, fun d hd => ⟨(k2 d hd).1, (ts'.2.2.1 d hd).2⟩, O'S', ts'.2.2.2.2⟩, le_top, fun u _ => ?_⟩
  obtain ⟨d1, d1J, hS⟩ := on.2 u trivial
  have hσ : (u * d1⁻¹)⁻¹ ∈ ((O.toSubgroup ⊔ S'.toSubgroup : Subgroup X.P) : Set X.P) := by
    rw [sup_comm]
    exact e2 ▸ inv_mem hS
  rw [T1.G.coe_sup_eq_mul_of_conj_mem fun d hd s hs => (ts.2.2.1 d hd).2 s (lS hs)] at hσ
  obtain ⟨o, ho, s', hs', e⟩ := Set.mem_mul.1 hσ
  obtain ⟨d2, d2J, -, h2⟩ := onO o⁻¹ (inv_mem ho)
  refine ⟨d2 * d1, mul_mem d2J d1J, ?_⟩
  have e3 : u * (d2 * d1)⁻¹ = s'⁻¹ * (o⁻¹ * d2⁻¹) := by
    rw [mul_inv_rev, ← mul_assoc, ← inv_inv (u * d1⁻¹), ← e]; group
  rw [e3]
  exact mul_mem (inv_mem hs') (O'S' h2)
theorem on_of_forall_dvd_imp_eq_smul {J N : Subgroup X.P} {O' : OpenSubgroup X.P} (cJ : IsClosed (J : Set X.P)) (fq : IsFreeQuotient p N O'.toSubgroup) {Λ' : Submodule ℤ_[p] (O'.toSubgroup → ℤ_[p])}
    (lN : ∀ e : O'.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup N e → ∃ E' ∈ Λ', ∀ d, (p : ℤ_[p]) ∣ (e d).toAdd - E' d)
    (li : ∀ E' ∈ Λ', (∀ x : O'.toSubgroup, x.1 ∈ J → (p : ℤ_[p]) ∣ E' x) → ∃ E'' ∈ Λ', E' = (p : ℤ_[p]) • E'') : SetSubgroupPairCondition (J : Set X.P) N O'.toSubgroup := by
  refine ⟨fq.2.2.1, fun u hu => ?_⟩
  have sp : ((N ⊔ (J ⊓ O'.toSubgroup) : Subgroup X.P) : Set X.P) = (N : Set X.P) * ((J ⊓ O'.toSubgroup : Subgroup X.P) : Set X.P) := T1.G.coe_sup_eq_mul_of_conj_mem fun d hd s hs => (fq.2.2.2.1 d hd).2 s hs.2
  have cT : IsClosed ((N ⊔ (J ⊓ O'.toSubgroup) : Subgroup X.P) : Set X.P) := by
    rw [sp]
    exact (fq.1.isCompact.mul (cJ.inter O'.isClosed).isCompact).isClosed
  by_cases hT : u ∈ N ⊔ (J ⊓ O'.toSubgroup)
  · have hT' : u ∈ ((N ⊔ (J ⊓ O'.toSubgroup) : Subgroup X.P) : Set X.P) := hT
    rw [sp] at hT'
    obtain ⟨n, hn, d, hd, e⟩ := Set.mem_mul.1 hT'
    exact ⟨d, hd.1, by rw [← e, mul_inv_cancel_right]; exact hn⟩
  · exfalso
    obtain ⟨f, cf, fT, d0, hd0⟩ := T1.G.exists_zmod_character_trivial_on_proper_closed (p := p) (U := O'.toSubgroup) (H := O'.toSubgroup) O'.isClosed cT (fq.2.1.trans le_sup_left) le_rfl hu hT
    obtain ⟨e, ke, he⟩ := fq.2.2.2.2.2 O'.toSubgroup le_rfl f O'.isOpen fq.2.2.1 cf fun d hd => fT d (Subgroup.mem_sup_left hd)
    obtain ⟨E', mE', hE'⟩ := lN e ke
    obtain ⟨E'', -, e2⟩ := li E' mE' fun x hx => by
      have h0 : PadicInt.toZMod (e x).toAdd = 0 := by rw [he, fT x (Subgroup.mem_sup_right ⟨hx, x.2⟩)]; rfl
      have := dvd_sub ((padicInt_dvd_iff_toZMod_eq_zero _).2 h0) (hE' x)
      rwa [sub_sub_cancel] at this
    apply hd0
    have h0 : PadicInt.toZMod (e d0).toAdd = 0 := (padicInt_dvd_iff_toZMod_eq_zero _).1 (by
      have a := hE' d0
      rw [e2] at a
      have := dvd_add a (Dvd.intro (E'' d0) rfl : (p : ℤ_[p]) ∣ p * E'' d0)
      rwa [Pi.smul_apply, smul_eq_mul, sub_add_cancel] at this)
    rw [he] at h0
    exact toAdd_eq_zero.1 h0
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
