import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.T.K (isNearInDegree isNearInDegree_pow_refl m2_of' m2_tr m2_mu isNearInDegree_pow m2_dp ClassKillsSubgroup EveryKillingClassIsNorm)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {V : Subgroup X.P} (τ : V →* Multiplicative ℤ_[p])

def twW (a : ℕ) : Subgroup X.P := (LevelSubgroupAt τ a).map V.subtype
variable {τ}
theorem mem_characterLevel_iff {a : ℕ} {d : X.P} : d ∈ twW τ a ↔ ∃ h : d ∈ V, (p : ℤ_[p]) ^ a ∣ (τ ⟨d, h⟩).toAdd :=
  ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, (H.mem_level_iff_pow_dvd₂ τ a x).1 hx⟩, fun ⟨h, k⟩ => ⟨⟨d, h⟩, (H.mem_level_iff_pow_dvd₂ τ a _).2 k, rfl⟩⟩
theorem isOpen_characterLevel (oV : IsOpen (V : Set X.P)) (cτ : Continuous τ) (a : ℕ) : IsOpen (twW τ a : Set X.P) :=
  oV.isOpenEmbedding_subtypeVal.isOpenMap _ (H.isOpen_level₃ cτ a)
theorem characterLevel_succ_le (a : ℕ) : twW τ (a + 1) ≤ twW τ a := fun _ h => let ⟨m, k⟩ := mem_characterLevel_iff.1 h; mem_characterLevel_iff.2 ⟨m, (pow_dvd_pow _ a.le_succ).trans k⟩
theorem characterLevel_le_domain (a : ℕ) : twW τ a ≤ V := fun _ h => (mem_characterLevel_iff.1 h).1
theorem toAdd_character_pow_generator {t : V} (ht : τ t = ofAdd 1) (n : ℕ) : (τ (t ^ n)).toAdd = n := by simp [ht]
theorem generator_pow_mem_characterLevel {t : V} (ht : τ t = ofAdd 1) (a i : ℕ) : (t ^ (i * p ^ a) : V).1 ∈ twW τ a :=
  mem_characterLevel_iff.2 ⟨(t ^ (i * p ^ a)).2, by rw [Subtype.coe_eta, toAdd_character_pow_generator ht]; push_cast; exact Dvd.intro_left _ rfl⟩

open Classical in
variable (τ) in
def twE (a : ℕ) (l : twW τ a →* Multiplicative ℤ_[p]) (d : V) : ℤ_[p] := if h : d.1 ∈ twW τ a then (l ⟨d.1, h⟩).toAdd else 0
theorem extendedClass_apply_of_mem_characterLevel {a : ℕ} (l : twW τ a →* Multiplicative ℤ_[p]) {d : V} (h : d.1 ∈ twW τ a) : twE τ a l d = (l ⟨d.1, h⟩).toAdd := dif_pos h

theorem bijective_generator_pow_characterLevel_quotient {t : V} (ht : τ t = ofAdd 1) (a : ℕ) : Function.Bijective fun i : Fin p =>
    ((⟨_, generator_pow_mem_characterLevel ht a i.1⟩ : twW τ a) : twW τ a ⧸ (twW τ (a + 1)).subgroupOf (twW τ a)) := by
  have pz : (p : ℤ_[p]) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have key : ∀ (u w : twW τ a), (u : twW τ a ⧸ (twW τ (a + 1)).subgroupOf (twW τ a)) = w ↔
      (p : ℤ_[p]) ^ (a + 1) ∣ (τ ⟨w.1, characterLevel_le_domain a w.2⟩).toAdd - (τ ⟨u.1, characterLevel_le_domain a u.2⟩).toAdd := fun u w => by
    rw [QuotientGroup.eq, mem_subgroupOf, mem_characterLevel_iff]
    have e : ∀ h, (τ ⟨((u⁻¹ * w : twW τ a) : X.P), h⟩).toAdd = (τ ⟨w.1, characterLevel_le_domain a w.2⟩).toAdd - (τ ⟨u.1, characterLevel_le_domain a u.2⟩).toAdd := fun h => by
      have : (⟨((u⁻¹ * w : twW τ a) : X.P), h⟩ : V) = (⟨u.1, characterLevel_le_domain a u.2⟩ : V)⁻¹ * ⟨w.1, characterLevel_le_domain a w.2⟩ := rfl
      rw [this, map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
    exact ⟨fun ⟨h, k⟩ => e h ▸ k, fun k => ⟨characterLevel_le_domain a (u⁻¹ * w).2, (e _).symm ▸ k⟩⟩
  refine ⟨fun i j o => ?_, QuotientGroup.mk_surjective.forall.2 fun u => ?_⟩
  · have := (key _ _).1 o
    simp only [Subtype.coe_eta, toAdd_character_pow_generator ht] at this
    push_cast at this
    rw [← sub_mul, pow_succ, mul_comm (((j.1 : ℕ) : ℤ_[p]) - ((i.1 : ℕ) : ℤ_[p])), mul_dvd_mul_iff_left pz] at this
    have h2 : (p : ℤ) ∣ (j.1 : ℤ) - i.1 := by
      have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) ((j.1 : ℤ) - i.1)).1 (by
        rw [PadicInt.norm_lt_one_iff_dvd]; push_cast; exact this)
      exact this
    have hi := i.2
    have hj := j.2
    obtain ⟨k, hk⟩ := h2
    refine Fin.ext ?_
    rcases lt_trichotomy k 0 with q | q | q
    · nlinarith
    · subst q; omega
    · nlinarith
  · obtain ⟨x, hx⟩ := (mem_characterLevel_iff.1 u.2).2
    refine ⟨⟨x.appr 1, by simpa using x.appr_lt 1⟩, (key _ _).2 ?_⟩
    simp only [Subtype.coe_eta, toAdd_character_pow_generator ht]
    rw [hx]
    push_cast
    rw [mul_comm ((x.appr 1 : ℕ) : ℤ_[p]), ← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ (by simpa using g2_as x 1)

end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
