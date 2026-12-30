import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.ThreeEigenformVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.EigenformPieces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.OrbitSums

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def latticeReduceModPow (n : ℕ) {ι : Type} (x : Lat p ι) : ι → ZMod (p ^ n) :=
  fun i => PadicInt.toZModPow n (x i)

def latticeStandardLift (n : ℕ) {ι : Type} (a : ι → ZMod (p ^ n)) : Lat p ι :=
  fun i => (((a i).val : ℕ) : ℤ_[p])

theorem latticeReduceModPow_lift (n : ℕ) {ι : Type} (a : ι → ZMod (p ^ n)) :
    latticeReduceModPow n (latticeStandardLift (p := p) n a) = a := by
  funext i
  simp only [latticeReduceModPow, latticeStandardLift, map_natCast, ZMod.natCast_zmod_val]

theorem toZModPow_eq_iff_norm_le_invPrimePow (n : ℕ) (a b : ℤ_[p]) :
    PadicInt.toZModPow n a = PadicInt.toZModPow n b ↔ ‖a - b‖ ≤ InvPrimePow₂ p n := by
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]

theorem latticeReduceModPow_eq_iff (n : ℕ) {ι : Type} (x y : Lat p ι) :
    latticeReduceModPow n x = latticeReduceModPow n y ↔ ∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n := by
  rw [funext_iff]
  exact forall_congr' fun i => toZModPow_eq_iff_norm_le_invPrimePow n (x i) (y i)

theorem latticeReduceModPow_lin (n : ℕ) {ι : Type} (T : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (x y : Lat p ι)
    (h : latticeReduceModPow n x = latticeReduceModPow n y) : latticeReduceModPow n (T x) = latticeReduceModPow n (T y) := by
  have hz : ∀ i, ∃ c, x i - y i = (p : ℤ_[p]) ^ n * c := fun i => by
    have := congrFun h i
    simp only [latticeReduceModPow] at this
    rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
    exact this
  choose z hz using hz
  have hxy : x - y = ((p : ℤ_[p]) ^ n) • z := funext fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz i]
  funext i
  simp only [latticeReduceModPow]
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have : T x i - T y i = (p : ℤ_[p]) ^ n * T z i := by
    rw [← Pi.sub_apply, ← map_sub, hxy, map_smul]; rfl
  rw [this]; exact Dvd.intro _ rfl

theorem toZMod_cont (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) := by
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_isOpen_fiber]
  intro b
  have e : (PadicInt.toZModPow (p := p) n) ⁻¹' {b} =
      Metric.closedBall ((((b.val : ℕ) : ℤ_[p]))) (InvPrimePow₂ p n) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
    rw [← toZModPow_eq_iff_norm_le_invPrimePow, map_natCast, ZMod.natCast_zmod_val]
  rw [e]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne'

theorem latticeReduceModPow_cont (n : ℕ) {ι : Type} : Continuous (latticeReduceModPow (p := p) n (ι := ι)) :=
  continuous_pi fun i => (toZMod_cont n).comp (continuous_apply i)

theorem Pn_anti {n m : ℕ} (h : n ≤ m) : InvPrimePow₂ p m ≤ InvPrimePow₂ p n :=
  zpow_le_zpow_right₀ one_lt_natCast_prime.le (by omega)

theorem exists_Pn_lt {r : ℝ} (hr : 0 < r) : ∃ m : ℕ, InvPrimePow₂ p m < r := by
  have h1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_natCast_prime
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr h1
  refine ⟨m, ?_⟩
  rw [InvPrimePow₂, zpow_neg, zpow_natCast, ← inv_pow]; exact hm

theorem exists_uniform_level_nonvanishing {G : Type} [Group G] [Finite G] {Z : Type} [TopologicalSpace Z] {ι : Type}
    (Kc : Set Z) (hK : IsCompact Kc) (D : G → Z → Lat p ι × Lat p ι)
    (hD : ∀ h, Continuous (D h)) (hne : ∀ h, h ≠ 1 → ∀ x ∈ Kc, D h x ≠ 0) :
    ∃ n : ℕ, ∀ h, h ≠ 1 → ∀ x ∈ Kc,
      ¬ ∀ i, ‖(D h x).1 i‖ ≤ InvPrimePow₂ p n ∧ ‖(D h x).2 i‖ ≤ InvPrimePow₂ p n := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let O : ℕ → Set Z := fun n =>
    ⋂ h : {h : G // h ≠ 1}, ⋃ i : ι, ({x | InvPrimePow₂ p n < ‖(D h x).1 i‖} ∪ {x | InvPrimePow₂ p n < ‖(D h x).2 i‖})
  have hO : ∀ n, IsOpen (O n) := by
    intro n
    apply isOpen_iInter_of_finite
    intro h
    apply isOpen_iUnion
    intro i
    apply IsOpen.union
    · exact isOpen_lt continuous_const
        (continuous_norm.comp ((continuous_apply i).comp (continuous_fst.comp (hD h))))
    · exact isOpen_lt continuous_const
        (continuous_norm.comp ((continuous_apply i).comp (continuous_snd.comp (hD h))))
  have hmono : Monotone O := by
    intro n m hnm x hx
    simp only [O, Set.mem_iInter, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    intro h
    obtain ⟨i, hi⟩ := hx h
    exact ⟨i, hi.imp (lt_of_le_of_lt (Pn_anti hnm)) (lt_of_le_of_lt (Pn_anti hnm))⟩
  have hcov : Kc ⊆ ⋃ n, O n := by
    intro x hx
    have hm : ∀ h : {h : G // h ≠ 1}, ∃ m : ℕ, ∃ i : ι,
        InvPrimePow₂ p m < ‖(D h x).1 i‖ ∨ InvPrimePow₂ p m < ‖(D h x).2 i‖ := by
      intro h
      have h0 := hne h.1 h.2 x hx
      by_contra hc
      apply h0
      push Not at hc
      ext i
      · by_contra hi
        obtain ⟨m, hm⟩ := exists_Pn_lt (p := p) (norm_pos_iff.mpr hi)
        exact absurd (hc m i).1 (not_le.mpr hm)
      · by_contra hi
        obtain ⟨m, hm⟩ := exists_Pn_lt (p := p) (norm_pos_iff.mpr hi)
        exact absurd (hc m i).2 (not_le.mpr hm)
    choose m i hmi using hm
    refine Set.mem_iUnion.mpr ⟨Finset.univ.sup m, ?_⟩
    simp only [O, Set.mem_iInter, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    intro h
    have hle : m h ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ h)
    exact ⟨i h, (hmi h).imp (lt_of_le_of_lt (Pn_anti hle)) (lt_of_le_of_lt (Pn_anti hle))⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover O hO hcov hmono.directed_le
  refine ⟨n, fun h h1 x hx hall => ?_⟩
  have := hn hx
  simp only [O, Set.mem_iInter, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at this
  obtain ⟨i, hi⟩ := this ⟨h, h1⟩
  rcases hi with hi | hi
  · exact absurd (hall i).1 (not_le.mpr hi)
  · exact absurd (hall i).2 (not_le.mpr hi)

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
