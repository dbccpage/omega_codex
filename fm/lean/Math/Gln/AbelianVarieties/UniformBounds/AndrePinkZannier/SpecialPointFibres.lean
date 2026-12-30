import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix
open SiegelEffective.U.FibrePowerBlockStatement (mem_realSpan_iff_map_mem lie_construction_mono)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem SpecialPointFibre.mp {g : ℕ} (Y : Mat g ℝ) (A : Mat g ℚ) (l : ℝ →ₗ[ℚ] ℚ) : (Y * toR A - toR A * Y).map l = Y.map l * A - A * Y.map l := by
  have e : ∀ (q : ℚ) (y : ℝ), l (q * y) = q * l y := fun q y => (congrArg l (Rat.smul_def q y).symm).trans (l.map_smul q y)
  have e' : ∀ (q : ℚ) (y : ℝ), l (y * q) = l y * q := fun q y => by rw [mul_comm, e, mul_comm]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, toR, _root_.map_sub, _root_.map_sum, e, e']

theorem fibreOverSpecialPoint_holds₂ (rS : AndrePinkZannierTheory.RealSpanCharacterisation) (fib : AndrePinkZannierTheory.FibreLieAlgebra) (l1 : SiegelZilberPink.L1) (l4 : SiegelZilberPink.L4) (l9 : SiegelZilberPink.L9) (l11 : SiegelZilberPink.SpecialDomainsAdmissible) : AndrePinkZannierTheory.FibreOverSpecialPoint := by
  rintro g h 𝔥 𝔱 s ds lie ⟨τ₀, m₀⟩
  have dom : ∀ {g : ℕ} (𝔪 : Lie g) τ, τ ∈ domain 𝔪 ↔ τ ∈ siegel g ∧ cx τ ∈ rs 𝔪 := fun {g} 𝔪 τ => and_congr_right fun t =>
    ⟨fun ⟨J, a, b⟩ => (((l1 g).1 τ t).2.2.2.2 J).1 b ▸ a, fun a => ⟨_, a, (((l1 g).1 τ t).2.2.2.2 _).2 rfl⟩⟩
  obtain ⟨s0, s1⟩ := (dom 𝔱 s).1 (ds.ge rfl)
  obtain ⟨ad, le⟩ := (l4 h).2.2.2.2 s s0
  obtain ⟨nr, dw, -, da, -⟩ := (l11 h s).2.1 _ ad
  obtain ⟨nb, wb, -⟩ := (l11 h s).2.2.2 s0
  have k0 := ((dom _ s).1 ((da s).2 ad)).2
  have bot := ((l9 h _ s nr).2.2.2.1 ⊥ nb).1.1 fun τ t => wb.ge (ds.le ((dom _ τ).2 (((dom _ τ).1 (dw.ge t)).imp_right fun a => lie_construction_mono (le 𝔱 s1) a)))
  have com : ∀ B ∈ mt s, ∀ l : ℝ →ₗ[ℚ] ℚ, (cx s).map l * B - B * (cx s).map l = 0 := fun B b l => by
    have a : cx s * (cx s * toR B - toR B * cx s) + (cx s * toR B - toR B * cx s) * cx s = 0 := by
      rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc (toR B), ((l1 h).1 s s0).1, neg_one_mul, mul_neg_one]; abel
    exact (SpecialPointFibre.mp _ B l).symm.trans ((LieSubalgebra.mem_bot _).1 ((mem_realSpan_iff_map_mem _ _).1 (bot ⟨nr.2.2 B b, LinearMap.mem_ker.2 a⟩) l))
  obtain ⟨𝔰, sp, rsp⟩ := (l4 g).2.1
  obtain ⟨𝔪, hm⟩ : ∃ 𝔪 : Lie g, ∀ A, A ∈ 𝔪 ↔ A ∈ 𝔰 ∧ ∃ B ∈ mt s, (A, B) ∈ 𝔥 :=
    ⟨{ carrier := {A | A ∈ 𝔰 ∧ ∃ B ∈ mt s, (A, B) ∈ 𝔥}
       add_mem' := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨add_mem a a', _, add_mem b b', 𝔥.add_mem c c'⟩
       zero_mem' := ⟨zero_mem _, 0, zero_mem _, 𝔥.zero_mem⟩
       smul_mem' := fun q _ ⟨a, _, b, c⟩ => ⟨𝔰.smul_mem q a, _, (mt s).smul_mem q b, 𝔥.smul_mem q c⟩
       lie_mem' := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨𝔰.lie_mem a a', _, (mt s).lie_mem b b', lie _ c _ c'⟩ }, fun _ => Iff.rfl⟩
  have js : ∀ τ ∈ siegel g, ∀ l : ℝ →ₗ[ℚ] ℚ, (cx τ).map l ∈ 𝔰 := fun τ t => (mem_realSpan_iff_map_mem _ _).1 ((rsp _).2 ((l1 g).1 τ t).2.1)
  have sub : fibre 𝔥 s ⊆ domain 𝔪 := fun τ t => (dom _ τ).2 ⟨t.1, (mem_realSpan_iff_map_mem _ _).2 fun l => (hm _).2 ⟨js τ t.1 l, _, (mem_realSpan_iff_map_mem _ _).1 k0 l, ((rS g h).2.2 𝔥 _).1 t.2 l⟩⟩
  obtain ⟨𝔩, hl, f⟩ := fib g h 𝔥 lie
  obtain ⟨nl, fw⟩ := f s τ₀ m₀
  obtain ⟨nm, dm, -⟩ := (l11 g τ₀).2.1 𝔪 ⟨m₀.1, fun A a => (sp A).1 ((hm A).1 a).1, ((dom _ _).1 (sub m₀)).2⟩
  have br : ∀ Y ∈ rs 𝔪, cx τ₀ * Y - Y * cx τ₀ ∈ rs 𝔩 := fun Y y =>
    (Submodule.span_le (p := (rs 𝔩).comap (LinearMap.mulLeft ℝ (cx τ₀) - LinearMap.mulRight ℝ (cx τ₀)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨a, B, b, c⟩ := (hm A).1 a
      refine (mem_realSpan_iff_map_mem 𝔩 (cx τ₀ * toR A - toR A * cx τ₀)).2 fun l => ?_
      rw [SpecialPointFibre.mp]
      refine (hl _).2 ⟨(sp _).1 (𝔰.lie_mem (js τ₀ m₀.1 l) a), ?_⟩
      rw [← com B b l]
      exact lie _ (((rS g h).2.2 𝔥 _).1 m₀.2 l) _ c) y
  refine ⟨𝔪, Set.Subset.antisymm (dm.le.trans ((((l9 g 𝔪 τ₀ nm).2.2.2.1 𝔩 nl).1.2 fun Y y => ?_).trans fw.ge)) sub⟩
  have a : Y * cx τ₀ = -(cx τ₀ * Y) := eq_neg_of_add_eq_zero_right (LinearMap.mem_ker.1 y.2)
  have j := ((l1 g).1 τ₀ m₀.1).1
  have b := (rs 𝔩).smul_mem (-4⁻¹ : ℝ) (br _ (lie_construction_mono (fun A c => (hm A).2 ⟨(sp A).2 ((hl A).1 c).1, 0, zero_mem _, ((hl A).1 c).2⟩) (br Y y.1)))
  have e : cx τ₀ * (cx τ₀ * Y) = -Y := by rw [← mul_assoc, j, neg_one_mul]
  rw [mul_sub, sub_mul, mul_assoc, mul_assoc, j, mul_neg_one, a, mul_neg, e] at b
  convert b using 1
  module
end AndrePinkZannierTheory.P
