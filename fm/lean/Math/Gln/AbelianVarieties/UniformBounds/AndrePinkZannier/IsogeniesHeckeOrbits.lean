import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P.IsogenyHeckeOrbits
open SiegelZilberPink Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g h : ℕ}

def hom (s : Pt h) (τ : Pt g) : Pair g h where
  carrier := {A | ∀ α, IsHom s τ α → A.1 * α.map (Int.cast : ℤ → ℚ) = α.map (Int.cast : ℤ → ℚ) * A.2}
  add_mem' := by
    intro a b ha hb α hα
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, ha α hα, hb α hα]
  zero_mem' := by intro α _; simp
  smul_mem' := by
    intro c a ha α hα
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul, ha α hα]

theorem mem_hom (s : Pt h) (τ : Pt g) (A : Mat g ℚ × Mat h ℚ) : A ∈ hom s τ ↔
    ∀ α, IsHom s τ α → A.1 * α.map (Int.cast : ℤ → ℚ) = α.map (Int.cast : ℤ → ℚ) * A.2 := Iff.rfl

theorem hom_lie (s : Pt h) (τ : Pt g) : IsLie (hom s τ) := by
  intro A hA B hB α hα
  have e1 : A.1 * B.1 * α.map (Int.cast : ℤ → ℚ) = α.map (Int.cast : ℤ → ℚ) * (A.2 * B.2) := by
    rw [Matrix.mul_assoc, hB α hα, ← Matrix.mul_assoc, hA α hα, Matrix.mul_assoc]
  have e2 : B.1 * A.1 * α.map (Int.cast : ℤ → ℚ) = α.map (Int.cast : ℤ → ℚ) * (B.2 * A.2) := by
    rw [Matrix.mul_assoc, hA α hα, ← Matrix.mul_assoc, hB α hα, Matrix.mul_assoc]
  simp only [Prod.fst_sub, Prod.fst_mul, Prod.snd_sub, Prod.snd_mul]
  rw [Matrix.sub_mul, Matrix.mul_sub, e1, e2]

theorem map_mul_int {m n k : Type} [Fintype n] (l : ℝ →ₗ[ℚ] ℚ) (C : Matrix m n ℝ) (α : Matrix n k ℤ) :
    (C * α.map (Int.cast : ℤ → ℝ)).map l = C.map l * α.map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]

theorem map_int_mul {m n k : Type} [Fintype n] (l : ℝ →ₗ[ℚ] ℚ) (α : Matrix m n ℤ) (C : Matrix n k ℝ) :
    (α.map (Int.cast : ℤ → ℝ) * C).map l = α.map (Int.cast : ℤ → ℚ) * C.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem clear {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ w : ι → ℤ, ∀ i, (w i : ℚ) = d * v i := by
  refine ⟨∏ i, ((v i).den : ℤ), Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (v i).den_nz,
    fun i => (∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ)) * (v i).num, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ((v j).den : ℤ)) (Finset.mem_univ i)]
  push_cast
  rw [mul_comm ((v i).den : ℚ), mul_assoc, mul_comm ((v i).den : ℚ), Rat.mul_den_eq_num]

theorem real_eq_zero (x : ℝ) (hx : ∀ l : ℝ →ₗ[ℚ] ℚ, l x = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℚ x).1 hx

end AndrePinkZannierTheory.P.IsogenyHeckeOrbits

namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix IsogenyHeckeOrbits
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem orb (hRS : AndrePinkZannierTheory.RealSpanCharacterisation) (hL1 : SiegelZilberPink.L1) : AndrePinkZannierTheory.IsogenyOrbitPairs := by
  refine ⟨fun g n τ hτ s ⟨α, hα, hd, _⟩ => ⟨hτ, fun v hv => Matrix.eq_zero_of_vecMul_eq_zero hd (hv α hα)⟩,
    fun g h s => ⟨?_, ?_, ?_⟩⟩
  ·
    rintro τ ⟨hτ, hq⟩
    refine ⟨hom s τ, hom_lie s τ, ⟨hτ, ((hRS g h).2.2 _ _).2 fun l α hα => ?_⟩, fun A hA => ?_⟩
    · have e : (cx τ * α.map (Int.cast : ℤ → ℝ)).map l = (α.map (Int.cast : ℤ → ℝ) * cx s).map l :=
        congrArg (fun M => Matrix.map M l) hα
      rw [map_mul_int, map_int_mul] at e
      exact e
    · ext i j
      obtain ⟨d, hd, w, hw⟩ := clear (A i)
      have hw0 : w = 0 := hq w fun α hα => by
        funext k
        apply Int.cast_injective (α := ℚ)
        have e := congrFun (congrFun (hA α hα) i) k
        simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.map_apply, mul_zero, Finset.sum_const_zero] at e
        simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul, Pi.zero_apply, Int.cast_zero, hw,
          mul_assoc, ← Finset.mul_sum, e, mul_zero]
      have := hw j
      rw [hw0, Pi.zero_apply, Int.cast_zero, zero_eq_mul] at this
      exact this.resolve_left (by exact_mod_cast hd)
  ·
    rintro τ ⟨𝔥, hl, hτ, h0⟩
    refine ⟨𝔥, hl, Set.eq_singleton_iff_unique_mem.2 ⟨hτ, fun τ' hτ' => ?_⟩⟩
    have e : cx τ' = cx τ := by
      ext i j
      rw [← sub_eq_zero]
      refine real_eq_zero _ fun l => ?_
      have m1 := ((hRS g h).2.2 _ _).1 hτ'.2 l
      have m2 := ((hRS g h).2.2 _ _).1 hτ.2 l
      have m := 𝔥.sub_mem m1 m2
      have z := h0 _ (by simpa only [Prod.mk_sub_mk, sub_self] using m)
      have := congrFun (congrFun z i) j
      simpa only [Matrix.sub_apply, Matrix.map_apply, Matrix.zero_apply, map_sub] using this
    exact (hL1 g).2.1 hτ'.1 hτ.1 e
  ·
    intro 𝔱
    refine ⟨𝔱.toSubmodule.prod ⊤, fun A hA B hB => ?_, ?_⟩
    · rw [Submodule.mem_prod] at hA hB ⊢
      refine ⟨?_, Submodule.mem_top⟩
      have := 𝔱.lie_mem hA.1 hB.1
      rw [Ring.lie_def] at this
      simpa only [Prod.fst_sub, Prod.fst_mul, LieSubalgebra.mem_toSubmodule] using this
    · ext τ
      simp only [fibre, domain, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hτ, hr⟩
        refine ⟨hτ, cx τ, (SiegelEffective.U.FibrePowerBlockStatement.mem_realSpan_iff_map_mem 𝔱 _).2 fun l => (Submodule.mem_prod.1 (((hRS g h).2.2 _ _).1 hr l)).1,
          (((hL1 g).1 τ hτ).2.2.2.2 _).2 rfl⟩
      · rintro ⟨hτ, J, hJ, hc⟩
        rw [(((hL1 g).1 τ hτ).2.2.2.2 J).1 hc] at hJ
        exact ⟨hτ, ((hRS g h).2.2 _ _).2 fun l =>
          Submodule.mem_prod.2 ⟨(SiegelEffective.U.FibrePowerBlockStatement.mem_realSpan_iff_map_mem 𝔱 _).1 hJ l, Submodule.mem_top⟩⟩

end AndrePinkZannierTheory.P
