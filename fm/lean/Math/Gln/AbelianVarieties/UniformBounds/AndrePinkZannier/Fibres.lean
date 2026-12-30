import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal
set_option autoImplicit false

noncomputable section
namespace AndrePinkZannierTheory.P.LieAlgebraFibres
open SiegelZilberPink AndrePinkZannierTheory Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g h : ℕ}

theorem isSp_sub₂ {X Y : Mat g ℝ} (hX : IsSymplecticLie X) (hY : IsSymplecticLie Y) : IsSymplecticLie (X - Y) := by
  unfold IsSymplecticLie at *
  have e : (X - Y)ᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * (X - Y) =
      (Xᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * X) - (Yᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * Y) := by
    rw [transpose_sub]; noncomm_ring
  rw [e, hX, hY, sub_zero]

theorem isSp_commutator₂ {X Y : Mat g ℝ} (hX : IsSymplecticLie X) (hY : IsSymplecticLie Y) : IsSymplecticLie (X * Y - Y * X) := by
  unfold IsSymplecticLie at *
  have e : (X * Y - Y * X)ᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * (X * Y - Y * X) =
      Yᵀ * (Xᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * X) - Xᵀ * (Yᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * Y)
        - (Yᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * Y) * X + (Xᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * X) * Y := by
    rw [transpose_sub, transpose_mul, transpose_mul]; noncomm_ring
  rw [e, hX, hY]; simp

theorem ratToReal_mul {n : ℕ} (A B : Mat n ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

theorem ratToReal_sub {n : ℕ} (A B : Mat n ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

theorem ratToReal_zero {n : ℕ} : toR (0 : Mat n ℚ) = 0 := by
  ext i j; simp [toR]

def alg (𝔰 : Lie g) (𝔥 : Pair g h) (h𝔥 : IsLie 𝔥) : Lie g where
  carrier := {A | A ∈ 𝔰 ∧ ((A, 0) : Mat g ℚ × Mat h ℚ) ∈ 𝔥}
  add_mem' := fun {a b} ha hb => ⟨𝔰.add_mem ha.1 hb.1, by simpa using 𝔥.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨𝔰.zero_mem, 𝔥.zero_mem⟩
  smul_mem' := fun c {a} ha => ⟨𝔰.smul_mem c ha.1, by simpa using 𝔥.smul_mem c ha.2⟩
  lie_mem' := fun {a b} ha hb => ⟨𝔰.lie_mem ha.1 hb.1, by
    have := h𝔥 _ ha.2 _ hb.2
    simpa [Ring.lie_def] using this⟩

theorem mem_alg (𝔰 : Lie g) (𝔥 : Pair g h) (h𝔥 : IsLie 𝔥) (A : Mat g ℚ) :
    A ∈ alg 𝔰 𝔥 h𝔥 ↔ A ∈ 𝔰 ∧ ((A, 0) : Mat g ℚ × Mat h ℚ) ∈ 𝔥 := Iff.rfl

theorem inl_mem (𝔥 : Pair g h) {𝔩 : Lie g} (h𝔩 : ∀ A ∈ 𝔩, ((A, 0) : Mat g ℚ × Mat h ℚ) ∈ 𝔥)
    {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) : ((Y, 0) : Mat g ℝ × Mat h ℝ) ∈ rspan 𝔥 := by
  have : rs 𝔩 ≤ (rspan 𝔥).comap (LinearMap.inl ℝ (Mat g ℝ) (Mat h ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨A, hA, rfl⟩
    refine Submodule.subset_span ⟨(A, 0), h𝔩 A hA, ?_⟩
    simp [toR]
  exact this hY

theorem lie_mem (𝔥 : Pair g h) (h𝔥 : IsLie 𝔥) {B : Mat g ℚ × Mat h ℚ} (hB : B ∈ 𝔥)
    {P : Mat g ℝ × Mat h ℝ} (hP : P ∈ rspan 𝔥) :
    P * (toR B.1, toR B.2) - (toR B.1, toR B.2) * P ∈ rspan 𝔥 := by
  unfold rspan at hP ⊢
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    refine Submodule.subset_span ⟨A * B - B * A, h𝔥 A hA B hB, ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sub, Prod.fst_mul, Prod.snd_sub, Prod.snd_mul, ratToReal_sub, ratToReal_mul]
  | zero => simp
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1; noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    simp [smul_sub]

end AndrePinkZannierTheory.P.LieAlgebraFibres

open SiegelZilberPink AndrePinkZannierTheory in
theorem AndrePinkZannierTheory.P.fib (hrs : AndrePinkZannierTheory.RealSpanCharacterisation) (l1 : SiegelZilberPink.L1) (l4 : SiegelZilberPink.L4) : AndrePinkZannierTheory.FibreLieAlgebra := by
  intro g h 𝔥 h𝔥
  obtain ⟨𝔰, h𝔰, h𝔰r⟩ := (l4 g).2.1
  refine ⟨AndrePinkZannierTheory.P.LieAlgebraFibres.alg 𝔰 𝔥 h𝔥, fun A => by rw [AndrePinkZannierTheory.P.LieAlgebraFibres.mem_alg, h𝔰], ?_⟩
  have key : ∀ Y : Mat g ℝ, IsSymplecticLie Y → ((Y, 0) : Mat g ℝ × Mat h ℝ) ∈ rspan 𝔥 →
      Y ∈ rs (AndrePinkZannierTheory.P.LieAlgebraFibres.alg 𝔰 𝔥 h𝔥) := by
    intro Y hY hY0
    refine (SiegelEffective.U.FibrePowerBlockStatement.mem_realSpan_iff_map_mem _ Y).2 fun l => ⟨(SiegelEffective.U.FibrePowerBlockStatement.mem_realSpan_iff_map_mem 𝔰 Y).1 ((h𝔰r Y).2 hY) l, ?_⟩
    simpa using ((hrs g h).2.2 𝔥 _).1 hY0 l
  have back : ∀ Y, Y ∈ rs (AndrePinkZannierTheory.P.LieAlgebraFibres.alg 𝔰 𝔥 h𝔥) → ((Y, 0) : Mat g ℝ × Mat h ℝ) ∈ rspan 𝔥 :=
    fun Y hY => AndrePinkZannierTheory.P.LieAlgebraFibres.inl_mem 𝔥 (𝔩 := AndrePinkZannierTheory.P.LieAlgebraFibres.alg 𝔰 𝔥 h𝔥)
      (fun A hA => ((AndrePinkZannierTheory.P.LieAlgebraFibres.mem_alg 𝔰 𝔥 h𝔥 A).1 hA).2) hY
  intro s τ hτ
  simp only [fibre, Set.mem_ofPred_eq] at hτ
  obtain ⟨hτs, hτr⟩ := hτ
  have spτ : IsSymplecticLie (cx τ) := ((l1 g).1 τ hτs).2.1
  refine ⟨?_, ?_⟩
  · unfold Nor InSymplecticLieAlgebra₂
    refine ⟨hτs, fun A hA => (h𝔰 A).1 hA.1, fun A hA => key _ (AndrePinkZannierTheory.P.LieAlgebraFibres.isSp_commutator₂ spτ ?_) ?_⟩
    · exact (h𝔰r _).1 (SiegelEffective.U.FibrePowerBlockStatement.toR_mem_realSpan₂ 𝔰 A hA.1)
    · have := AndrePinkZannierTheory.P.LieAlgebraFibres.lie_mem 𝔥 h𝔥 hA.2 hτr
      simpa [AndrePinkZannierTheory.P.LieAlgebraFibres.ratToReal_zero] using this
  · ext τ'
    simp only [fibre, ws, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, key _ (AndrePinkZannierTheory.P.LieAlgebraFibres.isSp_sub₂ ((l1 g).1 τ' h1).2.1 spτ) ?_⟩
      have := Submodule.sub_mem _ h2 hτr
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := Submodule.add_mem _ (back _ h2) hτr
      simpa using this
