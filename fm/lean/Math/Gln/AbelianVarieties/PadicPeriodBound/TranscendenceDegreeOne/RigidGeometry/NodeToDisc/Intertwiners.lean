import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.SheetIdempotents
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeToDisc
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.FrameLeftInverseEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TilesAndValues

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
namespace Dd
def Itw {T R I J : Type} [CommRing T] [CommRing R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (P : Matrix J I R) (ψ : T →+* Matrix I I R) (χ : T →+* Matrix J J R) : Subring T where
  carrier := {x | P * ψ x = χ x * P}
  mul_mem' h h' := by rw [Set.mem_setOf_eq, map_mul, map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]
  one_mem' := by simp
  add_mem' h h' := by rw [Set.mem_setOf_eq, map_add, map_add, Matrix.mul_add, Matrix.add_mul, h, h']
  zero_mem' := by simp
  neg_mem' h := by rw [Set.mem_setOf_eq, map_neg, map_neg, Matrix.mul_neg, Matrix.neg_mul, h]
variable {j N s : ℕ} {o o₁ m : Fin n → ℕ} {a a' : Ax → ℕ} {G S R I J : Type} [Fintype G] [DecidableEq G] [Fintype S] [DecidableEq S] [CommRing R] {d : Fin n → ℂ_[p]}
def dg (o : Fin n → ℕ) : (G → PS n R) →+* Matrix (G × ExponentBox₅ o) (G × ExponentBox₅ o) R := (vi o).comp (diagonalRingHom _ _)
def H3 (o : Fin n → ℕ) (a : R) (H H' : G → PS n R) : Matrix (G × ExponentBox₅ o) (G × ExponentBox₅ o) R := a • (dg o H * (dg o H * dg o H'))
abbrev mU [Fintype I] (t : Matrix J I R) (w : Matrix I Unit R) : Matrix J Unit R := t * w
theorem blockDiagonalJet_apply (F : G → PS n R) (y x) : dg o F y x = if y.1 = x.1 then jm o (F y.1) y.2 x.2 else 0 := by
  change jH o (diagonal F y.1 x.1) _ _ = _; rw [diagonal_apply]; split_ifs; exacts [rfl, by simp]
theorem blockDiagonalJet_intCast (D : G → ℤ) : dg o (fun σ => (D σ : PS n R)) = diagonal fun y => (D y.1 : R) := by
  ext y x; rw [blockDiagonalJet_apply, show jm o _ = jH o _ from rfl, map_intCast, diagonal_apply, ← diagonal_intCast, diagonal_apply]; by_cases h : y.1 = x.1 <;> simp [h, Prod.ext_iff]
variable (R o₁ o a') in
def GridBlockMatrix (f : S → G) (q : ExponentBox₅ a) : Matrix (G × ExponentBox₅ o₁) (ExponentBox₅ o × S × ExponentBox₅ a') R := fun y x => if y.1 = f x.2.1 ∧ ∀ u, (x.2.2 u : ℕ) = q u then Tm o₁ o 0 y.2 x.1 else 0
theorem characterBlock_mul (h : ∀ i, o₁ i ≤ o i) (f : S → G) (q : ExponentBox₅ a) {F : S × ExponentBox₅ a' → PS n R} {F' : G → PS n R} (e : ∀ x : S × ExponentBox₅ a', (∀ u, (x.2 u : ℕ) = q u) → F x = F' (f x.1)) :
    GridBlockMatrix o o₁ a' R f q * blockDiagonal (fun x => jm o (F x)) = dg o₁ F' * GridBlockMatrix o o₁ a' R f q := by
  ext y x
  have := congrFun₂ (shiftMatrix_zero_mul_jetMatrix h (F x.2)) y.2 x.1
  rw [Matrix.mul_apply, Matrix.mul_apply] at this
  by_cases u : y.1 = f x.2.1 ∧ ∀ u, (x.2.2 u : ℕ) = q u
  · simpa [Matrix.mul_apply, sum_prod_type (α₂ := S × ExponentBox₅ a'), sum_prod_type (α₂ := ExponentBox₅ o₁), blockDiagonal_apply, blockDiagonalJet_apply, GridBlockMatrix, u, ← e _ u.2] using this
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun v _ => ?_).trans (Finset.sum_eq_zero fun v _ => ?_).symm
    · rw [blockDiagonal_apply]; split_ifs with k; exacts [mul_eq_zero_of_left (if_neg (k ▸ u)) _, mul_zero _]
    · rw [blockDiagonalJet_apply]; split_ifs with k; exacts [mul_eq_zero_of_right _ (if_neg (k ▸ u)), zero_mul _]
variable (π j) in
abbrev rM (t : Matrix I J K) : Matrix I J (π.o.O j) := (t.map π.io).map (π.o.rd j)
variable (π j o₁ m d) in
def LevelShiftRelatedSubring : Subring (ShiftRelatedSeriesPairs o₁ m d ((p : ℝ≥0) ^ π.r j)⁻¹) := (π.o.IntegralSeries₄ j n).comap f2
abbrev g1 : LevelShiftRelatedSubring π j o₁ m d →+* PS n ℂ_[p] := f1.comp (Subring.subtype _)
abbrev g2 : LevelShiftRelatedSubring π j o₁ m d →+* PS n ℂ_[p] := f2.comp (Subring.subtype _)
def g3 : LevelShiftRelatedSubring π j o₁ m d →+* PS n (π.o.O j) := (π.o.rsH j n).comp (g2.codRestrict _ fun x => x.2)
theorem via_integral_and_reduction (B : Matrix G G (LevelShiftRelatedSubring π j o₁ m d)) : π.o.PadicMatrixCondition j (vi o₁ (B.map g2)) ∧ (vi o₁ (B.map g2)).map (π.o.rd j) = vi o₁ (B.map g3) :=
  ⟨fun _ _ => Pw.jetMatrix_integral (B _ _).2 _ _, Matrix.ext fun _ _ => Pw.residue_jetMatrix _ _⟩
theorem diagonal_integral_and_reduction (F : G → LevelShiftRelatedSubring π j o₁ m d) : π.o.PadicMatrixCondition j (dg o₁ (g2 ∘ F)) ∧ (dg o₁ (g2 ∘ F)).map (π.o.rd j) = dg o₁ (g3 ∘ F) := by
  have := via_integral_and_reduction (diagonal F); rwa [diagonal_map (map_zero _), diagonal_map (map_zero _)] at this
theorem keyO (hd : ∀ i, d i ∈ PadicFieldIntegerSubring (π.o.k j)) {B C : Matrix G G (LevelShiftRelatedSubring π j o₁ m d)} {H U F : G → LevelShiftRelatedSubring π j o₁ m d} (e : B * C = diagonal (H * U))
    (v : ∀ σ, ‖constantCoeff (g1 (U σ))‖ = 1 ∧ ‖constantCoeff (g2 (U σ))‖ = 1) (u : IsUnit (vi m (B.map g1))) {t : Matrix _ _ K}
    (h : vi m (B.map g1) * t.map π.io = dg m (g1 ∘ (H * F)) * vi m (B.map g1)) : π.o.PadicMatrixCondition j (t.map π.io) ∧
      vi o₁ (B.map g3) * T1 G o₁ m (π.o.rd j ∘ d) * rM π j t = dg o₁ (g3 ∘ (H * F)) * (vi o₁ (B.map g3) * T1 G o₁ m (π.o.rd j ∘ d)) := by
  choose V b b' using fun σ => exists_inv_mem_shiftRelatedSeriesPairs (U σ).1.2 (v σ).1 (v σ).2
  have k := key (t := t.map π.io) (B := B.map (Subring.subtype _)) (C := C.map (Subring.subtype _)) (H := (H ·)) (U := (U ·)) (F := (F ·)) (V := fun σ => ⟨V σ, b σ⟩)
    (by rw [← Matrix.map_mul, e, diagonal_map (map_zero _)]; rfl) (fun σ => Subtype.ext (b' σ))
  have e1 : ∀ f : ShiftRelatedSeriesPairs o₁ m d _ →+* PS n ℂ_[p], (B.map (Subring.subtype _)).map f = B.map (f.comp (Subring.subtype _)) := fun f => Matrix.map_map
  have e2 : ∀ o (f : ShiftRelatedSeriesPairs o₁ m d _ →+* PS n ℂ_[p]), vi o (diagonal fun σ => f ((H σ).1 * (F σ).1)) = dg o (f.comp (Subring.subtype _) ∘ (H * F)) := fun o f => rfl
  rw [e1, e1, e2, e2] at k
  obtain ⟨x, y⟩ := k u h
  have i : π.o.PadicMatrixCondition j (t.map π.io) := fun a b => mem_admissible_iff.2 ⟨(π.o.fin j).2.2 _, x a b⟩
  have T : π.o.PadicMatrixCondition j (T1 G o₁ m d) ∧ (T1 G o₁ m d).map (π.o.rd j) = T1 G o₁ m (π.o.rd j ∘ d) := by
    refine ⟨fun y x => ?_, Matrix.ext fun y x => ?_⟩ <;> by_cases h : y.1 = x.1 <;> simp [one_apply, h, zero_mem]
    exacts [(Pw.seriesReduction_prod_translate hd _).1 _, congrArg (coeff _) (Pw.seriesReduction_prod_translate hd _).2]
  have w := (via_integral_and_reduction B).1.mul T.1
  refine ⟨i, ?_⟩
  rw [← (via_integral_and_reduction B).2, ← T.2, ← (diagonal_integral_and_reduction _).2, ← w.2, ← (w.1.mul i).2, ← ((diagonal_integral_and_reduction _).1.mul w.1).2]
  ext a b
  have := y a b
  rw [Matrix.sub_apply] at this
  rw [map_apply, map_apply]
  exact (Pw.residue_eq_of_norm_sub_le (((diagonal_integral_and_reduction _).1.mul w.1).1 a b) (mem_admissible_iff.1 ((w.1.mul i).1 a b)).1 (this.trans_eq (by simp))).2
theorem le_rank_diagonal {F : G → PS n ℂ_[p]} (i : ∀ σ, F σ ∈ π.o.IntegralSeries₄ j n) (h : ∀ σ, ‖constantCoeff (F σ)‖⁻¹ ≤ 2 ^ s ∧ constantCoeff (F σ) ≠ 0) :
    card (G × ExponentBox₅ o) * (1 - s / π.r j : ℝ) ≤ π.w.S.rk (dg o (π.o.rs j ∘ F)) := by
  have a : ∀ σ, p ^ s * (constantCoeff (F σ))⁻¹ ∈ PadicFieldIntegerSubring (π.o.k j) := fun σ => mem_admissible_iff.2 ⟨mul_mem (pow_mem (natCast_mem _ _) _) (inv_mem (mem_admissible_iff.1 (i σ 0)).1), by
    have : ‖(p : ℂ_[p])‖ ≤ 2⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]; exact inv_anti₀ two_pos (by exact_mod_cast (Fact.out : p.Prime).two_le)
    rw [norm_mul, norm_pow, norm_inv]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) this s) (h σ).1 (by positivity) (by positivity)).trans_eq (by rw [← mul_pow]; simp)⟩
  refine (π.w.rk_left (t := diagonal fun y : G × ExponentBox₅ o => π.o.rd j (constantCoeff (F y.1))) (s := diagonal fun y => π.o.rd j (p ^ s * (constantCoeff (F y.1))⁻¹)) ?_).trans
    (π.w.S.rk_tri (d' := fun y => lex y.2) (d := fun y => lex y.2) fun y x => ⟨fun l => by simp [blockDiagonalJet_apply, jetMatrix_apply₂, mt lex_le l.not_ge], ?_⟩)
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]; congr 1; funext y
    rw [← Pw.placeReduction_mul (a _) (show constantCoeff (F y.1) ∈ _ from i _ 0), inv_mul_cancel_right₀ (h _).2, Pw.placeReduction_prime_pow]
  · by_cases l : y.2 = x.2 <;> simp [blockDiagonalJet_apply, jetMatrix_apply₂, lex_inj, l, diagonal_apply, Prod.ext_iff]; rfl
variable {z : c.NodeClassWithJet} {W : Set Ax} {μ μ' h : ℕ → ℕ} (r : z.JetGridPresentation W μ μ' h) (Λ : π.Loc) (t : ∀ j, (c.X j).G) (o₁ N j)
abbrev N₀ := c.Gx.ι j × ExponentBox₅ (r.o.e j)
abbrev LevelGridBlockMatrix (R : Type) [CommRing R] (q : ExponentBox₅ (r.a.e j)) : Matrix (c.Gx.ι j × ExponentBox₅ o₁) ((Λ.o.ix.mul Λ.B).ι j) R := GridBlockMatrix (Λ.o.e j) o₁ (Λ.a.e j) R (fun x => (c.eG j).symm (t j * Λ.sh j x)) q
structure IntertwinerLevel (T : Matrix (c.Gx.ι j × ExponentBox₅ o₁) (N₀ j r) (π.o.O j)) (U : Matrix (N₀ j r) (c.Gx.ι j × ExponentBox₅ o₁) (π.o.O j)) (H H' : c.Gx.ι j → PS n (π.o.O j)) (A₀ : Matrix (N₀ j r) (N₀ j r) K) : Prop where
  inv : T * U = dg o₁ H * dg o₁ H' ∧ card (c.Gx.ι j × ExponentBox₅ o₁) * (1 - (c.C₀ * c.ν j ^ 2 : ℕ) / π.r j : ℝ) ≤ π.w.S.rk (dg o₁ H * dg o₁ H')
  mv : ∀ (θ : Matrix (N₀ j r) (N₀ j r) K) (D : c.Gx.ι j → ℤ), Sh z.z r.o 1 * θ.map (algebraMap K ℂ) = (diagonal fun y : N₀ j r => (D y.1 : ℂ)) * Sh z.z r.o 1 →
    π.o.PadicMatrixCondition j ((A₀ * θ).map π.io) ∧ T * rM π j (A₀ * θ) = dg o₁ H * ((diagonal fun y : c.Gx.ι j × ExponentBox₅ o₁ => (D y.1 : π.o.O j)) * T : Matrix (c.Gx.ι j × ExponentBox₅ o₁) (N₀ j r) _)
  ev : ∀ q (e : c.V → ℕ) x (y : ExponentBox₅ e) γ, (∀ u, e (Sum.inr u) ≤ r.a.e j u) → γ = c.cov.fr j x * c.cov.y j (.monomial (mon y) 1) →
    π.o.PadicMatrixCondition j (((r.φ q).ψ j γ * (p : K) ^ N • A₀).map π.io) ∧ ∀ w : Matrix ((Λ.o.ix.mul Λ.B).ι j) Unit ℂ_[p], π.o.PadicMatrixCondition j w → π.o.PadicMatrixCondition j (mU (Λ.ψ j γ) w) →
      T * rM π j ((r.φ q).ψ j γ * (p : K) ^ N • A₀) * (U * LevelGridBlockMatrix j o₁ r Λ t (π.o.O j) (q j) * w.map (π.o.rd j) : Matrix (N₀ j r) Unit (π.o.O j)) =
        H3 o₁ ((p : π.o.O j) ^ N) H H' * LevelGridBlockMatrix j o₁ r Λ t (π.o.O j) (q j) * (mU (Λ.ψ j γ) w).map (π.o.rd j)
variable {o₁ N j r Λ t}
theorem cen {S : Subring (PS n ℂ_[p] × PS n ℂ_[p])} {b : MvPolynomial (Fin n) (𝓞 K)} {e : 𝓞 K} {w : PS n K} {w' : PS n ℂ_[p]} {y : Fin n → K} {x : Fin n → PS n ℂ_[p]} (e0 : e ≠ 0)
    (a : (e : K) • w = b.eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) fun i => .C (y i) + .X i) (a' : π.io e • w' = b.eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) x)
    (i : ∀ x, ‖(p : ℂ_[p]) ^ N * π.io (b.coeff x)‖ ≤ ‖π.io e‖) (hC : ∀ u ∈ PadicFieldIntegerSubring (π.o.k j), (.C u, .C u) ∈ S) (hX : ∀ i, (.C (π.io (y i)) + .X i, x i) ∈ S) :
    (p : _ × _) ^ N * (w.map π.io, w') ∈ S := by
  have z : π.io e ≠ 0 := (map_ne_zero _).2 (by simpa using e0)
  have : (p : _ × _) ^ N * (w.map π.io, w') = ∑ v ∈ b.support, (.C (p ^ N * π.io (b.coeff v) / π.io e), .C (p ^ N * π.io (b.coeff v) / π.io e)) * ∏ i, (.C (π.io (y i)) + .X i, x i) ^ v i := by
    replace a := congrArg (MvPowerSeries.map π.io) a
    rw [MvPowerSeries.smul_eq_C_mul, MvPolynomial.eval₂_eq'] at a a'
    have u : IsUnit (MvPowerSeries.C (π.io e) : PS n ℂ_[p]) := (IsUnit.mk0 _ z).map _
    have k : ∀ v, MvPowerSeries.C (π.io e) * .C (p ^ N * v / π.io e) = (p ^ N * .C v : PS n ℂ_[p]) := fun v => by rw [← map_mul, mul_div_cancel₀ _ z]; simp
    refine Prod.ext (u.mul_left_cancel ?_) (u.mul_left_cancel ?_) <;>
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Prod.pow_fst, Prod.pow_snd, Prod.fst_natCast, Prod.snd_natCast, Finset.mul_sum, ← mul_assoc, k]
    · rw [mul_right_comm, mul_comm, ← MvPowerSeries.map_C π.io, ← map_mul, a]; simp [Finset.mul_sum, mul_assoc]
    · rw [mul_right_comm, mul_comm, a']; simp [Finset.mul_sum, mul_assoc]
  rw [this]
  exact sum_mem fun v _ => mul_mem (hC _ (mem_admissible_iff.2 ⟨div_mem (mul_mem (pow_mem (natCast_mem _ _) _) ((π.o.fin j).2.2 _)) ((π.o.fin j).2.2 _), by
    rw [norm_div]; exact div_le_one_of_le₀ (i _) (norm_nonneg _)⟩)) (prod_mem fun i _ => pow_mem (hX i) _)
end Dd

end TranscendenceDegreeOne.E
