import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.JacquetModules.Conjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.LocalLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetModuleLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.SchwartzBruhatMajorant (exUnif)

variable {n : ℕ}

theorem low {R : Type} [CommRing R] (y : GL (Fin n) R) (hy : Uni y) (c b : Fin n) (h : b < c) : y⁻¹.val c b = 0 := by
  have hT : BlockTriangular y.val (id : Fin n → Fin n) := fun a b' hab => by
    have hab' : b' < a := hab
    rw [hy a b' hab'.le, if_neg (ne_of_gt hab')]
  haveI : Invertible y.val := y.invertible
  rw [coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular hT h

theorem key {R : Type} [CommRing R] (i : ℕ) (x : Rˣ) (y : GL (Fin n) R) (hy : Uni y) :
    ∃ z : Blk n i → R, blockScalarDiagonal i x * y = uni z * y * blockScalarDiagonal i x := by
  set N : GL (Fin n) R := blockScalarDiagonal i x * y * (blockScalarDiagonal i x)⁻¹ * y⁻¹ with hN
  have hn : ∀ a b : Fin n, ¬(a.val < i ∧ i ≤ b.val) → N.val a b = (1 : Matrix (Fin n) (Fin n) R) a b := fun a b hab => by
    have e1 : (1 : Matrix (Fin n) (Fin n) R) a b = ∑ c, y.val a c * y⁻¹.val c b := by
      rw [← mul_apply, ← Units.val_mul, mul_inv_cancel]; rfl
    have e2 : N.val = (diagonal (fun a : Fin n => if a.val < i then (x : R) else 1) * y.val * diagonal (fun a : Fin n => if a.val < i then ((x⁻¹ : Rˣ) : R) else 1)) * y⁻¹.val := rfl
    rw [e1, e2, mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_diagonal, diagonal_mul]
    rcases lt_or_ge c a with h1 | h1
    · rw [hy a c h1.le, if_neg (ne_of_gt h1)]; simp
    rcases lt_or_ge b c with h2 | h2
    · rw [low y hy c b h2]; simp
    have h1' : a.val ≤ c.val := h1
    have h2' : c.val ≤ b.val := h2
    by_cases ha : a.val < i
    · have hc : c.val < i := by
        by_contra hc; exact hab ⟨ha, by omega⟩
      rw [if_pos ha, if_pos hc]
      have : (x : R) * y.val a c * ((x⁻¹ : Rˣ) : R) = y.val a c * ((x : R) * ((x⁻¹ : Rˣ) : R)) := by ring
      rw [this, Units.mul_inv, mul_one]
    · have hc : ¬ c.val < i := by omega
      rw [if_neg ha, if_neg hc, one_mul, mul_one]
  refine ⟨fun p => N.val p.1.1 p.1.2, ?_⟩
  have e : N = uni fun p : Blk n i => N.val p.1.1 p.1.2 := by
    apply Units.ext
    ext a b
    show N.val a b = (1 + blk fun p : Blk n i => N.val p.1.1 p.1.2) a b
    by_cases h : a.val < i ∧ i ≤ b.val
    · have hab : a ≠ b := fun e => by subst e; omega
      simp [blk, h, hab]
    · rw [hn a b h]; simp [blk, h]
  rw [← e, hN]; group

theorem dd {R : Type} [CommRing R] (i : ℕ) (x : Rˣ) (t : Fin n → Rˣ) : (blockScalarDiagonal i x : GL (Fin n) R) * dg t = dg t * blockScalarDiagonal i x := by
  apply Units.ext
  show diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext a; exact mul_comm _ _

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.St_f1 → UnipotentRadicalInvarianceExtends := by
  intro _ hc hi hf k _ _ u n i ε₀ Ξ h0 h1 hU hK x g hx
  obtain ⟨ϖ, hϖ⟩ := exUnif u
  obtain ⟨l, ⟨y, κ, hy, hκ, e⟩, _⟩ := hi k u n ϖ hϖ (gv u g)
  obtain ⟨J, hJ, _, hJK, hJn, _⟩ := (hf k u n).2.2 ε₀ h0 h1
  obtain ⟨z, hz⟩ := key i x y hy
  have C := hc k n
  set D : GL (Fin n) (u.adicCompletion k) := blockScalarDiagonal i x with hD
  have hDJ : D ∈ J := (hJ D).2 fun a b => by
    show ‖((diagonal fun a : Fin n => if a.val < i then (x : u.adicCompletion k) else 1) - 1) a b‖ ≤ ε₀
    by_cases hab : a = b
    · subst hab
      by_cases ha : a.val < i
      · simpa [ha] using hx
      · simpa [ha] using h0.le
    · simpa [hab] using h0.le
  have hw := hJn κ⁻¹ (inv_mem hκ) D hDJ
  set w := κ⁻¹ * D * κ⁻¹⁻¹ with hw'
  obtain ⟨g', hg'⟩ : ∃ g' : G k n, g' = finitePlaceEmbedding u (gv u g)⁻¹ * g := ⟨_, rfl⟩
  have g1 : gv u g' = 1 := by rw [hg', map_mul, (C.jF u _).2.1, inv_mul_cancel]
  have eg : g = finitePlaceEmbedding u (gv u g) * g' := by rw [hg', ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have eD : D * gv u g = uni z * gv u g * w := by
    rw [e, hw']
    have : uni z * (y * dg (fun j => ϖ ^ l j) * κ) * (κ⁻¹ * D * κ⁻¹⁻¹) = (uni z * y * D) * D⁻¹ * (dg (fun j => ϖ ^ l j) * D) * κ := by group
    have hdd : dg (fun j => ϖ ^ l j) * D = D * dg (fun j => ϖ ^ l j) := (dd i x _).symm
    rw [this, ← hz, hdd]; group
  calc Ξ (finitePlaceEmbedding u D * g) = Ξ (finitePlaceEmbedding u (D * gv u g) * g') := by rw [map_mul, mul_assoc, ← eg]
    _ = Ξ (finitePlaceEmbedding u (uni z) * (finitePlaceEmbedding u (gv u g) * g' * finitePlaceEmbedding u w)) := by
        rw [eD, map_mul, map_mul, mul_assoc, mul_assoc, GeneralLinearForms.Proofs₂.TestMeasureCompactSupport.comm C u w g' g1, mul_assoc]
    _ = Ξ g := by rw [hU, hK w (hJK hw) ((hJ w).1 hw), ← eg]

end GeneralLinearForms.Proofs₂.JacquetModuleLowerBound
