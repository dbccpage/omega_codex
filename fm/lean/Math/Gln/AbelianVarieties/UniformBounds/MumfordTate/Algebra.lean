import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import Gln.ZilberPink.Siegel.WeaklySpecial.RealSpan
import Gln.ZilberPink.Siegel.WeaklySpecial.TraceProjector
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.LinearFormsAsTraces
import Gln.ZilberPink.SiegelEffective.EffectiveComplexity.RationalMatrixSpaces

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace AbelianUniformBounds.P.MumfordTateOrthogonal

variable {g : ℕ}

theorem toRealMatrix_mul (a b : SiegelZilberPink.Mat g ℚ) : SiegelZilberPink.toR (a * b) = SiegelZilberPink.toR a * SiegelZilberPink.toR b := by
  ext i j; simp [SiegelZilberPink.toR, Matrix.mul_apply]

theorem trace_toRealMatrix (a : SiegelZilberPink.Mat g ℚ) : (SiegelZilberPink.toR a).trace = (a.trace : ℝ) := by
  simp [SiegelZilberPink.toR, Matrix.trace]

theorem toRealMatrix_add (a b : SiegelZilberPink.Mat g ℚ) : SiegelZilberPink.toR (a + b) = SiegelZilberPink.toR a + SiegelZilberPink.toR b := by
  ext i j; simp [SiegelZilberPink.toR]

theorem toRealMatrix_smul (r : ℚ) (a : SiegelZilberPink.Mat g ℚ) : SiegelZilberPink.toR (r • a) = (r : ℝ) • SiegelZilberPink.toR a := by
  ext i j; simp [SiegelZilberPink.toR]

theorem toRealMatrix_zero : SiegelZilberPink.toR (0 : SiegelZilberPink.Mat g ℚ) = 0 := by
  ext i j; simp [SiegelZilberPink.toR]

theorem orth (S : Set (SiegelZilberPink.Mat g ℚ)) (w : SiegelZilberPink.Mat g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ SiegelZilberPink.realSpan S, (SiegelZilberPink.toR w * Z).trace = 0 := by
  intro Z hZ
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (SiegelZilberPink.toR w * SiegelZilberPink.toR a).trace = 0
    rw [← toRealMatrix_mul, trace_toRealMatrix, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem comm (S : Set (SiegelZilberPink.Mat g ℚ)) (z : SiegelZilberPink.Mat g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ SiegelZilberPink.realSpan S, Y * SiegelZilberPink.toR z = SiegelZilberPink.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change SiegelZilberPink.toR b * SiegelZilberPink.toR z = SiegelZilberPink.toR z * SiegelZilberPink.toR b
    rw [← toRealMatrix_mul, ← toRealMatrix_mul, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem conjugateHomomorphisms_of_mem_realSpan {𝔩 : SiegelZilberPink.Lie g} {τ : SiegelZilberPink.Pt g} (hs : τ ∈ SiegelZilberPink.siegel g) (hsp : SiegelZilberPink.InSymplecticLieAlgebra₂ 𝔩)
    (hc : SiegelZilberPink.cx τ ∈ SiegelZilberPink.rs 𝔩) : SiegelZilberPink.Nor 𝔩 τ :=
  ⟨hs, hsp, fun A hA => ((SiegelZilberPink.L3_holds g).2.2 𝔩).2.2.1 _ hc _ ((((SiegelZilberPink.L3_holds g).2.2 𝔩).2.1 A).2 hA)⟩

theorem nondeg {𝔩 : SiegelZilberPink.Lie g} {τ : SiegelZilberPink.Pt g} (hN : SiegelZilberPink.Nor 𝔩 τ) {w : SiegelZilberPink.Mat g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (SiegelZilberPink.L5_holds g 𝔩 τ hN).2.1 (SiegelZilberPink.toR w) ((((SiegelZilberPink.L3_holds g).2.2 𝔩).2.1 w).2 hw)
    (orth (𝔩 : Set (SiegelZilberPink.Mat g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [SiegelZilberPink.toR] using this

theorem scale {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem dec {τ : SiegelZilberPink.Pt g} (hN : SiegelZilberPink.Nor (SiegelZilberPink.mt τ) τ) (a : SiegelZilberPink.Mat g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ SiegelZilberPink.mt τ, ∀ y ∈ SiegelZilberPink.mt τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := SiegelZilberPink.L5_holds g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, hv0, hv⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := scale a
  have hA' : (d : ℚ) • a = SiegelZilberPink.toQ A := hA
  obtain ⟨h1, h2⟩ := hv A
  refine ⟨N * d, Nat.mul_pos hv0 hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def cz (𝔥 : SiegelZilberPink.Lie g) : Submodule ℚ (SiegelZilberPink.Mat g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem centraliser_eq_transporter_bot (𝔥 : SiegelZilberPink.Lie g) : (cz 𝔥 : Set (SiegelZilberPink.Mat g ℚ)) =
    MumfordTateComplexity.bracketTransporter (𝔥.toSubmodule : Set (SiegelZilberPink.Mat g ℚ)) ((⊥ : Submodule ℚ (SiegelZilberPink.Mat g ℚ)) : Set (SiegelZilberPink.Mat g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (SiegelZilberPink.Mat g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (SiegelZilberPink.Mat g ℚ)) : Set (SiegelZilberPink.Mat g ℚ))
  simp [sub_eq_zero]

def cen (𝔥 : SiegelZilberPink.Lie g) : Submodule ℚ (SiegelZilberPink.Mat g ℚ) := 𝔥.toSubmodule ⊓ cz 𝔥

def traceZeroCentre (𝔥 : SiegelZilberPink.Lie g) (τ : SiegelZilberPink.Pt g) : Submodule ℚ (SiegelZilberPink.Mat g ℚ) where
  carrier := {z | z ∈ cen 𝔥 ∧ (SiegelZilberPink.cx τ * SiegelZilberPink.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [toRealMatrix_add, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [toRealMatrix_zero, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [toRealMatrix_smul, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem central_and_trace_eq_zero_of_mem {𝔥 : SiegelZilberPink.Lie g} {τ : SiegelZilberPink.Pt g} {z : SiegelZilberPink.Mat g ℚ} (h : z ∈ traceZeroCentre 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (SiegelZilberPink.cx τ * SiegelZilberPink.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (SiegelZilberPink.Mat g ℚ)) : Submodule ℚ (SiegelZilberPink.Mat g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def cut (𝔥 : SiegelZilberPink.Lie g) (z : SiegelZilberPink.Mat g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : SiegelZilberPink.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem cx_mem_rs_cut_of_trace_eq_zero {𝔥 : SiegelZilberPink.Lie g} {τ : SiegelZilberPink.Pt g} (hc : SiegelZilberPink.cx τ ∈ SiegelZilberPink.rs 𝔥) {z : SiegelZilberPink.Mat g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (SiegelZilberPink.cx τ * SiegelZilberPink.toR z).trace = 0) :
    SiegelZilberPink.cx τ ∈ SiegelZilberPink.rs (cut 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((SiegelZilberPink.L3_holds g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (SiegelZilberPink.Mat g ℚ)) = {A | ∀ B ∈ (T : Set (SiegelZilberPink.Mat g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((cut 𝔥 z hz : SiegelZilberPink.Lie g) : Set (SiegelZilberPink.Mat g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (SiegelZilberPink.Mat g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (SiegelZilberPink.Mat g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : SiegelZilberPink.cx τ ∈ SiegelZilberPink.realSpan {A | ∀ B ∈ (T : Set (SiegelZilberPink.Mat g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(SiegelZilberPink.L3_holds g).2.1] at h1
  show SiegelZilberPink.cx τ ∈ SiegelZilberPink.realSpan ((cut 𝔥 z hz : SiegelZilberPink.Lie g) : Set (SiegelZilberPink.Mat g ℚ))
  rw [e2, (SiegelZilberPink.L3_holds g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem le_cut {𝔥 : SiegelZilberPink.Lie g} {τ : SiegelZilberPink.Pt g} (hs : τ ∈ SiegelZilberPink.siegel g) (hc : SiegelZilberPink.cx τ ∈ SiegelZilberPink.rs 𝔥) :
    ∀ x ∈ SiegelZilberPink.mt τ, ∀ z ∈ traceZeroCentre 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, hzc, ht⟩ := central_and_trace_eq_zero_of_mem hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((SiegelZilberPink.L4_holds g).2.2.2.2 τ hs).2 _ (cx_mem_rs_cut_of_trace_eq_zero hc hzc ht) hx).2

theorem exists_nsmul_sub_mumfordTate_mem_central {𝔥 : SiegelZilberPink.Lie g} {τ : SiegelZilberPink.Pt g} (hA : SiegelZilberPink.MumfordTateComplexityBound.IsDerivedAdmissible 𝔥 τ) {a : SiegelZilberPink.Mat g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ SiegelZilberPink.mt τ, (n : ℚ) • a - m ∈ traceZeroCentre 𝔥 τ := by
  have hs := hA.1.1
  have P4 := (SiegelZilberPink.L4_holds g).2.2.2.2 τ hs
  have hNm := conjugateHomomorphisms_of_mem_realSpan hs P4.1.2.1 P4.1.2.2
  have hNh := conjugateHomomorphisms_of_mem_realSpan hs hA.1.2.1 hA.1.2.2
  have le := P4.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := dec hNm a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with hwd
  clear_value w
  have hw : w ∈ 𝔥 := by rw [hwd]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (nondeg hNh hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have htr : (SiegelZilberPink.cx τ * SiegelZilberPink.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact orth (SiegelZilberPink.mt τ : Set (SiegelZilberPink.Mat g ℚ)) w ho _ P4.1.2.2
  show w ∈ cen 𝔥 ∧ (SiegelZilberPink.cx τ * SiegelZilberPink.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, htr⟩

theorem mumfordTate_eq_inter_orthogonal {𝔥 : SiegelZilberPink.Lie g} {τ : SiegelZilberPink.Pt g} (hA : SiegelZilberPink.MumfordTateComplexityBound.IsDerivedAdmissible 𝔥 τ) :
    SiegelZilberPink.MumfordTateComplexityBound.st (SiegelZilberPink.mt τ) = (𝔥.toSubmodule : Set (SiegelZilberPink.Mat g ℚ)) ∩ (pp (traceZeroCentre 𝔥 τ) : Set (SiegelZilberPink.Mat g ℚ)) := by
  have hs := hA.1.1
  have le := ((SiegelZilberPink.L4_holds g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := le_cut (𝔥 := 𝔥) hs hA.1.2.2
  have hNh := conjugateHomomorphisms_of_mem_realSpan hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ traceZeroCentre 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := exists_nsmul_sub_mumfordTate_mem_central hA hx'
    have wp : ∀ y ∈ traceZeroCentre 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have w0 : (n : ℚ) • x - m = 0 := by
      refine nondeg hNh (central_and_trace_eq_zero_of_mem hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := exists_nsmul_sub_mumfordTate_mem_central hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ SiegelZilberPink.mt τ := by rw [sub_eq_zero.1 w0]; exact hm
    have := (SiegelZilberPink.mt τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end AbelianUniformBounds.P.MumfordTateOrthogonal

namespace AbelianUniformBounds.P
open AbelianUniformBounds.P.MumfordTateOrthogonal

theorem mumfordTateSpan (rel : RationalTraceRelations) (num : NumericalBounds₂) : MumfordTateSmallSpan := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, z1⟩ := MumfordTateComplexity.Z.z1n (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, hc2, z2⟩ := MumfordTateComplexity.Z.z2n MumfordTateComplexity.r1 (Fin h ⊕ Fin h) R hR hκ
  have pwc : ∀ (k c Y : ℕ), c ≤ SiegelEffective.E k R → ((Y : ℝ) + 2) ^ c ≤ (pw k R Y : ℝ) := fun k c Y hc => by
    simp only [AbelianUniformBounds.pw, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ pw b R Z → (pw a R Y : ℝ) ≤ (pw c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have selfle : ∀ a Y : ℕ, (Y : ℝ) ≤ (pw a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (SiegelZilberPink.Mat h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → MumfordTateComplexity.Small U Y → MumfordTateComplexity.Small U Z :=
    fun U Y Z h0 h1 hs => (z2 Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have sbot : MumfordTateComplexity.Small ((⊥ : Submodule ℚ (SiegelZilberPink.Mat h ℚ)) : Set (SiegelZilberPink.Mat h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : MumfordTateComplexity.Small ((𝔥.toSubmodule : Submodule ℚ (SiegelZilberPink.Mat h ℚ)) : Set (SiegelZilberPink.Mat h ℚ)) (X : ℝ) := hX
  have scz : MumfordTateComplexity.Small ((cz 𝔥 : Submodule ℚ (SiegelZilberPink.Mat h ℚ)) : Set (SiegelZilberPink.Mat h ℚ)) (pw 2 R X : ℝ) := by
    rw [centraliser_eq_transporter_bot]
    exact mono _ _ _ (by positivity) (pwc 2 c2 X hc2) ((z2 X (by positivity)).2.2 _ _ sh sbot).2.2
  have scen : MumfordTateComplexity.Small ((cen 𝔥 : Submodule ℚ (SiegelZilberPink.Mat h ℚ)) : Set (SiegelZilberPink.Mat h ℚ)) (pw 3 R X : ℝ) := by
    have := ((z2 (pw 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (selfle 2 X) sh) scz).2.1
    exact mono _ _ _ (by positivity)
      ((pwc 2 c2 _ hc2).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have szz : MumfordTateComplexity.Small ((traceZeroCentre 𝔥 τ : Submodule ℚ (SiegelZilberPink.Mat h ℚ)) : Set (SiegelZilberPink.Mat h ℚ)) (pw 6 R X : ℝ) := by
    have := rel h R (pw 3 R X) τ (cen 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      comm (𝔥 : Set (SiegelZilberPink.Mat h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) scen
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have spp : MumfordTateComplexity.Small ((pp (traceZeroCentre 𝔥 τ) : Submodule ℚ (SiegelZilberPink.Mat h ℚ)) : Set (SiegelZilberPink.Mat h ℚ)) (pw 7 R X : ℝ) := by
    have := (z1 (traceZeroCentre 𝔥 τ) (pw 6 R X) (by positivity) szz).1
    exact mono _ _ _ (by positivity)
      ((pwc 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((z2 (pw 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (selfle 7 X) sh) spp).2.1
  rw [mumfordTate_eq_inter_orthogonal hA]
  exact mono _ _ _ (by positivity)
    ((pwc 2 c2 _ hc2).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end AbelianUniformBounds.P
