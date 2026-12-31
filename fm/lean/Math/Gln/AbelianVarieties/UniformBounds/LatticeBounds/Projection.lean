import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import Gln.ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import Gln.ZilberPink.Siegel.WeaklySpecial.RealSpan
import Gln.ZilberPink.SiegelEffective.EffectiveComplexity.RationalMatrixSpaces
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.LinearFormsAsTraces

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Prj
open Matrix
open SiegelZilberPink (Pt Mat SymplecticIndex siegel cx)
open SiegelEffective (Big)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem zc_one {κ : Type} [DecidableEq κ] : zc ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem zc_zero {α β : Type} : zc ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem zc_blocks {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : zc ℝ (fromBlocks A B C D) = fromBlocks (zc ℝ A) (zc ℝ B) (zc ℝ C) (zc ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem blocks_sub {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem trace_blocks {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem mem_unit {ι : Type} [Fintype ι] [DecidableEq ι] (L : Sys Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ zc ℝ x * L.j = L.j * zc ℝ x := by
  show (zc ℝ x * L.j = L.j * zc ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), zc ProfiniteIntegerRing x * L.ρ s = L.ρ s * zc ProfiniteIntegerRing x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem proj_unit {ι : Type} [Fintype ι] [DecidableEq ι] (L : Sys Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    zc ℝ y * L.j = L.j * zc ℝ y ∧ ∀ z, zc ℝ z * L.j = L.j * zc ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, mem_unit]

theorem comm_of_neg {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem neg_of_comm {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem cp_fac {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : zc ℝ a * j = M * zc ℝ a) (hb : zc ℝ b * M = j * zc ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, zc ℝ y * M = M * zc ℝ y ∧
      ∀ z, zc ℝ z * M = M * zc ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, zc ℝ y * j = j * zc ℝ y ∧
      ∀ z, zc ℝ z * j = j * zc ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [intCastMatrix_mul₃]
    calc zc ℝ b * zc ℝ y * zc ℝ a * j = zc ℝ b * (zc ℝ y * M) * zc ℝ a := by
          rw [Matrix.mul_assoc _ (zc ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = zc ℝ b * M * zc ℝ y * zc ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (zc ℝ b * zc ℝ y * zc ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : zc ℝ (a * z * b) * M = M * zc ℝ (a * z * b) := by
      simp only [intCastMatrix_mul₃]
      calc zc ℝ a * zc ℝ z * zc ℝ b * M = zc ℝ a * (zc ℝ z * j) * zc ℝ b := by
            rw [Matrix.mul_assoc _ (zc ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = zc ℝ a * j * zc ℝ z * zc ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (zc ℝ a * zc ℝ z * zc ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem cp_two {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, zc ℝ y * M = M * zc ℝ y ∧
      ∀ z, zc ℝ z * M = M * zc ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, zc ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * zc ℝ y ∧
      ∀ z, zc ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * zc ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, x2, x3, x4, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f x2) (f x3) (f x4), ?_, fun z hz => ?_⟩
  · simp only [zc_blocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨z1, z2, z3, z4, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [zc_blocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, blocks_sub, fromBlocks_multiply, trace_blocks, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem mem_tran {h : ℕ} (S : Set (Mat h ℚ)) (x : Mat h ℚ) :
    x ∈ MumfordTateComplexity.bracketTransporter S ((⊥ : Submodule ℚ (Mat h ℚ)) : Set (Mat h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [MumfordTateComplexity.bracketTransporter, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def enQ {h : ℕ} (S : Set (Mat h ℚ)) : Submodule ℚ (Mat h ℚ) where
  carrier := MumfordTateComplexity.bracketTransporter S ((⊥ : Submodule ℚ (Mat h ℚ)) : Set (Mat h ℚ))
  add_mem' {x x'} hx hx' := (mem_tran S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (mem_tran S x).1 hx y hy, (mem_tran S x').1 hx' y hy]
  zero_mem' := (mem_tran S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (mem_tran S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (mem_tran S x).1 hx y hy]

theorem rs_mono {h : ℕ} {a b : SiegelZilberPink.Lie h} (hle : a ≤ b) : SiegelZilberPink.rs a ≤ SiegelZilberPink.rs b := by
  unfold SiegelZilberPink.rs SiegelZilberPink.realSpan
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem key_mt {h : ℕ} {τ : Pt h} (hτ : τ ∈ siegel h) (x : Mat h ℚ) :
    x ∈ enQ (SiegelZilberPink.mt τ : Set (Mat h ℚ)) ↔ SiegelZilberPink.toR x * cx τ = cx τ * SiegelZilberPink.toR x := by
  obtain ⟨-, -, -, descentField1, hmt⟩ := SiegelZilberPink.L4_holds h
  obtain ⟨𝔷, h𝔷, hr𝔷⟩ := descentField1 {x}
  obtain ⟨hadm, hmin⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (mem_tran _ x).2 fun y hy => ?_⟩
  · have hle : SiegelZilberPink.mt τ ≤ 𝔷 := fun y hy => (h𝔷 y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((mem_tran _ x).1 hx y hy).symm
    exact ((hr𝔷 (cx τ)).1 (rs_mono hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : cx τ ∈ SiegelZilberPink.rs 𝔷 := (hr𝔷 (cx τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((h𝔷 y).1 (hmin 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem small_mono {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : MumfordTateComplexity.Small U A) (hAB : A ≤ B) : MumfordTateComplexity.Small U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem latticeBounds_lemma2 {h : ℕ} (z : Mat h ℤ) : SiegelZilberPink.toR (MumfordTateComplexity.zq z) = zc ℝ z := by
  ext i k; simp [SiegelZilberPink.toR, MumfordTateComplexity.zq]

theorem toR_toQ {h : ℕ} (z : Mat h ℤ) : SiegelZilberPink.toR (SiegelZilberPink.toQ z) = zc ℝ z := by
  ext i k; simp [SiegelZilberPink.toR, SiegelZilberPink.toQ]

theorem latticeBounds_lemma3 {h : ℕ} (N : ℕ) (x B : Mat h ℤ) :
    MumfordTateComplexity.zq (N • x - B) = (N : ℚ) • MumfordTateComplexity.zq x - MumfordTateComplexity.zq B := by
  ext i k
  simp only [MumfordTateComplexity.zq, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem negJ_map {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem inv_bare {h : ℕ} {τ : Pt h} (hτ : τ ∈ siegel h) :
    AbelianUniformBounds.Inv (fun _ => (1 : ProfiniteIntegerRing)) (Sys.bare (-cx τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, hsp, hpos, -⟩ := (SiegelZilberPink.L1_holds h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -cx τ * -cx τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-cx τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (cx τ)ᵀ * Matrix.J (Fin h) ℝ = SiegelZilberPink.qf τ := by
      rw [SiegelZilberPink.qf]; exact eq_neg_of_add_eq_zero_left hsp
    rw [negJ_map, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [Sys.bare]

theorem latticeBounds_lemma1 {h : ℕ} {τ : Pt h} (adj : AdjointClosureOfEndomorphisms) (hτ : τ ∈ siegel h) :
    MumfordTateComplexity.Nondeg (enQ (SiegelZilberPink.mt τ : Set (Mat h ℚ)) : Set (Mat h ℚ)) := by
  intro x hx horth
  obtain ⟨m, B, hm, hB⟩ := MumfordTateComplexity.Z.scale x
  have hnd0 := (adj Unit (SymplecticIndex h) (Sys.bare (-cx τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (inv_bare hτ)).2
  have hxc := (key_mt hτ x).1 hx
  have hzB : zc ℝ B = (m : ℝ) • SiegelZilberPink.toR x := by
    rw [← latticeBounds_lemma2, hB]; ext i k; simp [SiegelZilberPink.toR]
  have hBm : B ∈ Hom (Sys.bare (-cx τ)) (Sys.bare (-cx τ)) ⊥ := by
    rw [mem_unit]
    show zc ℝ B * -cx τ = -cx τ * zc ℝ B
    rw [hzB, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have hBz : ∀ z ∈ Hom (Sys.bare (-cx τ)) (Sys.bare (-cx τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [mem_unit] at hz
    have hz' : MumfordTateComplexity.zq z ∈ enQ (SiegelZilberPink.mt τ : Set (Mat h ℚ)) :=
      (key_mt hτ _).2 (by rw [latticeBounds_lemma2]; exact comm_of_neg hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← MumfordTateComplexity.Z.trace_intMatrixToRat_mul, hB, Matrix.smul_mul, Matrix.trace_smul, horth _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := hnd0 B hBm hBz
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [MumfordTateComplexity.zq]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem fac_act {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : Pt h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ siegel h) (hf : Fac j τ) (γ : SiegelZilberPink.Sp h) : Fac j (SiegelZilberPink.act γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, hsp, -, hα⟩ := SiegelZilberPink.L2_holds h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : zc ℝ (γ⁻¹).1 * zc ℝ γ.1 = 1 := by rw [← intCastMatrix_mul₃, h1, zc_one]
  have hgi' : ∀ {μ : Type} (Y : Matrix (SymplecticIndex h) μ ℝ), zc ℝ (γ⁻¹).1 * (zc ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : cx (SiegelZilberPink.act γ.1 τ) = zc ℝ γ.1 * cx τ * zc ℝ (γ⁻¹).1 := by
    have := ((hα _ (hsp γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, toR_toQ, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [intCastMatrix_mul₃, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hgi']
  · calc zc ℝ (b * (γ⁻¹).1) * -cx (SiegelZilberPink.act γ.1 τ) = -(zc ℝ b * (cx τ * zc ℝ (γ⁻¹).1)) := by
          rw [intCastMatrix_mul₃, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, hgi']
      _ = zc ℝ b * -cx τ * zc ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * zc ℝ (b * (γ⁻¹).1) := by rw [hb, intCastMatrix_mul₃, Matrix.mul_assoc]

theorem core {h R X : ℕ} {τ : Pt h} (adj : AdjointClosureOfEndomorphisms) (num : NumericalBounds₂) (hR : Big R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ siegel h) (hc : AbelianUniformBounds.Core τ X) : ∃ N ≤ pw 4 R X, (0 < N ∧ ∀ x : Matrix (SymplecticIndex h) (SymplecticIndex h) ℤ, ∃ y,
      zc ℝ y * -cx τ = -cx τ * zc ℝ y ∧
        ∀ z, zc ℝ z * -cx τ = -cx τ * zc ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (SymplecticIndex h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := key_mt hτ
  have hsm : MumfordTateComplexity.Small (enQ (SiegelZilberPink.mt τ : Set (Mat h ℚ)) : Set (Mat h ℚ)) (pw 2 R X : ℝ) := by
    obtain ⟨c2, hc2, H2⟩ := MumfordTateComplexity.Z.z2n MumfordTateComplexity.r1 (SymplecticIndex h) R hR hcard
    have hbot : MumfordTateComplexity.Small ((⊥ : Submodule ℚ (Mat h ℚ)) : Set (Mat h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (SiegelZilberPink.mt τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine small_mono h2 ?_
    have : (X + 2) ^ c2 ≤ pw 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ SiegelEffective.E 2 R
      exact Nat.pow_le_pow_right (by omega) hc2
    exact_mod_cast this
  have hnd := latticeBounds_lemma1 adj hτ
  obtain ⟨c1, hc1, H1⟩ := MumfordTateComplexity.Z.z1n (SymplecticIndex h) R hR hcard
  obtain ⟨N, hD, hNle⟩ :=
    (H1 (enQ (SiegelZilberPink.mt τ : Set (Mat h ℚ))) (pw 2 R X : ℝ) (Nat.cast_nonneg _) hsm).2 hnd
  have hN : N ≤ pw 4 R X := by
    have h0 : (pw 2 R X + 2) ^ c1 ≤ pw 1 R (pw 2 R X) := by
      show (pw 2 R X + 2) ^ c1 ≤ (pw 2 R X + 2) ^ SiegelEffective.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (pw 1 R (pw 2 R X) : ℝ) := hNle.trans (by exact_mod_cast h0)
    have h1' : N ≤ pw 1 R (pw 2 R X) := by exact_mod_cast h1
    exact h1'.trans (num.1 1 2 4 R (pw 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, hBY⟩ := hD.2 x
  refine ⟨B, neg_of_comm (by rw [← latticeBounds_lemma2]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : MumfordTateComplexity.zq z ∈ enQ (SiegelZilberPink.mt τ : Set (Mat h ℚ)) :=
    (key _).2 (by rw [latticeBounds_lemma2]; exact comm_of_neg hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← MumfordTateComplexity.Z.trace_intMatrixToRat_mul, latticeBounds_lemma3]; exact hBY _ hz'
  exact_mod_cast this

end AbelianUniformBounds.P.Prj

open Matrix AbelianUniformBounds AbelianUniformBounds.P.Prj
open SiegelZilberPink (cx)

theorem AbelianUniformBounds.P.prj (adj : AbelianUniformBounds.AdjointClosureOfEndomorphisms) (num : AbelianUniformBounds.NumericalBounds₂) : AbelianUniformBounds.HomProjectionBound := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => fac_act hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := core adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(zc ℝ b * cx τ) = j * zc ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (proj_unit _ N).2 (cp_fac a b hba ha hb hP), (proj_unit _ N).2 ?_⟩
  exact cp_fac (j := fromBlocks j 0 0 (-cx τ)) (M := fromBlocks (-cx τ) 0 0 (-cx τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [zc_blocks]; simp [fromBlocks_multiply, ha])
    (by rw [zc_blocks]; simp [fromBlocks_multiply, hb]) (cp_two hP)
