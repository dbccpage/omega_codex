import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscKummerField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

abbrev fracKummerAlgebra {F : Subfield Cp} (hF : S.F' ≤ F) (n : ℕ) : Type :=
  AddMonoidAlgebra (FractionRing (S.PolydiscTateAlgebra F)) (S.lat n) ⧸
    Ideal.span (Set.range fun t : (aedeca_small S).addSubgroupOf (S.lat n) =>
      AddMonoidAlgebra.single (t : S.lat n) (1 : FractionRing (S.PolydiscTateAlgebra F)) -
        AddMonoidAlgebra.single 0
          ((expCharacterFracUnits S hF (S.lat n) (Multiplicative.ofAdd t) : (FractionRing (S.PolydiscTateAlgebra F))ˣ) :
            FractionRing (S.PolydiscTateAlgebra F)))

def latticeQuotientFinite : Prop :=
  ∀ n : ℕ, Finite (S.lat n ⧸ (aedeca_small S).addSubgroupOf (S.lat n))

def kummerAlgebraEmbedding : Prop :=
  ∀ (F : Subfield Cp) (hF : S.F' ≤ F) (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∃ Ψ : S.A n F →+* fracKummerAlgebra S hF n, Function.Injective Ψ ∧
      ∀ (a : S.lat n) (f : S.PolydiscTateAlgebra F) (h : S.mono a f ∈ S.A n F),
        Ψ ⟨S.mono a f, h⟩ = Ideal.Quotient.mk _
          (AddMonoidAlgebra.single a (algebraMap (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F)) f))

lemma w_mono_mem {F : Subfield Cp} {n : ℕ} (a : S.lat n) (f : S.PolydiscTateAlgebra F) :
    S.mono a f ∈ S.A n F :=
  Subring.subset_closure ⟨a, a.2, f, f.2, rfl⟩

lemma exists_prime_pow_smul_mem_small (n : ℕ) (a : S.lat n) :
    ∃ k : ℕ, p ^ k • a ∈ (aedeca_small S).addSubgroupOf (S.lat n) := by
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  set B : ℝ := ∑ i, S.rad i * ‖S.lin a i‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (aedeca_rad_pos S i).le (norm_nonneg _)
  have hpinv := inv_prime_lt_one₃ (p := p)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hom (by linarith : (0 : ℝ) < B + 1)) hpinv
  refine ⟨k, AddSubgroup.mem_addSubgroupOf.mpr ?_⟩
  rw [AddSubgroup.coe_nsmul, aedeca_mem_small]
  intro i
  rw [w_lin_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, S.norm_p]
  have hle : S.rad i * ‖S.lin a i‖ ≤ B :=
    Finset.single_le_sum (f := fun i => S.rad i * ‖S.lin a i‖)
      (fun j _ => mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)) (Finset.mem_univ i)
  have hpk : 0 ≤ (p : ℝ)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) k
  calc S.rad i * ((p : ℝ)⁻¹ ^ k * ‖S.lin (↑a) i‖) = (p : ℝ)⁻¹ ^ k * (S.rad i * ‖S.lin a i‖) := by
        ring
    _ ≤ (p : ℝ)⁻¹ ^ k * B := mul_le_mul_of_nonneg_left hle hpk
    _ ≤ (p : ℝ)⁻¹ ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hpk
    _ < expConvergenceRadius p / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
    _ = expConvergenceRadius p := div_mul_cancel₀ _ (by linarith)

set_option maxHeartbeats 1000000 in
theorem kummerExtensionStructure_of_embedding (hfin : latticeQuotientFinite S) (hemb : kummerAlgebraEmbedding S) : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.kummerExtensionStructure S := by
  intro hN F _ hF n hT x hx hx0
  obtain ⟨Ψ, hinj, hmono⟩ := hemb F hF n hT
  have hR : IsField (fracKummerAlgebra S hF n) := w_field S hN hF (S.lat n) (hfin n) (exists_prime_pow_smul_mem_small S n)
  obtain ⟨mk, hmk⟩ : ∃ mk : AddMonoidAlgebra (FractionRing (S.PolydiscTateAlgebra F)) (S.lat n) →+* fracKummerAlgebra S hF n,
      mk = Ideal.Quotient.mk _ := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : S.PolydiscTateAlgebra F →+* FractionRing (S.PolydiscTateAlgebra F),
      ι = algebraMap (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F)) := ⟨_, rfl⟩
  simp only [← hmk, ← hι] at hmono
  have hιinj : Function.Injective ι := hι ▸ IsFractionRing.injective (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F))
  have hclear : ∀ zz : AddMonoidAlgebra (FractionRing (S.PolydiscTateAlgebra F)) (S.lat n),
      ∃ d ∈ nonZeroDivisors (S.PolydiscTateAlgebra F), ∃ Y : S.A n F,
        Ψ Y = mk (AddMonoidAlgebra.single 0 (ι d)) * mk zz := by
    intro zz
    induction zz using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨1, one_mem _, 0, by rw [map_zero, map_zero, mul_zero]⟩
    | add z1 z2 h1 h2 =>
      obtain ⟨d1, hd1, Y1, hY1⟩ := h1
      obtain ⟨d2, hd2, Y2, hY2⟩ := h2
      refine ⟨d1 * d2, mul_mem hd1 hd2,
        ⟨S.mono ((0 : S.lat n) : padicRationalSpace p S.h) d2, w_mono_mem S 0 d2⟩ * Y1 +
          ⟨S.mono ((0 : S.lat n) : padicRationalSpace p S.h) d1, w_mono_mem S 0 d1⟩ * Y2, ?_⟩
      have e : ∀ c c' : FractionRing (S.PolydiscTateAlgebra F), mk (AddMonoidAlgebra.single 0 (c * c')) =
          mk (AddMonoidAlgebra.single 0 c) * mk (AddMonoidAlgebra.single 0 c') := by
        intro c c'
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero]
      rw [map_add, map_mul, map_mul, hmono 0 d2 (w_mono_mem S 0 d2),
        hmono 0 d1 (w_mono_mem S 0 d1), hY1, hY2, map_mul ι d1 d2, e, map_add, mul_add,
        mul_left_comm (mk (AddMonoidAlgebra.single 0 (ι d2))) (mk (AddMonoidAlgebra.single 0 (ι d1)))
          (mk z1), ← mul_assoc, ← mul_assoc]
    | single a c =>
      obtain ⟨g, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := S.PolydiscTateAlgebra F) c
      refine ⟨d, hd, ⟨S.mono a g, w_mono_mem S a g⟩, ?_⟩
      have hd0 : ι d ≠ 0 := by
        rw [hι]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
      rw [← hι, hmono a g (w_mono_mem S a g), ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hd0]
  have hX0 : Ψ ⟨x, hx⟩ ≠ 0 := by
    intro h
    apply hx0
    have := hinj (h.trans (map_zero Ψ).symm)
    exact congrArg Subtype.val this
  obtain ⟨b, hb⟩ := hR.mul_inv_cancel hX0
  obtain ⟨zz, hzz⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨d, hd, Y, hY⟩ := hclear zz
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  refine ⟨Y.1, Y.2, (d : S.PS), d.2, fun h => hd0 (Subtype.ext h), ?_⟩
  have key : Ψ (⟨x, hx⟩ * Y) =
      Ψ ⟨S.mono ((0 : S.lat n) : padicRationalSpace p S.h) d, w_mono_mem S 0 d⟩ := by
    rw [map_mul, hY, hmono 0 d (w_mono_mem S 0 d), hmk, hzz, mul_left_comm, hb, mul_one]
  have := hinj key
  exact congrArg Subtype.val this

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
