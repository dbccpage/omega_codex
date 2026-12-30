import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LongMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.ContractionMean
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.UpwardStep

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {Γ : ℕ → Type} {Y : Vr Γ} {N M R R' s μ : ℕ → ℕ}
  {ν : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {i a x x' : ℕ} {e : BoxSides c.b c.V} {w : c.S.X (P v)}
theorem contraction_first_consequence (z : CarrierHypotheses v) : LongMapThirdCondition v := fun N μ i a x x' _ _ d q o e e' => by
  have k := (contraction_symmetry_of_powerInCellRange (i := i) (a := a) d q o).sl
  have t := arrow_one_add_columnShift (i := i) (a := a) z.H z.I z.Mo d q o.symm
  subst e e'
  refine ⟨⟨k.1, .of_forall fun _ _ _ _ _ _ => cen_add⟩, Set.mem_of_eq_of_mem (carrierMove_carrier_one z.H z.I z.Mo k (inj p1_inj)) (cellPoint_mem₂ z.H z.I k (inj p1_inj)), arrow_one_add_columnShift z.H z.I z.Mo d q o,
    (congrArg₂ (· ⊞₂ ·) t.fix.symm (move_one_add_columnShift_symm z.H z.I z.Mo d q o)).trans ?_⟩
  rw [← t.iso.2.2, box_comm, t.sum, box_comm]
theorem contraction_value_eq_of_modulus_eq (z : CarrierHypotheses v) (i : Inj ρ) (p : ∀ᶠ j in c.UU, N j = M j) : km v N ν ρ B 1 = km v M ν ρ B 1 :=
  have p : ∀ᶠ j in c.UU, tf N ρ 1 j = tf M ρ 1 j := p.mono fun j p => funext₂ fun _ _ => by rw [tf, tf, p]
  congrArg₂ (· ⊞₂ ·) (point_congr_of_eventually_eq small_cell₂ (p.mono fun j p => funext₂ fun _ _ => by rw [ce, ce, p]))
    (xa_congr z.H z.I (small_rows_atomShift sl_one i) (small_rows_atomShift sl_one i) (p.mono fun j p => ⟨rfl, funext₂ fun _ _ => by simp only [ng, p]⟩))
theorem contracted_point_mem_carriers (hC : 2 * c.h ≤ c.C) (z : CarrierHypotheses v) (L : L0 v e s M) (o : x ≠ x') {b : Prop} (p : k1 v N 1 0 δ x b ∈ CarrierDomain v e s M) (p' : k1 v N μ (2 * δ) (2 * δ) x' b ∈ CarrierDomain v e s M) :
    km v N (Sum.elim (fun _ => 1) fun _ => μ) (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ x'))) (fun _ => b) (hZ c x x') ∈ CarrierDomain v e s M := by
  have i := inj (c := c) (sum_elim_positions_injective (g := g) (δ := δ) o)
  have u : IsSmallMatrixFamily (hZ c x x') := contraction_carrier_bound (c := c) (fun _ => Φ.E) o
  have a := carrierMove_carrier_one (N := N) (ν := Sum.elim (fun _ => 1) fun _ => μ) (B := fun _ => b) z.H z.I z.Mo u i
  have a' : k1 v N μ (2 * δ) (2 * δ) x' b = kw v N (fun _ => μ) (pY g δ x') fun _ => b := carrier_comp_bijective z.H z.I contractionIndex_bijective (inj p1_inj)
  have t : kw v N (Sum.elim (fun _ => 1) fun _ => μ) (Sum.elim (p1 g δ 0 δ x) (pY g δ x')) (fun _ => b) = k1 v N 1 0 δ x b ⊞₂ kw v N (fun _ => μ) (pY g δ x') fun _ => b :=
    (carrier_sum_of_bijective z.H z.I lr i rfl rfl).1
  exact Set.mem_of_eq_of_mem a.symm (contraction_mem_carriers hC z L o (Set.mem_of_eq_of_mem t ((rl0 z L).see.cn.box p (Set.mem_of_eq_of_mem a'.symm p')))
    (Set.mem_of_eq_of_mem a (cellPoint_mem₂ z.H z.I u i)))
theorem contraction_condition_of_two_mul_le (hC : 2 * c.h ≤ c.C) (z : CarrierHypotheses v) : HasTwistPowerCarriers v := fun e s M R R' N μ x L o k => by
  have b := L.nn z.I le_rfl
  have d : IsPowerInCellRange (c := c) N := (o.and b.1).mono fun _ a => a.1.trans a.2
  have q := k.mono fun _ a => a.1
  have r := rl0 z L.l0
  have t : ∀ x, k1 v N μ (2 * δ) (2 * δ) x True ∈ CarrierDomain v e s M := fun x => by
    have u := dw z _ le_rfl e s M R L x μ True ((o.and k).mono fun _ a => ⟨a.2.1.trans a.1, a.2.2⟩)
    rcases c.b.U.em fun j => N j < l ^ c.ν j with p | p
    · exact (r.ch z p1_inj u (upperBound_of_modulus_lt_pow p) (fun _ a => a ▸ Nat.lt_succ_self x)
        (modn (X := {x}) z.H z.I b.1 ((o.and q).mono fun _ a => ⟨a.1, fun _ => a.2⟩) p1_inj fun _ => ⟨Nat.lt_succ_self x, rfl⟩)).1
    · have p : ∀ᶠ j in c.UU, N j = NN c R' (2 * δ) j := by
        filter_upwards [p, o, b.1] with j p o b
        have := Nat.le_of_dvd (NeZero.pos _) b
        have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos b (NeZero.pos _)) o
        simp only [NN] at *; omega
      exact Set.mem_of_eq_of_mem (contraction_value_eq_of_modulus_eq z (inj p1_inj) p) u
  exact ⟨contraction_mean d q z.H z.I True _ (.of r.see.cl r.see.cn) fun a => contracted_point_mem_carriers hC z L.l0 (by omega)
    (mem_domain_and_reading_eq z L.l0 (rowCarrier_mem_hull z p1_inj) (con_full z.H z.I z.Mo d)).1 (t _), t x⟩
theorem long_map_contraction : TwistPowerCarriersExist := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e h _ _ z _ _ _ => ⟨contraction_condition_of_two_mul_le (e ▸ h) z, contraction_first_consequence z⟩

end TranscendenceDegreeOne.E.Ca
