import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.GrowingCells
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.UpwardStep

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {N m M R R' D s s₀ μ μ' : ℕ → ℕ} {ν : σ → ℕ → ℕ} {B : σ → Prop} {h : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ}
  {X : Set ℕ} {f : ℕ → ℕ} {b i a i' a' x x' o J : ℕ} {y y' : Lt} {e e' e₀ : BoxSides c.b c.V} {w w' : c.S.X (P v)} {q : SignedMove} {S : Set (c.S.X (P v))} {cp : ℕ × TT g → ℕ} {ε : ℝ}
attribute [local instance] Und.met Und.had Und.cone
variable (z : CarrierHypotheses v)
include z
theorem chain {μ} (d : ℕ) (hd : d ≤ δ) (n : IsPowerInCellRange (c := c) N) (k : Gro c N R μ) (h₀ : ∀ e s, LevelScaleCondition v (2 * δ) e s M R R' → ∀ x, kc v N μ d 0 x ∈ CarrierDomain v e s M) (hi : i ≤ 2 * δ) :
    ∀ e s, LevelScaleCondition v (2 * δ + i) e s M R R' → ∀ x, kc v N μ d i x ∈ CarrierDomain v e s M := by
  induction i with
  | zero => exact h₀
  | succ i ih => exact fun e s L => up_step z (pairingCondition (c := c) d hd hi) L (ih (by omega)) n (k i hi)
theorem up_approximation (G : Prg δ Φ.E i a i' a') (L₀ : L0 v e₀ s₀ M) (L : LevelScaleCondition v o e s M R R') (t : Stg v s₀ D m s R) (h₀ : ∀ x, k1 v N μ i a x True ∈ CarrierDomain v e₀ s₀ M) (d : IsPowerInCellRange (c := c) N)
    (q : ∀ᶠ j in c.UU, μ' j = R j * μ j ∧ μ' j ∣ N j ∧ R j ∣ μ j) (ci : Injective cp) (cx : ∀ t, cp t ≠ x) (h₁ : k1 v N μ' i' a' x True ∈ CarrierDomain v e s M) (p : 0 < ε) :
    ∃ J, dist ((hE v e (mU i a i' a' x J cp) D).av (cr e s M (wU v N 1 μ i a i' a' x J cp))) (cr e s M (wU v N μ' μ i a i' a' x J cp)) ≤ ε := by
  obtain ⟨ok, U, φ, φi, φe⟩ := G
  obtain ⟨u⟩ := z.U e s D L.1 t.w t.b
  have sR := (L.num z.I).2.of ((L.num z.I).1.mono fun _ a => a.1)
  obtain ⟨J, l⟩ := exists_nat_gt ((card (ShapedRows g δ i' a') * (4 * c.lam : ℕ) : ℝ) / ε ^ 2)
  have J0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) l
  have j₁ := upwardPosition_injective (g := g) (δ := δ) (i := i) (a := a) (i' := i') (a' := a') (J := J) ci cx
  have m₀ := cellSum_mem_cone (J := J) z (rl0 z L₀).see.cn ci cx (mem_domain_and_reading_eq z L₀ (rowCarrier_mem_hull z p1_inj) (con_full (i := i') (a := a') z.H z.I z.Mo d)).1 fun _ => h₀ _
  obtain ⟨m₁, a₁⟩ := mem_domain_and_carrier_eq_lift z L₀ L.l0 (lt' t.a t.b) m₀
  have m₂ := isCarrier_carrier (cellSum_mem_cone (J := J) z (rl0 z L.l0).see.cn ci cx h₁ fun _ => (mem_domain_and_carrier_eq_lift z L₀ L.l0 (lt' t.a t.b) (h₀ _)).1)
  have n := fun b => (nilpotentShift_family_property (U := U) (z := fun t => ⟨i, a, cp (b, t)⟩) (z' := fun _ => ⟨i', a', x⟩) (fun _ _ => (cx _).symm) (sR.of t.dv)).1
  obtain ⟨k₁, k₂⟩ := up_law (J := J) z.H z.I z.Mo d φi φe ci cx ((q.and t.dv).mono fun _ q => ⟨q.1.1, q.1.2.1, q.2, q.2.trans q.1.2.2⟩) (sR.of t.dv) t.lg fun _ => rfl
  obtain ⟨α⟩ := ex_at z L.l0
  have := up_count (E := hE v e (mU i a i' a' x J cp) D) (τ := α.pl (wU v N μ' μ i a i' a' x J cp))
    (reading_lower_part z L.l0 α) (isCarrier_carrier m₁).1 (lower_part_of_fixed_by_moves z L.l0 (fun t => ⟨ok _ _ (cx _), fixed_by_move z.H z.I z.Mo d j₁ (cx _).symm L.2.2.2.1 sR
      (q.mono fun j q => by rintro (α | α); exacts [q.2.1, (dvd_mul_left _ _).trans (q.1 ▸ q.2.1)]) (by
        rintro (α | α) r e o
        exacts [⟨.inr (t, ⟨r, o⟩), rfl, id, q.mono fun j q => q.1.ge⟩, (cx _ e).elim])⟩) (lt' t.w le0) t.b (rowCarrier_mem_hull z j₁) α)
    (by rw [(isCarrier_carrier m₁).2, (reading_placement z L.l0 α).ip m₁.1 (rowCarrier_mem_hull z j₁), inner_upward_eq_norm_sq z.H z.I ci cx, (reading_placement z L.l0 α).nrm _ (rowCarrier_mem_hull z j₁)]) (lo := u.f) (D := {y | Fam e y})
    (fun y a => ⟨(u.lip y y 0 a a).1, fun y' a' => (u.lip y y' 0 a a').2.2⟩) (fun _ a => a.1) (Nat.cast_pos.1 J0)
    (fun b l => ⟨(u.act_isometry_compatible _ (n b)).1, fun y a => underlying_act_fixes z L.l0 u _ (fun _ => ⟨ok _ _ (cx _), fun _ => (cx _).symm⟩) t.b t.d (sR.of t.dv) a.1
      fun r => (mem_fixedSet_iff_forall_fixed_move z L.l0 (fun _ => ok _ _ (cx _)) (lt' t.w le0) t.b).1 a.2 (⟨b, l⟩, r)⟩) (ε := ε ^ 2) (by
      simp only [a₁, gradedReading_lift_carrier_eq z L₀ L.1 u t.a t.b (lt' t.b L.2.2.1) m₀, underlying_act_induced z u (n _)]
      rw [← reading_boxSum (underlying_reading_on_hull z u) k₁, (underlying_reading_on_hull z u).nrm _ ((c.isCone_boundCone _ _).boxSum k₁), (reading_placement z L.l0 α).nrm _ (rowCarrier_mem_hull z j₁)]
      rw [div_lt_iff₀ (by positivity)] at l
      nlinarith [mul_le_mul_of_nonneg_left l.le J0.le])
  exact ⟨J, by rw [← (reading_lower_part z L.l0 α).iso _ this.1 _ m₂.1, m₂.2]; exact (pow_le_pow_iff_left₀ dist_nonneg p.le two_ne_zero).1 this.2⟩

end TranscendenceDegreeOne.E.Ca
