import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.TwistCarriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LongMap

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
open MumfordTateTateForms.LU (JGr)
open JetTheory (FunOf)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F}
section
variable {e e' : BoxSides c.b c.V} {s s' M D : ℕ → ℕ} {y y' : CarrierSpace v e} {α : At (c := c) s M} {m : SignedMove} {a : ℕ → Fin c.gens.κ → ℕ} (I : c.WindowInRange v) (T : Thin v e s)
  (ok : m.IsAdmissibleMove δ) (l₀ : Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·)) (l₄ : Le' (c := c) 4 (D ·) (s ·)) (ha : ∀ j i, a j i ≤ D j)
include I T ok l₀ l₄ ha
theorem ht_eq (y z) : (mv e (moveMonomialMatrix v m (c.τ * D) 0) z = mv e (moveMonomialMatrix v m (c.τ * D) a) y ↔ z = ht v e m D a y) ∧ (Fam e y → Fam e (ht v e m D a y)) := by
  have b := mv_bij ((move_bijOn_and_commute I T ok l₀ l₄).1 0 fun _ _ => Nat.zero_le _)
  exact ⟨by rw [← show mv e (moveMonomialMatrix v m (c.τ * D) 0) (ht v e m D a y) = mv e (moveMonomialMatrix v m (c.τ * D) a) y from @invFun_eq _ _ ⟨0⟩ _ _ (b.2 _), b.1.eq_iff],
    fun f => (hat_bij I T ok l₀ l₄ ⟨a, ha, rfl⟩).2.1.1 f⟩
theorem gr_ht (hC : 2 * c.h ≤ c.C) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (G : ScalingRelation y y' α) : ScalingRelation (ht v e m D a y) (ht v e m D a y') α := by
  have h := fun y => ht_eq I T ok l₀ l₄ ha y (ht v e m D a y)
  rwa [← gr_mv hC I T L ok l₀ l₄ (a := 0) (fun _ _ => Nat.zero_le _) ((h y).2 G.1.1) ((h y').2 G.2.1.1), (h y).1.2 rfl, (h y').1.2 rfl,
    gr_mv hC I T L ok l₀ l₄ ha G.1.1 G.2.1.1]
theorem up_ht (T' : Thin v e' s') (p : ScaleComparison c 1 s s') {z : CarrierSpace v e'} (u : Up y z) : Up (ht v e m D a y) (ht v e' m D a z) := by
  obtain ⟨f, r, q, rfl⟩ := u
  have h := ht_eq I T ok l₀ l₄ ha y (ht v e m D a y)
  have w := fun a b y f => (hat_rep (a := a) I T ok l₀ l₄ b).elim fun _ h => have h' := h e' s' T' (p.nat.mono fun _ a => a.2)
    (h e s T (.of_forall fun _ => le_rfl)).2.1.up (y := y) h'.2.1 h'.1 f q
  exact ⟨h.2 f, r, q, ((ht_eq I T' ok l₀ (lt' l₄ p) ha _ _).1.1 (by rw [w a ha y f, w 0 (fun _ _ => Nat.zero_le _) _ (h.2 f), h.1.2 rfl])).symm⟩
end
theorem TwoLevelData.tw (hC : 2 * c.h ≤ c.C) (z : CarrierHypotheses v) (H : TwoLevelData v) : H.HasScalarTwist := by
  have L := H.L.l0
  have L' := H.L'.l0
  have J := jets hC
  have I := z.I
  obtain ⟨α⟩ := ex_at z L
  obtain ⟨α'⟩ := ex_at z L'
  obtain ⟨U, i, u, t⟩ := z.Mo.lift _ _ _ _ L.1 L'.1 H.le.1
  have up := fun y f => ((u y f).2 _).2 rfl
  have k : ∀ w, U (cn c.S H.e w) = cn c.S H.e' w := fun w => val_eq I hC J L'.1 (up_val I hC J L.1 L'.1 (up _ (mem_family_const I hC L.1 w)))
    ⟨mem_family_const I hC L'.1 w, fun _ Ψ x V => by
      rw [dist_le_zero.1 ((c.bk.lip Ψ _ _ _ _ V (c.bk.const Ψ _ (L'.1.good hC I))).1.trans_eq (dist_self _))]
      exact c.bk.const Ψ _ (L.1.good hC I)⟩
  obtain ⟨𝒟, ρ, s, q⟩ := tw_abs ((reading_lower_part z L α).comp (α.E.act_iso _ (sc_tame hC I L.1 L.2.2)).1) (reading_lower_part z L α) i
    ((reading_lower_part z L' α').comp (α'.E.act_iso _ (sc_tame hC I L'.1 L'.2.2)).1) (reading_lower_part z L' α')
  have d : IsPowerInCellRange (c := c) H.N := (H.dvd.and (H.L.num I).1).mono fun j a => a.1.1.trans (Nat.div_dvd_of_dvd ((pow_dvd_pow _ (by omega)).trans a.2.2.1))
  refine ⟨fun w => (((up_iff_eq_lift z L.1 L'.1 H.le.1 (mem_family_const I hC L.1 w) _).1 (up _ (mem_family_const I hC L.1 w))).symm).trans (k w), 𝒟, ρ, s, fun y m => ?_,
    fun μ i a x w e m m' => (q _ _).2 ⟨_, twist_carrier_property z.H I z.Mo hC L.1 L.2.2 d e m.1 (isCarrier_carrier m) α, k w ▸ twist_carrier_property z.H I z.Mo hC L'.1 L'.2.2 d e m.1 (isCarrier_carrier m') α'⟩⟩
  obtain ⟨y', G, G'⟩ := (q y _).1 ⟨m, rfl⟩
  exact ⟨G'.1.1, fun h o => (q _ _).2 ⟨_, scalingRelation_transform hC I L.1 L.2.2 o G, t h y' o ▸ scalingRelation_transform hC I L'.1 L'.2.2 o G'⟩, fun r D a ok l₀ l₄ ha => (q _ _).2
    ⟨_, gr_ht I L.1 ok l₀ l₄ ha hC L.2.2 G, ((u _ ((ht_eq I L.1 ok l₀ l₄ ha y' y').2 G.2.1.1)).2 _).1 (up_ht I L.1 ok l₀ l₄ ha L'.1 H.le.1 (up y' G.2.1.1)) ▸
      gr_ht I L'.1 ok l₀ (lt' l₄ H.le.1) ha hC L'.2.2 G'⟩⟩
theorem twist_proposition : ScalarTwistExists := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e h _ _ z _ _ _ H => H.tw (e ▸ h) z

end TranscendenceDegreeOne.E.Ca
