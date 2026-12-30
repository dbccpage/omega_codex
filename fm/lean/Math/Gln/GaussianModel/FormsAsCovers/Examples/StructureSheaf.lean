import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Main

noncomputable section
namespace FormsAsCovers.Tests.Global.StructureSheafExamples
open GaussianFoundations.Laurent (Op)
open scoped Grand.Volume
open GaussianFoundations Grand Grand.Limit NumberField Filter FormsAsCovers.Graph

inductive IsComplexes {Q : Type} (d : ℕ) : ∀ T : Tests.Sheaves Q, (T.Ob → ℝ) → Prop
  | mk {A : Type} [Ring A] {Y : Tests.Space Q} (F : Tests.Filtration Y (d + 1) A) (H) (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] :
    IsComplexes d (F.sheaves H R) fun M => (Cox.IsomorphismClass.out M).obj.chi 0

theorem IsComplexes.isTest {Q : Type} {d} {T : Tests.Sheaves Q} {χ} (h : IsComplexes d T χ) (S) : T.IsTest S 1 χ := by
  cases h; exact Cox.isTest_chi _ _ _

theorem IsComplexes.const {Q : Type} {d} {T : Tests.Sheaves Q} {χ} (h : IsComplexes d T χ) : T.C = Cox.const (d + 1) 0 := by
  cases h; rfl

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {P : Type} [PairPlaces n P] {J : Joined L n} (h : Realises P J.numbers (tropical n)) (two : 2 ≤ frank n)

omit [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] in
theorem of_formal {A : Set P} {B : Type} [Ring B] {Y : Tests.Space A} {F : Tests.Filtration Y (2 * frank n - 1 + 1) B} {H} {R : Type} [Ring R] [Algebra ℚ R]
    [RamanujanBound.BigLength R] {u : P → ℝ} {v} (O : (F.sheaves H R).Formal fun p => -u p) (iff : ∀ p, p ∈ A ↔ u p ≤ 0) (pos : -u ⊔ 0 = leg v)
    (under : (fun p : A => -u p) ∈ Space.under H) (num : ∀ U : Fin (2 * frank n - 1) → P → ℝ, (∀ i, IsDivisor (U i) ∧ U i ∘ Subtype.val ∈ Space.under H) →
      O.res (fun p => -u p) (Sheaves.op _ (∏ i, .X (U i ∘ Subtype.val)) fun M => (Cox.IsomorphismClass.out M).obj.chi 0) = Graph.deg (cl (-u ⊔ 0) * ∏ i, cl (U i)))
    (Q : Tests.Sheaves A → Prop) (q : Q (F.sheaves H R)) :
    ∃ T χ, IsComplexes (2 * frank n - 1) T χ ∧ Q T ∧ ∃ O y, T.LiesOn (fun p => leg v p.1) O ∧ FormsAsCovers.Near.Cross.Counts (T.act y χ) O v 1 := by
  have div {u} : u ∈ (F.sheaves H R).Div ↔ ∃ g : Space.under H, g.1 = u := (F.cox H).mem_div (R := R)
  have t := IsComplexes.mk F H R
  have key (T : Tests.Sheaves A) (χ) (O : T.Formal fun p => -u p) (div : ∀ {u}, u ∈ T.Div ↔ ∃ g : Space.under H, g.1 = u)
      (num : ∀ U : Fin (2 * frank n - 1) → P → ℝ, (∀ i, IsDivisor (U i) ∧ U i ∘ Subtype.val ∈ Space.under H) →
        O.res (fun p => -u p) (T.op (∏ i, .X (U i ∘ Subtype.val)) χ) = Graph.deg (cl (-u ⊔ 0) * ∏ i, cl (U i))) :
      ∃ O y, T.LiesOn (fun p => leg v p.1) O ∧ FormsAsCovers.Near.Cross.Counts (T.act y χ) O v 1 := by
    refine ⟨O.cone fun p => -u p, T.todd fun p => -u p, ?_, fun U d => ?_⟩
    · have nn (p : A) : 0 ≤ -u p := neg_nonneg.2 ((iff p).1 p.2)
      exact (O.liesOn ⟨div.2 ⟨⟨_, under⟩, rfl⟩, nn⟩ ⟨1, zero_le_one, fun p => (abs_of_nonneg (nn p)).trans_le (one_mul _).ge⟩).mono
        fun p _ => le_sup_left.trans (congrFun pos p.1).le
    rw [one_mul, ← pos, ← num U fun i => ⟨(d i).1, by obtain ⟨g, e⟩ := div.1 (d i).2; exact e ▸ g.2⟩, Sheaves.Formal.res_apply, Sheaves.op_apply,
      FormsAsCovers.Near.Cross.act_comm]
  exact ⟨_, _, t, q, key _ _ O div num⟩

include h two

theorem exists_true (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld n))) {Q : Tests.Sheaves {p : P | (pair p).chain.z = 0} → Prop}
    (no : ∀ᶠ T in (space {p : P | (pair p).chain.z = 0}).rich, Q T) :
    ∃ T χ, IsComplexes (2 * frank n - 1) T χ ∧ Q T ∧ ∃ O y, T.LiesOn (fun p => leg v p.1) O ∧ FormsAsCovers.Near.Cross.Counts (T.act y χ) O v 1 := by
  have dim : 2 * frank n = 2 * frank n - 1 + 1 := by omega
  have unit (φ) : (fun p : P => (pair p).val φ) ∈ units P := add_mem ((PairPlaces.chains P).unit _) ((PairPlaces.dets P).unit _)
  have ex := Stage.exist (K := Op J.k.lin) h.computes dim
    (fun u => ⟨fun m => (PairPlaces.exists_exponent m).imp fun _ e => (funext e).symm, fun ⟨φ, e⟩ => e ▸ unit φ⟩)
    fun s => by obtain ⟨E, a, b, f, X, -, -, c, d, -⟩ := J.variety s; exact ⟨E, a, b, f, X, c, d⟩
  obtain ⟨u, m, iff, pos⟩ : ∃ u ∈ units P, (∀ p, p ∈ {p : P | (pair p).chain.z = 0} ↔ u p ≤ 0) ∧ -u ⊔ 0 = leg v := by
    have a (p : P) := mul_nonneg ((pair p).chain.zFin_nonneg v) (GraphBandOrders.step_pos (v := v)).le
    have b (p : P) z := mul_pos (div_pos (GraphBandOrders.step_pos (v := v)) (Nat.cast_pos.2 (NeZero.pos (fdeg n)))) ((pair p).chain.z_nonneg.lt_of_ne' z)
    refine ⟨_, neg_mem (unit_leg (P := P) (v := v)), fun p => ?_, funext fun p => ?_⟩ <;> by_cases z : (pair p).chain.z = 0
    · simpa [pole, leg, z] using a p
    · simpa [pole, leg, z, (pair p).chain.zFin_of_z_pos ((pair p).chain.z_nonneg.lt_of_ne' z)] using b p z
    · simpa [pole, leg, z] using a p
    · simpa [pole, leg, (pair p).chain.zFin_of_z_pos ((pair p).chain.z_nonneg.lt_of_ne' z)] using (b p z).le
  obtain ⟨H, t, c, l, k⟩ := Stage.exists_algebra_convex_divisors_act (K := Op J.k.lin) (U := J.Q ∘ fun p : P => (pair p).val) (Y := space _) (fun _ x => x) no
    (by obtain ⟨s, ne, e⟩ := J.polytope; rw [e]; exact .sup' ne fun φ _ => .of_unit (unit φ))
    (by rw [sup_of_le_left fun _ => J.nonneg _, Stage.volume_eq h.computes dim J.polytope]; exact div_pos J.big (by positivity))
  obtain ⟨t₁, l₁, c₁, n₁⟩ := Stage.exists_near (K := Op J.k.lin) (u := u) (Divisors.unit_mem m)
  obtain ⟨t₂, l₂, c₂, n₂⟩ := Stage.exists_near (K := Op J.k.lin) (u := -u) (Divisors.unit_mem (neg_mem m))
  obtain ⟨t₃, l₃, c₃, n₃⟩ := Stage.exists_near (K := Op J.k.lin) (u := (majorant : P → ℝ)) Divisors.majorant_mem
  obtain ⟨S, has⟩ := ex.stages (((c.union c₁).union (c₂.union c₃)).insert _) (Set.insert_subset m (Set.union_subset (Set.union_subset l l₁) (Set.union_subset l₂ l₃)))
  obtain ⟨big, mem, k⟩ := k S fun u i => has u (.inr (.inl (.inl i)))
  replace n₁ := n₁ S fun u i => has u (.inr (.inl (.inr i)))
  replace n₂ := n₂ S fun u i => has u (.inr (.inr (.inl i)))
  replace n₃ := n₃ S fun u i => has u (.inr (.inr (.inr i)))
  obtain ⟨φ, e⟩ := skolem.1 (has _ (.inl rfl))
  let H' : ((Stage.tower S big).space.onSet {p : P | (pair p).chain.z = 0}).Convex := ⟨_, H, mem, rfl⟩
  have under : (fun p : {p : P | (pair p).chain.z = 0} => -u p) ∈ Space.under H' := ⟨0, ⟨_, n₂, by ext; simp⟩, _, n₁, by ext; simp⟩
  obtain ⟨R, _, _, _, O, num⟩ := Stage.exists_formal m big e iff H' (fun g => by
    obtain ⟨c, ⟨V, ⟨_, a⟩, e⟩, -⟩ := g.2
    obtain ⟨M, le⟩ := Divisors.exists_le a.1
    obtain ⟨M', le'⟩ := Divisors.exists_le mem.choose_spec.1
    refine ⟨_, PointedCone.smul_mem _ (abs_nonneg (M + |c| * M')) ⟨_, n₃, rfl⟩, fun p => ?_⟩
    have e : V p = c * H p + g.1 p := congrFun e p
    have x := mul_le_mul_of_nonneg_left (le' p) (abs_nonneg c)
    have y := mul_le_mul_of_nonneg_right (le_abs_self (M + |c| * M')) (majorant_pos p.1).le
    rw [← abs_mul] at x
    change g.1 p ≤ |M + |c| * M'| * majorant p.1
    linarith [abs_le.1 x, abs_le.1 (le p)]) under
  have z : H'.1 - H ∘ Subtype.val = 0 := sub_self _
  exact of_formal O iff pos under num Q (k H' (by rw [z]; exact zero_mem _) _ R)

end FormsAsCovers.Tests.Global.StructureSheafExamples
