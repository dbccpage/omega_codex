import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.DivisorCut
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Set Fibres
open Grand.Limit (Divisors IsConvex majorant)
open Hecke (Killed Above supportFrameCostConst)
open FormsAsCovers.Tests.Space (polar inf_div)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B u u' : P → ℝ} {δ δ' : ℝ} {L L' : List (P → ℝ)}

variable (X B u δ L) in
structure Covers : Prop where
  eff : ∀ D ∈ L, 0 ≤ D ∧ D ∈ (convex P).Div
  le : ∃ v ∈ (convex P).Div, 0 ≤ v ∧ X.Negligible B v ∧ u ≤ L.sum + (δ • X.weak + v)

omit [NeZero d] in
theorem Covers.mono (c : Covers X B u δ L) (l : u' ≤ u) (k : δ ≤ δ') : Covers X B u' δ' L :=
  ⟨c.1, let ⟨v, a, b, n, le⟩ := c.2; ⟨v, a, b, n, by grw [l, le]; gcongr; exact fun p => (X.weak_pos p).le⟩⟩

omit [NeZero d] in
theorem Covers.add (c : Covers X B u δ L) (k : Covers X B u' δ' L') : Covers X B (u + u') (δ + δ') (L ++ L') :=
  ⟨List.forall_mem_append.2 ⟨c.1, k.1⟩, let ⟨v, a, b, n, l⟩ := c.2; let ⟨v', a', b', n', l'⟩ := k.2
    ⟨v + v', add_mem a a', add_nonneg b b', n.add n', (add_le_add l l').trans_eq (by rw [List.sum_append]; module)⟩⟩

omit [NeZero d] in
theorem isDivisor_of_mem (m : u ∈ (convex P).Div) : Graph.IsDivisor u := let ⟨H, a, b⟩ := Tests.Space.exists_dominates m; ⟨H, a, b⟩

set_option maxHeartbeats 1600000 in
theorem eventually_le_thin {C : ℝ} (C1 : 1 ≤ C) (theta : X.HasTheta B) (B0 : 0 ≤ B) (cB : IsConvex B) (du : u ∈ (convex P).Div) (u0 : 0 ≤ u) {L : ℕ → List (P → ℝ)}
    (cover : ∀ n : ℕ, Covers X B u (1 / (n + 1)) (L n)) : ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b g : Deg H⦄, b.1 = B → g.1 = u → ∀ r > 0, ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) →
    ∀ c, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y > (0 : ℝ), ∃ η > 0, ∀ᶠ N in atTop, ∀ ⦃h⦄, Above b r N h → Dom (X.self.all.rich H) ((80 * C)⁻¹ • h) g →
      ∀ ⦃Y : X.Over⦄ ⦃σ⦄ ⦃E : Y.Cx H⦄ ⦃m τ⦄, IsFrame (Y.all.rich H) h C σ → Regular (Y.all.rich H) h E → HasModulus h ω m E → Killed g E →
        OnShares h E C σ τ c → ∀ a ≥ 0, (∀ D ∈ L n, ∀ ⦃G : Deg H⦄ ⦃I⦄, G.1 = D → IsShare σ E I h C (lastPiecesConstCost C) (Y.all.rich H) →
          σ.Between (-(Real.pi / 4)) (1 / 4) I → Killed (y • G) I → |τ I| ≤ a * size h I + η * m) → |τ E| ≤ 290 * C ^ 4 * a * size h E + ε * m := by
  obtain ⟨A, A0, D, hD, eff⟩ := theta.exists B0
  have sum (n i) : 0 ≤ ((L n).take i).sum ∧ ((L n).take i).sum ∈ (convex P).Div :=
    ⟨List.sum_nonneg fun D m => ((cover n).1 D (List.mem_of_mem_take m)).1, list_sum_mem fun D m => ((cover n).1 D (List.mem_of_mem_take m)).2⟩
  have cD (k) : D k ∈ (convex P).Convex := sub_add_cancel (D k) _ ▸ add_mem (Divisors.unit_mem (hD k).2) ((convex P).Convex.smul_mem A0.le Divisors.majorant_mem)
  filter_upwards [polars_mem (Tests.Space.mem_div (Y := convex P) Divisors.majorant_mem), eventually_countable_forall.2 fun k => polars_mem (Tests.Space.mem_div (cD k)),
    eventually_countable_forall.2 fun x : ℕ × ℕ => polars_mem (inf_div du (sum x.1 x.2).2),
    eventually_countable_forall.2 fun n => (L n).finite_toSet.eventually_all.2 fun D m => polars_mem ((cover n).1 D m).2] with H maj mD mS mL big b g eb eg r r0 ω lim c ε ε0
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 3
  have s0 : 0 < lastPiecesConstCost C := by unfold lastPiecesConstCost; positivity
  have nb : b ∈ Hecke.nefs H := by rw [← eb] at cB; exact cB
  have dom (G : Deg H) {x : ℝ} (p : 0 < x) : ∀ᶠ K : ℕ in atTop, ∀ ⦃N h⦄, Above b r N h → Dom (X.self.all.rich H) (x • h) ((K : ℝ)⁻¹ • G) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos p r0)).eventually ((IsAmple.polar (A := X.self.all.rich H)).eventually G), eventually_gt_atTop 0]
      with K k K0 N h a
    refine (k.smul (x := (K : ℝ)⁻¹) (by positivity)).mono (mem_of_eq_of_mem ?_ ((Hecke.nefs H).smul_mem p.le (a.polar nb r0)))
    change x • h - _ • _ • polar H = _
    match_scalars <;> field_simp
  have small (x : ℝ) {s : ℝ} (p : 0 < s) : ∃ δ ∈ Ioc 0 s, x * (ω δ + δ) ≤ ε / 3 :=
    (Eventually.and (Ioc_mem_nhdsGT p) (((Hecke.tendsto_modulus lim).const_mul x).eventually_le_const (by simpa))).exists
  obtain ⟨δ, ⟨δ0, δ1⟩, hδ⟩ := small (11 * lastPiecesConstCost C * cost d 1 * C ^ 3 * (c * (1 + cost d 3)) * (1 + cost d 1)) (s := (20 * C)⁻¹) (by positivity)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (dom (A • ⟨_, maj⟩) δ0)] with n narrow y y0
  let m := (L n).length
  let S (i : ℕ) : Deg H := if i ≤ m then ⟨_, mS (n, i)⟩ else g
  obtain ⟨K, ⟨K0, thin⟩, tiny⟩ := (((eventually_gt_atTop 0).and (tendsto_inv_atTop_nhds_zero_nat.eventually_le_const y0)).and
    ((finite_Iic (m + 1)).eventually_all.2 fun i _ => dom (S i) (x := (80 * C)⁻¹) (by positivity))).exists
  obtain ⟨θ, ⟨θ0, θ1⟩, hθ⟩ := small ((K * (m + 1) : ℕ) * (c * (1 + cost d 3) * cost d 1 * lastPiecesConstCost C)) one_pos
  obtain ⟨v, dv, v0, neg, le⟩ := (cover n).2
  have K1 : 0 ≤ (K : ℝ)⁻¹ := by positivity
  have top : S (m + 1) = g := by simp [S]
  obtain ⟨k, eff⟩ := (eff (δ := (K : ℝ)⁻¹ * (1 / (n + 1))) (u := ((K : ℝ)⁻¹ • (S (m + 1) - S m)).1) (by positivity) (mul_pos θ0 r0)
    (isDivisor_of_mem (Submodule.smul_mem _ _ (sub_mem (by simpa [top, eg]) (by simpa [S] using inf_div du (sum n m).2))))
    (isDivisor_of_mem (Submodule.smul_mem _ (K : ℝ)⁻¹ dv)) (smul_nonneg K1 v0) (neg.smul B0 v0 _) (by
      rw [mul_smul, ← smul_add]
      refine smul_le_smul_of_nonneg_left (fun p => ?_) K1
      have := le p; have := v0 p; have := mul_pos (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) (X.weak_pos p)
      simp [S, m, eg] at *; grind) big).exists
  refine ⟨ε / 3 / (K * (m + 1) : ℕ), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eff] with N eff h above dg Y σ E μ τ F reg mod kills t a a0 each
  have nef := (above.ample (Y := Y) nb r0).nef
  let V : Deg H := ((K : ℝ)⁻¹ * (1 / (n + 1))) • ⟨_, mD k⟩
  have V0 : 0 ≤ V.1 := smul_nonneg (by positivity : 0 ≤ (K : ℝ)⁻¹ * (1 / (n + 1))) (hD k).1
  have dV : Dom (Y.all.rich H) (δ • h) (K • V) := by
    have unit := Submodule.smul_mem _ ((n + 1 : ℕ) : ℝ)⁻¹ (hD k).2
    have := (narrow above).add (show Dom _ 0 (((n + 1 : ℕ) : ℝ)⁻¹ • (⟨_, mD k⟩ - A • ⟨_, maj⟩) : Deg H) from
      ⟨(zero_add (M := Deg H) _).symm ▸ Divisors.unit_mem unit, (zero_sub (G := Deg H) _).symm ▸ Divisors.unit_mem (neg_mem unit)⟩)
    rw [add_zero] at this
    refine Eq.subst (motive := Dom _ _) ?_ this
    simp only [V]; match_scalars <;> field_simp; simp
  have gap {i} (l : i < m) : (S (i + 1) - S i).1 ∈ Icc 0 (L n)[i] := by
    have pos := ((cover n).1 _ (List.getElem_mem l)).1
    simp only [S, l.le, Nat.add_one_le_of_lt l, ite_true, Submodule.coe_sub, List.sum_take_succ _ _ l]
    constructor <;> intro p <;> have := pos p <;> dsimp at this ⊢ <;> grind
  have μ0 := (size_nonneg h E).trans mod.1
  have c0 := t.nonneg
  have half : δ ≤ 1 / 2 := δ1.trans (by grw [← C1]; norm_num)
  have mono : Monotone (S · |>.1) := monotone_nat_of_le_succ fun i => by
    obtain l | rfl | l := lt_trichotomy i m
    exacts [sub_nonneg.1 (gap l).1, by simp [S, eg], by simp [S, l.not_ge, l.not_gt]]
  replace eff : X.Effective (θ • h.1 - (((K : ℝ)⁻¹ • (S (m + 1) - S m)).1 - V.1)⁺) :=
    (eff.add (.of_convex (D := θ • (h.1 - r • (H.1 + N • b.1))) ((Hecke.nefs H).smul_mem θ0.le above.1))).mono (le_of_eq (by rw [eb, show V.1 = _ • D k from rfl]; module))
  grw [abs_le_of_parts F nef reg (m := m) K0 (Subtype.ext (by simpa [S])) mono (top ▸ kills) (top ▸ dg) (fun i l => tiny i l above) ⟨δ0.le, δ1⟩ ⟨θ0.le, θ1⟩ V0 dV eff t a0
    (by positivity) fun i l I s x k => each _ (List.getElem_mem l) (G := ⟨_, mL n _ (List.getElem_mem l)⟩) rfl s x 
      (k.mono (smul_nonneg K1 (gap l).1) (smul_le_smul' (α := ℝ) (β := P → ℝ) thin (gap l).2 y0.le (gap l).1))]
  · have first : along h (K • V) E + δ * size h E ≤ (1 + cost d 1) * (ω δ + δ) * μ := by
      grw [along_le_thinAt nef (nsmul_nonneg V0 K) dV half, mod.2 δ ⟨δ0, by linarith only [half]⟩, mod.1]
      linarith only [show 0 ≤ cost d 1 * δ * μ by positivity]
    have second : gauge h θ E ≤ (ω θ + θ) * μ := by grw [Transport.gauge, mod.2 θ ⟨θ0, θ1⟩, mod.1]; linarith only
    grw [first, second, mul_add (Nat.cast _), ← mul_assoc _ (ε / 3 / _), mul_div_cancel₀ _ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hδ μ0, mul_le_mul_of_nonneg_right hθ μ0]

theorem eventually_le (theta : X.HasTheta B) (B0 : 0 ≤ B) (cB : IsConvex B) (du : u ∈ (convex P).Div) (u0 : 0 ≤ u) {L : ℕ → List (P → ℝ)}
    (cover : ∀ n : ℕ, Covers X B u (1 / (n + 1)) (L n)) : ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b g : Deg H⦄, b.1 = B → g.1 = u → ∀ r > 0, ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) →
    ∀ c, ∀ ε > 0, ∀ᶠ n in atTop, ∃ η > 0, ∀ᶠ N in atTop, ∀ ⦃h⦄, Above b r N h → Dom (X.self.all.rich H) ((80 * supportFrameCostConst d)⁻¹ • h) g →
      ∀ ⦃Y : X.Over⦄ ⦃σ⦄ ⦃E : Y.Cx H⦄ ⦃m τ⦄, IsFrame (Y.all.rich H) h (supportFrameCostConst d) σ → Regular (Y.all.rich H) h E → HasModulus h ω m E → Killed g E →
        OnShares h E (supportFrameCostConst d) σ τ c → ∀ a ≥ 0, (∀ D ∈ L n, ∀ ⦃G : Deg H⦄ ⦃I⦄, G.1 = D → IsShare σ E I h (supportFrameCostConst d) (lastPiecesConstCost (supportFrameCostConst d)) (Y.all.rich H) →
          σ.Between (-(Real.pi / 4)) (1 / 4) I → Killed G I → |τ I| ≤ a * size h I + η * m) → |τ E| ≤ 290 * supportFrameCostConst d ^ 4 * a * size h E + ε * m :=
  (eventually_le_thin (Hecke.one_le_supportFrameCostConst d) theta B0 cB du u0 cover).mono fun _ k big _ _ eb eg r r0 _ lim c ε p => (k big eb eg r r0 lim c ε p).mono fun _ k => by
    simpa only [one_smul] using k 1 one_pos

end FormsAsCovers.Summit.Boundary
