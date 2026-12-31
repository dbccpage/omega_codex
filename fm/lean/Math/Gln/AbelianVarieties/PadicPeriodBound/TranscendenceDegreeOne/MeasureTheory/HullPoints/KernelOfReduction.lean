import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.OrdersOfVanishing
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr variableMap₂ FunOf)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.LG (Low)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open HadamardCones (IsometryFamily co)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] {Γ Γ' Γ'' : ℕ → Type}
open Rc HullContext JetTheory.FiniteVariables
namespace TS
open TE MvPolynomial
open MumfordTateTateForms.LU (Van PolynomialPresentation)
variable {P : Type} [Fintype P] {h : HullContext c V} {w : LowDistanceReduction c} {ν : ExponentialSizeIndexSets c.b} {N N' θ : ∀ j, w.O j} {ψ : PolynomialModuleFamily c.F.L P ν}
theorem ch {α : ℕ → Type} [∀ j, Nonempty (α j)] {r : ∀ j, α j → Prop} (h : ∀ᶠ j in c.UU, ∃ x, r j x) : ∃ x : ∀ j, α j, ∀ᶠ j in c.UU, r j (x j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
theorem multiplierCondition_mul (a : w.Tm N) (a' : w.Tm N') : w.Tm (N * N') := by
  have := (moduleSystemLawsStatement_holds _ _ _ w.S).qi_mul _ _ a a'
  simpa [LowDistanceReduction.Tm, smul_smul, mul_pow, mul_comm] using this
theorem eventually_reduction_multiplier_ne_zero (a : w.Tm N) : ∀ᶠ j in c.UU, w.f j (N j) ≠ 0 := by
  have q : IsQuasiIsomorphism₂ (k := c.F.L) (ι := one c.b) (κ := one c.b) _ := ((gradingProjectionStatement_holds w.D).op (one c.b) (one c.b) (fun j => N j ^ c.sc 2 j • 1) (by
    refine (congrArg _ (funext fun j => ?_)).mp a; ext; simp)).1
  filter_upwards [q.eventually (gt_mem_nhds one_pos), (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0] with j q p e
  rw [show (N j ^ c.sc 2 j • (1 : Matrix Unit Unit _)).map (w.f j) = 0 by ext; simp [e, p.ne'], rank_zero] at q
  norm_num at q
theorem ex_cen {f : Polynomial ℤ} (m : f.Monic) {θ n : ∀ j, c.F.L j} {x : ∀ j, V → MvPolynomial P (c.F.L j)} {C B : ℕ}
    (a : ∀ᶠ j in c.UU, f.aeval (θ j) = 0 ∧ c.κ j ^ B * c.Q₀ j ≤ c.Q j ∧ n j ≠ 0 ∧ Szd (P := P) (θ j) (C * c.κ j ^ B) (.C (n j)) ∧ ∀ u, Szd (θ j) (C * c.κ j ^ B) (n j • x j u)) :
    ∃ z : Cen c V P, ∀ᶠ j in c.UU, z.w j = x j := by
  obtain ⟨H, b⟩ := root_bd m
  obtain ⟨z, e⟩ := ch (r := fun j (z : 𝓞 (c.F.L j) × (V → MvPolynomial P (𝓞 (c.F.L j)))) => (z.1 ≠ 0 ∧ ∀ u,
      (z.2 u).totalDegree * c.Q₀ j ≤ (card P + 2 + H) * C * c.Q j ∧ ∀ x ∈ insert z.1 (Set.range (z.2 u).coeff), ∀ s : c.F.L j →+* ℂ,
        ‖s x‖ ≤ Real.exp (((card P + 2 + H) * C : ℕ) * c.Q j / c.Q₀ j)) ∧ ∀ u, .C (z.1 : c.F.L j)⁻¹ * (z.2 u).map (algebraMap _ _) = x j u) (by
    filter_upwards [a, c.κ_le, c.κ_pos] with j ⟨r, l, o, ⟨F₀, p₀, q₀⟩, p⟩ a₁ a₂
    choose F p q using p
    let t : 𝓞 (c.F.L j) := ⟨θ j, f, m, r⟩
    have q0 : 0 < c.Q₀ j := (pow_pos a₂ _).trans_le a₁
    have e₀ : (((ev (P := P) t F₀).coeff 0 : 𝓞 (c.F.L j)) : c.F.L j) = n j := by
      have := congrArg (·.coeff 0) ((map_ev (algebraMap _ (c.F.L j)) t F₀).trans q₀.symm)
      simpa only [coeff_map, coeff_zero_C] using this
    have bd : ∀ G, Low (C * c.κ j ^ B) G → ∀ μ (s : c.F.L j →+* ℂ), ‖s ((ev (P := P) t G).coeff μ : 𝓞 (c.F.L j))‖ ≤
        Real.exp (((card P + 2 + H) * C : ℕ) * c.Q j / c.Q₀ j) := fun G g μ s =>
      ((ev_bd t g).2 μ (s.comp (algebraMap _ _)) H (b _ ((Polynomial.aeval_algHom_apply s.toIntAlgHom (θ j) f).trans (by rw [r, map_zero])))).trans
        (Real.exp_le_exp.2 ((le_div_iff₀ (by exact_mod_cast q0)).2 (by exact_mod_cast (by rw [mul_assoc, mul_assoc, mul_assoc]; gcongr :
          (card P + 2 + H) * (C * c.κ j ^ B) * c.Q₀ j ≤ (card P + 2 + H) * C * c.Q j))))
    refine ⟨((ev t F₀).coeff 0, fun u => ev t (F u)), ⟨fun z => o (by rw [← e₀]; exact congrArg _ z), fun u => ⟨?_, ?_⟩⟩, fun u => ?_⟩
    · calc _ ≤ C * c.κ j ^ B * c.Q₀ j := Nat.mul_le_mul_right _ (ev_bd t (p u)).1
        _ ≤ 1 * C * c.Q j := by rw [one_mul, mul_assoc]; gcongr
        _ ≤ _ := by gcongr; omega
    · rintro _ (rfl | ⟨μ, rfl⟩)
      exacts [bd _ p₀ 0, bd _ (p u) μ]
    · rw [e₀, map_ev, show ev (algebraMap _ (c.F.L j) t) (F u) = _ from (q u).symm, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ o, C_1, one_mul])
  exact ⟨⟨fun j => (z j).1, fun j => (z j).2, _, e.mono fun _ e => e.1⟩, e.mono fun _ e => funext e.2⟩
theorem ex_int {T : Type} {t} (i : w.Int 1 ψ t) {ε : ∀ j, T → MvPolynomial P (c.F.L j)} [Fintype T] (i' : w.Int 1 (pull ε ψ) 0) (a : w.Tm N) {x : ∀ j, V → MvPolynomial P (c.F.L j)}
    {s : ℕ → ℕ} (b : ∀ᶠ j in c.UU, ∀ u, Szd (w.f j (θ j)) (s j) (w.f j (N j) • x j u)) (o : V) : ∃ t', ∀ (e : Option T) x',
      (∀ᶠ j in c.UU, x' j = Function.update (x j) o (e.elim 0 (ε j))) → w.Int N (pull x' ψ) t' := by
  obtain ⟨z, p⟩ := ch (r := fun j (z : V → Matrix (ν.ι j) (ν.ι j) (w.O j)) => ∀ u, (z u).map (w.f j) = ψ j (w.f j (N j) • x j u))
    ((b.and i.2).mono fun j ⟨b, i⟩ => axiomOfChoice fun u => let ⟨F, _, q⟩ := b u
      q ▸ ev_int _ _ (fun p => (i p).imp fun _ e => by simpa using e.1) _ F)
  refine ⟨fun u j => if u = o then 0 else (z j u).map (w.ρ j), fun e x' q => ⟨a, ?_⟩⟩
  filter_upwards [p, q, i'.2] with j p q i u
  simp only [pull, AlgHom.comp_apply, aeval_X, q] at i ⊢
  by_cases l : u = o
  · rw [if_pos l, l, Function.update_self]
    rcases e with _ | e
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨y, r, r'⟩ := i e
      refine ⟨N j • y, ?_, ?_⟩ <;> rw [Matrix.map_smul' _ _ _ (map_mul _)]
      · rw [r]; simp
      · rw [r']; simp
  · rw [if_neg l, Function.update_of_ne l]
    exact ⟨_, (p u).trans (map_smul _ _ _), rfl⟩
variable (T : HullAuxiliaryLaws h) {M : c.PartialDegreeName V σ} {d : σ → ℕ}
include T
theorem o_fix (L : h.OLaw) (z : Cen c V P) {R} (l : DepthCondition k d) (f : M.Fit R) (a : ∀ᶠ j in c.UU, ∀ p ω, Van (z.w j) (d p) (R j ω p)) :
    w.bar h (pull z.w ψ) (h.hp false d (M.G + R)) = w.bar h (pull z.w ψ) (h.hp false d M.G) := by
  obtain ⟨M', -, e⟩ := (T.M.new Empty M.I).1 M.K (TE.big M)
  have B := T.X.vl ν (pull z.w ψ)
  have r : NameMap₂.ap (0 : NameMap₂ V σ Empty) M'.G + R = R := add_eq_right.2 (funext₂ fun _ _ => zero_mulVec _)
  have l' : DepthCondition k (fun _ : Empty => 0) := fun _ => Nat.zero_le _
  have m := (T.H.ex false _ _ l' (gd_G T.M M')).1.2.1
  have n : h.vl (pull z.w ψ) (h.hp false (fun _ => 0) M'.G) = 0 := nrm_eq_zero.1 ((B.sh _ _ m m).2.trans (pow_eq_zero_iff two_ne_zero |>.1 (by
    rw [← coneInner_self, T.H.gram _ _ _ _ _ l' l' (gd_G T.M M')]; simp)))
  have := L P σ Empty z ν ψ M M' 0 R false d _ _ l l' (namesDisjoint_symm e) (r.symm ▸ f) (a.mono fun j a p => ⟨fun p' => p'.elim, fun ω α b _ => a p ω α b⟩) rfl
  rw [r, n, box_zero, act_nameAdd_hullPoint B T l f] at this
  exact congrArg w.D.red this
theorem act_nameAdd_sum_fixed {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y} (B : h.Br act β) {ι : Type} {R : ι → Nam V σ} {y}
    (a : ∀ i, c.Fr M.I (R i) ∧ act (M.add (R i)) y = y) (s : Finset ι) : c.Fr M.I (∑ i ∈ s, R i) ∧ act (M.add (∑ i ∈ s, R i)) y = y := by
  induction s using Finset.induction_on with
  | empty =>
    have f := (fit_zero (σ' := σ) M).1
    exact ⟨f, (B.iso (M.add 0)).1.injective ((act_nameAdd_add B T f f y).symm.trans (by rw [add_zero]))⟩
  | insert i s n e => rw [Finset.sum_insert n]; exact ⟨fr_add (a i).1 e.1, by rw [act_nameAdd_add B T (a i).1 e.1, e.2, (a i).2]⟩
theorem star (p : PolynomialPresentation) (L : h.OLaw) : h.Star := by
  intro w P I σ σ' _ _ _ _ ν ψ B f θ N a ε W t t' M g R d m tf i₁ i₂ i₃ l lg fR e
  obtain ⟨C, o, ⟨o', rfl⟩, p⟩ := p V P I d B f W
  have l : DepthCondition k fun _ : σ => d := fun _ => l
  have tn := multiplierCondition_mul i₂.1 tf
  have ae : ∀ j (q : Polynomial ℤ), q.aeval (w.f j (θ j)) = w.f j (q.aeval (θ j)) := fun j q => Polynomial.aeval_algHom_apply (w.f j).toIntAlgHom _ q
  set n : ∀ j, w.O j := N * fun j => f.derivative.aeval (θ j) with hn
  obtain ⟨x, q⟩ := ch (r := fun j (x : (V → MvPolynomial P (c.F.L j)) × (I → Matrix σ σ' (PolynomialsIn V))) => (∀ u ∉ Set.range W, x.1 u = a j u) ∧
      (Szd (P := P) (w.f j (θ j)) (C * c.κ j ^ B) (.C (w.f j (n j))) ∧ ∀ (i : Option I) u, Szd (w.f j (θ j)) (C * c.κ j ^ B)
        (w.f j (n j) • Function.update x.1 (W o') (i.elim 0 (ε j)) u)) ∧ (∀ i p p', Low (c.κ j ^ 4) (x.2 i p p')) ∧
      ∀ (i : Option I) p p', Van (Function.update x.1 (W o') (i.elim 0 (ε j))) d (i.elim (g j - ∑ i, x.2 i) x.2 p p')) (by
    filter_upwards [e, c.κ_top p, eventually_reduction_multiplier_ne_zero i₂.1, eventually_reduction_multiplier_ne_zero tf] with j ⟨e₁, _, _, e₂, e₃, e₄, e₅, e₆⟩ p a₁ a₂
    obtain ⟨x, b₁, b₂, b₃, b₄, b₅, b₆⟩ := p _ _ _ (a j) (ε j) a₁ (by rw [ae, e₁, map_zero]) (by rwa [ae]) e₃ e₄ e₅
    choose r r₁ r₂ using fun p p' => b₆ (g j p p') (fun i => (e₂ i p').1 p) (e₆ p p')
    rw [ae, ← map_mul] at b₃ b₄ b₅
    have u : Function.update x (W o') 0 = x := Function.update_eq_self_iff.2 b₂.symm
    refine ⟨(x, fun i p p' => r p p' i), b₁, ⟨b₅, ?_⟩, fun i p p' => (r₁ p p' i).1, ?_⟩
    · rintro (_ | i) v
      · exact (congrFun u v).symm ▸ b₃ v
      · by_cases z : v = W o'
        · rw [z, Function.update_self]; exact b₄ i
        · rw [Function.update_of_ne z]; exact b₃ v
    · rintro (_ | i) p p'
      · change Van (Function.update x (W o') 0) d (g j p p' - (∑ i, Matrix.of fun p p' => r p p' i) p p')
        rw [u, Matrix.sum_apply]; exact r₂ p p'
      · exact (r₁ p p' i).2)
  choose z hz using fun i : Option I => ex_cen (x := fun j => Function.update (x j).1 (W o') (i.elim 0 (ε j))) m (by
    filter_upwards [e, q, eventually_reduction_multiplier_ne_zero tn] with j e q r using ⟨by rw [ae, e.1, map_zero], e.2.1, r, q.2.1.1, q.2.1.2 i⟩)
  obtain ⟨s, hs⟩ := ex_int i₁ i₃ tn (q.mono fun j q => q.2.1.2 none) (W o')
  have i := fun i => hs i _ ((hz i).mono fun j e => e.trans (Function.update_idem _ _ _).symm)
  have B₀ := fun e => T.X.bar w ν _ _ _ (i e)
  obtain ⟨𝒯, y⟩ := eqv_x T M
  have same : ∀ e, w.bar h (pull (z e).w ψ) (h.hp false (fun _ => d) M.G) = w.bar h (pull (z none).w ψ) (h.hp false (fun _ => d) M.G) := fun e => by
    have := T.X.hom w ν ν _ _ _ _ _ (fun _ => 1) 𝒯 (i e) (i none) ((moduleSystemLawsStatement_holds _ _ _ w.S).quasiIso_of_unit _ (fun _ => 1) (by simp)) (by simp) _ (y false _ l).1
    simp only [one_kronecker_one] at this
    rwa [(moduleSystemLawsStatement_holds _ _ _ w.S).op_one] at this
  let r : Option I → NameMap₂ V σ σ' := fun i j => i.elim (g j - ∑ i, (x j).2 i) (x j).2
  have lr : ∀ i : I, c.IsLowMap M.K (r i) := fun i => (lo_iff (TE.big M)).2 fun C => by
    filter_upwards [e, q, c.κ_top.eventually_ge_atTop (C + 1), c.Q_top.eventually_ge_atTop 2] with j e q a b _ p
    have := q.2.2.1 i p.1 p.2
    exact TE.L.mono ⟨this.1, fun α => (this.2 α).trans (by gcongr; exact_mod_cast b)⟩ (by omega)
      ((Nat.le_div_iff_mul_le C.succ_pos).2 (le_trans (by rw [pow_succ _ 4]; gcongr) e.2.2.1))
  have fg : M.Fit (g.ap R) := ⟨fr_ap fR.1 g, lo_ap (TE.big M) lg fR.2⟩
  have sm : ∑ i, (r i).ap R = g.ap R := funext₂ fun j ω => by simp [r, NameMap₂.ap, Fintype.sum_option, sub_mulVec, sum_mulVec]
  have fr : ∀ i, M.Fit ((r i).ap R) := fun i => ⟨fr_ap fR.1 _, by
    rcases i with _ | i
    · rw [Fintype.sum_option, ← eq_sub_iff_add_eq, sub_eq_add_neg] at sm
      exact sm ▸ lo_add (TE.big M) fg.2 (lo_neg (lo_sum (TE.big M) fun i => lo_ap (TE.big M) (lr i) fR.2))
    · exact lo_ap (TE.big M) (lr i) fR.2⟩
  have := (act_nameAdd_sum_fixed T (B₀ none) (y := w.bar h (pull (z none).w ψ) (h.hp false (fun _ => d) M.G)) (fun e => ⟨(fr e).1, by
    rw [← same e, act_nameAdd_hullPoint (B₀ e) T l (fr e)]
    exact o_fix T L _ l (fr e) ((q.and (hz e)).mono fun j q p ω => q.2 ▸ van_dot (q.1.2.2.2 e p) _)⟩) Finset.univ).2
  rw [sm, act_nameAdd_hullPoint (B₀ none) T l fg] at this
  refine T.X.spare w ν P σ ψ _ a _ _ _ _ M false _ _ (i none) i₂ l fg (fun u => ?_) this
  by_cases v : u ∈ Set.range W
  · obtain ⟨u, rfl⟩ := v
    exact .inr (e.mono fun j e ω p => Nat.le_zero.1 ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p' _ => (degreeOf_mul_le _ _ _).trans_eq
      (congrArg₂ (· + ·) ((e.2.2.2.1 u p').1 p) ((e.2.2.2.1 u p').2 ω)))))
  · exact .inl ((q.and (hz none)).mono fun j q => by rw [q.2, Function.update_of_ne fun z => v ⟨_, z.symm⟩, q.1.1 u v])
end TS
theorem starred_atom (p : MumfordTateTateForms.LU.PolynomialPresentation) : StarredAtomStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M H X => TS.star ⟨M, H, X⟩ p

end TranscendenceDegreeOne.E
