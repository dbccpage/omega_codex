import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsCauchyFormula
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Fractions
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Op.EllipticFunctions.Tr
open C.Rec C.Rec.Disc Loc
variable {p : ℕ} [hp : Fact p.Prime] {ι Y V : Type} {D : Disc p Unit Y} {P Q u : Y → ℂ_[p]} {ε B : ℝ} {a : Pole p Unit}

variable (D) in
def sys : Submonoid (Y → ℂ_[p]) where
  carrier := {P | D.IsSys fun _ => P}
  one_mem' := by simpa using (isSys_pows (D := D) Symb.onePole).pow 0
  mul_mem' h k := (CauchyFormula.inv_mul k h).1

variable (D) in
def sy (P : Y → ℂ_[p]) : M p Unit := D.inv fun _ => P

theorem sys_hol (h : P ∈ sys D) : P ∈ D.hol := Div.sys_hol h ()
theorem dec_symbol (h : P ∈ sys D) : Div.Dec D (sy D P) := Div.dec_inv h
theorem norm_symbol_le_one (h : P ∈ sys D) : ‖sy D P‖ ≤ 1 := Symb.norm_inv_le h
theorem mul_symbol_mul (h : P ∈ sys D) (k : Q ∈ sys D) : D.mul Q (sy D (Q * P)) = sy D P := (CauchyFormula.inv_mul h k).2.symm
theorem symbol_one₂ : sy D 1 = 0 := (Div.unit_mul _).symm.trans (IsSys.mul_inv (sys D).one_mem ())

theorem mem_sys_and_norm_sy_sub_single_le (hP : P ∈ D.int) (h1 : ε < 1) (h : ∀ x, ‖P x - D.T x () (a.e ())‖ ≤ ε) : P ∈ sys D ∧ ‖sy D P - .single a‖ ≤ ε := by
  have n : D.Near (fun _ => P) ε a 1 := ⟨(norm_nonneg _).trans (h D.nonempty.some), fun _ _ => by simp,
    fun _ x => by rw [Matrix.one_mulVec, norm_sub_rev]; exact h x⟩
  have s : D.IsSys fun _ => P := ⟨fun _ => hP, ε, h1, _, _, n⟩
  exact ⟨s, by simpa [sy] using s.norm_inv_sub n⟩

variable (D) in
structure Level (u : Y → ℂ_[p]) (a : Pole p Unit) : Prop where
  mem : u ∈ D.int
  near : ∀ x, ‖u x - D.T x () (a.e ())‖ ≤ ‖(p : ℂ_[p])‖

theorem T_lt (a : Pole p Unit) (x : Y) : ‖D.T x () (a.e ())‖ < 1 :=
  (norm_addChar _ _).trans_lt (Real.rpow_lt_one (norm_nonneg _) (D.lt _ _) (Rat.cast_pos.2 (a.pos ())))

theorem pow_near {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ ‖(p : ℂ_[p])‖) {N m : ℕ} (hm : p ^ N ∣ m) :
    ‖x ^ m - y ^ m‖ ≤ ‖(p : ℂ_[p])‖ ^ (N + 1) := by
  obtain ⟨m, rfl⟩ := hm
  have : (p : padicComplexIntegers₄ p) ∣ ⟨x, hx⟩ - ⟨y, hy⟩ :=
    ⟨⟨(x - y) / p, by simpa using div_le_one_of_le₀ h (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel₀ _ Div.p_ne).symm⟩
  obtain ⟨z, e⟩ := (dvd_sub_pow_of_dvd_sub this N).trans (sub_dvd_pow_sub_pow _ _ m)
  replace e := congrArg Subtype.val e
  push_cast at e
  rw [pow_mul, pow_mul, e, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) z.2

def HasNormAtMost (L : M p ι →L[ℂ_[p]] ℂ_[p]) (B : ℝ) : Prop := 0 ≤ B ∧ ∀ α, ‖L α‖ ≤ B * ‖α‖

theorem pair_eq (L : M p ι →L[ℂ_[p]] ℂ_[p]) (α : M p ι) : M.pair (fun a => L (.single a)) α = L α := by
  simpa [M.pair, mul_comm] using (L.hasSum α.hasSum_single).tsum_eq

theorem exists_form {μ : Pole p ι → ℂ_[p]} (h : ∀ a, ‖μ a‖ ≤ B) : ∃ L, HasNormAtMost L B ∧ μ = fun a => L (.single a) := by
  obtain ⟨L, e, k⟩ := M.exists_clm μ h
  exact ⟨L, ⟨(norm_nonneg _).trans (h Symb.onePole), k⟩, (funext e).symm⟩

namespace Level
variable (h : Level D u a)
include h

theorem lt (x : Y) : ‖u x‖ < 1 := by simpa using Ser.add_lt' ((h.near x).trans_lt Div.p_lt) (T_lt (D := D) a x)
theorem sys : u ∈ sys D := (mem_sys_and_norm_sy_sub_single_le h.mem Div.p_lt h.near).1
theorem sub {c : ℂ_[p]} (hc : ‖c‖ < 1) : (u - fun _ => c) ∈ Tr.sys D :=
  (mem_sys_and_norm_sy_sub_single_le (a := a) (sub_mem h.mem (const_mem (mem_integers_iff_norm_le_one₅.2 hc.le))) (max_lt (Div.p_lt (p := p)) hc) fun x => by
    rw [Pi.sub_apply, sub_right_comm]; exact Ser.sub_le' (le_max_of_le_left (h.near x)) (le_max_right _ _)).1

theorem pow {N m : ℕ} (hm : p ^ N ∣ m) {b : Pole p Unit} (e : b.e () = m • a.e ()) : ‖sy D (u ^ m) - .single b‖ ≤ ‖(p : ℂ_[p])‖ ^ (N + 1) :=
  (mem_sys_and_norm_sy_sub_single_le (pow_mem h.mem m) (pow_lt_one₀ (norm_nonneg _) Div.p_lt N.succ_ne_zero) fun x => by
    rw [e, AddChar.map_nsmul_eq_pow]; exact pow_near (h.lt x).le (T_lt a x).le (h.near x) hm).2

theorem exists_form {c : ℕ → ℂ_[p]} (hc : ∀ k, ‖c k‖ ≤ B) : ∃ L, HasNormAtMost L B ∧ ∀ k, L (sy D (u ^ (k + 1))) = c k := by
  let b (k : ℕ) : Pole p Unit := a.add (k • a.e)
  have inj : Injective b := fun k l e => by
    simpa [b, Pole.add, (a.pos ()).ne'] using congrArg (fun b : Pole p Unit => (b.e () : ℚ)) e
  obtain ⟨i, hi⟩ := inj.hasLeftInverse
  obtain ⟨L, eL, nL⟩ := M.exists_clm (fun x => c (i x)) fun _ => hc _
  obtain ⟨S, eS, nS⟩ := M.exists_clm (B := ‖(p : ℂ_[p])‖) (fun x => M.single (b (i x)) - sy D (u ^ (i x + 1))) fun x => by
    simpa [norm_sub_rev] using h.pow (N := 0) (m := i x + 1) (b := b (i x)) (by simp) (succ_nsmul' _ _).symm
  obtain ⟨T, e1, e2⟩ := isUnit_iff_exists.1 (isUnit_one_sub_of_norm_lt_one (x := S) ((S.opNorm_le_bound (norm_nonneg _) nS).trans_lt Div.p_lt))
  have B0 := (norm_nonneg _).trans (hc 0)
  refine ⟨L ∘L T, ⟨B0, fun α => (nL _).trans (mul_le_mul_of_nonneg_left (le_of_not_gt fun k => ?_) B0)⟩, fun k => ?_⟩
  · have e : T α - S (T α) = α := DFunLike.congr_fun e1 α
    have := (IsUltrametricDist.norm_add_le_max α (S (T α))).trans_lt
      (max_lt k ((nS _).trans_lt (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt k) Div.p_lt)))
    rw [← eq_add_of_sub_eq e] at this
    exact lt_irrefl _ this
  · have e : T (.single (b k) - S (.single (b k))) = .single (b k) := DFunLike.congr_fun e2 _
    rw [eS, hi k, sub_sub_cancel] at e
    simp [e, eL, hi k]

end Level

theorem factor [TopologicalSpace V] {v : V → Y} {Ψ : V → ℂ_[p]} (o : D.IsRationalFractionData (fun _ => Q * P) v Ψ 1) (hP : P ∈ sys D) (hQ : Q ∈ D.hol)
    (e : Ψ = Set.indicator {a | P (v a) = 0} 1) (h0 : ∀ a, P (v a) = 0 → Q (v a) ≠ 0) :
    D.mul Q (D.rationalFractionSymbol (fun _ => Q * P) v Ψ 1) = sy D P ∧ D.mul P (D.rationalFractionSymbol (fun _ => Q * P) v Ψ 1) = 0 := by
  have m : (Matrix.diagonal fun _ : Unit => Q).mulVec (fun _ => P) = fun _ => Q * P := funext (Matrix.mulVec_diagonal _ _)
  have := IsSys.inv_eq_frac (v := v) hP (Symb.diag_mem fun _ => hQ) (m ▸ o.zeros) (by simpa using h0)
  have Q0 (a) (k : Ψ a ≠ 0) : Q (v a) ≠ 0 := h0 a (by simpa [e] using k)
  rw [m] at this
  rw [RF.mul' o hQ, RF.mul' o (sys_hol hP), mul_one, mul_one]
  constructor
  · rw [(FractionHypotheses.mk o.zeros o.smooth o.compact hQ (one_mem _) (by simp)).rationalFractionSymbol_eq (by simp), sy, this, e]; simp
  · rw [← RF.inv_cancel (RF.to' o (hol_le_ratOn (sys_hol hP))) (hol_le_ratOn hQ) Q0, mul_comm Q⁻¹, ← mul_assoc]
    exact RF.kill (RF.to' o (inv_mem_ratOn (hol_le_ratOn hQ) (Set.forall_mem_image.2 Q0))) ()

theorem tendsto_form {L : ℕ → M p ι →L[ℂ_[p]] ℂ_[p]} {L' : M p ι →L[ℂ_[p]] ℂ_[p]} (h : ∀ n, HasNormAtMost (L n) B)
    (l : ∀ a, Tendsto (L · (.single a)) atTop (𝓝 (L' (.single a)))) {α : ℕ → M p ι} {β} (k : Tendsto α atTop (𝓝 β)) :
    Tendsto (fun n => L n (α n)) atTop (𝓝 (L' β)) := by
  have e : Equicontinuous fun n => ⇑(L n) := ((NormedSpace.equicontinuous_TFAE L).out 4 2).1 (⟨B, fun n => (h n).2⟩ : ∃ B, ∀ n α, ‖L n α‖ ≤ B * ‖α‖)
  have h1 : Tendsto (L · β) atTop (𝓝 (L' β)) := (e.isClosed_setOf_tendsto L'.continuous).mem_of_tendsto β.hasSum_single
    (.of_forall fun S => by simpa using tendsto_finset_sum S fun a _ => (l a).const_mul (β a))
  have h2 := squeeze_zero_norm (fun n => (h n).2 (α n - β)) (mul_zero B ▸ (tendsto_iff_norm_sub_tendsto_zero.1 k).const_mul B)
  simpa using h1.add h2

theorem total_pi [Fintype ι] [DecidableEq ι] {S : ι → Set (M p Unit)}
    (hS : ∀ i (L : M p Unit →L[ℂ_[p]] ℂ_[p]), (∀ α ∈ S i, L α = 0) → ∀ α, L α = 0) {μ : Pole p ι → ℂ_[p]} (hμ : ∀ a, ‖μ a‖ ≤ B)
    (h : ∀ α : ι → M p Unit, (∀ i, α i ∈ S i) → ∑' a, μ a * ∏ i, α i (subPole (fun _ => i) a) = 0) : μ = 0 := by
  let π (a : Pole p ι) (i : ι) : Pole p Unit := subPole (fun _ => i) a
  have inj : Injective π := fun a b e => Pole.ext (funext fun i => congrArg (fun f : ι → Pole p Unit => (f i).e ()) e)
  let F (α : ι → M p Unit) (a) := μ a * ∏ i, α i (π a i)
  have split (α i) : ∃ (w : Pole p ι → ℂ_[p]) (C : ℝ), (∀ a, ‖w a‖ ≤ C) ∧ ∀ β, F (update α i β) = fun a => w a * β (π a i) := by
    refine ⟨fun a => μ a * ∏ j ∈ {i}ᶜ, α j (π a j), B * ∏ j ∈ {i}ᶜ, ‖α j‖, fun a => norm_mul_le_of_le (hμ a) ?_, fun β => funext fun a => ?_⟩
    · rw [norm_prod]; gcongr; exact Symb.apply_le _ _
    · simp only [F]
      rw [Fintype.prod_eq_prod_compl_mul i, update_self, mul_assoc, Finset.prod_congr rfl]
      simp +contextual
  have sum (α) : Summable (F α) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [← inj.comap_cofinite_eq, ← coprodᵢ_cofinite, Filter.coprodᵢ, comap_iSup, tendsto_iSup]
    intro i
    obtain ⟨w, C, hw, e⟩ := split α i
    rw [← update_eq_self i α, e, comap_comap]
    exact isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨C, hw⟩) ((α i).tendsto.comp tendsto_comap)
  have key (T : Finset ι) (α : ι → M p Unit) (hα : ∀ i ∉ T, α i ∈ S i) : tsum (F α) = 0 := by
    induction T using Finset.induction generalizing α with
    | empty => exact h α (by simpa using hα)
    | insert i T _ ih =>
      obtain ⟨w, C, hw, e⟩ := split α i
      let L : M p Unit →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨fun β => tsum (F (update α i β)), fun β γ => by
        rw [← (sum _).tsum_add (sum _)]; simp [e, mul_add]⟩, fun c β => by simp [e, ← tsum_mul_left, mul_left_comm]⟩
      rw [← update_eq_self i α]
      refine hS i (L.mkContinuous C fun β => ?_) (fun β hβ => ih (update α i β) fun j hj => ?_) (α i)
      · have : Nonempty (Pole p ι) := ⟨Symb.onePole⟩
        exact IsUltrametricDist.norm_tsum_le_of_forall_le (f := F (update α i β)) fun a => by
          rw [e]; exact norm_mul_le_of_le (hw a) (Symb.apply_le _ _)
      · obtain rfl | k := eq_or_ne j i
        · simpa
        · simpa [k, hj] using hα j
  ext a
  classical
  have := key .univ (fun i => .single (π a i)) (by simp)
  simpa [F, M.single_apply, Finset.prod_boole, ← funext_iff, inj.eq_iff] using this

end ArtinSoluble.L.Op.EllipticFunctions.Tr
