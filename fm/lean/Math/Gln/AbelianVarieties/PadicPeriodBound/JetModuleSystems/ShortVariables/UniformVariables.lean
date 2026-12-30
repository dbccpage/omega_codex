import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Mass

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace Sh
variable {q w : ℕ} [Fact q.Prime] [NeZero q] {W : ResData q} {𝒥 : Jets W w (1 / 8) (AbuttingWindows q)} {t a T : ℝ} {J : ℕ}
def mk {R : Type} (E₀ : NameSampleSpace → R) (E : NameSampleSpace → Fin J → R) : Option (Fin J) → NameSampleSpace → R := fun o ω => o.elim (E₀ ω) (E ω)
theorem unif_mk {R : Type} [Fintype R] {E₀ : NameSampleSpace → R} {E : NameSampleSpace → Fin J → R} (u : JetTheory.Unif (pair E₀ E)) : JetTheory.Unif fun ω o => mk E₀ E o ω := by
  convert unif_equiv u (Equiv.piOptionEquivProd (β := fun _ => R)).symm using 2 with ω
  ext (_ | i) <;> rfl
theorem unif2 {R : Type} [Fintype R] {E₀ : NameSampleSpace → R} {E : NameSampleSpace → Fin J → R} (u : JetTheory.Unif (pair E₀ E)) (i) : JetTheory.Unif (pair E₀ (E · i)) :=
  let ⟨a, b, c⟩ := unif_pair_iff.1 u
  unif_pair_iff.2 ⟨a, ((unif_pi_iff (E := fun a ω => E ω a)).1 b).1 i, c.mono (funOf_refl _) (funOf_comp E (· i))⟩
theorem unif_sh {R : Type} [Fintype R] [CommRing R] {E₀ : NameSampleSpace → R} {E : NameSampleSpace → Fin J → R} (u : JetTheory.Unif (pair E₀ E)) (i) (s : R) :
    JetTheory.Unif (pair (fun ω => E₀ ω + s * E ω i) E) :=
  let ⟨a, b, c⟩ := unif_pair_iff.1 u
  let ⟨d, e⟩ := c.shear a fun y => Equiv.addRight (s * y i)
  unif_pair_iff.2 ⟨d, b, e⟩
theorem line (L : ZtLaws 𝒥 a T) (j : ℕ) {E₀} {E : NameSampleSpace → Fin J → ZMod (q ^ w)} (u : JetTheory.Unif (pair E₀ E)) (i) {E₁} (u' : JetTheory.Unif (pair E₁ E)) :
    zt 𝒥 a T (fun o => o.elim (j + 1) fun _ => j) (mk E₁ E) = zt 𝒥 a T ![j + 1, j] ![E₁, (E · i)] ⊞₂
      zt 𝒥 a T (fun o => o.elim 0 fun k => if k = i then 0 else j) (mk E₀ E) := by
  have e₁ := L.sub ⟨![none, some i], fun x y => by fin_cases x <;> fin_cases y <;> simp⟩ (fun o => o.elim (j + 1) fun k => if k = i then j else 0) (mk E₁ E)
    (by convert unif_mk u') (by
      rintro (_ | k) n
      · exact ⟨0, rfl⟩
      · exact ⟨1, congrArg some (by_contra fun e => n (if_neg (Ne.symm e)))⟩)
  have e₂ : zt 𝒥 a T (fun o => o.elim 0 fun k => if k = i then 0 else j) (mk E₀ E) = zt 𝒥 a T (fun o => o.elim 0 fun k => if k = i then 0 else j) (mk E₁ E) :=
    𝒥.modp _ _ _ (unif_mk u) (unif_mk u') (by rintro (_ | k) l m n ω <;> simp [mk] at n ⊢)
  rw [e₂, show zt 𝒥 a T ![j + 1, j] ![E₁, (E · i)] = _ from (e₁.trans (congrArg₂ _ (funext fun x => by fin_cases x; exacts [rfl, if_pos rfl]) (funext fun x => by fin_cases x <;> rfl))).symm]
  refine Eq.trans (congrArg (𝒥.comb (mk E₁ E)) (funext ?_)) (𝒥.comb_add _ _ _ (unif_mk u'))
  rintro ⟨_ | k, x⟩
  · simp
  · by_cases e : k = i <;> simp [e] <;> congr <;> simp [e]
theorem test (hT : OneLevelFiltrationLaws W) (L : ZtLaws 𝒥 a T) (F : FzLaws W) {p j ν β β' : ℕ} (c : CompanionConfiguration β β') (t1 : 100 * (w + 1) ≤ t) (lq : Real.log q ≤ 2 * t) (tq : t ^ 10 ≤ q)
    (Tq : 2 * T ≤ q) (jw : j < w) (νq : ν < q) (νp : ν < p) (Jt : J ≤ t) (b₁ : q ^ (w + 2) ≤ β') (b₂ : t ^ 10 * (p * β') ≤ β) (lβ : Real.log β ≤ t ^ 2)
    (ln : ∀ E E', JetTheory.Unif (pair E E') → LineIntervalCondition (fun s => zt 𝒥 a T ![j + 1, j] ![fun ω => E ω + s * E' ω, E']) ν 1 (1 / 2)) :
    ∃ (z : W.M.F) (E₀ : NameSampleSpace → ZMod (q ^ w)) (U : Finset Name), nrm z ^ 2 = (j + 1 + J * j) * om a T ∧ (∀ i < J, dv ν p (c.B i).g z ≤ 1) ∧
      (j + 1) * om a T - 1 ≤ ip (FZ W c.X) z ∧ JetTheory.Unif E₀ ∧ Disjoint U (c.all J) ∧ pr (fun ω => E₀ ω ≠ JetTheory.rs _ (iv c.X) ω) ≤ (q : ℝ)⁻¹ ∧
      projLivesOn (c.I 0 ∪ U) z = z1 𝒥 a T (j + 1) E₀ ∧ ∀ i < J, ∃ E, JetTheory.Unif E ∧ pr (fun ω => E ω ≠ JetTheory.rs _ (iv (c.B i).Y) ω) ≤ (q : ℝ)⁻¹ ∧
        ip (z1 𝒥 a T j E) z = j * om a T := by
  have q2 := (Fact.out : q.Prime).two_le
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have t0 : 0 < t := by linarith
  have t10 : t ≤ t ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have m0 := Nat.pow_pos (n := w) (NeZero.pos q)
  have m1 : 2 * q ^ (w + 1) ≤ β' := le_trans (by rw [pow_succ' q (w + 1)]; gcongr) b₁
  have m2 : q ^ w ≤ q ^ (w + 1) := Nat.pow_le_pow_right (NeZero.pos q) w.le_succ
  have bb : β' ≤ β := by
    have : (1 : ℝ) * (1 * β') ≤ t ^ 10 * (p * β') := by gcongr; exacts [by linarith, by exact_mod_cast (show 1 ≤ p by omega)]
    exact_mod_cast (show (β' : ℝ) ≤ β by linarith)
  haveI : NeZero β := ⟨by omega⟩
  haveI : NeZero β' := ⟨by omega⟩
  obtain ⟨uX, uY, iXY⟩ := unif_pair_iff.1 (c.unif J (by omega) (by omega))
  have qq : ∀ n b : ℕ, (n : ℝ) ≤ t → β' ≤ b → (n : ℝ) * ((q ^ w : ℕ) / b) ≤ (q : ℝ)⁻¹ := fun n b h l => by
    have : (q : ℝ) ^ (w + 2) ≤ b := by exact_mod_cast b₁.trans l
    rw [← mul_div_assoc, div_le_iff₀ (lt_of_lt_of_le (by positivity) this), le_inv_mul_iff₀ (by positivity)]
    refine le_trans ?_ this
    rw [pow_succ', pow_succ', Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.trans (t10.trans tq)) (by positivity)) (by positivity)
  obtain ⟨E₀', a1, a2, a3⟩ := hats (β := fun _ : Unit => β) (q ^ w) (X := fun _ => c.X) (Z := fun _ => ()) (unif1 uX) (Vars.indep_const (unif1 uX).1) fun _ => by omega
  replace a1 := (unif_pi_iff.1 a1).1 ()
  obtain ⟨E₀, U, dU, u₀, -, h₀, f₀⟩ := hat_fresh (V := JetTheory.rs (q ^ w) (iv c.X)) (uX.1.comp fun x => ((x.val : ℤ) : ZMod (q ^ w))) a1 (Vars.indep_const a1.1) (c.all J)
  replace h₀ := h₀.trans ((a3 ()).trans (by simpa using qq 1 β (by push_cast; linarith) bb))
  obtain ⟨E', b1, -, b3⟩ := hats (β := fun _ : Fin J => β') (q ^ w) (X := fun i => (c.B i).Y) uY (Vars.indep_const uY.1) fun _ => by omega
  obtain ⟨E, U', dU', u₁, -, h₁, f₁⟩ := hat_fresh (V := c.lo J (q ^ w)) (uY.1.comp fun y i => (((y i).val : ℤ) : ZMod (q ^ w))) b1 (Vars.indep_const b1.1) (c.I 0 ∪ U)
  replace h₁ : ∀ i : Fin J, pr (fun ω => E ω i ≠ JetTheory.rs _ (iv (c.B i).Y) ω) ≤ (q : ℝ)⁻¹ := fun i =>
    (Vars.prob_mono₄ fun ω n e => n (congrFun e i)).trans (h₁.trans ((Vars.prob_mono₄ fun ω n => Function.ne_iff.1 n).trans ((parts_lemma120 _).trans
      ((Finset.sum_le_sum fun i _ => b3 i).trans (by simpa using qq J β' Jt le_rfl)))))
  have d₀ : DependsOn E₀ ((c.I 0 ∪ U : Finset Name) : Set Name) := dependsOn_funOf (dependsOn_pair (Z := pair (fun _ => ()) (JetTheory.rs (q ^ w) (iv c.X)))
    (fun _ _ e => Prod.ext rfl ((residue_eq_iff_val_mod_eq _ _ _).2 (by rw [c.dX e]))) (dependsOn_coordinateRestriction₃ U)) f₀
  have d₁ : DependsOn E (((Finset.univ.biUnion fun i : Fin J => c.I (i + 1)) ∪ U' : Finset Name) : Set Name) := dependsOn_funOf (dependsOn_pair (Z := pair (fun _ => ()) (c.lo J (q ^ w)))
    (fun _ _ e => Prod.ext rfl (funext fun i => (residue_eq_iff_val_mod_eq _ _ _).2 (by rw [c.companion_dependsOn i fun n h => e n (by simpa using ⟨i, h⟩)]))) (dependsOn_coordinateRestriction₃ U')) f₁
  have dd : Disjoint (c.I 0 ∪ U) ((Finset.univ.biUnion fun i : Fin J => c.I (i + 1)) ∪ U') := Finset.disjoint_union_right.2
    ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun i _ => Finset.disjoint_union_left.2 ⟨c.disj (by omega), (dU.mono_left (c.sub i.2)).symm⟩, dU'⟩
  have u := unif_pair_iff.2 ⟨u₀, u₁, indep_of_disjoint d₀ d₁ dd⟩
  have um : ∀ {E₁}, JetTheory.Unif (pair E₁ E) → @JetTheory.Unif _ (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _) fun ω o => mk E₁ E o ω := fun u => by convert unif_mk u
  have u1 : ∀ {E₁}, JetTheory.Unif (pair E₁ E) → ∀ o, JetTheory.Unif (mk E₁ E o) := fun u => (unif_pi_iff.1 (unif_mk u)).1
  have dw : ∀ o : Option (Fin J), (o.elim (j + 1) fun _ => j) ≤ w := by rintro (_ | _); exacts [jw, jw.le]
  have iq : (q : ℝ)⁻¹ ≤ t⁻¹ ^ 10 := by rw [inv_pow]; exact inv_anti₀ (by positivity) tq
  refine ⟨zt 𝒥 a T (fun o => o.elim (j + 1) fun _ => j) (mk E₀ E), E₀, U, ?_, fun i l => ?_, ?_, u₀, dU.symm, h₀, ?_, fun i l => ⟨_, u1 u (some ⟨i, l⟩), h₁ _, ?_⟩⟩
  · rw [← coneInner_self, L.gram _ _ _ a T (um u) (fun o => ⟨dw o, dw o⟩) Tq]; simp
  · have k : ∀ s : ℕ, s ≤ 2 * p → dist ((c.B i).g s • zt 𝒥 a T (fun o => o.elim (j + 1) fun _ => j) (mk E₀ E))
        (zt 𝒥 a T (fun o => o.elim (j + 1) fun _ => j) (mk (fun ω => E₀ ω + ((s : ℤ) : ZMod (q ^ w)) * E ω ⟨i, l⟩) E)) ≤ 1 / 4 := fun s sp => by
      have v := unif_sh u ⟨i, l⟩ ((s : ℤ) : ZMod (q ^ w))
      rw [L.eqv _ _ _ (um u), L.split _ (fun α => variableMap₂ ((c.B i).g s) (mk E₀ E α)) (@JetTheory.Unif.variableMap₃ _ (_) _ (um u) _), L.split _ _ (um v)]
      refine (lipschitz_dist_finsetBoxSum_le _ _ _).trans ((Finset.sum_le_sum fun o _ => hat_le L t1 lq _ ((u1 u o).variableMap₃ _) (u1 v o) ?_).trans ?_)
      · have p0 := pow_pos (inv_pos.2 t0) 10
        rcases o with _ | o
        · have r1 := (parts_lemma122 ((c.B i).g s) u₀.1 (uX.1.comp fun x => ((x.val : ℤ) : ZMod (q ^ w)))).trans_le h₀
          have r2 := JetTheory.prob_wrap_le (V := fun ω => s * iv (c.B i).Y ω) uX (iXY.mono (funOf_refl _) fun _ _ e => congrArg (fun y : ZMod β' => (s : ℤ) * (y.val : ℤ)) (congrFun e ⟨i, l⟩)) (m := 2 * (p * β')) fun ω => by
            have := ZMod.val_lt ((c.B i).Y ω)
            simp only [iv]; push_cast; rw [abs_of_nonneg (by positivity), ← mul_assoc]; gcongr; exact_mod_cast sp
          have r3 : 2 * ((p : ℝ) * β') / β ≤ 2 * t⁻¹ ^ 10 := by
            rw [mul_div_assoc, inv_pow]; gcongr
            rwa [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos β)), le_inv_mul_iff₀ (by positivity)]
          refine le_trans (Vars.prob_le_add₃ (B := fun ω => _ ∨ _) (C := fun ω => _ ∨ _) fun ω x y => ?_)
            ((add_le_add ((Vars.prob_le_add₃ fun _ x y => not_or.2 ⟨x, y⟩).trans (add_le_add r1 r2)) ((Vars.prob_le_add₃ fun _ x y => not_or.2 ⟨x, y⟩).trans (add_le_add h₀ (h₁ ⟨i, l⟩)))).trans (by linarith))
          simp only [not_or, not_not] at x y ⊢
          refine x.1.trans ((congrArg (fun x : ZMod β => ((x.val : ℤ) : ZMod (q ^ w))) (congrFun (c.shear_shifts_variable i s) ω)).trans ((congrArg Int.cast x.2).trans ?_))
          simp only [mk, Option.elim, y.1, y.2, JetTheory.rs, Int.cast_add, Int.cast_mul]
        · have r1 := (parts_lemma122 ((c.B i).g s) (u1 u (some o)).1 (uY.1.comp fun x => (((x o).val : ℤ) : ZMod (q ^ w)))).trans_le (h₁ o)
          refine le_trans (Vars.prob_le_add₃ fun ω x y => ?_) ((add_le_add r1 (h₁ o)).trans (by linarith))
          simp only [not_not] at x y ⊢
          exact x.trans ((congrArg (fun x : ZMod β' => ((x.val : ℤ) : ZMod (q ^ w))) (congrFun (c.shear_fixes_companion i s o) ω)).trans y.symm)
      · rw [Finset.sum_const, Finset.card_univ, card_option, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp; nlinarith
    simp only [fun s => line L j u ⟨i, l⟩ (unif_sh u ⟨i, l⟩ s)] at k
    have k0 := dist_vandermonde_inv_le_of_line hT q νq p (ln _ _ (unif2 u ⟨i, l⟩)) (zt 𝒥 a T (fun o => o.elim 0 fun k => if k = ⟨i, l⟩ then 0 else j) (mk E₀ E))
    have k1 := hT.ds_le _ _ _ fun s : Fin (ν + 1) => k s (by omega)
    have k2 := hT.ds_le _ _ _ fun s : Fin (ν + 1) => k (p + s) (by omega)
    rw [← (hT.op_iso _ (bij_inv (bijective_vandermonde_consecutive q νq 0)).1).1.dist_eq] at k1
    rw [← (hT.op_iso _ (bij_inv (bijective_vandermonde_consecutive q νq p)).1).1.dist_eq, dist_comm] at k2
    exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three k1 k0 k2).trans (by norm_num))
  · rw [L.split _ _ (um u)]
    refine le_trans ?_ (inner_finsetBoxSum _ _ _)
    rw [Fintype.sum_option, ← Nat.cast_add_one]
    refine (mass L F c.l t1 lq tq Tq jw (by omega) lβ u₀ h₀).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_))
    exact (𝒥.pos _ _ _ _ (u1 u (some i)) uX.1 ⟨(F.nrm _ uX.1).2.2.2.1, (F.nrm _ uX.1).2.2.1⟩).trans_eq (coneInner_comm _ _)
  · have g₀ : FunOf E₀ (CoordinateRestriction₂ (c.I 0 ∪ U)) := fun _ _ e => d₀ fun n h => congrFun e ⟨n, h⟩
    rw [projLivesOn_eq_proj dd (dependsOn_coordinateRestriction₃ _) d₁ ((L.nrm_le _ _ (um u)).2.2.1.2.mono fun _ _ e => funext (by
      rintro (_ | i); exacts [g₀ _ _ (Prod.ext_iff.1 e).1, congrFun (Prod.ext_iff.1 e).2 i])),
      L.proj _ _ (· = none) _ (um u) (by rintro _ rfl; exact g₀) ((indep_of_disjoint d₁ (dependsOn_coordinateRestriction₃ _) dd.symm).mono (fun _ _ e => funext (by
        rintro ⟨_ | i, n⟩; exacts [(n rfl).elim, congrFun e i])) (funOf_refl _)), z1_eq L (um u) none, if_pos rfl]
    exacts [rfl, fun _ n => by simp [n]]
  · have := z1_eq L (um u) (some ⟨i, l⟩) (d := fun o => if o = some ⟨i, l⟩ then j else 0) fun _ n => if_neg n
    rw [if_pos rfl] at this
    rw [← this, L.gram _ _ _ a T (um u) (fun o => ⟨by split_ifs <;> omega, dw o⟩) Tq, Finset.sum_eq_single (some ⟨i, l⟩) (fun _ _ n => by simp [n]) (by simp)]
    simp
end Sh
end JetModuleSystems.U
