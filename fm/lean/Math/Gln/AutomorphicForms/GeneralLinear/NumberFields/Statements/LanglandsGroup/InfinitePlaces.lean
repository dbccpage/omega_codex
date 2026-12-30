import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Correspondence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Shifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.ExponentsAtInfinity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix Complex
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic tx)
open GeneralLinearForms.Twisted (eW IsArch)
open Automorphic (IsChar isChar_iff)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas

theorem conj_of_trace {Γ : Type} [_root_.Group Γ] {d : ℕ} (ρ ρ' : Γ →* ComplexUnitaryGroup₂ d) (h : ∀ z, (ρ z).val.trace = (ρ' z).val.trace) : ∃ U, ∀ z, ρ' z = U * ρ z * U⁻¹ := by
  let Q := (ρ.prod ρ').range
  obtain ⟨B, hB⟩ := Unique.CharP.conj_of_tr (G := (Unique.Cpt.mk (ComplexUnitaryGroup₂ d × ComplexUnitaryGroup₂ d)).sub Q.topologicalClosure isClosed_closure)
    ((ContinuousMonoidHom.fst (ComplexUnitaryGroup₂ d) (ComplexUnitaryGroup₂ d)).comp (Unique.incl _)) ((ContinuousMonoidHom.snd (ComplexUnitaryGroup₂ d) (ComplexUnitaryGroup₂ d)).comp (Unique.incl _))
    (funext fun p => closure_minimal (t := {p : ComplexUnitaryGroup₂ d × ComplexUnitaryGroup₂ d | p.1.val.trace = p.2.val.trace}) (by rintro _ ⟨z, rfl⟩; exact h z)
      (isClosed_eq (Continuous.matrix_trace (by fun_prop)) (Continuous.matrix_trace (by fun_prop))) p.2)
  exact ⟨B, fun z => hB ⟨_, Q.le_topologicalClosure ⟨z, rfl⟩⟩⟩

theorem conjugate (W : CommonWitness) (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar) (P : Isobaric K) (d : ℕ) (ρ ρ' : UnitaryRep (W.L.sub ε) d) :
    W.L.IsParameter ε P ρ → W.L.IsParameter ε P ρ' → ∃ U, ∀ z, ρ' z = U * ρ z * U⁻¹ :=
  fun a b => conj_of_trace ρ.toMonoidHom ρ'.toMonoidHom fun z => (a z).symm.trans (b z)

theorem number (ζ : ℂ) : IsNumber (eW ζ) (exp ζ) := rfl
theorem of_number {w ζ} (e : IsNumber w (exp ζ)) : w = eW ζ := Subtype.ext (Units.ext e)
theorem phase_iff (w : WeilReal) : phase w ≠ 0 ↔ ∃ ζ, w = eW ζ := Twisted.s_weil.1 w
theorem inf_pow (L : Langlands) (ζ : ℂ) (k : ℕ) : L.inf (eW ζ) ^ k = L.inf (eW (k * ζ)) := (map_pow L.inf _ _).symm.trans (congrArg L.inf (GoodFieldModel.Infty.eW_pow_eq_eW_mul ζ k))
theorem torusTrace_eq_sum (l : Multiset ℂ) (ζ : ℂ) : tx l ζ = (l.map (torus ζ)).sum := congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => torus_eq ζ z)

theorem finiteImage (W : CommonWitness) (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar) (d : ℕ) (ρ : UnitaryRep (W.L.sub ε) d) :
    (Set.range ρ).Finite ↔ ∀ (x : W.L.Z) (w : WeilReal) (z : W.L.sub ε), phase w ≠ 0 → x * z.val * x⁻¹ = W.L.inf w → ρ z = 1 := by
  refine ⟨fun f x w z n e => ?_, fun k => ?_⟩
  · obtain ⟨ζ, rfl⟩ := (phase_iff w).1 n
    have : Finite ρ.toMonoidHom.range := f
    have c := Nat.card_pos (α := ρ.toMonoidHom.range)
    have g (η) : W.L.gal (W.L.inf (eW η)) = 1 := AlgEquiv.ext fun a => W.L.complex.injective ((W.L.gal_inf _ a).trans (ite_eq_right ((phase_iff _).2 ⟨η, rfl⟩)))
    have m (η) : x⁻¹ * W.L.inf (eW η) * x ∈ W.L.sub ε := by
      show W.L.gal _ ∈ (⨅ a, MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε a))
      rw [map_mul, map_mul, g, mul_one, ← map_mul, inv_mul_cancel, map_one]
      exact one_mem _
    have : z = (⟨_, m (ζ / Nat.card ρ.toMonoidHom.range)⟩ : W.L.sub ε) ^ Nat.card ρ.toMonoidHom.range := Subtype.ext (by
      have := conj_pow (a := x⁻¹) (b := W.L.inf (eW (ζ / Nat.card ρ.toMonoidHom.range))) (i := Nat.card ρ.toMonoidHom.range)
      rw [inv_inv, inf_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 c.ne'), ← e] at this
      exact Eq.trans (by group) this.symm)
    rw [this, map_pow]
    exact congrArg Subtype.val (pow_card_eq_one' (G := ρ.toMonoidHom.range) (x := ⟨_, _, rfl⟩))
  · obtain ⟨y, h⟩ := GoodField₂.Group.ex W.toScene ε
    refine (W.extra.finite F d (GoodField₂.Group.back h ρ) fun x ζ u e => k (x * y⁻¹) (eW ζ) _ ((phase_iff _).2 ⟨ζ, rfl⟩) ?_).subset ?_
    · show x * y⁻¹ * (y * u.1 * y⁻¹) * (x * y⁻¹)⁻¹ = W.P.ι (eW ζ)
      rw [e]; group
    · rintro _ ⟨z, rfl⟩
      exact ⟨GoodField₂.Group.iso h z, congrArg ρ ((GoodField₂.Group.iso h).symm_apply_apply z)⟩

theorem comp_onto {K : Type} [Field K] [NumberField K] (c : Qbar →+* ℂ) : Function.Surjective (c.comp : (K →+* Qbar) → K →+* ℂ) :=
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => RingHom.ext fun a => c.injective (RingHom.congr_fun h a), by rw [Embeddings.card, Embeddings.card]⟩).2

theorem isCharacter_real {d : ℕ} {f : WeilReal → ℂ} : IsCharacter d f ↔ IsChar (G := Twisted.RealWeilGroup) d f :=
  ⟨fun ⟨ρ, h⟩ => isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, h⟩, fun h => have ⟨ρ, c, h⟩ := isChar_iff.1 h; ⟨⟨ρ, c⟩, h⟩⟩

theorem hasShifts {χ μ} (h : HasShifts χ μ) : FiniteCoverTheory.HasShifts χ μ := by
  induction h with
  | even β => exact .one β
  | odd β => exact .sign β
  | induced β k => exact .induced β k
  | zero => exact .zero
  | add _ _ a b => exact a.add b

theorem shifts {K : Type} [Field K] [NumberField K] {P : Isobaric K} {μ T Λ} (h : IsCompletion P μ T Λ) {γ : Sys K} (e : Local.lr γ = P.roots) : Twisted.Shifts γ μ := by
  obtain ⟨k, -, fe⟩ := h.equation
  refine ⟨h.shifts.2, T, P.level, _, Λ, ?_, ?_, h.entire.1, fe, h.zeros, e ▸ h.euler⟩
  · exact mul_pos (pow_pos (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))) _)
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => pow_pos (one_pos.trans (Places.one_lt_q v)) _)
  · generalize I ^ (k - P.rank * InfinitePlace.nrComplexPlaces K) * (∏ᶠ v, P.rootNumber v) = c at fe
    have a := congrArg norm (fe 0)
    have b := congrArg norm (fe 1)
    have n : ‖Λ 0‖ ≠ 0 := fun z => by simpa using h.zeros 0 (norm_eq_zero.1 z)
    simp only [map_zero, map_one, sub_zero, sub_self, norm_mul, norm_conj] at a b
    rw [b, ← mul_assoc] at a
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((sq _).trans (mul_right_cancel₀ n (a.symm.trans (one_mul _).symm)))

theorem torus_weight (ζ : ℂ) {h a : ℕ} (l : h ≤ a) : (‖exp ζ‖ : ℂ) ^ a * torus ζ ((h : ℂ) - (a : ℂ) / 2) = exp ζ ^ h * conj (exp ζ) ^ (a - h) := by
  rw [norm_exp, ofReal_exp, torus, ← exp_conj, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, Nat.cast_sub l, re_eq_add_conj]
  congr 1
  simp only [map_sub, map_div₀, map_natCast, map_ofNat]
  ring

variable (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K)
include g

theorem eigenvalues (ε : K →+* Qbar) (P : Isobaric K) (d : ℕ) (ρ : UnitaryRep (W.L.sub ε) d) (x : W.L.Z) (w ζ) (z : W.L.sub ε) : W.L.IsParameter ε P ρ → IsNumber w (exp ζ) →
    x * z.val * x⁻¹ = W.L.inf w → unitaryMatrixEigenvalues (ρ z) = (P.exponents (W.L.complex.comp (move W.L x ε))).map (torus ζ) := fun h n e => by
  obtain rfl := of_number n
  refine (GoodFieldModel.Infty.roots_eq _ _ ζ fun k => ?_).trans (Multiset.map_congr rfl fun z _ => torus_eq ζ z)
  rw [torusTrace_eq_sum, ← exponents W _ (.inl g) _ _ (number _), ← inf_pow, ← e, conj_pow, moved W _ (.inl g), ← map_pow]
  exact (h (z ^ k)).symm

theorem weights (P : Isobaric K) (a : ℕ) : (∀ ε : K →+* Qbar, ∃ h : Fin P.rank → ℕ, (∀ i, h i ≤ a) ∧ ∀ w u, IsNumber w u →
    (‖u‖ : ℂ) ^ a * W.L.χ ε P (W.L.inf w) = ∑ i, u ^ h i * conj u ^ (a - h i)) ↔ ∀ τ, ∀ z ∈ P.exponents τ, ∃ h : ℕ, h ≤ a ∧ z = (h : ℂ) - (a : ℂ) / 2 := by
  refine ⟨fun k τ z m => ?_, fun k ε => ?_⟩
  · obtain ⟨ε, rfl⟩ := comp_onto W.L.complex τ
    obtain ⟨h, l, k⟩ := k ε
    have : P.exponents (W.L.complex.comp ε) = Finset.univ.val.map fun i => (h i : ℂ) - (a : ℂ) / 2 := LanglandsGroupStatements.s_ex.auxiliaryMapInjective (funext fun ζ => by
      refine mul_left_cancel₀ (pow_ne_zero a (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (exp_ne_zero ζ)))) ?_
      rw [torusTrace_eq_sum, ← exponents W _ (.inl g) _ _ (number _), k _ _ (number _), torusTrace_eq_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact Finset.sum_congr rfl fun i _ => (torus_weight ζ (l i)).symm)
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (this ▸ m)
    exact ⟨_, l i, rfl⟩
  · have ex := exponents (P := P) W ε (.inl g)
    replace k := k (W.L.complex.comp ε)
    obtain ⟨ρ, r⟩ := parameter (P := P) W ε (.inl g)
    have c := ex 1 0 (by simp [IsNumber])
    rw [map_one, show W.L.χ ε P 1 = _ from r 1] at c
    generalize P.exponents (W.L.complex.comp ε) = l at *
    replace c : P.rank = l.card := by simpa [show torus 0 = fun _ => 1 from funext fun z => by simp [torus]] using c
    clear r ρ
    rw [c]
    obtain ⟨l, rfl⟩ : ∃ m : List ℂ, ↑m = l := ⟨_, l.coe_toList⟩
    choose h l' e using fun i : Fin l.length => k (l.get i) (List.get_mem l i)
    refine ⟨h, l', fun w u n => ?_⟩
    have : u ≠ 0 := fun z => w.1.ne_zero (n.trans (by simp [z]))
    obtain ⟨ζ, rfl⟩ : ∃ ζ, exp ζ = u := ⟨_, exp_log this⟩
    rw [ex w ζ n, ← Multiset.sum_map_mul_left]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (congrArg (fun z => (‖exp ζ‖ : ℂ) ^ a * torus ζ z) (e i)).trans (torus_weight ζ (l' i)))
    exact (Fin.sum_univ_fun_getElem l fun z => (‖exp ζ‖ : ℂ) ^ a * torus ζ z).symm

theorem isArchimedean : IsArchimedean fun τ (P : Isobaric K) => W.A τ P.roots := by
  have a := (W.loc K g).parameters.2.2.2
  refine ⟨fun τ P r => isCharacter_real.2 (rank P ▸ a.char τ _ _ (has P) r), fun τ P w r o => a.off τ _ w (wa P) r o, fun τ P w ζ n => ?_, fun P => ?_, fun τ P η _ _ => ?_⟩
  · obtain rfl := of_number n
    exact (a.inf τ _ _ ζ (wa P) (hl P)).trans (torusTrace_eq_sum _ _)
  · obtain ⟨μ, T, Λ, h, u⟩ := (W.allGoodFieldProperties K g).completed P
    obtain ⟨μ', s, s'⟩ := a.gamma _ (wa P)
    exact ⟨μ, T, Λ, h, u _ s' ▸ Places.hasShifts s⟩
  · obtain ⟨ε, rfl⟩ := comp_onto W.L.complex τ
    funext w
    have := congrFun ((W.laws K g).transfers.ring ε P {η}).2.1 (W.L.inf w)
    exact ((W.compatibility_of_good K g).inf ε _ w).symm.trans (this.trans (congrArg₂ (· * ·) ((W.compatibility_of_good K g).inf ε _ w) ((W.compatibility_of_good K g).inf ε _ w)))

omit W in
theorem isArch [Footing] {A} (a : IsArchimedean (K := K) A) : IsArch fun τ γ => A τ (ofRoots γ) := by
  have su := (GoodField₂.formProperties_of_good g).sum
  refine ⟨fun τ Y γ h r => ?_, fun τ γ w _ r o => a.off τ _ w r o, fun τ γ l ζ w h => ?_, fun γ w => ?_, fun τ γ κ w c => ?_⟩
  · rw [(su.max _ _ _ h (su.ex γ ((api K).sat _ _ h).1)).2.1]
    exact isCharacter_real.1 (a.real τ _ r)
  · rw [← (Main.Top.exact_transfers_aux_one K).1 _ _ _ _ (hl _) h (su.ex γ w), torusTrace_eq_sum]
    exact a.exponents τ _ _ ζ (number ζ)
  · obtain ⟨μ, T, Λ, h, s⟩ := a.gamma (ofRoots γ)
    obtain ⟨Y, hY, -⟩ := (api K).full γ w
    exact ⟨μ, hasShifts s, shifts h (su.max _ _ _ hY (su.ex γ w)).2.2.1⟩
  · have := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨f, hf⟩ := id c
    replace hf (v) := hf v (by simp)
    obtain ⟨η, s, -⟩ := (s_form K).ex f (.of_forall fun v => ⟨_, hf v⟩)
    have e (v) := (((s_form K).max η).2.2 _ s).1 v _ (hf v)
    have r : η.roots = SatakeSystemBackground.ch κ := funext fun v => (sat_of (e v)).2
    have o : ofRoots (SatakeSystemBackground.ch κ) = {η} := su.foundations.unique _ _ (by
      rw [← r, ← Sum.roots_single]; exact su.ex _ (wa _))
    have t : ofRoots (SatakeSystemBackground.tw γ κ) = tensor (ofRoots γ) {η} := by
      have : SatakeSystemBackground.tw γ κ =ᶠ[cofinite] fun v => SatakeSystemBackground.ten ((ofRoots γ).roots v) (Isobaric.roots {η} v) := by
        filter_upwards [su.ex γ w] with v h
        rw [h, Sum.roots_single, r]
        simp [SatakeSystemBackground.tw, SatakeSystemBackground.ten, SatakeSystemBackground.ch, Multiset.bind_singleton]
      exact congrArg Classical.epsilon (funext fun P => propext ⟨fun h => h.trans this, fun h => h.trans this.symm⟩)
    show A τ _ = A τ _ * A τ _
    rw [t, o]
    exact a.twist τ _ η (e (Classical.arbitrary _)).1.symm fun v => (sat_of (e v)).1

theorem infinite [Footing] : (∃ A, IsArchimedean (K := K) A) ∧ ∀ A, IsArchimedean A → ∀ (ε : K →+* Qbar) P w, A (W.L.complex.comp ε) P w = W.L.χ ε P (W.L.inf w) := by
  refine ⟨⟨_, isArchimedean W K g⟩, fun A a ε P w => ?_⟩
  have su := (GoodField₂.formProperties_of_good g).sum
  have := Twisted.archimedeanParameterUniqueness_holds Twisted.s_weil Twisted.s_shifts api K _ _ (isArch K g a) (W.loc K g).parameters.2.2.2 (W.L.complex.comp ε) _ (wa P)
  beta_reduce at this
  rw [su.foundations.unique _ _ (su.ex _ (wa P))] at this
  exact (congrFun this w).trans ((W.compatibility_of_good K g).inf ε P w).symm

end GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
