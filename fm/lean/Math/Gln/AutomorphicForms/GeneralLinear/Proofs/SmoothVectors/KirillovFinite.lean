import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovFiniteLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.KirillovFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors

theorem main : NumberFieldPlaces.St_q1 → St_bas → St_box → St_cmp → St_psi → St_mat → St_co1 → St_co2 → AllRightTranslationProperties → St_kf := by
  intro _ hb hx hc hp hm h1 h2 _ l
  induction l with
  | zero =>
    refine ⟨1, one_pos, fun k k' _ _ _ _ _ _ _ m n X h S M D _ _ _ hM _ _ => ⟨1, ⟨Unit, inferInstance, 1, 1, ?_, by simp,
      fun _ => ⟨map_one _, fun _ _ => map_one _, ((hm _ n).zs 0).1.1, fun a b w => ?_⟩⟩, fun φ _ lv => ⟨(pow_one M).symm ▸ lv,
      fun _ _ => rfl, fun g _ _ e => .inr ⟨g, 1, ((hm _ m).z0 g).1.2 e, near_one _ _, (mul_one g).symm, by simp⟩⟩⟩⟩
    · exact (RtH (k := k') (n := n)).map_one.symm.trans (by simp [RtH])
    · rw [map_mul, norm_mul, pow_one]
      exact mul_le_one₀ (iι hb _ hM.2.1 w) (norm_nonneg _) (by simpa [Matrix.one_apply, apply_ite (pv w)] using matrixBound_one_one (v := w) a b)
  | succ l ih =>
  obtain ⟨e, e0, ih⟩ := ih
  refine ⟨3 * e + 2, by omega, fun k k' _ _ _ _ _ _ _ m n X h S M D lm ln hD hM lt hθ => ?_⟩
  obtain ⟨T, mT, hT⟩ := ih k k' m n X h S M D (by omega) (by omega) hD hM lt hθ
  have A := hb k
  have C := hc k' n
  have Q := hm (Ad k') n
  obtain ⟨ψ1, ψ2, -, -, ψ3⟩ := hp k
  have iM : ∀ j : ℕ, IsIntegralAdele₂ (M ^ j).val := fun j v => by simpa using pow_le_one₀ (norm_nonneg _) (hM.2.1 v)
  obtain ⟨Λ, Λ', hΛ, hΛ', _⟩ := lat A hx S (l + 1) (D * (M ^ (2 * e + 1))⁻¹).val
  have := Fintype.ofFinite (Λ ⧸ Λ')
  let u : Λ → Fin (l + 1) → Ad k := fun o => (D * (M ^ e)⁻¹).val • o.1
  let c : Λ → G k' n := fun o => RankinSelbergDefinitions.col (l + 1) fun i => algebraMap k' _ X.θ * X.ι (u o i)
  let f : Λ → AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n := fun o => conj (psi (lastEntry (u o))) • RightTranslationOperator₂ (c o)
  have ca : ∀ o o', c (o + o') = c o * c o' := fun o o' => Eq.trans (congrArg (RankinSelbergDefinitions.col (l + 1)) (funext fun i => by
    simp only [u, AddSubgroup.coe_add, smul_add, Pi.add_apply, map_add, mul_add])) (Q.col _ _ _).2.1
  have ci : ∀ o, (c o)⁻¹ = c (-o) := fun o => inv_eq_of_mul_eq_one_right (by
    rw [← ca, add_neg_cancel]; exact left_eq_mul.1 (by rw [← ca 0, add_zero]))
  have fa : ∀ o o', f (o + o') = f o * f o' := fun o o' => by
    simp only [f, ca, u, lst_eq_apply_last₂, AddSubgroup.coe_add, smul_add, Pi.add_apply, ψ1, map_mul, smul_mul_smul_comm]
    exact congrArg _ (RtH.map_mul _ _)
  have c1 : ∀ o, glInfiniteComponent (c o) = 1 := fun o => col_one _ _ fun i => by
    simp only [u, Pi.smul_apply, smul_eq_mul, map_mul, X.inf, norm_le_zero_iff.1 ((hΛ _).1 o.2 i).1.1, map_zero, mul_zero]
  have c2 : ∀ o, IsTrivialOff (placesOver₉ k' (S : Set (Pl k))) (c o) := fun o w a => col_one _ _ fun i => by
    simp only [u, Pi.smul_apply, smul_eq_mul, map_mul, X.fin w _ rfl, ((hΛ _).1 o.2 i).2 _ a, map_zero, mul_zero]
  have c3 : ∀ o (N : (Ad k)ˣ) w, (∀ i, IsIntegralAdele₂ ((N * M ^ (e + 1))⁻¹.val * o.1 i)) → mb ((gv w (c o)).val - 1) ‖pv w (X.ι N.val)‖ :=
    fun o N w a => if b : w ∈ placesOver₉ k' (S : Set (Pl k)) then col_sub_one_entries_bounded (norm_nonneg _) fun i => by
      rw [show u o i = (M * D).val * ((N * M ^ (e + 1))⁻¹.val * o.1 i) * N.val by
        rw [mul_right_comm, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, g1]; rfl,
        map_mul X.ι, map_mul X.ι, ← mul_assoc, ← mul_assoc, map_mul, map_mul, norm_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hθ w b) (norm_nonneg _) (iι hb _ (a i) w))
    else fun x y => by rw [c2 o w b, Units.val_one, sub_self]; exact norm_zero.trans_le (norm_nonneg _)
  have ρ0 : ∀ w, 0 < ‖pv w (X.ι M.val)‖ := fun w => norm_pos_iff.2 ((M.isUnit.map _).map _).ne_zero
  have ρ1 := iι hb X.toExt hM.2.1
  have c4 : ∀ o w, mb (gv w (c o)).val (‖pv w (X.ι M.val)‖ ^ (e + 1))⁻¹ := fun o w => by
    have := c3 o (M ^ (e + 1))⁻¹ w fun i => by simpa using ((hΛ _).1 o.2 i).1.2
    rw [show pv w (X.ι _) = _ from map_units_inv ((pv w).comp X.ι) _, norm_inv, Units.val_pow_eq_pow_val, map_pow, norm_pow] at this
    exact sub_add_cancel (gv w (c o)).val 1 ▸ this.add (matrixBound_one_one.mono ((one_le_inv₀ (pow_pos (ρ0 w) _)).2 (pow_le_one₀ (ρ0 w).le (ρ1 w))))
  have c5 : ∀ o w, mb (gv w (c o)⁻¹).val (‖pv w (X.ι M.val)‖ ^ (e + 1))⁻¹ := fun o w => by rw [ci]; exact c4 _ w
  let T' := (Fintype.card (Λ ⧸ Λ') : ℂ)⁻¹ • ∑ j : Λ ⧸ Λ', f j.out
  have mT' : Mean X.toExt S (M ^ (3 * e + 2)) (T' * T) := mean_step Q ρ0 ρ1 mT (I := Λ ⧸ Λ') (c := fun j => c j.out)
    (b := fun j => conj (psi (lastEntry (u j.out)))) (fun j => (norm_conj _).trans (ψ2 _)) fun j => ⟨c1 _, c2 _, (Q.col _ _ 0).1.1, c5 _⟩
  refine ⟨_, mT', fun φ iφ lv => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hT φ iφ lv
  have i1 := mean_inv mT iφ
  have i2 := mean_inv mT' iφ
  rw [ContinuousLinearMap.mul_apply] at i2 ⊢
  generalize T φ = w at *
  have fq : ∀ o, f (QuotientAddGroup.mk (s := Λ') o).out w = f o w := fun o => by
    obtain ⟨⟨o', a⟩, b⟩ := QuotientAddGroup.mk_out_eq_add Λ' o
    have d : ∀ o' ∈ Λ', ∀ i, IsIntegralAdele₂ ((M ^ e * M ^ (e + 1))⁻¹.val * o'.1 i) := fun o' a i => by
      simpa only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, ← pow_add, two_mul, add_assoc] using im hD.2.1 ((hΛ' _).1 a i)
    rw [b, fa, ContinuousLinearMap.mul_apply, show f o' w = w from ?_]
    rw [ContinuousLinearMap.smul_apply, show RightTranslationOperator₂ (c o') w = w from BoundedContinuousFunction.ext fun x => b1 _ x (near_of C
      (iι hb _ (iM e)) (c1 _) (c2 _) fun v => ⟨c3 _ _ v (d _ a), by rw [ci]; exact c3 _ _ v (d _ (neg_mem a))⟩), lst_eq_apply_last₂, ψ3 _ (by
        convert im (iM (e + 1)) ((hΛ' _).1 a (.last l)) using 1
        rw [← mul_assoc, ← Units.val_mul, g2]; rfl)]
    simp [u, ee, norm_le_zero_iff.1 ((hΛ _).1 o'.2 _).1.1]
  have fT : ∀ o, f o (T' w) = T' w := fun o => by
    simp only [T', ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (.addLeft (QuotientAddGroup.mk o)) _ _ fun j => ?_)
    rw [← ContinuousLinearMap.mul_apply, ← fa, ← fq, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']; rfl
  obtain ⟨W, -, hW⟩ := (h1 k' n X.c).clm 0
  obtain ⟨eqv, rt', ju, key⟩ := keys hc hp hm h1 h2 X h lm ln hW
  replace key : ∀ F z a x o, _ → _ → _ → W (f o F) _ = _ := fun F z a x o iF hz (hx : Off (S : Set (Pl k)) x) =>
    key F z a x (u o) iF hz (off_comm C hx (c1 o) (c2 o))
  have mn : ∀ g, (∀ o, W (f o w) g = W w g) → W (T' w) g = W w g := fun g a => by
    simp [T', ContinuousLinearMap.sum_apply, a]
  simp only [← hW] at b2 b3 ⊢
  refine ⟨lev_step b1 (I := Λ ⧸ Λ') (c := fun j => c j.out) (b := fun j => conj (psi (lastEntry (u j.out)))) fun j y hy =>
    near_conj₂ C (iι hb _ (iM e)) hy fun v => ⟨c4 j.out v, c5 _ v, le_of_eq ?_⟩,
    fun x hx => (mn x fun o => by
    simpa [ψ3 0 (by simp [IsIntegralAdele₂]), ee] using key w 1 1 x o i1 ((hm _ m).zs 0).1.1 hx).trans (b2 x hx),
    fun g q1 q2 q3 => or_iff_not_imp_left.2 fun ne => ?_⟩
  · have := (ρ0 v).ne'
    simp only [Ext.ιu, map_pow, Units.val_pow_eq_pow_val, norm_pow, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    field_simp
    ring
  obtain ⟨z, a, z1, rfl⟩ := ((hm _ m).qz _ lm g).1 q3
  push Not at ne
  obtain ⟨x₀, x1, x2⟩ := ne
  have p1 := fun o => (mul_eq_right₀ x2).1 ((key _ z a x₀ o i2 z1.1 x1).symm.trans (by rw [fT]))
  have p2 := fun x hx => mn _ fun o => (key w z a x o i1 z1.1 hx).trans (by rw [p1, one_mul])
  obtain ⟨s, s1, s2⟩ := clear A (hc k m) (iM e) (fun v b => by simpa using pow_lt_one₀ (norm_nonneg _) (lt v b) e0.ne')
    ⟨l, lm⟩ q1 q2 q3 fun v b j d => by
      have := cong A hD (fun o a => p1 ⟨o, (hΛ o).2 a⟩) b ⟨j, Nat.lt_succ_of_le d⟩
      rwa [Pi.sub_apply, ent (hm _ m) lm z1, ent (hm _ m) lm ((hm _ m).zs _).1, map_one, mul_one] at this
  have js := near_j hb hc hm X.toExt h (iM e) s1
  have p3 : ∀ y x, Off (S : Set (Pl k)) x → W w (X.j h (y * s) * x) = W w (X.j h y * x) := fun y x hx => by
    rw [map_mul (X.j h), mul_assoc, ← off_comm C hx (infinite_component_eq_one_of_near_zero js) js.2.1, ← mul_assoc, ← rt',
      show RightTranslationOperator₂ _ w = w from BoundedContinuousFunction.ext fun x => b1 _ x js]
  generalize z * up lm a = g at *
  obtain b | ⟨y, t, t1, t2, t3, t4⟩ := b3 _ (by simp [q1, infinite_component_eq_one_of_near_zero s1]) (fun v b => by simp [q2 v b, s1.2.1 v b]) s2
  · exact (x2 (by rw [p2 _ x1, ← b _ x1, ← p3 (g * s⁻¹) _ x1, inv_mul_cancel_right])).elim
  obtain rfl := (mul_inv_eq_iff_eq_mul.1 t3).trans (mul_assoc _ _ _)
  refine ⟨y, t * s, t1, near_mul (hc k m) t2 ⟨s1.1, s1.2.1, fun v => ⟨(s1.2.2 v).1, fun i j => ((s1.2.2 v).2 i j).trans (by
    simpa using pow_le_of_le_one (norm_nonneg _) (hM.2.1 v) e0.ne')⟩⟩, rfl, fun x hx => ?_⟩
  have := p2 x hx
  rw [map_mul (X.j h), mul_assoc, eqv _ _ _ i1 (ju t1), eqv _ _ _ i2 (ju t1), mul_right_inj' (norm_ne_zero_iff.1 (by simp [(hp k').2.1]))] at this
  rw [this, p3 _ _ hx, t4 x hx]

end GeneralLinearForms.Proofs₂.KirillovFinitePlaces
