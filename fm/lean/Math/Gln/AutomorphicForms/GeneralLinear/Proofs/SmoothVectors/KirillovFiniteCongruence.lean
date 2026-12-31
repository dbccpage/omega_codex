import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.KirillovFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}
theorem near_of (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {N : (Ad k)ˣ} {y : G k n} (i : IsIntegralAdele₂ N.val) (h1 : glInfiniteComponent y = 1) (h2 : IsTrivialOff S y)
    (h : ∀ v, mb ((gv v y).val - 1) ‖pv v N.val‖ ∧ mb ((gv v y⁻¹).val - 1) ‖pv v N.val‖) : Near S 0 N y :=
  ⟨by simp [h1], h2, fun v => ⟨(C.ko v _).2 fun a b => ⟨sub_add_cancel (gv v y).val 1 ▸ ((h v).1.mono (i v)).add matrixBound_one_one a b,
    show ‖(gv v y⁻¹).val a b‖ ≤ 1 from sub_add_cancel (gv v y⁻¹).val 1 ▸ ((h v).2.mono (i v)).add matrixBound_one_one a b⟩, (h v).1⟩⟩
theorem near_conj₂ (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {N N' : (Ad k)ˣ} {x c : G k n} (i : IsIntegralAdele₂ N.val) (h : Near S 0 N' x) {t : Pl k → ℝ}
    (hc : ∀ v, mb (gv v c).val (t v) ∧ mb (gv v c⁻¹).val (t v) ∧ t v * ‖pv v N'.val‖ * t v ≤ ‖pv v N.val‖) :
    Near S 0 N (c⁻¹ * x * c) := by
  have : ∀ {x : G k n}, Near S 0 N' x → ∀ v, mb ((gv v (c⁻¹ * x * c)).val - 1) ‖pv v N.val‖ := fun {x} h v => by
    rw [show (gv v (c⁻¹ * x * c)).val - 1 = (gv v c⁻¹).val * ((gv v x).val - 1) * (gv v c).val by
      rw [mul_sub, sub_mul, mul_one, ← Units.val_mul (gv v c⁻¹) (gv v c), ← map_mul, inv_mul_cancel, map_one, map_mul, map_mul]; rfl]
    exact (((hc v).2.1.mul (h.2.2 v).2).mul (hc v).1).mono (hc v).2.2
  exact near_of C i (by simp [infinite_component_eq_one_of_near_zero h]) (fun v e => by simp [h.2.1 v e]) fun v => ⟨this h v, by
    rw [show (c⁻¹ * x * c)⁻¹ = c⁻¹ * x⁻¹ * c by group]; exact this (near_inv C h) v⟩
theorem nι (hb : St_bas) (X : Ext k k') (w : Pl k') {x y : Ad k} (h : ‖pv (w.under (𝓞 k)) x‖ ≤ ‖pv (w.under (𝓞 k)) y‖) :
    ‖pv w (X.ι x)‖ ≤ ‖pv w (X.ι y)‖ := by
  rw [(((hb k').nrm w _).2.2 _).1, X.fin w _ rfl, X.fin w _ rfl, X.val, X.val]
  exact pow_le_pow_left' ((((hb k).nrm _ _).2.2 _).1.1 h) _
theorem iι (hb : St_bas) (X : Ext k k') {x : Ad k} (h : IsIntegralAdele₂ x) : IsIntegralAdele₂ (X.ι x) := fun w => by
  simpa using nι hb X w (y := 1) (by simpa using h _)
theorem near_j (hb : St_bas) (hc : St_cmp) (hm : St_mat) (X : Ext k k') (h : m ≤ n) {S : Set (Pl k)} {N : (Ad k)ˣ} {s : G k m}
    (i : IsIntegralAdele₂ N.val) (hs : Near S 0 N s) : Near (placesOver₉ k' S) 0 (X.ιu N) (X.j h s) := by
  have : ∀ {s : G k m}, Near S 0 N s → ∀ w, mb ((gv w (X.j h s)).val - 1) ‖pv w (X.ι N.val)‖ := fun {s} hs w a b => by
    have e : ((gv w (X.j h s)).val - 1) a b = pv w ((up h (GeneralLinearGroup.map X.ι s)).val a b) - if a = b then 1 else 0 := rfl
    rw [e, ((hm _ n).up m h _).2.2.2.2]
    by_cases d : a.val < m ∧ b.val < m
    · have := nι hb X w (x := (s.val - 1) ⟨a, d.1⟩ ⟨b, d.2⟩) (y := N.val) (by
        simpa [gv, Matrix.one_apply, apply_ite (pv _)] using (hs.2.2 _).2 ⟨a, d.1⟩ ⟨b, d.2⟩)
      simpa [d, Matrix.one_apply, apply_ite (pv _), apply_ite X.ι, Fin.ext_iff] using this
    · simp [d, apply_ite (pv _)]
  refine near_of (hc k' n) (iι hb X i) ((((hm _ n).map _ pinf).2.1 m h _).trans ?_) (fun w e =>
    (((hm _ n).map _ (pv w)).2.1 m h _).trans ?_) fun w => ⟨this hs w, map_inv (X.j h) s ▸ this (near_inv (hc k m) hs) w⟩
  · rw [← map_one (up h), ← map_one (GeneralLinearGroup.map X.ιE.toRingHom), ← infinite_component_eq_one_of_near_zero hs]
    exact congrArg (up h) (Units.ext (Matrix.ext fun a b => X.inf _))
  · rw [← map_one (up h), ← map_one (GeneralLinearGroup.map (X.loc w _ rfl)), ← hs.2.1 _ e]
    exact congrArg (up h) (Units.ext (Matrix.ext fun a b => X.fin w _ rfl _))
theorem off_comm (C : AdelicGLComponentProperties k' n) {S : Set (Pl k)} {x y : G k' n} (hx : Off S x) (h1 : glInfiniteComponent y = 1) (h2 : IsTrivialOff (placesOver₉ k' S) y) :
    x * y = y * x := C.ext _ _ (by simp [h1]) fun w => by
  by_cases e : w ∈ placesOver₉ k' S
  · simp [hx w e]
  · simp [h2 w e]
theorem mean_inv {X : Ext k k'} {S M} {T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n} (h : Mean X S M T) {φ : AdelicBoundedContinuous k' n} (i : IsInvariantRationalUnipotentFromRow n φ) : IsInvariantRationalUnipotentFromRow n (T φ) := by
  obtain ⟨J, _, y, c, rfl, -⟩ := h
  intro γ g e
  simp only [ContinuousLinearMap.sum_apply, BoundedContinuousFunction.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·) ((congrArg φ (mul_assoc _ _ _)).trans (i γ _ e))
theorem ent {R : Type} [CommRing R] (M : MatApi R m) {l} (h : l + 1 ≤ m) {z : GL (Fin m) R} (hz : IsUnipotentTrivialColumns₂ (l + 1) z) (a i) :
    lastRow₄ a i = (z * up h a).val ⟨l, h⟩ (i.castLE h) := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨l, h⟩ (Finset.mem_univ _) fun c _ e => ?_, hz.1 _ _ le_rfl, if_pos rfl,
    one_mul, (M.up _ h a).2.2.2.2, dif_pos ⟨l.lt_succ_self, i.2⟩, lastRow₄, lst_eq_apply_last₂]
  · rfl
  rcases lt_or_ge c.val (l + 1) with d | d
  · rw [hz.2 _ _ d e.symm, zero_mul]
  · rw [(M.up _ h a).2.2.2.2, dif_neg fun x => x.1.not_ge d, if_neg fun x => (x ▸ d).not_gt i.2, mul_zero]
theorem clear (A : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) {S : Set (Pl k)} {N : (Ad k)ˣ} (i : IsIntegralAdele₂ N.val) (lt : ∀ v ∈ S, ‖pv v N.val‖ < 1)
    {g : G k m} (L : Fin m) (g1 : glInfiniteComponent g = 1) (g2 : IsTrivialOff S g) (g3 : IsUnipotentFromRow (L + 1) g)
    (h : ∀ v ∈ S, ∀ j ≤ L, ‖pv v ((g.val - 1) L j)‖ ≤ ‖pv v N.val‖) : ∃ s, Near S 0 N s ∧ IsUnipotentFromRow L (g * s⁻¹) := by
  let d : Fin m → Ad k := fun j => if j ≤ L then (g.val - 1) L j else 0
  have z : ∀ (R : Type) [CommRing R] (f : Ad k →+* R), GeneralLinearGroup.map f g = 1 → ∀ j, f (d j) = 0 := fun R _ f e j => by
    have : f (g.val L j) = _ := congrArg (·.val L j) e
    simp [d, apply_ite f, this, Matrix.one_apply]
  have d1 : ∀ v j, ‖pv v (d j)‖ ≤ ‖pv v N.val‖ := fun v j => by
    by_cases e : v ∈ S
    · simp only [d]; split_ifs with c
      exacts [h v e j c, by simp]
    · simp [z _ _ (g2 v e)]
  have t1 : ∀ v, ‖1 + pv v (d L)‖ = 1 := fun v => by
    have : ‖pv v (d L)‖ < ‖(1 : v.adicCompletion k)‖ := by
      by_cases e : v ∈ S
      exacts [norm_one (α := v.adicCompletion k) ▸ (d1 v L).trans_lt (lt v e), by simp [z _ _ (g2 v e)]]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, norm_one]
  obtain ⟨t, t2, t3⟩ := A.ex 1 (fun v => (1 + pv v (d L))⁻¹) (.of_forall fun v => by simp [t1])
  have t4 : t * (1 + d L) = 1 := A.ext _ _ (by simp [t2, z _ _ g1]) fun v => by
    simp [t3, inv_mul_cancel₀ (norm_ne_zero_iff.1 ((t1 v).trans_ne one_ne_zero))]
  let P := vecMulVec (Pi.single L 1) d
  have p : (1 + P) * (1 - t • P) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_single_one]
    have := congrArg (· • P) t4
    simp only [mul_add, mul_one, add_smul, one_smul, mul_smul] at this
    rw [sub_add_sub_comm, this, add_sub_cancel_right]
  have z' : ∀ (R : Type) [CommRing R] (f : Ad k →+* R), GeneralLinearGroup.map f g = 1 →
      GeneralLinearGroup.map f ⟨_, _, p, mul_eq_one_comm.1 p⟩ = 1 := fun R _ f e => Units.ext (Matrix.ext fun a b => by
    simp [P, vecMulVec_apply, z R f e, Matrix.one_apply, apply_ite f])
  refine ⟨⟨_, _, p, mul_eq_one_comm.1 p⟩, near_of C i (z' _ _ g1) (fun v e => z' _ _ (g2 v e)) fun v => ⟨fun a b => ?_, fun a b => ?_⟩,
    fun a b c e => ?_⟩
  · show ‖pv v ((1 + P) a b) - (1 : Matrix _ _ _) a b‖ ≤ _
    by_cases c : a = L <;> simp [P, vecMulVec_apply, Matrix.one_apply, apply_ite (pv v), c, d1]
  · show ‖pv v ((1 - t • P) a b) - (1 : Matrix _ _ _) a b‖ ≤ _
    by_cases c : a = L <;> simp [P, vecMulVec_apply, Matrix.one_apply, apply_ite (pv v), c, d1, t3, t1]
  · show (g.val * (1 - t • P)) a b = _
    rw [mul_sub, mul_one, mul_smul_comm, mul_vecMulVec, mulVec_single_one, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, col_apply]
    rcases (show L ≤ a from c).eq_or_lt with rfl | f
    · simp only [d, le_refl, if_true, if_pos e, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul] at t4 ⊢
      linear_combination (-(g.val L b - if L = b then 1 else 0)) * t4
    · rw [g3 a L f f.le, if_neg f.ne', zero_mul, smul_zero, sub_zero, g3 a b f e]
theorem im {x y : Ad k} (a : IsIntegralAdele₂ x) (b : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (a v) (norm_nonneg _) (b v)
theorem lat [AdeleTopologyProperties k] (A : AdeleComponentProperties k) (hx : St_box) (S : Finset (Pl k)) (l : ℕ) (d : Ad k) : ∃ (Λ : AddSubgroup (Fin l → Ad k)) (Λ' : AddSubgroup Λ),
    (∀ o, o ∈ Λ ↔ ∀ i, o i ∈ box 0 ∧ ∀ v ∉ S, pv v (o i) = 0) ∧ (∀ o, o ∈ Λ' ↔ ∀ i, IsIntegralAdele₂ (d * o.1 i)) ∧ Finite (Λ ⧸ Λ') := by
  have ia : ∀ {x y : Ad k}, IsIntegralAdele₂ x → IsIntegralAdele₂ y → IsIntegralAdele₂ (x + y) := fun a b v => by
    rw [map_add]; exact ((A.nrm v _).2.2 _).2.trans (max_le (a v) (b v))
  let Λ : AddSubgroup (Fin l → Ad k) :=
    { carrier := Set.univ.pi fun _ => box 0 ∩ {o | ∀ v ∉ S, pv v o = 0}
      add_mem' := fun a b i t => ⟨⟨by simp [norm_le_zero_iff.1 (a i t).1.1, norm_le_zero_iff.1 (b i t).1.1],
        ia (a i t).1.2 (b i t).1.2⟩, fun v c => by simp [(a i t).2 v c, (b i t).2 v c]⟩
      zero_mem' := by simp [box, IsIntegralAdele₂]
      neg_mem' := fun a => by simpa [box, IsIntegralAdele₂] using a }
  let Λ' : AddSubgroup Λ :=
    { carrier := {o | ∀ i, IsIntegralAdele₂ (d * o.1 i)}
      add_mem' := fun a b i => by simpa only [AddSubgroup.coe_add, Pi.add_apply, mul_add] using ia (a i) (b i)
      zero_mem' := by simp [IsIntegralAdele₂]
      neg_mem' := fun a => by simpa [IsIntegralAdele₂] using a }
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => (hx k 0).inter_right (by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (A.cont.2.2 v).1 continuous_const))
  refine ⟨Λ, Λ', fun _ => Set.mem_univ_pi, fun _ => .rfl, Λ'.quotient_finite_of_isOpen ?_⟩
  show IsOpen {o : Λ | ∀ i, _}
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => A.opn.2.preimage (f := fun o : Λ => d * o.1 i)
    (continuous_const.fun_mul ((continuous_apply i).comp' continuous_subtype_val))

end GeneralLinearForms.Proofs₂.KirillovFinitePlaces
