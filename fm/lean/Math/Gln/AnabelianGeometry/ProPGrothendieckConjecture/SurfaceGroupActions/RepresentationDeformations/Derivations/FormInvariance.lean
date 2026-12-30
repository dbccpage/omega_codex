import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter B
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {σ n : Type} [Fintype n] [DecidableEq n]
theorem kf_alg (ck : CupProductAlgebra) {A G : Type} [CommRing A] [Group G] {g : ℕ} {a b : Fin g → G} (e : rel a b = 1) (ρ : G →* Matrix n n A) {D x y x' y' : G → Matrix n n A}
    (d : ∀ s t, D (s * t) = D s * ρ t + ρ s * D t) (dx : ∀ s t, x (s * t) = x s * ρ t + ρ s * x t) (dy : ∀ s t, y (s * t) = y s * ρ t + ρ s * y t)
    (kx : ∀ s t, x' (s * t) = x' s * ρ t + D s * x t + (x s * D t + ρ s * x' t)) (ky : ∀ s t, y' (s * t) = y' s * ρ t + D s * y t + (y s * D t + ρ s * y' t)) :
    IsTrivialActionTwoCocycle (fun s t => (ρ s⁻¹ * x s * (y t * ρ t⁻¹)).trace) ∧ (cup (du (ρ ∘ Sum.elim a b) (D ∘ Sum.elim a b)) (du (x ∘ Sum.elim a b) (x' ∘ Sum.elim a b)) (du (y ∘ Sum.elim a b) (y' ∘ Sum.elim a b))).snd =
      cv (fun s t => ((D s⁻¹ * x s + ρ s⁻¹ * x' s) * (y t * ρ t⁻¹)).trace + (ρ s⁻¹ * x s * (y' t * ρ t⁻¹ + y t * D t⁻¹)).trace) a b := by
  have d1 : D 1 = 0 := by simpa using d 1 1
  let r : G →* Matrix n n (DualNumber A) := ⟨⟨fun q => dualNumberMatrix₂ (ρ q) (D q), by rw [map_one, d1, dualNumberMatrix_one_zero]⟩, fun a b => by simp only [dualNumberMatrix_mul, map_mul, d, add_comm]⟩
  have k : ∀ x x' : G → Matrix n n A, (∀ s t, x (s * t) = x s * ρ t + ρ s * x t) → (∀ s t, x' (s * t) = x' s * ρ t + D s * x t + (x s * D t + ρ s * x' t)) →
      ∀ a b, dualNumberMatrix₂ (x (a * b)) (x' (a * b)) = dualNumberMatrix₂ (x a) (x' a) * r b + r a * dualNumberMatrix₂ (x b) (x' b) := fun x x' dx kx a b => by
    show _ = _ * dualNumberMatrix₂ _ _ + dualNumberMatrix₂ _ _ * _
    rw [dualNumberMatrix_mul, dualNumberMatrix_mul, dualNumberMatrix_add, ← dx, kx]
    congr 1
    abel
  constructor
  · refine (congrArg IsTrivialActionTwoCocycle (funext₂ fun a b => ?_)).mpr ((ck _ n g).2.2 _ a b ρ x y e dx dy).1
    rw [_root_.mul_inv_rev, map_mul, ← mul_assoc _ (ρ b⁻¹), trace_mul_comm _ (ρ a⁻¹)]; simp only [mul_assoc]
  have := ((ck _ n g).2.2 _ a b r (fun q => dualNumberMatrix₂ (x q) (x' q)) (fun q => dualNumberMatrix₂ (y q) (y' q)) e (k x x' dx kx) (k y y' dy ky)).2
  have s : ∀ c : G → G → DualNumber A, (cv c a b).snd = cv (fun s t => (c s t).snd) a b := fun c => map_cocycle_value (TrivSqZeroExt.sndHom A A).toAddMonoidHom c a b
  refine (congrArg TrivSqZeroExt.snd this).trans ((s _).trans ?_)
  congr 1
  funext a b
  rw [_root_.mul_inv_rev, map_mul, ← mul_assoc, trace_mul_comm _ (r a⁻¹), ← trace_add]
  show TrivSqZeroExt.snd (trace (dualNumberMatrix₂ (ρ a⁻¹) _ * (_ * dualNumberMatrix₂ (ρ b⁻¹) _))) = _
  simp only [dualNumberMatrix_mul, snd_trace_dualNumberMatrix]
  congr 1
  noncomm_ring
theorem kf_inv (ka : OperatorOnTwoVariableFunctions) (ck : CupProductAlgebra) {ν} {T : X.F →ₗ[ℂ_[p]] X.F} (nt : IsNaturalTensorDerivation X.χ 0 ν) (o : IsInducedOperator ν T) (oO : IsOpen (O : Set X.Q))
    (h : ∀ c f g, IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c g → T (f * g) = T f * g + f * T g) {ρ : X.Q →* Matrix n n (PS p σ)} {x y} (m : ⇑ρ ∈ evM X σ n (kfS O))
    (mi : (fun q => ρ q⁻¹) ∈ evM X σ n (kfS O)) (mx : x ∈ evM X σ n (kfS O)) (my : y ∈ evM X σ n (kfS O)) (d : De ρ (cw T ρ)) (dx : De ρ x) (dy : De ρ y) :
    (cup (du (ρ ∘ X.z) (cw T ρ ∘ X.z)) (du (x ∘ X.z) (cw T x ∘ X.z)) (du (y ∘ X.z) (cw T y ∘ X.z))).snd = 0 := by
  have d1 : cw T ρ 1 = 0 := by simpa using d.2 1 1
  have k : ∀ x ∈ evM X σ n (kfS O), De ρ x → ∀ a b, cw T x (a * b) = cw T x a * ρ b + cw T ρ a * x b + (x a * cw T ρ b + ρ a * cw T x b) := fun x mx dx a b => by
    ext1 k l
    refine ((coefficient_operator_leibniz_and_cocycle_value ka nt o oO (u := Sum.elim (fun j q => x q k j) fun j q => ρ q k j) (v := Sum.elim (fun j q => ρ q j l) fun j q => x q j l)
      (by rintro (j | j); exacts [⟨mx k j, m j l⟩, ⟨m k j, mx j l⟩])).1 (x · k l) (mx k l) (fun a b => by rw [dx.2, Fintype.sum_sum_type]; rfl) a b).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have i1 : ∀ q, ρ q⁻¹ * ρ q = 1 := fun q => by rw [← map_mul, inv_mul_cancel, map_one]
  have i2 : ∀ q, ρ q * ρ q⁻¹ = 1 := fun q => by rw [← map_mul, mul_inv_cancel, map_one]
  have ti : cw T (fun q => ρ q⁻¹) = fun q => cw T ρ q⁻¹ := funext fun q => by
    have e1 := congrFun (matrix_mul_mem_and_operator_leibniz h mi m).2 q
    have e2 := congrFun (matrix_mul_mem_and_operator_leibniz h (matrix_mul_mem_and_operator_leibniz h mi m).1 m).2 q
    have e3 := d.2 q⁻¹ q
    rw [show (fun q => ρ q⁻¹) * ⇑ρ = 1 from funext i1] at e1 e2
    rw [one_mul, one_mul, Pi.add_apply, right_eq_add, Pi.mul_apply, e1] at e2
    rw [inv_mul_cancel, d1] at e3
    have := congrArg (· * ρ q⁻¹ * ρ q⁻¹) (e2.trans (zero_mul (ρ q)).symm |>.trans (congrArg (· * ρ q) e3))
    simpa [add_mul, mul_assoc, ← mul_assoc (ρ q), i2] using this
  obtain ⟨mu, tu⟩ := matrix_mul_mem_and_operator_leibniz h mi mx
  obtain ⟨mv, tv⟩ := matrix_mul_mem_and_operator_leibniz h my mi
  have tr : ∀ A B : Matrix n n (PS p σ), (A * B).trace = ∑ j : n × n, A j.1 j.2 * B j.2 j.1 := fun A B => by rw [Fintype.sum_prod_type]; rfl
  obtain ⟨c1, c2⟩ := kf_alg ck X.sf.2.1 ρ d.2 dx.2 dy.2 (k x mx dx) (k y my dy)
  simp only [tr] at c1
  refine c2.trans (.trans ?_ ((coefficient_operator_leibniz_and_cocycle_value ka nt o oO (κ := n × n) (u := fun j q => (ρ q⁻¹ * x q) j.1 j.2) (v := fun j q => (y q * ρ q⁻¹) j.2 j.1) fun j => ⟨mu _ _, mv _ _⟩).2 c1))
  congr 1
  funext a b
  refine .trans ?_ (congrArg₂ (· + ·) (tr (cw T ((fun q => ρ q⁻¹) * x) a) (y b * ρ b⁻¹)) (tr (ρ a⁻¹ * x a) (cw T (y * fun q => ρ q⁻¹) b)))
  rw [tu, tv, ti]
  rfl
theorem B.kf (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (op : InducedOperatorExists) (cu : DerivationCupProduct) (ck : CupProductAlgebra) (ka : OperatorOnTwoVariableFunctions) (kb : LevelCommutatorInner) (dc : StableLevelsAndProductFunctions) : InducedOperatorFirstStatement := by
  intro p _ X σ n _ _ _ _ ρ f ν T0 nt cm o0 fi w w'
  obtain ⟨T, o, h, de⟩ := op p X 0 ν nt
  obtain ⟨O, hO⟩ := (rp.2 p X σ n ρ f).2.2.2.1 fi
  obtain ⟨N, le, oN, -, -, -, hN⟩ := dc p X O.toSubgroup O.isOpen
  have pl := fun k l I => polynomialOnSubgroup_mono (hO k l I) le le_rfl
  have dw := (rp.2 p X σ n ρ f).2.1
  have mw : ∀ w, cw (ev w) ρ ∈ evM X σ n (kfS N) := fun w k l I => ⟨_, (ev_ev an w).pl N _ _ oN (pl k l I)⟩
  rw [show cw T0 ρ = cw T ρ from funext fun q => Matrix.ext fun k l => funext fun I => by
    obtain ⟨m, r, φ, c, -, e, -⟩ := ((an p X).2 N (I.degree + 1) oN).2.2
    obtain ⟨x, w⟩ := e _ (pl k l I)
    show T0 (fun y => ρ y k l I) q = T (fun y => ρ y k l I) q
    rw [w, o _ r φ c, o0 _ r φ c]]
  have u : ∀ i, IsUnit ((ρ ∘ X.z) i) := fun i => (Group.isUnit _).map ρ
  have c := fun x y => (ck _ n X.g).2.1 _ x y u
  let E := fun w => (cw (ev w) (cw T ρ) - cw T (cw (ev w) ρ)) ∘ X.z
  have e := (c (cw (ev w) ρ ∘ X.z) (cw (ev w') ρ ∘ X.z)).2.2.2.2.2.1.map_add ![cw T ρ ∘ X.z, cw T (cw (ev w) ρ) ∘ X.z, cw T (cw (ev w') ρ) ∘ X.z] ![0, E w, E w']
  have z : ∀ w D, De ρ D → cup (ρ ∘ X.z) (E w) (D ∘ X.z) = 0 ∧ cup (ρ ∘ X.z) (D ∘ X.z) (E w) = 0 := fun w D d => by
    suffices ∀ I, cup (ρ ∘ X.z) (E w) (D ∘ X.z) I = 0 ∧ cup (ρ ∘ X.z) (D ∘ X.z) (E w) I = 0 from ⟨funext fun I => (this I).1, funext fun I => (this I).2⟩
    intro I
    obtain ⟨x, s⟩ := kb p X ν T N (I.degree + 1) w nt cm o oN
    obtain ⟨a, b⟩ := kf_in f (x.sum fun q r => r • ρ q)
    have t : (fun i => (E w i).map (Ideal.Quotient.mk (coeffVanishingBelowIdeal I))) = fun i => (((fun q => (x.sum fun q r => r • ρ q) * ρ q - ρ q * x.sum fun q r => r • ρ q) ∘ X.z) i).map (Ideal.Quotient.mk (coeffVanishingBelowIdeal I)) :=
      funext fun i => Matrix.ext fun k l => Ideal.Quotient.eq.2 fun J j => sub_eq_zero.2 ((s _ (polynomialOnSubgroup_mono (pl k l J) le_rfl (by obtain ⟨K, rfl⟩ := exists_add_of_le j; simp)) _).trans (by
        simp only [Finsupp.sum, Function.comp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← map_mul, ← smul_sub, Matrix.sum_apply]
        exact (map_sum (MvPowerSeries.coeff J) (fun c => (x c • (ρ (c * X.z i) - ρ (X.z i * c))) k l) _).symm))
    constructor <;> refine (Ideal.Quotient.eq_zero_iff_mem (I := coeffVanishingBelowIdeal I)).1 ?_ I le_rfl <;> rw [← (c _ _).2.2.1, t, (c _ _).2.2.1]
    · rw [(cu p X σ n ρ f _ _ a d).1 (.inl b), map_zero]
    · rw [(cu p X σ n ρ f _ _ d a).1 (.inr b), map_zero]
  refine .trans ?_ (e.trans ((congrArg₂ (· + ·) (kf_inv ka ck nt o oN (fun c f g a b => (h N c f g oN a b).2.1) (fun k l I => ⟨_, pl k l I⟩)
    (fun k l I => ⟨_, (hN _ _ (pl k l I)).2.1⟩) (mw w) (mw w') (de σ n ρ f fi) (dw w) (dw w')) ((c _ _).2.2.2.2.2.2.1 (E w) (E w'))).trans ?_))
  · unfold dF
    congr 3 <;> funext i <;> simp [E]
  · rw [(z w _ (dw w')).1, (z w' _ (dw w)).2, add_zero, add_zero]
end ProPGrothendieck.SurfaceGroupOuterActions
