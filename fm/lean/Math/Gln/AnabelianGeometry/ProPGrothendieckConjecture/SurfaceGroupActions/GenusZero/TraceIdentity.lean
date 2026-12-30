import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.InnerDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Coderivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.DerivationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.Bilinearity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.B (upperTriangularThree upperTriangularThree_mul upperTriangularThree_one upperTriangularThree_isUnit_and_inverse ringInverse_eq_of_mul_eq_one)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
variable (X) in
def continuousFunctionSubmodule : Submodule ℂ_[p] X.F := ⟨⟨⟨{f | Continuous f}, Continuous.add⟩, continuous_const⟩, fun c _ h => Continuous.const_smul h c⟩
variable (ρ) in
def hasCupProductPrimitive (x y : X.Q → Matrix n n (PS p σ)) : Prop := ∃ β ∈ evM X σ n (continuousFunctionSubmodule X), (∀ i, β (X.z i) = 0) ∧ ∀ s t, β (s * t) = ρ s * β t + x s * y t + β s * ρ t
theorem ring_inverse_map_eq_map_inv {R : Type} [Ring R] (Φ : X.Q →* R) (q) : Ring.inverse (Φ q) = Φ q⁻¹ := ringInverse_eq_of_mul_eq_one ((Group.isUnit q).map Φ) (by rw [← map_mul, mul_inv_cancel, map_one])
theorem upperTriangularThree_sub_one {R : Type} [Ring R] (r x y w : R) : upperTriangularThree r x y w - 1 = upperTriangularThree (r - 1) x y w := by
  rw [← upperTriangularThree_one]; simp [upperTriangularThree]
theorem hasCupProductPrimitive_of_norm_lt_one [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) {x y} (dx : IsFamilyDerivation ρ x) (dy : IsFamilyDerivation ρ y) (a : ∀ i k l I, ‖x (X.z i) k l I‖ < 1 ∧ ‖y (X.z i) k l I‖ < 1) : hasCupProductPrimitive ρ x y := by
  let e := compRingEquiv (Fin 3) n (PS p σ)
  obtain ⟨M, ⟨c, v⟩, -⟩ := r1_main X.pro X.fr (fun i => e (upperTriangularThree (ρ (X.z i)) (x (X.z i)) (y (X.z i)) 0)) fun i k l I => by
    rw [← map_one e, ← map_sub, upperTriangularThree_sub_one]
    obtain ⟨r, k⟩ := k
    obtain ⟨s, l⟩ := l
    have a1 := (f k l I).2 (X.z i)
    have z0 : ‖(0 : ℂ_[p])‖ ≤ 1 ∧ ‖(0 : ℂ_[p])‖ < 1 := by simp
    fin_cases r <;> fin_cases s
    exacts [a1, ⟨(a i k l I).1.le, (a i k l 0).1⟩, z0, z0, a1, ⟨(a i k l I).2.le, (a i k l 0).2⟩, z0, z0, a1]
  let Φ := e.symm.toMonoidHom.comp M
  have g (i) : Φ (X.z i) = upperTriangularThree (ρ (X.z i)) (x (X.z i)) (y (X.z i)) 0 := e.symm_apply_eq.2 (congrFun v i)
  have iv {D} (d : IsFamilyDerivation ρ D) (q) : D q⁻¹ = -(ρ q⁻¹ * D q * ρ q⁻¹) := by
    have := congrArg (· * ρ q⁻¹) (d.2 q⁻¹ q)
    simp only [inv_mul_cancel, derivation_map_one d, zero_mul, add_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this
    rw [mul_assoc]; exact eq_neg_of_add_eq_zero_left this.symm
  let S : Subgroup X.Q :=
    { carrier := {q | Φ q = upperTriangularThree (ρ q) (x q) (y q) (Φ q 0 2)}
      one_mem' := by show Φ 1 = upperTriangularThree _ _ _ _; rw [map_one, map_one, derivation_map_one dx, derivation_map_one dy, ← upperTriangularThree_one]; rfl
      mul_mem' := fun {s t} a b => by
        show Φ _ = upperTriangularThree _ _ _ _
        rw [map_mul, a, b, upperTriangularThree_mul, map_mul, dx.2, dy.2, add_comm (x s * _), add_comm (y s * _)]; rfl
      inv_mem' := fun {s} a => by
        show Φ _ = upperTriangularThree _ _ _ _
        rw [← ring_inverse_map_eq_map_inv, a, (upperTriangularThree_isUnit_and_inverse ((Group.isUnit s).map ρ) _ _ _).2, ring_inverse_map_eq_map_inv, iv dx, iv dy]; rfl }
  have h := mem_closed_subgroup_of_generators X.pro X.fr S (by
    have : (S : Set X.Q) = ⋂ r, ⋂ s, ⋂ k, ⋂ l, ⋂ I, {q | Φ q r s k l I = upperTriangularThree (ρ q) (x q) (y q) (Φ q 0 2) r s k l I} := Set.ext fun q => by
      simp only [Set.mem_iInter]
      exact ⟨fun a r s k l I => congrFun (congrFun (congrFun (congrFun (congrFun a r) s) k) l) I, fun a => funext fun r => funext fun s => funext fun k => funext fun l => funext (a r s k l)⟩
    rw [this]
    refine isClosed_iInter fun r => isClosed_iInter fun s => isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun I => isClosed_eq (c (r, k) (s, l) I).1 ?_
    fin_cases r <;> fin_cases s
    exacts [(f k l I).1, dx.1 k l I, (c (0, k) (2, l) I).1, continuous_const, (f k l I).1, dy.1 k l I, continuous_const, continuous_const, (f k l I).1]) fun i => by
      show Φ _ = upperTriangularThree _ _ _ _; rw [g]; rfl
  refine ⟨fun q => Φ q 0 2, fun k l I => (c (0, k) (2, l) I).1, fun i => by simp only [g]; rfl, fun s t => ?_⟩
  have := map_mul Φ s t
  rw [show Φ s = _ from h s, show Φ t = _ from h t, upperTriangularThree_mul] at this
  exact congrFun (congrFun this 0) 2
theorem hasCupProductPrimitive_of_isIntegralFamily [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) {x y} (dx : IsFamilyDerivation ρ x) (dy : IsFamilyDerivation ρ y) : hasCupProductPrimitive ρ x y := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  choose D d v using fun a : X.I × n × n => (derivation_with_given_values p X σ n ρ f (Pi.single a.1 (single a.2.1 a.2.2 (MvPowerSeries.C (p : ℂ_[p]))))).exists
  have sm (a i k l I) : ‖D a (X.z i) k l I‖ < 1 := by
    have z0 : ‖(0 : PS p σ) I‖ < 1 := show ‖(0 : ℂ_[p])‖ < 1 by simp
    rw [show D a (X.z i) = _ from congrFun (v a) i, Pi.single_apply]
    split_ifs
    · rw [single_apply]
      split_ifs
      · classical
        rw [show MvPowerSeries.C (p : ℂ_[p]) I = _ from MvPowerSeries.coeff_C I _]
        split_ifs
        exacts [A.r1_p, by simp]
      exact z0
    exact z0
  have ex {w} (dw : IsFamilyDerivation ρ w) : w = ∑ a, (w (X.z a.1) a.2.1 a.2.2 * MvPowerSeries.C (p : ℂ_[p])⁻¹) • D a := (derivation_with_given_values p X σ n ρ f (w ∘ X.z)).unique ⟨dw, rfl⟩
    ⟨⟨(evM X σ n (continuousFunctionSubmodule X)).sum_mem fun a _ => Submodule.smul_mem _ _ (d a).1, fun s t => by simp [(d _).2, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]⟩, funext fun i => by
      have this := fun a => show D a (X.z i) = _ from congrFun (v a) i
      simp [this, Fintype.sum_prod_type, Pi.single_apply, mul_assoc, ← map_mul, p0, ← matrix_eq_sum_single, -map_natCast]⟩
  choose β b1 b2 b3 using fun a b => hasCupProductPrimitive_of_norm_lt_one f (d a) (d b) fun i k l I => ⟨sm a i k l I, sm b i k l I⟩
  rw [ex dx, ex dy]
  exact ⟨∑ a, ∑ b, ((x (X.z a.1) a.2.1 a.2.2 * MvPowerSeries.C (p : ℂ_[p])⁻¹) * (y (X.z b.1) b.2.1 b.2.2 * MvPowerSeries.C (p : ℂ_[p])⁻¹)) • β a b,
    Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (b1 a b), fun i => by simp [b2], fun s t => by
      simp only [Finset.sum_apply, Pi.smul_apply, b3, smul_add, Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.mul_sum _ _ (ρ s), Finset.sum_mul _ _ (ρ t), mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (y _ _ _ * _)]⟩
theorem mem_evM_kfS_of_twisted_cocycle {x y β : X.Q → Matrix n n (PS p σ)} (c : β ∈ evM X σ n (continuousFunctionSubmodule X)) (h : ∀ s t, β (s * t) = ρ s * β t + x s * y t + β s * ρ t) (o : ∀ s ∈ O, ∀ k l, (ρ s - 1) k l 0 = 0)
    (m : ⇑ρ ∈ evM X σ n (kfS O)) (my : y ∈ evM X σ n (kfS O)) : β ∈ evM X σ n (kfS O) := by
  classical
  suffices ∀ d (I : σ →₀ ℕ), I.degree = d → ∀ k l, (fun q => β q k l I) ∈ kfS O from fun k l I => this _ I rfl k l
  intro d
  induction d using Nat.strong_induction_on with | _ d ih => ?_
  intro I e k l
  obtain ⟨N, h1, h2, h3⟩ := ((kf_cm (κ := n × Finset.HasAntidiagonal.antidiagonal I) fun j => m j.1 l j.2.1.2).and ((kf_cm (κ := n × Finset.HasAntidiagonal.antidiagonal I) fun j => my j.1 l j.2.1.2).and
    (kf_cm (κ := {j : n × Finset.HasAntidiagonal.antidiagonal I // j.2.1.1 ≠ 0}) fun j => ih _ (by
      rw [← e, ← congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 j.1.2.2), map_add]
      exact Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero (by simpa [Finsupp.degree_eq_zero_iff] using j.2))) j.1.2.1.2 rfl j.1.1 l))).exists
  refine ⟨N + 1, c k l I, fun L a b => ?_⟩
  obtain ⟨L, s, rfl⟩ := (List.eq_nil_or_concat' L).resolve_left (by rintro rfl; simp at a)
  have key (P : Matrix n n (PS p σ)) (D : X.Q → Matrix n n (PS p σ)) (w : ∀ j : n × Finset.HasAntidiagonal.antidiagonal I, P k j.1 j.2.1.1 = 0 ∨ IsKilledByIteratedDifferences O N fun q => D q j.1 l j.2.1.2) : (fun q => (P * D q) k l I) ∈ evP O N := by
    have : (fun q => (P * D q) k l I) = ∑ j : n × Finset.HasAntidiagonal.antidiagonal I, P k j.1 j.2.1.1 • fun q => D q j.1 l j.2.1.2 := funext fun q => by rw [mul_apply, kf_co, Finset.sum_apply]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun j _ => (w j).elim (fun z => by rw [z, zero_smul]; exact zero_mem _) fun z => (evP O N).smul_mem _ z
  have := add_mem (add_mem (key (ρ s - 1) β fun j => if z : j.2.1.1 = 0 then .inl (z ▸ o s (b s (by simp)) _ _) else .inr (h3 ⟨j, z⟩)) (key (x s) y fun j => .inr (h2 j))) (key (β s) ρ fun j => .inr (h1 j))
  rw [iteratedDifference_concat_eq_sub]
  refine .trans (congrArg _ (funext fun t => ?_)) (this.2 L (by simpa using a) fun r w => b r (by simp [w]))
  exact congrFun (congrFun (congrFun (show β (s * t) - β t = (ρ s - 1) * β t + x s * y t + β s * ρ t by rw [h]; noncomm_ring) k) l) I
omit [DecidableEq n] in
theorem leibniz_of_eq_sum_mul (an : LogarithmConvergenceBounds₂) {w ν T} (nt : IsNaturalTensorDerivation X.χ w ν) (o : IsOperatorOfFamily ν T) (oO : IsOpen (O : Set X.Q)) {κ : Type} [Fintype κ] {U V : κ → X.Q → Matrix n n (PS p σ)} {F} (m : F ∈ evM X σ n (kfS O))
    (a : ∀ j, U j ∈ evM X σ n (kfS O) ∧ V j ∈ evM X σ n (kfS O)) (h : ∀ s t, F (s * t) = ∑ j, U j s * V j t) (s t) : cw T F (s * t) = ∑ j, cw T (U j) s * V j t + ∑ j, U j s * cw T (V j) t := by
  classical
  have e (A B : κ → Matrix n n (PS p σ)) (k l I) : (∑ j, A j * B j) k l I = ∑ j : (κ × n) × Finset.HasAntidiagonal.antidiagonal I, A j.1.1 k j.1.2 j.2.1.1 * B j.1.1 j.1.2 l j.2.1.2 := by
    rw [← kf_co (fun j : κ × n => A j.1 k j.2) (fun j => B j.1 j.2 l) I, Fintype.sum_prod_type, Matrix.sum_apply]; rfl
  refine Matrix.ext fun k l => funext fun I => ?_
  obtain ⟨N, h1, h2, h3⟩ := ((kf_cm (κ := (κ × n) × Finset.HasAntidiagonal.antidiagonal I) fun j => (a j.1.1).1 k j.1.2 j.2.1.1).and
    ((kf_cm (κ := (κ × n) × Finset.HasAntidiagonal.antidiagonal I) fun j => (a j.1.1).2 j.1.2 l j.2.1.2).and (kf_cm (κ := Unit) fun _ => m k l I))).exists
  have q := coderivation_apply_mul_eq_sum an nt o oO (fun j => ⟨h1 j, h2 j⟩) (fun q => F q k l I) (h3 ()) (fun x y => by simp only [h]; exact e (fun j => U j x) (fun j => V j y) k l I) s t
  rw [Finset.sum_add_distrib] at q
  exact q.trans (congrArg₂ (· + ·) (e (fun j => cw T (U j) s) (fun j => V j t) k l I) (e (fun j => U j s) (fun j => cw T (V j) t) k l I)).symm
theorem exists_dualNumber_lift_trace_snd_eq {A G : Type} [CommRing A] [Group G] (ρ : G →* Matrix n n A) {x y β D x' y' β' γ : G → Matrix n n A} (dx : ∀ s t, x (s * t) = x s * ρ t + ρ s * x t) (dy : ∀ s t, y (s * t) = y s * ρ t + ρ s * y t)
    (b : ∀ s t, β (s * t) = ρ s * β t + x s * y t + β s * ρ t) (t0 : ∀ s t, D (s * t) = D s * ρ t + ρ s * D t) (tx : ∀ s t, x' (s * t) = x' s * ρ t + D s * x t + (x s * D t + ρ s * x' t))
    (ty : ∀ s t, y' (s * t) = y' s * ρ t + D s * y t + (y s * D t + ρ s * y' t)) (t2 : ∀ s t, β' (s * t) = D s * β t + x' s * y t + β' s * ρ t + (ρ s * β' t + x s * y' t + β s * D t))
    (g : ∀ s t, γ (s * t) = γ s * ρ t + ρ s * γ t) : ∃ (Ψ : G →* Matrix (Fin 3) (Fin 3) (Matrix n n (DualNumber A))) (r : G →* Matrix n n (DualNumber A)) (τ : G →* Multiplicative A),
      (∀ q, Ψ q = upperTriangularThree (dualNumberMatrix₂ (ρ q) (D q)) (dualNumberMatrix₂ (x q) (x' q)) (dualNumberMatrix₂ (y q) (y' q)) (dualNumberMatrix₂ (β q) (β' q - γ q))) ∧ (∀ q, r q = dualNumberMatrix₂ (ρ q) (D q)) ∧ ∀ q, β' q = 0 → D q⁻¹ = 0 → (Ψ q 0 2 * r q⁻¹).trace.snd = -(τ q).toAdd := by
  have x0 : x 1 = 0 := by simpa using dx 1 1
  have y0 : y 1 = 0 := by simpa using dy 1 1
  have g0 : γ 1 = 0 := by simpa using g 1 1
  have d0 : D 1 = 0 := by simpa using t0 1 1
  have d1 : x' 1 = 0 := by simpa [d0] using tx 1 1
  have d1' : y' 1 = 0 := by simpa [d0] using ty 1 1
  have d2 : β 1 = 0 := by simpa [x0] using b 1 1
  have d3 : β' 1 = 0 := by simpa [d0, d1, x0] using t2 1 1
  have z0 : dualNumberMatrix₂ (0 : Matrix n n A) 0 = 0 := rfl
  refine ⟨⟨⟨fun q => upperTriangularThree (dualNumberMatrix₂ (ρ q) (D q)) (dualNumberMatrix₂ (x q) (x' q)) (dualNumberMatrix₂ (y q) (y' q)) (dualNumberMatrix₂ (β q) (β' q - γ q)), by simp only [map_one, x0, y0, g0, d0, d1, d1', d2, d3, sub_zero, dualNumberMatrix_one_zero, z0, upperTriangularThree_one]⟩, fun s t => ?_⟩,
    ⟨⟨fun q => dualNumberMatrix₂ (ρ q) (D q), by rw [map_one, d0, dualNumberMatrix_one_zero]⟩, fun s t => by simp only [dualNumberMatrix_mul, map_mul, t0, add_comm]⟩,
    .mk' (fun q => .ofAdd (γ q * ρ q⁻¹).trace) fun s t => ?_, fun q => rfl, fun q => rfl, fun q a c => ?_⟩
  · simp only [upperTriangularThree_mul, dualNumberMatrix_mul, dualNumberMatrix_add, map_mul, t0, tx, ty, t2, b, g, dx, dy]
    congr 2 <;> first | noncomm_ring | abel
  · rw [← ofAdd_add, g, add_mul, trace_add, mul_assoc, ← map_mul, mul_assoc, trace_mul_comm (ρ s), mul_assoc, ← map_mul]
    simp
  · show (dualNumberMatrix₂ (β q) (β' q - γ q) * dualNumberMatrix₂ (ρ q⁻¹) (D q⁻¹)).trace.snd = -(γ q * ρ q⁻¹).trace
    rw [dualNumberMatrix_mul, snd_trace_dualNumberMatrix, a, c]
    simp
theorem trace_snd_eq_neg_of_chi_equivariant (an : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) (kb : OperatorCommutesWithWords) (kx : KX) [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) {ν T} (ce : ∀ q, ∀ e ∈ X.G, Commute (X.j q) e) (nt : IsNaturalTensorDerivation X.χ 0 ν) (cm : CommutesWithGeometric ν) (o : IsOperatorOfFamily ν T) (fi : HasFiniteImageAtOrigin₂ ρ) (w w' : WordCombination X) :
    ∃ (Ψ : X.Q →* Matrix (Fin 3) (Fin 3) (Matrix n n (DualNumber (PS p σ)))) (r : X.Q →* Matrix n n (DualNumber (PS p σ))) (τ : X.Q →* Multiplicative (PS p σ)), (∀ q, Ψ q 0 0 = r q ∧ r q = dualNumberMatrix₂ (ρ q) (cw T ρ q)) ∧
      (∀ i, Ψ (X.z i) = upperTriangularThree (r (X.z i)) (dualNumberMatrix₂ (cw (ev w) ρ (X.z i)) (cw (ev w) (cw T ρ) (X.z i))) (dualNumberMatrix₂ (cw (ev w') ρ (X.z i)) (cw (ev w') (cw T ρ) (X.z i))) 0) ∧
      ∀ (u : Multiplicative ℤ_[p] →* X.Q) t, Continuous u → (∀ e s, X.κ e (u (.ofAdd s)) = u (.ofAdd (X.χ e * s))) → (Ψ (u t) 0 2 * r (u t)⁻¹).trace.snd = -(τ (u t)).toAdd := by
  obtain ⟨O, pl⟩ := (rp.2 p X σ n ρ f).2.2.2.1 fi
  have oO := O.isOpen
  have dw := (rp.2 p X σ n ρ f).2.1
  have m : ⇑ρ ∈ evM X σ n (kfS O.toSubgroup) := fun k l I => ⟨_, pl k l I⟩
  have mw (w) : cw (ev w) ρ ∈ evM X σ n (kfS O.toSubgroup) := fun k l I => ⟨_, (ev_ev an w).pl _ _ _ oO (pl k l I)⟩
  have cw' (w) : cw (ev w) (cw T ρ) = cw T (cw (ev w) ρ) := funext fun q => Matrix.ext fun k l => funext fun I => congrFun (kb p X ν T _ _ w ce nt cm o oO _ (pl k l I)) q
  rw [cw', cw']
  obtain ⟨β, b1, b2, b3⟩ := hasCupProductPrimitive_of_isIntegralFamily f (dw w) (dw w')
  have mb := mem_evM_kfS_of_twisted_cocycle b1 b3 (fun s a k l => by
    have : ρ (s * 1) k l 0 - ρ 1 k l 0 = 0 := congrFun ((pl k l 0).2 [s] (by simp) (by simpa using a)) 1
    rwa [mul_one, map_one] at this) m (mw w')
  obtain ⟨γ, ⟨g1, g2⟩, -⟩ := derivation_with_given_values p X σ n ρ f (cw T β ∘ X.z)
  have t0 (s t) : cw T ρ (s * t) = cw T ρ s * ρ t + ρ s * cw T ρ t := by simpa only [Fintype.sum_unique] using leibniz_of_eq_sum_mul an nt o oO (κ := Unit) (U := fun _ => ρ) (V := fun _ => ρ) m (fun _ => ⟨m, m⟩) (by simp) s t
  have t1 (w s t) : cw T (cw (ev w) ρ) (s * t) = cw T (cw (ev w) ρ) s * ρ t + cw T ρ s * cw (ev w) ρ t + (cw (ev w) ρ s * cw T ρ t + ρ s * cw T (cw (ev w) ρ) t) :=
    (leibniz_of_eq_sum_mul an nt o oO (U := ![cw (ev w) ρ, ρ]) (V := ![ρ, cw (ev w) ρ]) (mw w) (Fin.forall_fin_two.2 ⟨⟨mw w, m⟩, m, mw w⟩) (fun s t => by rw [Fin.sum_univ_two]; exact (dw w).2 s t) s t).trans
      (by rw [Fin.sum_univ_two, Fin.sum_univ_two]; rfl)
  have t2 (s t) : cw T β (s * t) = cw T ρ s * β t + cw T (cw (ev w) ρ) s * cw (ev w') ρ t + cw T β s * ρ t + (ρ s * cw T β t + cw (ev w) ρ s * cw T (cw (ev w') ρ) t + β s * cw T ρ t) :=
    (leibniz_of_eq_sum_mul an nt o oO (U := ![ρ, cw (ev w) ρ, β]) (V := ![β, cw (ev w') ρ, ρ]) mb (Fin.forall_fin_succ.2 ⟨⟨m, mb⟩, Fin.forall_fin_two.2 ⟨⟨mw w, mw w'⟩, mb, m⟩⟩)
      (fun s t => by rw [Fin.sum_univ_three]; exact b3 s t) s t).trans (by rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl)
  obtain ⟨Ψ, r, τ, a1, a2, a3⟩ := exists_dualNumber_lift_trace_snd_eq ρ (dw w).2 (dw w').2 b3 t0 (t1 w) (t1 w') t2 g1.2
  refine ⟨Ψ, r, τ, fun q => ⟨by rw [a1, a2]; rfl, a2 q⟩, fun i => ?_, fun u t a b => ?_⟩
  · rw [a1, a2, b2, show γ (X.z i) = cw T β (X.z i) from congrFun g2 i, sub_self]; rfl
  · have k {F} (m : F ∈ evM X σ n (kfS O.toSubgroup)) (t) : cw T F (u t) = 0 := Matrix.ext fun k l => funext fun I => let ⟨c, h⟩ := m k l I; kx p X ν T u _ c _ t a b nt o oO h
    exact a3 _ (k mb t) (map_inv u t ▸ k m _)
end ProPGrothendieck.SurfaceGroupOuterActions.K
