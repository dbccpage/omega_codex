import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.SemilinearAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {h r : ℕ}
def q1_e (j : Ix h) : ℂ_[p] := j.elim (fun _ => 1) fun _ => -1
theorem q1_ne (j : Ix h) : q1_e (p := p) j ≠ 0 := by rcases j with j | j <;> simp [q1_e]
theorem symplectic_single_eq_sign_mul_swap (j : Ix h) (v : Ix h → ℂ_[p]) : sy (Pi.single j 1) v = q1_e j * v j.swap := by
  rcases j with j | j <;> simp [sy, q1_e, Pi.single_apply]
theorem q1_one (i : Ix h) (d v : Ix h → ℂ_[p]) (H : ∀ m ≠ i.swap, v m = 0) : sy d v = q1_e i * d i * v i.swap := by
  have : v = Pi.single i.swap (v i.swap) := funext fun m => by
    by_cases e : m = i.swap
    · simp [e]
    · simp [e, H m e]
  rw [this]
  rcases i with j | j <;> simp [sy, q1_e, Pi.single_apply]
theorem q1_sum (u : Ix h → ℂ_[p]) (v : Fin r → Ix h → ℂ_[p]) (w : Fin r → ℂ_[p]) : sy u (fun m => ∑ k, v k m * w k) = ∑ k, sy u (v k) * w k := by
  simp only [sy, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
variable {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {x : Ix h → Y.Q}
theorem q1_rel (hs : Y.IsSurfaceSystemOf O x) {ψ c : Y.Q → ℂ_[p]} (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : sy (ψ ∘ x - 1) (c ∘ x) = 0 := by
  obtain ⟨-, z, hx, hz⟩ := hs
  obtain rfl : x = fun i => (z i : Y.Q) := funext hx
  obtain ⟨F, hF⟩ := exists_affineHom_of_zc H
  refine (rel_c_eq_sy (F ∘ z) _ _ (fun i => by simp [hF]) (fun i => (hF _).2)).symm.trans ?_
  have := map_surface_relator₃ F (z ∘ .inl) (z ∘ .inr)
  rw [hz.2.1, map_one] at this
  exact congrArg kzG.c this.symm
theorem q1_det (D : k1_D p O) (hs : Y.IsSurfaceSystemOf O x) {i : Ix h} {e : Fin r → Ix h} (en : EnumeratesComplementOfPair₂ i e)
    (kk : ∀ (ψ : Y.Q → ℂ_[p]) j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (kc O x i ψ j) ∧ kc O x i ψ j ∘ x = kv i j (ψ ∘ x - 1))
    (ψ : CharacterSpace₂ p O) (h0 : ψ.1 (x i) - 1 ≠ 0) (h1 : ψ.1 (D.κ (x i)) - 1 ≠ 0) : (my O x i e D.κ ψ.1).det ≠ 0 := by
  intro hd
  have hx : ∀ i, x i ∈ O := fun i => by obtain ⟨-, z, hz, -⟩ := hs; rw [hz]; exact (z i).2
  obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ.1 ∘ D.κ) 0 := (D.one.T ψ).2.1
  let c : Y.Q → ℂ_[p] := fun u => ∑ k, kc O x i (ψ.1 ∘ D.κ) (e k) (D.κ.symm u) * w k
  have z2 : NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c := by
    have := D.one.inv.zc (k1_sum z1 (fun k => (kk _ (e k) z1).1) w)
    convert this using 1
    · funext u; simp [k1_D.one, k1_D.inv]
    · rfl
  let v : Ix h → ℂ_[p] := (ψ.1 (x i) - 1) • c ∘ x - c (x i) • (ψ.1 ∘ x - 1)
  have v1 : ∀ m ≠ i.swap, v m = 0 := fun m hm => by
    by_cases hi : m = i
    · simp [v, hi, mul_comm]
    obtain ⟨j, hj⟩ := (en.2 m.swap).2 ⟨fun a => hm (by simp [← a]), fun a => hi (Sum.swap_leftInverse.injective a)⟩
    have := congrFun hw j
    simp only [Matrix.mulVec, dotProduct, my, Matrix.of_apply, symplectic_single_eq_sign_mul_swap, hj, Sum.swap_swap, mul_assoc, ← Finset.mul_sum, Pi.zero_apply, mul_eq_zero, q1_ne, false_or] at this
    rw [← this]
    simp only [v, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have v2 : v i.swap = 0 := by
    have := q1_one i (ψ.1 ∘ x - 1) v v1
    rw [symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, q1_rel hs z2, symplecticForm_self₃, mul_zero, mul_zero, sub_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (q1_ne i) h0)
  have z3 : c ∘ x = (fun u => c (x i) / (ψ.1 (x i) - 1) * (ψ.1 u - 1)) ∘ x := by
    funext m
    have : v m = 0 := if a : m = i.swap then a ▸ v2 else v1 m a
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Pi.one_apply] at this
    simp only [Function.comp]
    rw [div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination this
  have z4 := (((systemsCocyclesSecondHomology_holds p Y O).2 h x hs).2.2.1 _ _ _ _ z2 (coboundary_isCocycle ψ.2.1 _) rfl).2 z3
  generalize c (x i) / (ψ.1 (x i) - 1) = b at z4
  have z5 : (fun m => ∑ k, kv i (e k) ((ψ.1 ∘ D.κ) ∘ x - 1) m * w k) = b • ((ψ.1 ∘ D.κ) ∘ x - 1) := funext fun m => by
    refine Eq.trans ?_ (z4 ((D.mem _).2 (hx m)))
    simp only [c, MulEquiv.symm_apply_apply, ← (kk _ _ z1).2, Function.comp]
  have z6 := fun u => congrArg (sy u) z5
  simp only [q1_sum, symplecticForm_koszulVector, symplecticForm_smul_right₂] at z6
  have ne := fun k => (en.2 (e k)).1 ⟨k, rfl⟩
  have sw : i ≠ i.swap := by rcases i with j | j <;> simp
  have b0 : b = 0 := by
    have := z6 (Pi.single i.swap 1)
    rw [symplectic_single_eq_sign_mul_swap, Sum.swap_swap, Finset.sum_eq_zero fun k _ => by simp [(ne k).2, sw]] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (mul_ne_zero (q1_ne _) h1)
  refine w0 (funext fun j => ?_)
  have := z6 (Pi.single (e j) 1)
  rw [b0, zero_mul, Finset.sum_eq_single j (fun k _ hk => by simp [en.1.ne hk, (ne j).1.symm]) (by simp)] at this
  simpa [(ne j).1.symm, h1] using this
end
theorem q1_of (hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) (rj : KoszulCocycleRows) : Q1 := by
  intro p _ Y S O h x hs ch X A _ r i e en
  have qe := hB.1 p Y S O h x hs ch
  have wa := (hB.2.1 p Y S O h x hs ch).1
  have r1 := fun j => (rj p Y S O h x hs ch X A i j).1
  have hx : ∀ i, x i ∈ O := fun i => by obtain ⟨-, z, hz, -⟩ := hs; rw [hz]; exact (z i).2
  let D : A.E → k1_D p O := fun e => ⟨MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] (X.res e.1.1), e.1.2, norm_padicAbsGalois_smul _, e.2.1,
    e.2.1.continuous_symm_of_equiv_compact_to_t2 (f := e.1.2.toEquiv), ch _ e.2.1⟩
  let t : Y.Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, wa u⟩ - 1
  let y : A.E → Ix h → Ix h → AnalyticFunctionAlgebra₂ p O := fun g k j => (D g).one.S ⟨_, r1 k _ (((D g).inv.mem _).2 (hx j))⟩
  let a : A.E → Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O) := fun g => .of fun j k => q1_e (p := p) (e j) • (t (x i) * y g (e k) (e j).swap - y g (e k) i * t (x (e j).swap))
  have ha : ∀ g ψ j k, (a g j k).1 ψ = my O x i e g.1.2 ψ.1 j k := fun g ψ j k => by
    simp only [my, Matrix.of_apply, symplectic_single_eq_sign_mul_swap]
    rfl
  have t0 : t (x i) ≠ 0 := fun h => by
    obtain ⟨ψ, hψ⟩ := (qe.1 fun _ => 1 + p).1 fun _ => by rw [add_sub_cancel_left]; exact norm_p_padicComplex_lt_one
    have h2 : ψ.1 (x i) - 1 = 0 := congrFun (congrArg Subtype.val h) ψ
    rw [show ψ.1 (x i) = 1 + p from congrFun hψ i, add_sub_cancel_left] at h2
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h2)
  have hd : ∀ g, ((a g).map (algebraMap _ (Cu.F (p := p) O))).det ≠ 0 := fun g h => by
    have h1 : (a g).det = 0 := IsFractionRing.injective (AnalyticFunctionAlgebra₂ p O) (Cu.F (p := p) O) (by rw [RingHom.map_det, map_zero]; exact h)
    refine mul_ne_zero t0 ((D g).one.S.map_ne_zero_iff.2 t0) (Subtype.ext (funext fun ψ => ?_))
    by_contra hn
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 (show (ψ.1 (x i) - 1) * (ψ.1 (g.1.2 (x i)) - 1) ≠ 0 from hn)
    refine q1_det (D g) hs en (fun ψ j z => ?_) ψ n1 n2 ?_
    · obtain ⟨c, c1, c2, -⟩ := (qe.2.2 ψ (kv i j (ψ ∘ x - 1)) z).2 (by rw [symplecticForm_koszulVector]; ring)
      exact Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = kv i j (ψ ∘ x - 1)) ⟨c, c1, c2⟩
    have := congrArg ((Pi.evalAlgHom ℂ_[p] _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val) h1
    rw [AlgHom.map_det, map_zero] at this
    refine Eq.trans ?_ this
    exact congrArg Matrix.det (Matrix.ext fun j k => (ha g ψ j k).symm)
  refine ⟨fun g => IsFractionRing.ringEquivOfRingEquiv (D g).S, fun g => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd g), fun g => ⟨fun φ => ⟨(D g).S φ, IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _, fun ψ ψ' h => ?_⟩, a g, rfl, ha g⟩⟩
  have : (D g).T ψ' = ψ := Subtype.ext (funext fun u => (RingEquiv.symm_apply_eq _).2 (h u))
  rw [← this]; rfl
end ProPGrothendieck.HyperbolicCurves
