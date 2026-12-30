import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.HodgeTateWeights.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GeometricInertiaDescent.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions (bc se_holds₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (senEigenvectors_of_senTheoryOnInertia)
open ProPGrothendieck.MarkedSurfaceGroups (ht_sen ht_desc ht_ev p0_holds)
open ProPGrothendieck.SenTheoryCharts (ex_holds₂ exp_log exp_zC_eq_zC_iff norm_coe_le_inv_prime_of_norm_lt_one norm_zC₂ galois_smul_zC)
section
variable {p : ℕ} [Fact p.Prime]
theorem exp_mulVec_eq_exp_smul_of_eigenvector {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ_[p]) (u : ι → ℂ_[p]) (z : ℂ_[p]) (hX : exp X ≠ 0)
    (hz : HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • z ^ n) (exp z)) (h : X *ᵥ u = z • u) : exp X *ᵥ u = exp z • u := by
  have s : Summable fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • X ^ n := by
    by_contra hs
    exact hX (by rw [exp_eq_tsum ℚ_[p]]; exact tsum_eq_zero_of_not_summable hs)
  have hs : HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • X ^ n) (exp X) := by
    rw [exp_eq_tsum ℚ_[p]]
    exact s.hasSum
  have pw : ∀ n : ℕ, X ^ n *ᵥ u = z ^ n • u := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  funext i
  have a : HasSum (fun n : ℕ => ∑ j, ((n.factorial : ℚ_[p])⁻¹ • X ^ n) i j * u j) (∑ j, exp X i j * u j) :=
    hasSum_sum fun j _ => (Pi.hasSum.1 (Pi.hasSum.1 hs i) j).mul_right (u j)
  have e : (fun n : ℕ => ∑ j, ((n.factorial : ℚ_[p])⁻¹ • X ^ n) i j * u j) = fun n => ((n.factorial : ℚ_[p])⁻¹ • z ^ n) * u i := funext fun n => by
    have := congrFun (pw n) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.smul_apply, smul_mul_assoc, ← Finset.smul_sum, this]
  rw [e] at a
  exact a.unique (hz.mul_right (u i))
theorem sen_extension_weight_zero_by_weight_one {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {r : E →* padicAbsGaloisGroup p} (rc : Continuous r) (hp : p ≠ 2)
    (ro : IsOpen (r.range : Set (padicAbsGaloisGroup p))) {d : ℕ} (m : E →* Matrix (Fin d) (Fin d) ℚ_[p]) (cm : Continuous m) (m1 : ∀ e, r e = 1 → m e = 1)
    (k : E → Fin d → ℚ_[p]) (ck : Continuous k) (k1 : ∀ e, r e = 1 → k e = 0) (kk : ∀ e e', k (e * e') = k e ᵥ* m e' + k e')
    (a : Fin d → ℂ_[p]) (ha : ∀ e, bc (m e) *ᵥ (fun i => r e • a i) = (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ))⁻¹ • a) :
    ∃ β γ : ℂ_[p], ∀ᶠ e in 𝓝 (1 : E), ∑ i, algebraMap ℚ_[p] ℂ_[p] (k e i) * r e • a i + r e • β - (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ))⁻¹ * β = r e • γ - γ := by
  classical
  let K : E → Matrix Unit (Fin d) ℚ_[p] := fun e => of fun _ j => k e j
  have K1 : ∀ e, r e = 1 → K e = 0 := fun e h => by ext i j; simp [K, k1 e h]
  let ρ : E →* Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℚ_[p] :=
    { toFun := fun e => fromBlocks (m e) 0 (K e) 1
      map_one' := by rw [map_one, K1 1 (map_one r), fromBlocks_one]
      map_mul' := fun e e' => by
        have : K (e * e') = K e * m e' + K e' := by ext i j; simp [K, kk, vecMul, dotProduct, Matrix.mul_apply]
        rw [fromBlocks_multiply, map_mul, this]
        simp }
  have cρ : Continuous ρ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with i | i <;> rcases j with j | j
    · exact (continuous_apply j).comp ((continuous_apply i).comp cm)
    · exact continuous_const
    · exact (continuous_apply j).comp ck
    · exact continuous_const
  have h1 : ∀ e, r e = 1 → ρ e = 1 := fun e h => by
    change fromBlocks (m e) 0 (K e) 1 = 1
    rw [m1 e h, K1 e h, fromBlocks_one]
  have bl : ∀ e (x : Fin d → ℂ_[p]) (y : ℂ_[p]), bc (ρ e) *ᵥ Sum.elim x (fun _ => y) = Sum.elim (bc (m e) *ᵥ x) fun _ => ∑ i, algebraMap ℚ_[p] ℂ_[p] (k e i) * x i + y := fun e x y => by
    change (fromBlocks (m e) 0 (K e) 1).map (algebraMap ℚ_[p] ℂ_[p]) *ᵥ _ = _
    rw [fromBlocks_map, fromBlocks_mulVec]
    funext i
    rcases i with i | i <;> simp [K, mulVec, dotProduct]
  have sl : ∀ (s : padicAbsGaloisGroup p) (x : Fin d → ℂ_[p]) (y : ℂ_[p]), (fun i => s • Sum.elim x (fun _ : Unit => y) i) = Sum.elim (fun i => s • x i) fun _ => s • y := fun s x y => by
    funext i
    rcases i with i | i <;> rfl
  obtain ⟨Θ, ⟨P, hP⟩, -⟩ := ht_sen rc p0_holds hp ro ρ cρ h1
  obtain ⟨H, oH, sj⟩ : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ t : H, t.1.1 ∈ r.range :=
    ⟨r.range.comap (padicInertiaSubgroup p).subtype, ro.preimage continuous_subtype_val, fun t => t.2⟩
  obtain ⟨σ, cσ, hσ⟩ := ht_desc rc sj ρ cρ h1
  obtain ⟨σ', cσ', hσ'⟩ := ht_desc rc sj m cm m1
  obtain ⟨ν, nt, se⟩ := se_holds₂ p H hp oH
  have eg := fun (κ : Type) [Fintype κ] [DecidableEq κ] (τ : H →* Matrix κ κ ℚ_[p]) k u (cτ : Continuous τ) => senEigenvectors_of_senTheoryOnInertia se_holds₂ p H κ τ _ k u hp oH cτ (((se κ τ cτ).1 _).2 rfl)
  obtain rfl : Θ = ν _ σ := ((se _ σ cσ).1 _).1 ⟨P, (ht_ev rc ro H hP).mono fun t ⟨e, u, m⟩ => by
    have := u trivial
    rw [← hσ e t m, m] at this
    exact this⟩
  let en : Fin d ⊕ Unit → ℂ_[p] := Sum.elim 0 fun _ => 1
  have be : ∀ e, bc (ρ e) *ᵥ (fun i => r e • en i) = en := fun e => by
    change bc (ρ e) *ᵥ (fun i => r e • Sum.elim (0 : Fin d → ℂ_[p]) (fun _ : Unit => (1 : ℂ_[p])) i) = _
    rw [sl, bl]
    have z0 : r e • (0 : ℂ_[p]) = 0 := smul_zero _
    have z1 : r e • (1 : ℂ_[p]) = 1 := smul_one _
    funext i
    rcases i with i | i
    · change ∑ j, algebraMap ℚ_[p] ℂ_[p] (m e i j) * r e • (0 : ℂ_[p]) = 0
      rw [z0]
      simp
    · change ∑ j, algebraMap ℚ_[p] ℂ_[p] (k e j) * r e • (0 : ℂ_[p]) + r e • (1 : ℂ_[p]) = 1
      rw [z0, z1]
      simp
  have E0 : ν _ σ *ᵥ en = 0 := by
    have := eg _ σ 0 en cσ (.of_forall fun t => by
      obtain ⟨e, u⟩ := sj t
      have := be e
      rw [u] at this
      rw [hσ e t u, zpow_zero, one_smul]
      exact this)
    simpa using this
  have E1 : ν _ σ' *ᵥ a = -a := by
    have := eg _ σ' (-1) a cσ' (.of_forall fun t => by
      obtain ⟨e, u⟩ := sj t
      have := ha e
      rw [u] at this
      rw [hσ' e t u, _root_.zpow_neg_one]
      exact this)
    simpa using this
  let A : Matrix (Fin d) (Fin d ⊕ Unit) ℚ_[p] := fromCols 1 0
  have bA : ∀ v : Fin d ⊕ Unit → ℂ_[p], bc A *ᵥ v = v ∘ Sum.inl := fun v => by
    change (fromCols (1 : Matrix (Fin d) (Fin d) ℚ_[p]) (0 : Matrix (Fin d) Unit ℚ_[p])).map (algebraMap ℚ_[p] ℂ_[p]) *ᵥ v = _
    rw [fromCols_map, fromCols_mulVec]
    simp
  have N := (nt.2 _ _ σ σ' cσ cσ').1 A (.of_forall fun t => by
    obtain ⟨e, u⟩ := sj t
    rw [hσ e t u, hσ' e t u]
    change fromCols 1 0 * fromBlocks (m e) 0 (K e) 1 = m e * fromCols 1 0
    rw [fromCols_mul_fromBlocks, mul_fromCols]
    simp)
  let a0 : Fin d ⊕ Unit → ℂ_[p] := Sum.elim a fun _ => 0
  have T1 : (ν _ σ *ᵥ a0) ∘ Sum.inl = -a := by
    rw [← bA, mulVec_mulVec, N, ← mulVec_mulVec, bA]
    exact E1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (ν _ σ *ᵥ a0) (Sum.inr ()) := ⟨_, rfl⟩
  let u : Fin d ⊕ Unit → ℂ_[p] := Sum.elim a fun _ => -τ
  have Eu : ν _ σ *ᵥ u = (-1 : ℂ_[p]) • u := by
    have e : u = a0 - τ • en := by
      funext i
      rcases i with i | i <;> simp [u, a0, en]
    rw [e, mulVec_sub, mulVec_smul, E0, smul_zero, sub_zero]
    funext i
    rcases i with i | i
    · change (ν _ σ *ᵥ a0) (Sum.inl i) = (-1 : ℂ_[p]) * (a i - τ * 0)
      rw [show (ν _ σ *ᵥ a0) (Sum.inl i) = -a i from congrFun T1 i]
      ring
    · change (ν _ σ *ᵥ a0) (Sum.inr ()) = (-1 : ℂ_[p]) * ((0 : ℂ_[p]) - τ * 1)
      rw [← hτ]
      ring
  let x := P⁻¹.1 *ᵥ u
  let f := P⁻¹.1 *ᵥ en
  have Pf : P.1 *ᵥ f = en := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  obtain ⟨i₀, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra hc
    push Not at hc
    have f0 : f = 0 := funext hc
    have := congrFun Pf (Sum.inr ())
    rw [f0, mulVec_zero] at this
    simp [en] at this
  refine ⟨-τ, x i₀ / f i₀, ?_⟩
  have cχ : ∀ᶠ e in 𝓝 (1 : E), (p : ℤ_[p]) ∣ ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
    have c1 : Continuous fun e : E => ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := (padicCyclotomicChar_cont.comp rc).sub continuous_const
    have : {z : ℤ_[p] | ‖z‖ < 1} ∈ 𝓝 (((padicCyclotomicChar (r 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
      rw [map_one, map_one, Units.val_one, sub_self]
      exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [c1.continuousAt this] with e he
    exact (PadicInt.norm_lt_one_iff_dvd _).1 he
  filter_upwards [hP, cχ] with e he hc
  obtain ⟨l, hl, el, -⟩ := exp_log ex_holds₂ hp hc
  have el' := (exp_zC_eq_zC_iff ex_holds₂ hp hl).2 el
  have R := he trivial l hl el'
  obtain ⟨X, hX⟩ : ∃ X, X = zC p l • ν _ σ := ⟨_, rfl⟩
  rw [← hX] at R
  have uW : IsUnit (bc (ρ e) * P.1.map (r e • ·)) :=
    (((Group.isUnit e).map ρ).map (algebraMap ℚ_[p] ℂ_[p]).mapMatrix).mul (P.isUnit.map (MulSemiringAction.toRingHom _ ℂ_[p] (r e)).mapMatrix)
  have uX : IsUnit (exp X) := (Units.isUnit_mul_units _ P).1 (R ▸ uW)
  have ex := (ex_holds₂ p ℂ_[p] hp (by simp)).1
  have nl : ‖zC p l‖ ≤ (p : ℝ)⁻¹ := by rw [norm_zC₂]; exact norm_coe_le_inv_prime_of_norm_lt_one hl
  have nl' : ‖-zC p l‖ ≤ (p : ℝ)⁻¹ := by rwa [norm_neg]
  have n0 : ‖(0 : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by rw [norm_zero]; positivity
  have F0 : exp X *ᵥ en = en := by
    have := exp_mulVec_eq_exp_smul_of_eigenvector X en 0 uX.ne_zero (ex 0 0 n0 n0).1 (by rw [hX, smul_mulVec, E0, smul_zero, zero_smul])
    rwa [exp_zero, one_smul] at this
  have ei : exp (-zC p l) = (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ))⁻¹ := by
    have := (ex _ _ nl' nl).2.2 (Commute.all _ _)
    rw [neg_add_cancel, exp_zero, el'] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have Fu : exp X *ᵥ u = (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ))⁻¹ • u := by
    rw [← ei]
    exact exp_mulVec_eq_exp_smul_of_eigenvector X u _ uX.ne_zero (ex _ _ nl' nl').1 (by rw [hX, smul_mulVec, Eu, smul_smul, mul_neg_one])
  have key : ∀ y y' : Fin d ⊕ Unit → ℂ_[p], bc (ρ e) *ᵥ (fun i => r e • y i) = exp X *ᵥ y' → (fun i => r e • (P⁻¹.1 *ᵥ y) i) = P⁻¹.1 *ᵥ y' := fun y y' h => by
    have e1 : (fun i => r e • y i) = P.1.map (r e • ·) *ᵥ fun i => r e • (P⁻¹.1 *ᵥ y) i := by
      funext i
      have := RingHom.map_mulVec (MulSemiringAction.toRingHom _ ℂ_[p] (r e)) P.1 (P⁻¹.1 *ᵥ y) i
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
      exact this
    rw [e1, mulVec_mulVec, R, ← mulVec_mulVec] at h
    rw [← mulVec_injective_of_isUnit uX h, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have kf := key en en ((be e).trans F0.symm)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i, algebraMap ℚ_[p] ℂ_[p] (k e i) * r e • a i + r e • -τ - (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ))⁻¹ * -τ := ⟨_, rfl⟩
  have kx := key u (u + δ • en) (by
    change bc (ρ e) *ᵥ (fun i => r e • Sum.elim a (fun _ : Unit => -τ) i) = _
    rw [sl, bl, ha, mulVec_add, mulVec_smul, Fu, F0]
    funext i
    rcases i with i | i
    · simp [u, en]
    · simp [u, en, hδ])
  rw [← hδ]
  have a1 : r e • x i₀ = x i₀ + δ * f i₀ := by
    have := congrFun kx i₀
    rw [mulVec_add, mulVec_smul] at this
    exact this
  have a2 : r e • f i₀ = f i₀ := congrFun kf i₀
  have a3 : r e • (x i₀ / f i₀) = r e • x i₀ / r e • f i₀ := map_div₀ (MulSemiringAction.toRingHom _ ℂ_[p] (r e)) _ _
  rw [a3, a1, a2, add_div, mul_div_assoc, div_self hi, mul_one, add_sub_cancel_left]
end
end ProPGrothendieck.MotivicMarkedExtensions.W
