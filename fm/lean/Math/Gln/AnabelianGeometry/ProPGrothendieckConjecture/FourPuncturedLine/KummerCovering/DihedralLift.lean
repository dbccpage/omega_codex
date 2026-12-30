import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerCovering.FieldAndPlane
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerCovering.EigenspaceRank

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Module Multiplicative TensorProduct ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.FourPuncturedLine.A
theorem baseChange_symmetrization_eq {k C V : Type} [Field k] [Field C] [Algebra k C] [AddCommGroup V] [Module k V] {S i : End k V} (c : Commute S i) {y y' u u' : C ⊗[k] V}
    (a : u = y + i.baseChange C y) (a' : u' = y' + i.baseChange C y') (e : y' = S.baseChange C y) : u' = S.baseChange C u := by
  rw [a, a', e, map_add, ← End.mul_apply, ← End.mul_apply, ← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, c.eq]
theorem nr_det {C V W : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] (c : C) (φ : V ≃ₗ[C] W) (T : End C V) : (c • φ.conj T).det = (c • T).det := by
  rw [← map_smul, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
theorem nr_grp {p : ℕ} [Fact p.Prime] {B G : Type} [Group B] [TopologicalSpace B] [Group G] {χ : B →* ℤ_[p]ˣ} {X : MovingFourthPointWithInvolution χ} {ψ : X.Q →* ℂ_[p]} {β m : ℕ} (h : X.IsCharacterOfSlopeAndLevel ψ β (m + 1)) (p2 : p ≠ 2)
    {o₀ : X.Q} (ho : ∀ q, X.io (X.io q) = o₀ * q * o₀⁻¹) {s : X.D →* MulAut X.Q} (s1 : ∀ d q, X.A.N.j (s d q) = d * X.A.N.j q * d⁻¹) {κ : X.Q →* nrA X ψ} (hκ : ∀ q y, (κ q).1 y = q * y * q⁻¹)
    {I : nrA X ψ} (hI : ∀ y, I.1 y = X.io y) (ρ : nrA X ψ →* G) (k2 : ∀ q q', ψ q = ψ q' → ρ (κ q) = ρ (κ q')) : (∀ q, ρ (κ q) ^ p ^ (m + 1) = 1) ∧
    ∃ σ : X.E → nrA X ψ, (∀ g q, ψ ((σ g).1 q) = ψ q) ∧ (∀ g (d : (nrA X ψ).comap s), X.A.N.π d = g → ∃ q, σ g = κ q * s.subgroupComap _ d ∨ σ g = κ q * (I * s.subgroupComap _ d)) ∧
      (∀ g q, Commute (ρ (σ g)) (ρ (κ q))) ∧ ∀ o, ρ (κ o * I) * ρ (κ o * I) = 1 ∧ (∀ q, ρ (κ q) * ρ (κ o * I) * ρ (κ q) = ρ (κ o * I)) ∧ (∀ g, Commute (ρ (σ g)) (ρ (κ o * I))) ∧
        (∀ d : (nrA X ψ).comap s, Commute (ρ (s.subgroupComap _ d)) (ρ (κ o * I)) → ρ (σ (X.A.N.π d)) = ρ (s.subgroupComap _ d) ∨ ρ (σ (X.A.N.π d)) = ρ (s.subgroupComap _ d) * ρ (κ o * I)) ∧
        ∀ d : (nrA X ψ).comap s, ∃ d' : (nrA X ψ).comap s, X.A.N.π d' = X.A.N.π d ∧ Commute (ρ (s.subgroupComap _ d')) (ρ (κ o * I)) := by
  have pp : p.Prime := Fact.out
  set t := s.subgroupComap (nrA X ψ)
  have ex : ∀ {σ τ : nrA X ψ}, (∀ y, X.A.N.j (σ.1 y) = X.A.N.j (τ.1 y)) → σ = τ := fun e => Subtype.ext (MulEquiv.ext fun y => X.A.N.inj (e y))
  have t1 : ∀ d y, X.A.N.j ((t d).1 y) = d.1 * X.A.N.j y * d.1⁻¹ := fun d => s1 d
  have k3 : ∀ σ q, σ * κ q = κ (σ.1 q) * σ := fun σ q => ex fun y => by simp [hκ]
  have kN : ∀ q, ρ (κ q) ^ p ^ (m + 1) = 1 := fun q => by rw [← map_pow, ← map_pow, k2 _ 1 (by rw [map_pow, character_pow_prime_pow_eq_one X h, map_one]), map_one, map_one]
  have kc : ∀ σ : nrA X ψ, (∀ q, ψ (σ.1 q) = ψ q) → ∀ q, Commute (ρ σ) (ρ (κ q)) := fun σ e q => by rw [Commute, SemiconjBy, ← map_mul, k3, map_mul, k2 _ _ (e q)]
  have kI : ∀ o q, ρ (κ o * I) * ρ (κ q) = (ρ (κ q))⁻¹ * ρ (κ o * I) := fun o q => by
    rw [← map_mul, k3, map_mul, k2 _ q⁻¹ (by simp only [Subgroup.coe_mul, MulAut.mul_apply, hκ, character_conj₄, hI, (character_involution_eq_inv h ho).2]), map_inv, map_inv]
  obtain ⟨b, hb⟩ := (pp.odd_of_ne_two p2).pow (n := m + 1)
  have od : ∀ o q, Commute (ρ (κ q)) (ρ (κ o * I)) → ρ (κ q) = 1 := fun o q c => by
    have := kN q
    rwa [hb, pow_succ, pow_mul, sq, mul_eq_one_iff_eq_inv.2 (mul_right_cancel (c.eq.trans (kI o q))), one_pow, one_mul] at this
  have jd : ∀ q (d : (nrA X ψ).comap s), ∃ d' : (nrA X ψ).comap s, X.A.N.π d' = X.A.N.π d ∧ t d' = κ q * t d := fun q d => by
    have : s (X.A.N.j q * d) = (κ q * t d).1 := MulEquiv.ext fun y => X.A.N.inj (by simp [s1, hκ, t1, mul_assoc])
    exact ⟨⟨_, show s _ ∈ _ from this ▸ (κ q * t d).2⟩, by rw [map_mul, (X.A.N.ex _).2 ⟨q, rfl⟩, one_mul], Subtype.ext this⟩
  have dj : ∀ d d', X.A.N.π d' = X.A.N.π d → ∃ q, d' = X.A.N.j q * d := fun d d' e =>
    ((X.A.N.ex (d' * d⁻¹)).1 (by rw [map_mul, map_inv, e, mul_inv_cancel])).imp fun q o => by rw [o, inv_mul_cancel_right]
  have : ∀ g, ∃ σ : nrA X ψ, (∀ q, ψ (σ.1 q) = ψ q) ∧ Commute (ρ σ) (ρ I) ∧ ∀ d : (nrA X ψ).comap s, X.A.N.π d = g → ∃ q, σ = κ q * t d ∨ σ = κ q * (I * t d) := fun g => by
    by_cases! e : ∀ d : (nrA X ψ).comap s, X.A.N.π d ≠ g
    · exact ⟨1, fun _ => rfl, by simp, fun d o => (e d o).elim⟩
    obtain ⟨d₀, rfl⟩ := e
    obtain ⟨q, e⟩ : ∃ q, I * t d₀ = κ q * t d₀ * I := by
      obtain ⟨d', a, b⟩ := X.cm d₀
      obtain ⟨q, rfl⟩ := dj _ _ a
      exact ⟨q, ex fun y => by simpa [hI, hκ, t1, mul_assoc] using b y _ (t1 d₀ y)⟩
    obtain ⟨τ, q, a1, a2, a3⟩ : ∃ τ q, (∀ y, ψ (τ.1 y) = ψ y) ∧ I * τ = κ q * τ * I ∧ (τ = t d₀ ∨ τ = I * t d₀) := (t d₀).2.2.2.elim (fun a => ⟨_, q, a, e, .inl rfl⟩) fun a =>
      ⟨_, I.1 q, fun y => by rw [Subgroup.coe_mul, MulAut.mul_apply, hI, (character_involution_eq_inv h ho).2, ← map_inv, a, inv_inv], by rw [← mul_assoc (κ _), ← k3]; nth_rw 1 [e]; simp only [mul_assoc], .inr rfl⟩
    refine ⟨κ (q ^ (b + 1)) * τ, fun y => by rw [Subgroup.coe_mul, MulAut.mul_apply, hκ, character_conj₄, a1], ?_, fun d o => ?_⟩
    · have := kI 1 (q ^ (b + 1))
      rw [map_one, one_mul] at this
      rw [Commute, SemiconjBy, map_mul, ← mul_assoc, this, mul_assoc _⁻¹, ← map_mul ρ I, a2, map_mul, map_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, map_pow, map_pow, ← pow_add,
        show b + 1 + (b + 1) = 2 * b + 1 + 1 by ring, pow_succ, ← hb, kN, one_mul]
    obtain ⟨r, e⟩ := dj _ _ o.symm
    have : t d₀ = κ r * t d := ex fun y => by simp [e, hκ, t1, mul_assoc]
    rcases a3 with rfl | rfl
    · exact ⟨_, .inl (by rw [this, ← mul_assoc, ← map_mul])⟩
    · exact ⟨_, .inr (by rw [this, ← mul_assoc I, k3 I, mul_assoc, ← mul_assoc, ← map_mul])⟩
  choose σ σ1 σ2 σ3 using this
  refine ⟨kN, σ, σ1, σ3, fun g => kc _ (σ1 g), fun o => ?_⟩
  have c1 : ∀ g, Commute (ρ (σ g)) (ρ (κ o * I)) := fun g => map_mul ρ _ _ ▸ (kc _ (σ1 g) o).mul_right (σ2 g)
  have σ4 : ∀ d : (nrA X ψ).comap s, ∃ q, σ (X.A.N.π d) = κ q * t d ∨ σ (X.A.N.π d) = κ o * I * (κ q * t d) := fun d => by
    obtain ⟨q, e | e⟩ := σ3 _ d rfl
    · exact ⟨q, .inl e⟩
    · exact ⟨I.1.symm (o⁻¹ * q), .inr (by rw [e, mul_assoc, ← mul_assoc I, k3 I, MulEquiv.apply_symm_apply, map_mul, map_inv]; group)⟩
  refine ⟨?_, fun q => by rw [mul_assoc, kI, mul_inv_cancel_left], c1, fun d c => ?_, fun d => ?_⟩
  · have e : κ o * I * (κ o * I) = κ (o * X.io o * o₀) := ex fun y => by simp [hκ, hI, ho, mul_assoc]
    rw [← map_mul, e, od o _ (by rw [← e, map_mul]; exact (Commute.refl _).mul_left (.refl _))]
  · have c' := c1 (X.A.N.π d)
    obtain ⟨q, e | e⟩ := σ4 d <;> rw [e] at c' ⊢
    · rw [map_mul ρ (κ q)] at c' ⊢
      exact .inl (by rw [od o q (by simpa only [mul_inv_cancel_right] using c'.mul_left c.inv_left), one_mul])
    · rw [map_mul ρ (_ * _), map_mul ρ (κ q)] at c' ⊢
      exact .inr (by rw [od o q (by simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using (Commute.refl _).inv_left.mul_left (c'.mul_left c.inv_left)), one_mul, c.eq])
  obtain ⟨q, e⟩ := σ4 d
  obtain ⟨d', a, b⟩ := jd q d
  have c' := c1 (X.A.N.π d)
  refine ⟨d', a, e.elim (fun e => b ▸ e ▸ c') fun e => ?_⟩
  rw [e, ← b, map_mul ρ (_ * _)] at c'
  simpa only [inv_mul_cancel_left] using (Commute.refl _).inv_left.mul_left c'
set_option maxHeartbeats 1600000 in
theorem nr_of (p0 : P0) : LiftsCommutingWithInvolution := by
  rintro p _ B _ _ _ χ X p2 β m ψ U h n ⟨o₀, ho⟩ hU
  have pp : p.Prime := Fact.out
  obtain ⟨ρ, hρ⟩ := nr_rho (X := X) (ψ := ψ)
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := nr_s X
  obtain ⟨κ, hκ⟩ : ∃ κ : X.Q →* nrA X ψ, ∀ q y, (κ q).1 y = q * y * q⁻¹ := ⟨MulAut.conj.codRestrict _ conj_mem_kerStabilizer, fun _ _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : nrA X ψ, ∀ y, I.1 y = X.io y := ⟨⟨_, (character_involution_eq_inv h ho).1⟩, fun _ => rfl⟩
  let t := s.subgroupComap (nrA X ψ)
  have mU : ∀ d, X.A.N.π d ∈ U → d ∈ (nrA X ψ).comap s := fun d o => ⟨(s2 d).1, (s2 d).2, character_comp_eq_or_eq_inv h p2 (σ := (s d).toMonoidHom) (hU.le o) (s2 d).1 (s1 d)⟩
  have k2 : ∀ q q', ψ q = ψ q' → ρ (κ q) = ρ (κ q') := fun q q' e => by
    let y : ψ.ker := ⟨q⁻¹ * q', by rw [MonoidHom.mem_ker, map_mul, ← e, mul_comm, character_mul_character_inv_eq_one]⟩
    rw [← inv_mul_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
    refine Units.ext (LinearMap.ext fun l => Subtype.ext (funext fun z => (hρ _ l z).trans ?_))
    have := (ge_h1.1 l.2).2.1 y (y⁻¹ * z * y)
    rw [mul_assoc, mul_inv_cancel_left, (ge_h1.1 l.2).2.1, add_comm, add_right_inj] at this
    rw [← map_inv]
    exact (congrArg l.1 (Subtype.ext ((hκ _ _).trans (by simp [y, mul_assoc])))).trans this.symm
  obtain ⟨kN, σ, σ1, σ3, kc, G⟩ := nr_grp h p2 ho s1 hκ hI ρ k2
  choose T hT using fun g => exists_end_of_character_invariant (σ g) (σ1 g)
  let x : X.E → ℚ_[p] := fun g => (χ (X.M.π g) : ℤ_[p])
  refine ⟨fun g => (algebraMap _ ℂ_[p] (x g) • T g).det, fun w η o δ ι hδ hι => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : (End ℚ_[p] (CuspKillingMapsOnCovering X ψ))ˣ →* End ℚ_[p] (Fin w → ℚ_[p]), ∀ u v, η (M u v) = u.1 (η v) :=
    ⟨η.symm.conjRingEquiv.toMonoidHom.comp (Units.coeHom _), fun u v => η.apply_symm_apply _⟩
  have mi : Function.Injective M := fun u u' e => Units.ext (LinearMap.ext (η.surjective.forall.2 fun v => by rw [← hM, ← hM, e]))
  have ac : ∀ τ : nrA X ψ, ActsInCoordinatesAs η (fun y z => τ⁻¹.1 z = y) (M (ρ τ)) := fun τ v y z e => by rw [hM, hρ]; exact congrArg _ (Subtype.ext e)
  have uq : ∀ (τ : nrA X ψ) {k T}, ActsInCoordinatesAs η k T → (∀ y, k y (τ.1 y)) → T = M (ρ τ) := fun τ k T a e => LinearMap.ext fun v => η.injective (Subtype.ext (funext fun z =>
    (a v (nrK τ⁻¹ z) z (by simpa [nrK] using e (τ.1.symm z))).trans (ac τ v _ z rfl).symm))
  obtain ⟨J, φ₁, j1, j2, j3⟩ := nr_hs h n η hδ
  have rk := nr_rk h (fun ψ h => ((p0 p B χ X p2 β _).2 ψ h n).1) n η hδ
  obtain rfl := uq (κ _) hδ (hκ _)
  obtain rfl := uq (κ o * I) hι fun y => by simp [hκ, hI]
  obtain ⟨i1, i2, c1, ky, su⟩ := G o
  have pr : IsPrimitiveRoot (ψ (X.A.N.S.c 3 (ofAdd 1))) (p ^ (m + 1)) := let ⟨_, _, a, b, _⟩ := h; b ▸ a
  obtain ⟨E, a, φ₀, r1, r2, r3, r4, r5, r6⟩ : ∃ (E : Subfield ℂ_[p]) (a : E →ₙ+* _) (φ : End.eigenspace ((M (ρ (κ (X.A.N.S.c 3 (ofAdd 1))))).baseChange ℂ_[p]) (ψ (X.A.N.S.c 3 (ofAdd 1)))⁻¹ ≃ₗ[ℂ_[p]] pl a),
      HasRankTwoOverNumberField a ∧ ActsThroughTraceOnNewPart a m (ψ (X.A.N.S.c 3 (ofAdd 1)))⁻¹ (M (ρ (κ (X.A.N.S.c 3 (ofAdd 1))))) (M (ρ (κ o * I))) ∧ (∀ (f : E →+* ℂ) e, (f e).im = 0) ∧
      (∀ e, a e ∈ Algebra.adjoin ℚ {M (ρ (κ (X.A.N.S.c 3 (ofAdd 1)))), M (ρ (κ o * I))}) ∧ M (ρ (κ o * I)) * a 1 = a 1 ∧ ∀ v, (φ v).1 = v.1 + (M (ρ (κ o * I))).baseChange ℂ_[p] v :=
    nr_alg p2 (i := M (ρ (κ o * I))) ((map_pow M _ _).symm.trans ((congrArg M (kN _)).trans M.map_one)) ((map_mul M _ _).symm.trans ((congrArg M i1).trans M.map_one))
    (((map_mul M _ _).trans (congrArg (· * _) (map_mul M _ _))).symm.trans (congrArg M (i2 _))) pr.inv rk
  have c2 : ∀ g e, Commute (M (ρ (σ g))) (a e) := fun g e => Algebra.commute_of_mem_adjoin_of_forall_mem_commute (r4 e) (by
    rintro _ (rfl | rfl)
    exacts [(kc g _).map M, (c1 g).map M])
  replace ky : ∀ d : (nrA X ψ).comap s, Commute (ρ (t d)) (ρ (κ o * I)) → M (ρ (σ (X.A.N.π d))) * a 1 = M (ρ (t d)) * a 1 := fun d c =>
    (ky d c).elim (fun e => congrArg (M · * a 1) e) fun e => (congrArg (M · * a 1) e).trans ((congrArg (· * a 1) (map_mul M _ _)).trans ((mul_assoc _ _ _).trans (congrArg _ r5)))
  replace su : ∀ g ∈ U, ∃ d : (nrA X ψ).comap s, X.A.N.π d = g ∧ Commute (ρ (t d)) (ρ (κ o * I)) := fun g u => by
    obtain ⟨d, rfl⟩ := X.A.N.surj g
    exact su ⟨d, mU d u⟩
  have ce : ∀ d, s d = 1 → x (X.A.N.π d) • M (ρ (σ (X.A.N.π d))) * a 1 = a 1 := fun d e => by
    have u : s d ∈ nrA X ψ := e ▸ one_mem _
    have e' : t ⟨d, u⟩ = 1 := Subtype.ext e
    refine (smul_mul_assoc _ _ _).trans ((congrArg (x (X.A.N.π d) • ·) (ky ⟨d, u⟩ (by rw [e', map_one]; exact .one_left _))).trans ?_)
    rw [e']
    simp [x, s5 d e]
  have pn : ∀ g, ActsOnPlaneAs a (x g • M (ρ (σ g)) * a 1) (algebraMap _ ℂ_[p] (x g) • (φ₁.trans φ₀).conj (T g)) := fun g => (φ₁.trans φ₀).surjective.forall.2 fun l => by
    have e : (φ₁ (T g l)).1 = (M (ρ (σ g))).baseChange ℂ_[p] (φ₁ l) := j1 (funext fun z => by rw [j3, hT, j2 _ _ (ac _) _ (nrK (σ g)⁻¹ z) z rfl, j3])
    have u : (a 1).baseChange ℂ_[p] (φ₀ (φ₁ l)) = φ₀ (φ₁ l) := (End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (φ₀ (φ₁ l)).2 1)).trans (one_smul _ _)
    rw [LinearMap.smul_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Submodule.coe_smul, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearMap.baseChange_mul, End.mul_apply, u,
      LinearMap.baseChange_smul, LinearMap.smul_apply, algebraMap_smul]
    exact congrArg (x g • ·) (baseChange_symmetrization_eq ((c1 g).map M) (r6 _) (r6 _) e)
  refine ⟨E, a, _, φ₁.trans φ₀, fun g => x g • M (ρ (σ g)) * a 1, r1, r2, r3, fun e => nr_int (r4 e), by simpa using ce 1 (map_one s), fun v => ?_, fun g u => ⟨fun g' u' => ?_,
    fun c => ((c2 g c).smul_left _).mul_left ((Commute.all _ _).map a), fun A o => ?_, fun d e c => e ▸ ce d (MulEquiv.ext fun q => X.A.N.inj ((s1 d q).trans (c q).mul_inv_cancel)), fun e A ⟨d, f, o⟩ => ?_, fun d S e k c => ?_⟩⟩
  · have cU : IsClosed (X.A.N.π ⁻¹' U) := by
      simp only [hU, Set.preimage_ofPred_eq, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact isClosed_le ((s4.pow 2).sub continuous_const).norm continuous_const
    have := isCompact_iff_compactSpace.1 cU.isCompact
    let F : X.A.N.π ⁻¹' U → End ℚ_[p] (Fin w → ℚ_[p]) := fun d => M (ρ (t ⟨d, mU d d.2⟩))
    have cF : ∀ v, Continuous (F · v) := fun v => (((CuspKillingMapsOnCovering X ψ).subtype ∘ₗ η.toLinearMap).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp η.injective))).isInducing.continuous_iff.2 <| continuous_pi fun z =>
      ((ge_h1.1 (η v).2).1.comp (Continuous.subtype_mk (f := fun d : X.A.N.π ⁻¹' U => s d.1⁻¹ z) ((s3 _).comp continuous_subtype_val.inv) fun d => (nrK (t ⟨d, mU d d.2⟩⁻¹) z).2)).congr fun d =>
        (ac _ v _ z (by rw [← map_inv]; rfl)).symm
    let Y := {d | ∀ v, F d (M (ρ (κ o * I)) v) = M (ρ (κ o * I)) (F d v)}
    have hY : ∀ d, d ∈ Y ↔ Commute (ρ (t ⟨d, mU d d.2⟩)) (ρ (κ o * I)) := fun d => LinearMap.ext_iff.symm.trans (commute_map_iff mi)
    have := isCompact_iff_compactSpace.1 (show IsClosed Y by
      simp only [Y, Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_eq (cF _) ((LinearMap.continuous_of_finiteDimensional _).comp (cF v))).isCompact
    have c0 : Continuous fun d : Y => d.1.1 := continuous_subtype_val.comp continuous_subtype_val
    have cq : Continuous fun d : Y => (⟨X.A.N.π d.1, d.1.2⟩ : U) := (X.A.N.π.continuous_toFun.comp c0).subtype_mk _
    refine continuousOn_iff_continuous_domRestrict.2 ((cq.isClosedMap.isQuotientMap cq fun ⟨g, u⟩ => ?_).continuous_iff.2
      (((continuous_subtype_val.comp (s4.comp c0)).smul ((cF (a 1 v)).comp continuous_subtype_val)).congr fun d => ?_))
    · obtain ⟨d, rfl, c⟩ := su g u
      exact ⟨⟨⟨d, u⟩, (hY _).2 c⟩, rfl⟩
    · exact congrArg (x _ • ·) (LinearMap.congr_fun (ky _ ((hY _).1 d.2)) v).symm
  · obtain ⟨d, rfl, c⟩ := su g u
    obtain ⟨d', rfl, c'⟩ := su g' u'
    have := ky (d * d') (by rw [map_mul, map_mul]; exact c.mul_left c')
    rw [Subgroup.coe_mul, map_mul X.A.N.π] at this
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [this, ky d c, map_mul t, map_mul ρ, map_mul M, mul_assoc, mul_assoc, ← ky d' c', ← mul_assoc (a 1), ← (c2 _ 1).eq, mul_assoc, ← map_mul a, mul_one]
    congr 1
    simp [x, mul_comm]
  · exact (congrArg LinearMap.det (LinearMap.ext fun v => Subtype.ext ((o v).trans (pn g v).symm))).trans (nr_det _ _ _)
  · subst f
    have k := character_conj_eq_of_prime_pow_dvd X h (σ := (s d).toMonoidHom) (by simp [e]) (s2 d).1 (s1 d)
    obtain ⟨q, f | f⟩ := σ3 _ ⟨d, mU d u⟩ rfl
    · refine ⟨ψ.toHomUnits q⁻¹, ?_⟩
      have := pn (X.A.N.π d)
      rw [show T (X.A.N.π d) = ψ q⁻¹ • A from LinearMap.ext fun l => Subtype.ext (funext fun z => ?_), map_smul] at this
      · simpa [x, e, Units.smul_def] using this
      rw [hT, f]
      exact (o l _ (MulAut.conjNormal q⁻¹ z) (by rw [← s1, mul_inv_rev, ← map_inv κ]; exact congrArg _ (((s d).apply_symm_apply _).trans (hκ _ _)).symm)).symm.trans (((p0_mem X).1 (A l).2).2.2 _ z)
    · have := σ1 (X.A.N.π d) (X.A.N.S.c 3 (ofAdd 1))
      rw [f, Subgroup.coe_mul, MulAut.mul_apply, hκ, character_conj₄, Subgroup.coe_mul, MulAut.mul_apply, hI, (character_involution_eq_inv h ho).2, character_inv] at this
      refine (p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 ((dvd_pow_self p m.succ_ne_zero).trans (pr.dvd_of_pow_eq_one 2 ?_)))).elim
      rw [sq]
      nth_rw 1 [← this]
      exact (congrArg (·⁻¹ * _) (k _)).trans (inv_mul_cancel₀ (pr.ne_zero (pow_ne_zero _ pp.ne_zero)))
  · subst e
    obtain rfl := uq (t ⟨d, mU d u⟩) k (s1 d)
    simp only [smul_mul_assoc]
    exact congrArg (x _ • ·) (ky _ (c.of_map mi))
end ProPGrothendieck.FourPuncturedLine.K
