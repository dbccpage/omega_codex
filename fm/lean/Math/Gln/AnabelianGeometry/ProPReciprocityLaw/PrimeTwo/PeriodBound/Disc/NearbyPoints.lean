import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.RadiusOfConvergence

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc

open Filter Topology Matrix MumfordTateTateForms.LG

variable {ι : ℂ ≃+* ℂ_[2]} {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g}
  {c : Fin g → ℕ} {w v : Fin n → ℂ} {r : ℝ} {x : Fin n → ℂ_[2]}

theorem exists_slope {X R E : Type} [CommRing R] [NormedField E] {L : Filter X} {φ : X → R →+* E} {φ₀ : R →+* E}
    {a b : X → E} {a₀ : E} (hφ : ∀ p, Tendsto (φ · p) L (𝓝 (φ₀ p))) (ha : Tendsto a L (𝓝 a₀))
    (hb : Tendsto b L (𝓝 a₀)) (A : Polynomial R) : ∃ Q : X → E, Tendsto Q L (𝓝 (A.derivative.eval₂ φ₀ a₀)) ∧
      ∀ t, Q t * (a t - b t) = A.eval₂ (φ t) (a t) - A.eval₂ (φ t) (b t) := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
    obtain ⟨Q, hQ, e⟩ := hA
    obtain ⟨Q', hQ', e'⟩ := hB
    exact ⟨_, by simpa only [map_add, Polynomial.eval₂_add] using hQ.add hQ', fun t => by
      rw [add_mul (Q t) (Q' t), e, e', Polynomial.eval₂_add, Polynomial.eval₂_add, add_sub_add_comm]⟩
  | monomial k p =>
    refine ⟨fun t => φ t p * ∑ i ∈ Finset.range k, a t ^ i * b t ^ (k - 1 - i), ?_, fun t => ?_⟩
    · rw [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, map_mul, map_natCast, mul_assoc,
        ← geom_sum₂_self]
      exact (hφ p).mul (tendsto_finsetSum _ fun i _ => (ha.pow _).mul (hb.pow _))
    · rw [mul_assoc, geom_sum₂_mul, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, mul_sub]

theorem eventually_primitive_eq_hensel (hF : Φ.Fam l) (hw : w ∈ Φ.T) {X : Type} {L : Filter X} {s s' : X → Fin n → ℂ}
    (hs : Tendsto s L (nearby ι Φ w)) (hs' : Tendsto s' L (nearby ι Φ w)) :
    ∀ᶠ t in L, Φ.y (s t) = Φ.y (s' t) → Φ.a (s t) = Φ.a (s' t) := by
  obtain ⟨A, u, u', -, bezout, root⟩ := hF.etale
  let φ (y : Fin n → ℂ) : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* ℂ_[2] :=
    ι.toRingHom.comp (MvPolynomial.aeval y).toRingHom
  have root (τ) (hτ : τ ∈ Φ.T) : A.eval₂ (φ (Φ.y τ)) (ι (Φ.a τ)) = 0 :=
    (Polynomial.hom_eval₂ A _ ι.toRingHom _).symm.trans (by rw [root τ hτ, map_zero])
  have simple : A.derivative.eval₂ (φ (Φ.y w)) (ι (Φ.a w)) ≠ 0 := fun e => by
    have := congrArg (Polynomial.eval₂ (φ (Φ.y w)) (ι (Φ.a w))) bezout
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, root w hw, e, mul_zero, add_zero,
      Polynomial.eval₂_C] at this
    exact (map_ne_zero ι).2 (hF.dom.2.2 w hw) this.symm
  obtain ⟨Q, hQ, e⟩ := exists_slope (φ := fun t => φ (Φ.y (s t))) (φ₀ := φ (Φ.y w))
    (fun p => (tendsto_aeval p).comp hs) (tendsto_nearby.1 hs).2.2 (tendsto_nearby.1 hs').2.2 A
  filter_upwards [hQ.eventually_ne simple, hs.eventually eventually_mem, hs'.eventually eventually_mem]
    with t ne mem mem' hy
  have := e t
  rwa [root _ mem, hy, root _ mem', sub_self, mul_eq_zero_iff_left ne, sub_eq_zero, ι.injective.eq_iff] at this

theorem regular_apply_eq {v' : Fin n → ℂ} (hy : Φ.y v = Φ.y v') (ha : Φ.a v = Φ.a v') {G : Fn n} (hG : G ∈ Φ.Reg) :
    G v = G v' := by
  induction hG using Algebra.adjoin_induction with
  | mem G h => rcases h with rfl | rfl | ⟨i, rfl⟩ <;> simp only [hy, ha]
  | algebraMap c => rfl
  | add F G _ _ h h' => exact congrArg₂ (· + ·) h h'
  | mul F G _ _ h h' => exact congrArg₂ (· * ·) h h'

theorem val_of_regular (hF : Φ.Fam l) (hw : w ∈ Φ.T) (regular : ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w x G = ι (G v))
    (hv : v ∈ Φ.T) {f : BaseFunction Φ} (hf : f ∈ RegK Φ K₀) : Φ.val ι.toRingHom w x (MumfordTateTateForms.LG.ext Φ f) = ι (f ⟨v, hv⟩) := by
  obtain ⟨G, hG, rfl⟩ := exists_reg hf
  rw [val_res hF _ hw, regular G hG]

variable (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l)
include hS hF

theorem standing : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩

namespace IsRadius

variable (D : IsRadius ι Φ w r)
include D

theorem exists_point (hx : ‖x - ι ∘ Φ.y w‖ < r) :
    ∃ v ∈ Φ.T, ι ∘ Φ.y v = x ∧ ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w x G = ι (G v) := by
  obtain ⟨ψ, hψ⟩ := exists_sumHom hF D.mem hx D.base
  obtain ⟨v, hv⟩ := hS.full (ι.symm.toRingHom.comp ψ) fun f a _ e =>
    ι.symm_apply_eq.2 (by rw [hψ, e]; exact val_cst hF _ D.mem x a)
  have regular (G) (hG : G ∈ Φ.Reg) : Φ.val ι.toRingHom w x G = ι (G v) := by
    have := ι.symm_apply_eq.1 (hv ⟨_, reg_mem (standing hS hF) ⟨G, hG⟩⟩)
    rwa [hψ, val_res hF _ D.mem] at this
  exact ⟨v, v.2, funext fun i => (regular _ (coordinate_mem_regular i)).symm.trans (val_coordinate hF D.mem i), regular⟩

theorem exists_section : ∃ s, Tendsto s (𝓝 (ι ∘ Φ.y w)) (nearby ι Φ w) ∧ ∀ᶠ x in 𝓝 (ι ∘ Φ.y w),
    ι ∘ Φ.y (s x) = x ∧ ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w x G = ι (G (s x)) := by
  obtain ⟨s, hs⟩ := ((eventually_norm_sub_lt (ι ∘ Φ.y w) D.pos).mono fun _ => D.exists_point hS hF).choice
  exact ⟨s, tendsto_nearby.2 ⟨hs.mono fun _ h => h.1, tendsto_id.congr' (hs.mono fun _ h => h.2.1.symm),
    ((D.reg (standing hS hF) primitive_mem_regular).tendsto_val hF D.mem D.pos).congr' (hs.mono fun _ h => h.2.2 _ primitive_mem_regular)⟩,
    hs.mono fun _ h => h.2⟩

theorem nhds_le_map : 𝓝 (ι ∘ Φ.y w) ≤ (nearby ι Φ w).map (ι ∘ Φ.y ·) := by
  obtain ⟨s, hs, h⟩ := D.exists_section hS hF
  exact le_map_of_right_inverse (h.mono fun _ h => h.1) hs

theorem eventually_regular :
    ∀ᶠ v in nearby ι Φ w, ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w (ι ∘ Φ.y v) G = ι (G v) := by
  obtain ⟨s, hs, h⟩ := D.exists_section hS hF
  filter_upwards [tendsto_coordinates_nearby.eventually h, eventually_primitive_eq_hensel hF D.mem (hs.comp tendsto_coordinates_nearby) tendsto_id]
    with v hv ha G hG
  have hy := ι.injective.comp_left hv.1
  rw [hv.2 G hG, regular_apply_eq hy (ha hy) hG]

theorem sum_thetaJets_eq_up_to_labels_keeping_weilPairing (hx : ‖x - ι ∘ Φ.y w‖ < r) (hv : v ∈ Φ.T)
    (regular : ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w x G = ι (G v)) {N : ℕ} (hN : Odd N) :
    ∃ U : Mx g ℤ, (Uᵀ * MumfordTateTateForms.StandardAlternatingMatrix₂ ℤ g * U).map Int.cast = MumfordTateTateForms.StandardAlternatingMatrix₂ (ZMod N) g ∧ ∀ m i α,
      Φ.val ι.toRingHom w x (MumfordTateTateForms.LG.ext Φ (dz Φ N m i α)) = ι (MumfordTateTateForms.LG.ext Φ (dz Φ N (U *ᵥ m) i α) v) := by
  obtain ⟨ψ, hψ⟩ := exists_sumHom hF D.mem hx (R := convergentOn ι hF D.mem D.pos) fun _ h => h
  obtain ⟨U, weil, hU⟩ := exists_label (standing hS hF) hN.pos.ne' (R := convergentOn ι hF D.mem D.pos)
    D.base ((mem_convergentOn _ _).2 (D.root hF N)) (fun m i α => (mem_convergentOn _ _).2 (D.jets N hN m i α))
    ψ ι.toRingHom ⟨v, hv⟩
    (fun f hf => (hψ f).trans (val_of_regular hF D.mem regular hv hf)) ((hψ _).trans (val_cst hF _ D.mem x _))
  rw [hS.E_eq] at weil
  exact ⟨U, weil.trans (LevelRing.Z.map_standardSymplectic (g := g) (Int.castRingHom (ZMod N)) :), fun m i α => by
    have := hU m i α
    simp only [hψ] at this
    rw [extendZero_apply_of_mem _ _ hv, this]
    rfl⟩

end IsRadius

variable [Fact l.Prime]

theorem periodMatrix_similitude_legendre_relation (hv : v ∈ Φ.T) :
    (Φ.per v)ᵀ * MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g * Φ.per v = (2 * Real.pi * Complex.I : ℂ)⁻¹ • MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g := by
  have := ProP.Count.Periods.legendre hS hF v hv
  rwa [MumfordTateTateForms.AH.Leg, Matrix.mul_smul, smul_right_inj Complex.two_pi_I_ne_zero, transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, ← eq_inv_smul_iff₀ Complex.two_pi_I_ne_zero] at this

theorem exists_carries (hw : w ∈ Φ.T) (hv : v ∈ Φ.T) (hx : ‖ι ∘ Φ.y v - ι ∘ Φ.y w‖ < r)
    (tower : ∀ ν, ∀ f ∈ LevelRing Φ K₀ (l ^ ν), Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ f))
    (per : ∀ i j, Converges ι Φ w r (Φ.per · i j))
    (regular : ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w (ι ∘ Φ.y v) G = ι (G v)) :
    ∃ (γ : Mx g ℤ_[l]) (T : _), Carries ι Φ w v γ T := by
  have point : LevelRing.C.IsTowerPoint l Φ K₀ (Φ.val ι.toRingHom w (ι ∘ Φ.y v)) := fun ν =>
    (exists_sumHom hF hw hx (tower ν)).imp fun ψ hψ f G e =>
      (hψ f).trans (val_congr hF hw fun τ hτ => (extendZero_apply_of_mem _ τ hτ).trans (e _))
  have fibre := LevelRing.C.pt_ev (l := l) (K := K₀) ι.toRingHom hv
  obtain ⟨γ, χ, law⟩ := LevelRing.C.lemA (standing hS hF) fibre point (same_of_regular hF hw regular hv)
  obtain rfl := law.one fibre fun _ => Raw.val_const _
  obtain ⟨T, hT⟩ : ∃ T, sumMatrix ι Φ w (ι ∘ Φ.y v) Φ.per = Φ.per v * T :=
    ⟨_, (mul_nonsing_inv_cancel_left _ _ (hF.per_unit hv)).symm⟩
  refine ⟨γ, T, hv, point, regular, (law.uniq γ).2 rfl, (transport_eq hF hw hx per).trans hT, ?_, ?_⟩
  · rw [← LevelRing.Z.map_standardSymplectic (Int.castRingHom _), ← hS.E_eq]
    exact law.sim.trans (one_smul _ _)
  have tr (i j) : Converges ι Φ w r fun y => (Φ.per y)ᵀ i j := per j i
  have form (i j) : Converges ι Φ w r fun _ => MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g i j := .const _
  have key := sumMatrix_congr (ι := ι) (x := ι ∘ Φ.y v) hF hw fun τ => periodMatrix_similitude_legendre_relation (v := τ) hS hF
  rw [sumMatrix_mul (A := fun y => (Φ.per y)ᵀ * MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g) hF hw hx (converges_matrix_mul
      (A := fun y => (Φ.per y)ᵀ) (B := fun _ => MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g) hF hw ((norm_nonneg _).trans_lt hx) tr form) per,
    sumMatrix_mul (A := fun y => (Φ.per y)ᵀ) (B := fun _ => MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g) hF hw hx tr form, sumMatrix_const,
    sumMatrix_const, show sumMatrix ι Φ w (ι ∘ Φ.y v) (fun y => (Φ.per y)ᵀ) = _ from congrArg transpose hT, hT] at key
  rw [← smul_right_inj (inv_ne_zero Complex.two_pi_I_ne_zero), ← key, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← periodMatrix_similitude_legendre_relation hS hF hv]
  simp only [transpose_mul, Matrix.mul_assoc]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc
