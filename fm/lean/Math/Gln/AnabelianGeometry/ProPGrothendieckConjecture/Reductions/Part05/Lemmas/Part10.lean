import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part07

noncomputable section
open NumberField Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix AutomorphismCondition₂ IsInDecompositionGroup)
theorem cyclotomicCharacter_eq_of_compatible (p : ℕ) [Fact p.Prime] {Ω k : Type} [Field Ω] [Field k] [CharZero Ω] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed k] (ι : Ω →+* k) (s : RingAut Ω) (g : RingAut k)
    (h : ∀ y, ι (s y) = g (ι y)) : cyclotomicCharacter k p g = cyclotomicCharacter Ω p s := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨μ, m⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have m' := m.map_of_injective ι.injective
  have := h μ
  rw [cyclotomicCharacter.spec p s μ m.pow_eq_one, cyclotomicCharacter.spec p g _ m'.pow_eq_one, map_pow] at this
  exact ZMod.val_injective _ (m'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) this.symm)
open Cardinal in
theorem padicAlgCl_ringEquiv_complex_nonempty (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
theorem m_one {F : IntermediateField ℚ Qb} {k : Type} [NormedField k] {r : ComplexAutomorphismsOver F → M2 k} (c : Ct r) (mu : ∀ σ τ, r (σ * τ) = r σ * r τ) {σ τ : ComplexAutomorphismsOver F} (h : ∀ x : Qb, τ x = σ x) :
    r σ = r τ := by
  have : r (τ⁻¹ * σ) - 1 = 0 := by
    ext a b
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε o => ?_)
    obtain ⟨S, hS⟩ := c ε o
    simpa using (hS _ (fun x _ => τ.symm_apply_eq.2 (h x).symm) a b).le
  rw [← mul_inv_cancel_left τ σ, mu, sub_eq_zero.1 this, mul_one]
theorem lc_of (tl : HilbertEigenformVarieties.PlaneDeterminedByOnePlace) (pk : PK) (kf : KF) (xa : XA) (is : IS) : LC := by
  classical
  intro p _ K _ r r' p2 t t' dt nl lo
  obtain ⟨κ⟩ : Nonempty (ℂ ≃+* PadicAlgCl p) := (padicAlgCl_ringEquiv_complex_nonempty p).map .symm
  obtain ⟨F, _, -, s, m, su, h⟩ := kf p K κ
  let e : Qb →+* ℂ_[p] := (algebraMap _ _).comp (κ.toRingHom.comp (algebraMap Qb ℂ))
  obtain ⟨E, g, A, ι, j, a1, a2, a3, a4, a5⟩ := t κ F s e h (fun _ => rfl) m
  obtain ⟨E', g', A', ι', j', b1, b2, b3, b4, -⟩ := t' κ F s e h (fun _ => rfl) m
  obtain ⟨-, c1, c2, -⟩ := pk F g A E ι p a2 j _ a3
  obtain ⟨-, d1, d2, -⟩ := pk F g' A' E' ι' p b2 j' _ b3
  have fx : ∀ (S : Finset Qb) σ, (∀ y ∈ S.image fun x : Qb => κ x, s σ y = y) → Fix S σ.toRingEquiv := fun S σ o x a =>
    κ.injective ((h σ x).symm.trans (o _ (Finset.mem_image_of_mem _ a)))
  have n : ∀ {ρ : _ → M2 ℂ_[p]} (S : Finset Qb), HilbertEigenformVarieties.NoLineStableUnder ρ (fun σ => ∀ y ∈ S.image fun x : Qb => κ x, σ y = y) → HilbertEigenformVarieties.NoLineStableUnder (ρ ∘ s) (Fix S ·.toRingEquiv) := fun S o v a => by
    obtain ⟨σ, b, c⟩ := o v a
    obtain ⟨σ, rfl⟩ := s.surjective σ
    exact ⟨σ, fx S σ b, c⟩
  obtain ⟨S, X, u, hX⟩ := tl p e F g g' A A' E E' ι ι' j j' _ _ p2 a1 b1 a2 b2 a3 b3 (fun σ o => by
    obtain ⟨γ, g1, g2⟩ := exists_local_aut_inducing xa is κ (e := e) (fun _ => rfl) m su σ fun x y w l => (o x y w).trans_le l
    obtain ⟨τ, w⟩ := s.surjective (.ofRingEquiv (f := γ.toRingEquiv) fun y => g2 y y.2)
    have k : ∀ x : Qb, τ x = σ x := fun x => κ.injective (by rw [← h, w]; exact g1 x)
    rw [m_one c2 c1 k, m_one d2 d1 k]
    exact (lo _ fun y => w ▸ (spectralNorm_eq_of_equiv γ y).symm).symm)
    (fun σ => ⟨by rw [← cyclotomicCharacter_eq_of_compatible p κ.toRingHom σ.toRingEquiv (s σ).toRingEquiv fun y => (h σ y).symm]; exact (dt _).1, (dt _).2⟩)
    (fun S => ⟨n S (nl _).1, n S (nl _).2⟩) a4 b4 (a5 trivial)
  exact ⟨S.image fun x : Qb => κ x, X, u, s.surjective.forall.2 fun σ o => hX σ (fx S σ o)⟩
theorem sixthReduction_of_hypotheses (lc : LC) (ma : VarietyOfPlaneOverNumberField) (tr : TR) : LG0 := by
  intro p _ _ K _ _ r r' p2 od lt hK q q' lo pc ht
  have l : ∀ (g : Gp p) σ, (∀ y, σ y = g y) → r' σ = r σ := fun g σ o => lo σ fun y => o y ▸ (spectralNorm_eq_of_equiv g y).symm
  have pc' : Pc r' := by
    obtain ⟨R, _, _, P, W, a, I, h1, h2, h3, h4, h5⟩ := pc
    obtain ⟨⟨c, h6⟩, h7⟩ := h5 _ rfl
    refine ⟨R, _, _, P, W, a, I, h1, h2, h3, h4, ?_⟩
    rintro _ rfl
    exact ⟨⟨c, fun g σ b o => by beta_reduce; rw [l g σ o]; exact h6 g σ b o⟩, fun g σ b o => by beta_reduce; rw [l g σ o]; exact h7 g σ b o⟩
  have ht' : Ht r' := fun k => by
    obtain ⟨A, u, c, h⟩ := ht k
    exact ⟨A, u, c, fun g σ b o => by beta_reduce; rw [l g σ o]; exact h g σ b o⟩
  have t : ∀ ρ (T : Prop), Rq (K := K) ρ → Pc ρ → Ht ρ → Tq (fun σ => (ρ σ).map (algebraMap _ ℂ_[p])) T := fun ρ T a b c κ F _ s e hs he m => by
    obtain ⟨E, g, A, ι, j, a1, a2, a3, a4, a5⟩ := ma p K ρ κ F s e p2 od lt hK a b c hs he fun g o x y => o _ ((m x).1 y)
    exact ⟨E, g, A, ι, j, a1, a2, a3, a4, fun _ => a5⟩
  have d : ∀ ρ, Rq (K := K) ρ → ∀ σ, ((ρ σ).map (algebraMap _ ℂ_[p])).det = algebraMap ℚ_[p] _ (cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) := fun ρ a σ =>
    ((algebraMap _ ℂ_[p]).map_det (ρ σ)).symm.trans (by rw [a.2.2.1]; rfl)
  have n : ∀ ρ, Rq (K := K) ρ → ∀ c : Finset (PadicAlgCl p), HilbertEigenformVarieties.NoLineStableUnder (fun σ => (ρ σ).map (algebraMap _ ℂ_[p])) fun σ => ∀ y ∈ c, σ y = y := fun ρ a c =>
    tr _ _ _ (algebraMap _ ℂ_[p]) ρ ((algebraMap _ ℂ_[p]).mapMatrix.toMonoidHom.comp ρ) _ (fun _ _ => rfl) (fun σ τ b d y o => by rw [AlgEquiv.mul_apply, d y o, b y o]) (a.2.2.2 c)
      fun σ _ => (AddMonoidHom.map_trace (algebraMap _ ℂ_[p]) (ρ σ)).symm
  exact lc p K _ _ p2 (t r _ q pc ht) (t r' _ q' pc' ht') (fun σ => ⟨d r q σ, (d r' q' σ).trans (d r q σ).symm⟩) (fun c => ⟨n r q c, n r' q' c⟩) fun σ o => by rw [lo σ o]
theorem m_of (tr : TR) (pk : PK) (kf : KF) (xa : XA) (is : IS) : OfM := fun tl ma => sixthReduction_of_hypotheses (lc_of tl pk kf xa is) ma tr
end ProPGrothendieck.GrothendieckReductions.S
