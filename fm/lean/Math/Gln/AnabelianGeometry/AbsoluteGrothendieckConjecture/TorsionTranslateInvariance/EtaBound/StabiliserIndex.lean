import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.Eta
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem et_idx {Γ Y : Type*} [Group Γ] [Finite Y] (W : Subgroup Γ) (f : Γ → Y)
    (hf : ∀ a b, f a = f b → a⁻¹ * b ∈ W) : W.index ≤ Nat.card Y := by
  refine Nat.card_le_card_of_injective (fun q : Γ ⧸ W => f q.out) fun q q' h => ?_
  rw [← q.out_eq', ← q'.out_eq']
  exact QuotientGroup.eq.mpr (hf _ _ h)

theorem et_form_add {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a + b) = form c a + form c b := by
  simp [form, add_mul, Finset.sum_add_distrib]
theorem et_form_sub {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a - b) = form c a - form c b := by
  simp [form, sub_mul, Finset.sum_sub_distrib]
theorem norm_padicInt_embedding_eq (a : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p a‖ = ‖a‖ := by
  simp [GaussFieldAbelConverse.zc]; rfl
theorem et_form_le {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) {μ : ℝ} (hμ : 0 ≤ μ) (hc : ∀ i, ‖c i‖ ≤ μ) :
    ‖form c a‖ ≤ μ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun i _ => ?_
  rw [norm_mul, norm_padicInt_embedding_eq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hc i)

section
variable {g : ℕ} (G : GaussField₂ p g)
theorem gaussField_constant_mem_subfield (a : ℂ_[p]) : G.io a ∈ G.FF := by
  have : G.io a ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).mpr ⟨a, rfl⟩)))
  exact this
theorem et_θ_mem (j : Fin g) : G.θ j ∈ G.FF := by
  have : G.θ j ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  exact this
theorem et_θ_norm (j : Fin g) : ‖G.θ j‖ = 1 := by
  have := G.gauss (MvPolynomial.X j)
  rw [MvPolynomial.eval₂_X] at this
  rw [this, mvPolynomialGaussNorm, MvPolynomial.support_X]
  simp [MvPolynomial.coeff_X]
theorem gaussField_map_mem_subfield {g' : ℕ} (G' : GaussField₂ p g') (φ : G.CC →+* G'.CC) (hn : ∀ a, ‖φ a‖ = ‖a‖)
    (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) ∈ G'.FF) {a : G.CC} (ha : a ∈ G.FF) : φ a ∈ G'.FF := by
  have hc : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hn).continuous
  have hcl : IsClosed (G'.FF : Set G'.CC) := by rw [G'.FF_eq]; exact isClosed_closure
  have h1 : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) ≤ G'.FF.comap φ := by
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | ⟨j, rfl⟩)
    · obtain ⟨b, rfl⟩ := (G.memIffMemRangeEmbedding y).mp hy
      show φ (G.io b) ∈ G'.FF
      rw [hio]; exact gaussField_constant_mem_subfield G' b
    · exact hθ j
  have h2 : (G.FF : Set G.CC) ⊆ φ ⁻¹' (G'.FF : Set G'.CC) := by
    rw [G.FF_eq]
    exact closure_minimal h1 (hcl.preimage hc)
  exact h2 ha
theorem et_fix {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F)
    (σ : G.De) (hσ : σ.1 x = x) : ∀ a ∈ L, σ.1 a = a := by
  intro a ha
  rw [hL.2.2.2.2] at ha
  have : Subfield.closure ((G.FF : Set G.CC) ∪ {x}) ≤ RingHom.eqLocusField σ.1.toRingHom (RingHom.id _) := by
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | rfl)
    · exact σ.2.2 y hy
    · exact hσ
  exact this ha
theorem et_ev_and {Q Q' : G.De → Prop} (h : G.HoldsOnOpenGaussSubgroup Q) (h' : G.HoldsOnOpenGaussSubgroup Q') : G.HoldsOnOpenGaussSubgroup fun σ => Q σ ∧ Q' σ := by
  classical
  obtain ⟨T, hT, h1⟩ := h
  obtain ⟨T', hT', h2⟩ := h'
  refine ⟨T ∪ T', fun s hs => (Finset.mem_union.mp hs).elim (hT s) (hT' s), fun σ hσ =>
    ⟨h1 σ fun s hs => hσ s (Finset.mem_union_left _ hs), h2 σ fun s hs => hσ s (Finset.mem_union_right _ hs)⟩⟩
end

section
variable {X : Ctx p} {M : Mod X} (z : Pt M)
theorem et_add (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp [Pt.β, et_form_add, mul_add, Finset.sum_add_distrib]
theorem et_sub (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  simp [Pt.β, et_form_sub, mul_sub, Finset.sum_sub_distrib]
theorem et_zero : z.β 0 = 0 := by simpa using et_sub z 0 0
theorem et_neg (a : M.B) : z.β (-a) = -z.β a := by simpa [et_zero] using et_sub z 0 a
theorem et_β_fix (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a :=
  σ.2.2 _ (Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (et_θ_mem z.G j) (gaussField_constant_mem_subfield z.G _))
theorem et_refl (x : z.G.CC) : Eqv z.β x x := ⟨0, by simp [et_zero]⟩
theorem et_symm {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by simp [et_neg]⟩
theorem et_trans {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) : Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [et_add, add_assoc]⟩
theorem et_map (σ : z.G.De) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β (σ.1 x) (σ.1 y) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, et_β_fix]⟩
def et_St (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := et_refl z x
  mul_mem' := fun {σ τ} hσ hτ => et_trans z hσ (et_map z σ hτ)
  inv_mem' := fun {σ} hσ => by
    have h := et_symm z (et_map z σ⁻¹ hσ)
    have e : (σ⁻¹ : z.G.De).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rwa [e] at h
theorem et_P {x : z.G.CC} {σ : z.G.De} (h : σ ∈ et_St z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
theorem et_P_mul (hi : Function.Injective z.β) {x : z.G.CC} {σ τ : z.G.De} (h : σ ∈ et_St z x)
    (h' : τ ∈ et_St z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hi
  rw [et_add, et_P z (mul_mem h h'), et_P z h, ← et_β_fix z σ (z.P x τ), et_P z h', map_sub]
  show σ.1 (τ.1 x) - x = _
  ring
theorem et_inj {c : ℝ} (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  intro a b hab
  have := h (a - b)
  rw [et_sub, hab, sub_self, norm_zero] at this
  have h2 : ‖a - b‖ ≤ 0 := by
    by_contra hh
    exact absurd this (not_le.mpr (mul_pos hc (not_le.mp hh)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
theorem et_orbit (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.Cl x) :
    ∃ f : z.G.De → Fin M.R, ∀ a b, f a = f b → a⁻¹ * b ∈ et_St z x := by
  obtain ⟨-, -, -, ⟨XX, hX⟩, hs, -, hK, -⟩ := hC X M z
  have hcard : Fintype.card XX ≤ Fintype.card (Fin M.R) := by
    rw [Fintype.card_coe, Fintype.card_fin, ← hs XX hX, Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun y hy => hX.1 y hy).trans (Nat.le_succ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have h1 : ∀ σ : z.G.De, ∃ x0 ∈ XX, Eqv z.β x0 (σ.1 x) := fun σ =>
    hX.2.2 _ (by unfold Pt.Cl; rw [(hK x).2.2.2.2 σ]; exact hx)
  choose f hf hf' using h1
  refine ⟨fun σ => e ⟨f σ, hf σ⟩, fun a b hab => ?_⟩
  have h2 : f a = f b := congrArg Subtype.val (e.injective hab)
  have h3 := et_map z a⁻¹ (et_trans z (et_symm z (hf' a)) (h2 ▸ hf' b))
  have e1 : (a⁻¹ : z.G.De).1 (a.1 x) = x := a.1.symm_apply_apply x
  rw [e1] at h3
  exact h3
end
end
end AbsoluteGrothendieck.W72.Eta
