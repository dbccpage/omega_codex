import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.FamilyRings
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.FamilyExponentials
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.CharacterExtensions
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}

theorem exists_wt [CompactSpace H] (o : IsOpen (H : Set (Γ p))) {E : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] E] (η : H →* O E) (c : IsAdicContinuous₂ η) :
    ∃ (δ : H →* O E) (μ : _), IsAdicContinuous₂ δ ∧ (∀ g, residue _ (δ g) = residue _ (η g)) ∧ P.IsChar H μ ∧ (∀ s, P.wt μ s = 1) ∧ ∀ g : H, (δ g).1 = μ g := by
  obtain ⟨t, ht⟩ : ∃ t : ResidueField (O E) →* O E, ∀ a, residue _ (t a) = a := by
    have : CharP (ResidueField (O E)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((residue_eq_zero_iff _).2 (p_mem E))
    have : CharP (O E ⧸ maximalIdeal (O E)) p := this
    exact ⟨(Perfection.teichmuller p (maximalIdeal (O E))).comp (Perfection.lift p _ _ (.id (ResidueField (O E)))).toMonoidHom, fun _ => Perfection.mk_teichmuller _⟩
  have he := PadicPeriodWeights.isChar_eps (H := H)
  obtain ⟨ε, hε⟩ : ∃ ε : H →* O E, ∀ g, (ε g).1 = epsL g.1 :=
    ⟨⟨⟨fun g => ⟨epsL g.1, (O E).algebraMap_mem _⟩, Subtype.ext (by simpa using he.1 1 H.one_mem 1 H.one_mem)⟩, fun a b => Subtype.ext (congrArg Units.val (he.1 _ a.2 _ b.2))⟩, fun _ => rfl⟩
  have cε : Continuous fun g => (ε g).1 := by simp only [hε]; exact he.2.restrict
  let q : H →* ResidueField (O E) := (residue _).toMonoidHom.comp (η * (⟨⟨fun g => ε g⁻¹, by simp⟩, by simp [mul_comm]⟩ : H →* O E))
  have ct : IsAdicContinuous₂ (t.comp q) := (c.mul (continuous_O E (y := fun g => ε g⁻¹) (cε.comp continuous_inv))).res t
  obtain ⟨ν, e⟩ := Subtype.val_injective.surjective_comp_right ((Units.map ((O E).val.toMonoidHom.comp t)).comp q.toHomUnits)
  have v (g : H) : (t (q g)).1 = ν g := (congrArg Units.val (congrFun e g)).symm
  have hν : P.IsChar H ν := ⟨fun a m b n => Units.ext ((v (⟨a, m⟩ * ⟨b, n⟩)).symm.trans (by simp only [map_mul, Subalgebra.coe_mul, v, Units.val_mul])),
    continuousOn_iff_continuous_restrict.2 ((ct.cont (pt_O E)).congr v)⟩
  refine ⟨t.comp q * ε, ν * epsL, ct.mul (continuous_O E cε), fun g => ?_, ⟨fun a m b n => ?_, hν.2.mul he.2⟩, fun s => ?_, by simp [v, hε]⟩
  · rw [MonoidHom.mul_apply, map_mul, t.comp_apply, ht]
    exact congrArg (residue _) (show η g * ε g⁻¹ * ε g = η g by rw [mul_assoc, ← map_mul]; simp)
  · simp only [Pi.mul_apply, hν.1 a m b n, he.1 a m b n, mul_mul_mul_comm]
  · rw [wt_mul o hν he, wt_eps, add_eq_right]
    exact wt_of_finOrder o fun g m => (congrArg IsOfFinOrder (congrFun e ⟨g, m⟩)).mpr ((Units.map _).isOfFinOrder (isOfFinOrder_of_finite (q.toHomUnits _)))

theorem exists_family [NeZero f] (h2 : p ≠ 2) (hf : IsExt f H) (hr : f * r = H.index * d) (z : Roots p) {σ : Type} [Fintype σ] {π : Γ p → σ → ℤ_[p]} {ℓ : σ → ℚ_[p]}
    (hπ : P.IsHom H π) (hℓ : ∀ g ∈ H, ∑ i, ℓ i * π g i = logEps g) [CompactSpace H] (R : H →* Matrix (Fin d) (Fin d) (Qp p)) (cR : ∀ i j, Continuous (R · i j))
    (tri : ∀ g i j, j < i → R g i j = 0) (sm : ∀ g i j, i ≠ j → ‖R g i j‖ < 1) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : CA.IsCNL Λ) (_ : Finite (ResidueField Λ)) (_ : Algebra ℤ_[p] Λ) (τ : Γ p → Matrix (Fin d) (Fin d) Λ) (x₀ : _) (ω : Λ) (x : Chars p σ → Λ →+* Qp p),
      IsMat (maximalIdeal Λ) H τ ∧ IsPt (maximalIdeal Λ) x₀ ∧ IsPrimitiveRoot (x₀ ω) (p ^ f - 1) ∧ (∀ᶠ n in atTop, ∀ ν : ZMod f, HasExps H (far z τ x₀ n) ν r) ∧
      IsDisc x ∧ (∀ χ, x χ ω = x₀ ω) ∧ ∀ χ n (g : H) v, far z τ (x χ) n g v = (along π (z.θ ℓ n * χ) g).1 • (R g).mulVec v := by
  have : NeZero (p ^ f - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (NeZero.ne f) hp.out.one_lt)⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ f - 1)
  obtain ⟨E, _, ωE, RE⟩ := exists_field R cR ω
  lift ω to O E using ⟨ωE, (hω.isOfFinOrder (NeZero.ne _)).norm_eq_one.le⟩
  obtain ⟨M, hM⟩ : ∃ M : H →* Matrix (Fin d) (Fin d) (O E), ∀ g i j, (M g i j).1 = R g i j := by
    have m (g i j) : R g i j ∈ O E := ⟨RE g i j, by obtain rfl | n := eq_or_ne i j; exacts [char_le (entry R tri i) (cR i i) g, (sm g i j n).le]⟩
    exact ⟨⟨⟨fun g => .of fun i j => ⟨_, m g i j⟩, by ext i j; simp [Matrix.one_apply, apply_ite Subtype.val]⟩, fun _ _ => by ext i j; simp [Matrix.mul_apply]⟩, fun _ _ _ => rfl⟩
  have cM (i j) : IsAdicContinuous₂ (M · i j) := continuous_O E (by simpa only [hM] using cR i j)
  choose δ μ cδ res hμ wt val using fun i => exists_wt hf.1 (entry M (fun g i j l => Subtype.ext ((hM ..).trans (tri g i j l))) i) (cM i i)
  obtain ⟨A, _, _, _, c, _, x, u, disc, cu, one, xc, xu⟩ := exists_disc σ E
  let π' : H →* Multiplicative (σ → ℤ_[p]) := .mk' (fun g => .ofAdd (π g)) fun a b => hπ.1 _ a.2 _ b.2
  obtain ⟨Λ, _, _, s, i, j, τ, hi, hj, hτ, e⟩ := exists_glue (H := H)
    ⟨⟨fun g => u (π' g) • c.mapMatrix (M g), by simp⟩, fun _ _ => by simp only [map_mul, smul_mul_smul]⟩
    ((Matrix.diagonalRingHom _ A).toMonoidHom.comp (MonoidHom.pi fun i => c.toMonoidHom.comp (δ i)))
    (fun a b => IsAdicContinuous₂.mul (y := fun g => u (π' g)) (fun k t => (hπ.2.restrict.tendsto t).eventually (cu k _)) ((cM a b).map c))
    (fun a b => by obtain rfl | n := eq_or_ne a b; exacts [by simpa using (cδ a).map c, by simp [IsAdicContinuous₂, n]]) fun g a b => by
      obtain rfl | n := eq_or_ne a b
      · simp [one, ← ResidueField.map_residue, res, entry]
      · simp [n, (residue_eq_zero_iff _).2 (map_nonunit c (M g a b) ((mem_max E).2 (hM g a b ▸ sm g a b n)))]
  have := IsLocalHom.of_surjective i hi.surjective
  have := IsLocalHom.of_surjective j hj.surjective
  have fr (y : Λ →+* Qp p) (n) (g : H) (v) : far z τ y n g v = (along π (z.θ ℓ n) g).1 • ((τ g).map y).mulVec v := by
    rw [← Matrix.smul_mulVec]; simp only [far, ofMatrix, ← hℓ _ g.2]; rfl
  obtain ⟨F, φ, fin, hφ⟩ := disc.ex
  refine ⟨Λ, _, ‹_›, .of_injective _ (ResidueField.map i).injective, (s.comp (c.comp (algebraMap ℤ_[p] _))).toAlgebra, τ, (x 1).comp j, s (c ω), fun χ => (x χ).comp i,
    hτ, pt_comp (disc.pt 1) j, by rwa [RingHom.comp_apply, hj, xc], ?_, ⟨fun χ => pt_comp (disc.pt χ) i, F, φ.comp i, fin, fun _ => hφ _⟩, by simp [hi _, hj _, xc], fun χ n g v => ?_⟩
  · refine (eventually_all.2 fun a => C.Spread.eventually_not_period (ℓ := ℓ) z h2 hf.1 (hμ a) hπ one_ne_zero (by simpa using hℓ)).mono fun n no =>
      hasExps h2 hf hr (fun a => C.Spread.isChar_along (hμ a) hπ _) (fun a => by rw [C.Spread.wt_finite hf.1 (hμ a) hπ (z.isOfFinOrder_θ ..)]; exact wt a) no fun g m v a => ?_
    lift g to H using m
    rw [fr, show (τ g).map ((x 1).comp j) = .diagonal fun a => (μ a g).1 by ext a b; by_cases n : a = b <;> simp [e, n, xc, val]]
    simp [Matrix.mulVec_diagonal, P.ofChar, P.twist, Units.smul_def]; ring
  · rw [fr, show (τ g).map ((x χ).comp i) = (χ (π' g)).1 • R g by ext a b; simp [e, xc, xu, hM], Matrix.smul_mulVec, smul_smul]; rfl

end ArtinSoluble.X.CohomologyInFamilies.CharacterExtensions
