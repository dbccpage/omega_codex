import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [Group F'] {M M' : Type} [Field M] [Field M']
  {π : GaM M →* F} {π' : GaM M' →* F'} {ψ ψ1 : M ≃+* M'} {Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'}
  {φ φ1 : F ≃* F'}

theorem fieldEquiv_eq_of_induces_of_eq_on_kernelField (h : Ind π π' ψ Ψ φ) (h1 : Ind π π' ψ1 Ψ1 φ1) (e : ∀ z : KernelFixedField₃ π, Ψ z = Ψ1 z) : ψ = ψ1 := by
  ext z
  apply (algebraMap M' (AlgebraicClosure M')).injective
  rw [← h.1, ← h1.1]
  exact e (algebraMap M (KernelFixedField₃ π) z)

theorem exists_conj_of_ind (hs : Function.Surjective π) (h : Ind π π' ψ Ψ φ) (h1 : Ind π π' ψ Ψ1 φ1) :
    ∃ t : F', ∀ y : F, φ1 y = t * φ y * t⁻¹ := by
  let δ : GaM M' := AlgEquiv.ofRingEquiv (f := Ψ.symm.trans Ψ1) fun z => by
    rw [RingEquiv.trans_apply, symm_algebraMap_of_extends h.1, h1.1, ψ.apply_symm_apply]
  have hδ : ∀ z, δ (Ψ z) = Ψ1 z := fun z => congrArg Ψ1 (Ψ.symm_apply_apply z)
  refine ⟨π' δ, fun y => ?_⟩
  obtain ⟨γ, rfl⟩ := hs y
  obtain ⟨γ', h'⟩ := exists_galois_conj_closureEquiv ψ Ψ1 h1.1 γ
  rw [← h1.2 γ γ' h']
  exact (induces_trans h (ind_refl_conj π' δ)).2 γ γ' fun z => by
    show γ' (δ (Ψ z)) = δ (Ψ (γ z))
    rw [hδ, hδ, h']

theorem exists_induces_trans_of_conj (hs : Function.Surjective π') (h : Ind π π' ψ Ψ φ) (t : F') (ht : ∀ y : F, φ1 y = t * φ y * t⁻¹) :
    ∃ δ : GaM M', π' δ = t ∧ Ind π π' ψ (Ψ.trans δ.toRingEquiv) φ1 := by
  obtain ⟨δ, rfl⟩ := hs t
  have k := induces_trans h (ind_refl_conj π' δ)
  exact ⟨δ, rfl, k.1, fun γ γ' hγ => (k.2 γ γ' hγ).trans (ht _).symm⟩
end

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {g n : ℕ} {x : Fin n → F} {M : Type} [Field M]
  [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)}
  {π : GaM M →* F} {a : G1 →* RingAut M} {ε : ℕ → Qb p}

theorem grp_eps_cus_of_isCurveW (h : IsCurveW p ρ1 x g M b S π a ε) : CurveSurfaceGroup.Grp p S π ∧ CurveSurfaceGroup.Eps p ε ∧ CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b x := by
  obtain ⟨-, h2, h3, h4, h5, h6, -, -, h9, h10⟩ := h
  refine ⟨⟨h4, h5, fun γ => (h6 γ).trans ⟨fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O hV hO δ hδ =>
    h4 V O δ hV ⟨hO, hδ⟩, fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O δ hV hδ => h4 V O hV hδ.1 δ hδ.2⟩⟩, h9, h2, h3,
    fun c => ?_⟩
  obtain ⟨O, γ, a1, a2, a3, a4⟩ := h10 c
  exact ⟨γ, ⟨O, ⟨a1, a2⟩, a4⟩, a3⟩

theorem cusp_generator_ne_one (h : In p) (hZ : Zen_Cut p) (hQ : CuspSectionOpenSubgroup p) (hp : p ≠ 2) (hX : IsCurveW p ρ1 x g M b S π a ε)
    (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (h3 : 3 ≤ 2 * g + n) (c : Fin n) : x c ≠ 1 := by
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, -, a2, a3, a4, -, -, a7, -⟩ := hQ hp G1 F ρ1 g n x M b S π a ε c hX ho h3
  intro e
  exact (hZ (cuspSectionMarkedGroup h.w.w.ex a3 a4 a7)).1 c (isConj_one_right.1 (e ▸ a2 c))
end

theorem curveIsoIffGroupIso_of_groupIsoFromFieldIso (h : In p) (hZ : Zen_Cut p) (hQ : CuspSectionOpenSubgroup p) (hU : Fun_Cut p) (hI : GroupIsoFromFieldIso p) :
    CurveIsoIffGroupIso p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ hX hX' ho hσ hn h3 h3'
  have ho' : IsOpen (G1' : Set (padicAbsGaloisGroup p)) := by
    have : (G1' : Set (padicAbsGaloisGroup p)) = (fun τ => σ⁻¹ * τ * σ) ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := by
      ext τ
      have := hσ (σ⁻¹ * τ * σ)
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
      simpa [mul_assoc] using this.symm
    rw [this]
    exact ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨c1, c2, c3⟩ := grp_eps_cus_of_isCurveW hX
  obtain ⟨d1, d2, d3⟩ := grp_eps_cus_of_isCurveW hX'
  have hT : ∀ τ : G1, ∃ T, Ind π π (a τ) T (ρ1 τ) := fun τ => (hX.2.2.2.2.2.2.2.1 τ).2.2
  have hT' : ∀ τ : G1', ∃ T, Ind π' π' (a' τ) T (ρ1' τ) := fun τ => (hX'.2.2.2.2.2.2.2.1 τ).2.2
  constructor
  · intro φ hφ hK hO
    obtain ⟨⟨ψ, Ψ, k1, k2⟩, k3⟩ := hI hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho
      ho' hn h3 h3' hφ hK ⟨⊤, isOpen_univ, fun τ τ' _ e => hO τ τ' e⟩
    refine ⟨ψ, ⟨⟨k1, fun τ τ' e z => ?_, (hU M F n x b S π ε M' F' n' x' b' S' π' ε' σ ψ c1 c2 c3 d1 d2 d3 k1).2 Ψ φ k2
      (cusp_generator_ne_one h hZ hQ hp hX ho h3) (cusp_generator_ne_one h hZ hQ hp hX' ho' h3')⟩, Ψ, k2⟩, ?_⟩
    · obtain ⟨T, t1⟩ := hT τ
      obtain ⟨T', t2⟩ := hT' τ'
      obtain ⟨u, hu⟩ := hO τ τ' e
      obtain ⟨δ, -, t3⟩ := exists_induces_trans_of_conj (φ1 := φ) d1.2.1
        (induces_trans (induces_trans (ind_symm t1) k2) t2) u fun y => by
          obtain ⟨y, rfl⟩ := (ρ1 τ).surjective y
          rw [hu]
          simp
      have t4 := fieldEquiv_eq_of_induces_of_eq_on_kernelField k2 t3 (k3 _ _ _ _ k1 k2 (fun s => by
        obtain ⟨s, rfl⟩ := (τ : padicAbsGaloisGroup p).surjective s
        rw [← (hX.2.2.2.2.2.2.2.1 τ).1 s]
        show a' τ' (ψ ((a τ : M ≃+* M).symm (a τ _))) = _
        rw [RingEquiv.symm_apply_apply, k1 s, (hX'.2.2.2.2.2.2.2.1 τ').1, e]
        simp) t3)
      conv_lhs => rw [t4]
      show a' τ' (ψ ((a τ : M ≃+* M).symm (a τ _))) = _
      rw [RingEquiv.symm_apply_apply]
    · rintro ψ1 ⟨l1, Ψ1, l2⟩
      exact fieldEquiv_eq_of_induces_of_eq_on_kernelField l2 k2 (k3 _ _ _ _ l1.1 l2 k1 k2)
  · intro ψ hψ
    obtain ⟨Ψ, φ, k1, k2, k3⟩ := (hU M F n x b S π ε M' F' n' x' b' S' π' ε' σ ψ c1 c2 c3 d1 d2 d3 hψ.1).1 hψ.2.2.1
      hψ.2.2.2
    refine ⟨φ, k1, k2, fun τ τ' e => ?_, fun φ1 => ⟨fun ⟨Ψ1, l⟩ => exists_conj_of_ind c1.2.1 k3 l, fun ⟨t, ht⟩ => ?_⟩⟩
    · obtain ⟨T, t1⟩ := hT τ
      obtain ⟨T', t2⟩ := hT' τ'
      have t3 := induces_trans t1 k3
      have t4 : RingEquiv.trans (a τ) ψ = ψ.trans (a' τ') := RingEquiv.ext (hψ.2.1 τ τ' e)
      rw [t4] at t3
      exact exists_conj_of_ind c1.2.1 (induces_trans k3 t2) t3
    · obtain ⟨δ, -, l⟩ := exists_induces_trans_of_conj d1.2.1 k3 t ht
      exact ⟨_, l⟩

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
