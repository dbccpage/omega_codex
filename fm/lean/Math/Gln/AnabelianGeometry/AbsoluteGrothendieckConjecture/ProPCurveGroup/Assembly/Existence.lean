import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]


theorem as_restr {G M Ω : Type} [Group G] [Field M] [Field Ω] [Algebra M Ω] (s : G →* RingAut Ω)
    (h : ∀ (σ : G) (z : M), ∃ z' : M, s σ (algebraMap M Ω z) = algebraMap M Ω z') :
    ∃ a : G →* RingAut M, ∀ (σ : G) (z : M), s σ (algebraMap M Ω z) = algebraMap M Ω (a σ z) := by
  choose a0 ha0 using h
  have hi := (algebraMap M Ω).injective
  have hm : ∀ (σ τ : G) (z : M), a0 (σ * τ) z = a0 σ (a0 τ z) := fun σ τ z => hi (by
    rw [← ha0, ← ha0, ← ha0, map_mul]
    rfl)
  have h1 : ∀ z : M, a0 1 z = z := fun z => hi (by
    rw [← ha0, map_one]
    rfl)
  let A : G → RingAut M := fun σ =>
    { toFun := a0 σ
      invFun := a0 σ⁻¹
      left_inv := fun z => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun z => by rw [← hm, mul_inv_cancel, h1]
      map_mul' := fun z w => hi (by rw [← ha0, map_mul, map_mul, map_mul, ha0, ha0])
      map_add' := fun z w => hi (by rw [← ha0, map_add, map_add, map_add, ha0, ha0]) }
  exact ⟨MonoidHom.mk' A fun σ τ => RingEquiv.ext (hm σ τ), ha0⟩

theorem as_curveEx (hI : In p) (hB : as_B p) : CurveGroupWithCuspSection p := by
  classical
  intro M _ _ _ _ _ n b c0 G2 hb hG2
  let S : Finset (Place (Qb p) M) := Finset.univ.image b
  have hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V := fun V => by simp [S]
  obtain ⟨⟨ε, hε⟩, ⟨F, _, _, _, _, _, _, π, hπ⟩, h3⟩ := hB.grp (Qb p) M (AlgebraicClosure M) S
  obtain ⟨hP, h4⟩ := h3 F π hπ
  choose O hO using fun c : Fin n => (hB.pow (Qb p) M (AlgebraicClosure M) ε (b c) hε).1
  choose γ hγ using fun c : Fin n => h4 ε hε (b c) (O c) (hO c)
  obtain ⟨G1, s, hG1, hle, hs, hf, -, hsO⟩ := hB.sec M (AlgebraicClosure M) S ∅ (b c0) (O c0) G2 (hO c0) hG2
  obtain ⟨H0, ρ1, ρ, ha, hj⟩ := hB.rho M (AlgebraicClosure M) F π S G1 s hG1 hπ hs hf
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hsemi : ∀ (σ : G1) (c : Qb p), a σ (algebraMap (Qb p) M c) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c) :=
    fun σ c => hi (by rw [← hsa, hs.1])
  have hfx : ∀ (σ : G1) (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1 :=
    fun σ c z => hf (b c) ((hS _).2 ⟨c, rfl⟩) σ z _ (hsa σ z)
  refine ⟨G1, H0, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ1, ρ,
    fun c => π (γ c), π, S, ε, hle, hπ, hε, ⟨hb, hS, fun c => ⟨γ c, ⟨O c, hγ c⟩, IsConj.refl _⟩⟩, ha,
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π, a, ε, rfl, hb, hS, hπ.1,
      hπ.2.1, fun δ => (hπ.2.2 δ).trans (fixesMaxProPUnramifiedOutside_iff₂ S δ).symm, fun z => ?_,
      fun σ => ⟨hsemi σ, hfx σ, s σ, hsa σ, hj σ⟩, hε,
      fun c => ⟨O c, γ c, (hγ c).1.1, (hγ c).1.2, IsConj.refl _, (hγ c).2⟩⟩, ?_⟩
  · obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩
  · obtain ⟨e, he1, he2⟩ := hI.zp F (π (γ c0)) hP
    refine ⟨e, he1, he2, fun τ => ?_⟩
    let σ : G1 := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) (s σ) (fun z => ⟨(a σ).symm z, by rw [hsa]; simp⟩) (γ c0)
    obtain ⟨t, ht, ht1⟩ := hB.mk' M (AlgebraicClosure M) F π ε (b c0) (O c0) (γ c0) γ' σ (a σ) (s σ) e hP hπ.1 hε
      (hγ c0) (hsemi σ) (hfx σ c0) (hsa σ) hγ' he1 he2
    rw [ht1 (hsO σ), one_mul, inv_one, mul_one] at ht
    rw [← ha.2.2.2 τ σ rfl, ← hj σ _ _ hγ', ht]
    rfl

theorem as_inst (hI : In p) (hB : as_B p) (hC : CoreStatement₂ p) : ExistsMarkedExtensionInstance p := by
  intro hp g n c0 h3
  obtain ⟨M, _, _, _, _, _, rfl⟩ := instEx (k := Qb p) g
  have := infinite_places (k := Qb p) (F := M)
  obtain ⟨G1, H0, F, _, _, _, _, _, _, ρ1, ρ, x, -, -, -, -, -, -, -, ha, hX, hA⟩ := as_curveEx hI hB M n
    (fun c => Infinite.natEmbedding (Place (Qb p) M) c)
    c0 ⊤ (fun c c' h => Fin.ext ((Infinite.natEmbedding _).injective h)) isOpen_univ
  obtain ⟨α, β, x', -, h0, h1, h2, h4, h5, h6⟩ := as_conv hI hB hC hp G1 H0 F ρ1 ρ _ n x c0 h3 ha hX
  exact ⟨G1, H0, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ1, ρ,
    α, β, x', h1, h5, h2, h4, h0 ▸ hA, h6⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
