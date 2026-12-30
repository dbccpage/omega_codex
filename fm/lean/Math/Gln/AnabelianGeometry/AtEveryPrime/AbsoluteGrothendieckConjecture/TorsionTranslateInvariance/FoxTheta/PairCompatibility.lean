import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.PairCompatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeRange


namespace AbsoluteGrothendieck.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72.Fox AbsoluteGrothendieck.W72.Step

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def th_Psi_atEveryPrime (p : ℕ) [Fact p.Prime] : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M'.V ≤ M.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ Ψ : Matrix (Fin M.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ r l, Ψ r l = onZ z.G.io z.β (M.D (M'.b l) r)) →
    Ψ.map (fun g => PowerSeries.X * PowerSeries.derivative (R := z.G.CC) g) + z.T * Ψ =
      Ψ * M'.T.map (onS z.G.io fun a => z.β (π a))
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k : ℕ} {π : M'.B →ₗ[ℤ_[p]] M.B}

theorem th_pi0_atEveryPrime (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) :
    ∃ π0 : M'.B →ₗ[ℤ_[p]] M.B, (∀ a, (p : ℤ_[p]) ^ k • π0 a = π a) ∧ Function.Surjective π0 := by
  have h1 : ∀ i, ∃ t : M.B, (p : ℤ_[p]) ^ k • t = π (Pi.single i 1) := fun i => by
    obtain ⟨a, ha, e⟩ := (range_comp_iff_exists_cong_atEveryPrime M M' k π hV hπ id _).mp ⟨Pi.single i 1, rfl⟩
    choose t ht using ha
    exact ⟨t, funext fun j => by have := ht j; rw [← id_eq a, ← e] at this; simpa using this.symm⟩
  choose t ht using h1
  have h2 : ∀ a, (p : ℤ_[p]) ^ k • (Pi.basisFun ℤ_[p] (Fin M'.h)).constr ℤ_[p] t a = π a := fun a =>
    LinearMap.congr_fun ((Pi.basisFun ℤ_[p] (Fin M'.h)).ext
      (f₁ := (p : ℤ_[p]) ^ k • (Pi.basisFun ℤ_[p] (Fin M'.h)).constr ℤ_[p] t) (f₂ := π) fun i => by
        rw [LinearMap.smul_apply, Module.Basis.constr_basis, ht, Pi.basisFun_apply]) a
  refine ⟨_, h2, fun a => ?_⟩
  obtain ⟨a', e⟩ := (range_comp_iff_exists_cong_atEveryPrime M M' k π hV hπ id ((p : ℤ_[p]) ^ k • a)).mpr ⟨_, fun i => ⟨a i, by simp⟩, rfl⟩
  refine ⟨a', smul_right_injective _ (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))) ?_⟩
  exact (h2 a').trans e.symm

theorem th_pair_atEveryPrime (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {π0 : M'.B →ₗ[ℤ_[p]] M.B}
    (h0 : ∀ a, (p : ℤ_[p]) ^ k • π0 a = π a) (h1 : Function.Surjective π0) {act : OpenInertiaAction p M.h}
    (hP : Pair p X.ρ M.V act M.ab) (hint : ∀ σ (a : padicRationalSpace p M.h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) :
    Pair p X.ρ M'.V act fun v => π0 (M'.ab v) := by
  obtain ⟨act', hP'⟩ := exists_action_pair₄_atEveryPrime M'
  have hk : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ u ∈ M'.V, X.ρ σ u ∈ M'.V := by
    intro σ hσ u hu
    obtain ⟨hu1, hu2⟩ := (hV u).mp hu
    refine (hV _).mpr ⟨(hP.2.1 σ hσ u).mpr hu1, fun i => ?_⟩
    choose t ht using hu2
    refine ⟨⟨act σ (fun j => (t j : ℚ_[p])) i, hint _ _ (fun j => (t j).2) i⟩, Subtype.ext ?_⟩
    refine (hP.2.2.2.2 σ hσ u hu1 i).trans ?_
    have : (fun j => ((M.ab u j : ℤ_[p]) : ℚ_[p])) = (p : ℚ_[p]) ^ k • fun j => (t j : ℚ_[p]) :=
      funext fun j => by rw [ht j]; simp
    rw [this, map_smul]
    refine Eq.trans ?_ (PadicInt.coe_mul _ _).symm
    rw [PadicInt.coe_pow, PadicInt.coe_natCast]
    rfl
  refine ⟨hP.1, fun σ hσ u => ⟨fun h => ?_, hk σ hσ u⟩, fun i => ⟨?_, fun x hx y hy => ?_⟩, fun a => ?_,
    fun σ hσ v hv i => ?_⟩
  · simpa using hk σ⁻¹ (act.G.inv_mem hσ) _ h
  · exact ((continuous_apply i).comp π0.continuous_on_pi).comp_continuousOn
      (continuousOn_pi.mpr fun j => (hP'.2.2.1 j).1)
  · show π0 (M'.ab (x * y)) i = _
    rw [abelianCoords_mul hP'.2.2.1 hx hy, map_add, Pi.add_apply]
  · obtain ⟨a', rfl⟩ := h1 a
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    exact ⟨v, hv, rfl⟩
  · have e : ∀ u ∈ M'.V, (fun j => ((M.ab u j : ℤ_[p]) : ℚ_[p])) =
        (p : ℚ_[p]) ^ k • fun j => ((π0 (M'.ab u) j : ℤ_[p]) : ℚ_[p]) := fun u hu =>
      funext fun j => by rw [hπ u hu, ← h0]; simp
    have := hP.2.2.2.2 σ hσ v ((hV v).mp hv).1 i
    rw [e v hv, map_smul, congrFun (e _ (hk σ hσ v hv)) i] at this
    exact smul_right_injective _ (pow_ne_zero k (NeZero.ne (p : ℚ_[p]))) this

end

end AbsoluteGrothendieck.W72.Th
