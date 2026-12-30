import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PeriodMapRank.PullbackCombinations

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.S0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p)

def r1_T {X : Ctx p} {M M' : Mod X} (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) :
    Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC) :=
  M'.T.map (res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ))

def r1_δ {X : Ctx p} {M M' : Mod X} (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) :
    Fin M'.R → PowerSeries z.G.CC :=
  fun r => res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p (th p (M'.ab (M'.b r)))) - 1

def r1_Cov {X : Ctx p} {M : Mod X} (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : Mod X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B) : Prop :=
  (∀ g ∈ M.V, ∃ q : M'.B ≃ₗ[ℤ_[p]] M'.B, ∀ w ∈ M'.V, M'.ab (g * w * g⁻¹) = q (M'.ab w)) ∧
    M.IsModPowerKernel k' M'.V ∧ (∀ a, ψ a ^ p ^ k = 1) ∧ (∀ i, v i ∈ M.V ∧ M.ab (v i) = - Pi.single i 1) ∧
    (∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) ∧
    (∀ i, ψ (M'.ab (v i ^ p ^ k')) = 1) ∧
    (∀ i l, l < i → ψ (M'.ab (v i * v l * (v i)⁻¹ * (v l)⁻¹)) = cm i l) ∧
    ∀ w ∈ M'.V, M.ab w = π (M'.ab w)

def r1_C_St : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : Mod X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), r1_Cov p k cm k' M' ψ v π →
    ∃ C C' : Fin M.h → Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ i, C i * C' i = 1 ∧ C' i * C i = 1 ∧ Matrix.vecMul (r1_δ p z π ψ) (C i) = r1_δ p z π ψ ∧
      (∀ r r', Hol (fun a => z.β (π a)) (C i r r') ∧ Hol (fun a => z.β (π a)) (C' i r r') ∧
        ∀ n, PowerSeries.coeff n (C i r r') ∈ z.G.FF) ∧
      (∀ w, r1_δ p z π ψ ⬝ᵥ w = 0 → ThetaConnection (r1_T p z π ψ) ((C i).mulVec w) =
        (C i).mulVec (ThetaConnection (r1_T p z π ψ) w - (PowerSeries.C (z.β (Pi.single i 1)) * PowerSeries.X) • w)) ∧
      ∃ m, C i ^ (p ^ k') = es (- ((p ^ k' : ℕ) : z.G.CC) * z.β (Pi.single i 1)) •
        (1 : Matrix (Fin M'.R) (Fin M'.R) _) - Matrix.vecMulVec m (r1_δ p z π ψ)) ∧
    ∀ i l, l < i → ∃ m, C i * C l =
      (PowerSeries.C (z.G.io (cm i l)) : PowerSeries z.G.CC) • (C l * C i) -
        Matrix.vecMulVec m (r1_δ p z π ψ)

def r1_Cg_St : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : Mod X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), r1_Cov p k cm k' M' ψ v π →
    ∃ Cg Cg' : X.F → Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ g ∈ M.V, Cg g * Cg' g = 1 ∧ Cg' g * Cg g = 1 ∧ Matrix.vecMul (r1_δ p z π ψ) (Cg g) = r1_δ p z π ψ ∧
      (∀ r r', Hol (fun a => z.β (π a)) (Cg g r r') ∧ Hol (fun a => z.β (π a)) (Cg' g r r') ∧
        ∀ n, PowerSeries.coeff n (Cg g r r') ∈ z.G.FF) ∧
      (∀ w, r1_δ p z π ψ ⬝ᵥ w = 0 → ThetaConnection (r1_T p z π ψ) ((Cg g).mulVec w) =
        (Cg g).mulVec (ThetaConnection (r1_T p z π ψ) w + (PowerSeries.C (z.β (M.ab g)) * PowerSeries.X) • w))) ∧
    (∀ g ∈ M.V, ∀ g' ∈ M.V, ∃ m, Cg (g * g') = Cg g * Cg g' - Matrix.vecMulVec m (r1_δ p z π ψ)) ∧
    ∀ g ∈ M'.V, ∃ m, Cg g = (PowerSeries.C (z.G.io (ψ (M'.ab g))) * es (z.β (M.ab g))) •
      (1 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC)) - Matrix.vecMulVec m (r1_δ p z π ψ)

def eigensectionInKernel : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k' M'.V → (∀ w ∈ M'.V, M.ab w = π (M'.ab w)) →
    ∀ ζ : Fin M'.h → ℂ_[p], IsPrimePowerTorsionPoint p ζ → ∀ x, z.eta x ≠ 0 →
      EigensectionsInKernelDelta p (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) ζ))
        (fun r => res p z.G.io (fun a => z.β (π a)) ζ (iA p (th p (M'.ab (M'.b r)))) - 1) x =
      Eig (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) ζ)) x

def r1_Dim_St : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : Mod X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), r1_Cov p k cm k' M' ψ v π →
    ∀ x, z.eta x ≠ 0 → Module.finrank z.G.CC (EigensectionsInKernelDelta p (fun a => z.β (π a)) (r1_T p z π ψ) (r1_δ p z π ψ) x) = z.m x

variable {p}

theorem coeff_senMatrix_translate_mem_FF₂ {X : Ctx p} {M M' : Mod X} (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p])
    (i j : Fin M'.R) (n : ℕ) : PowerSeries.coeff n (r1_T p z π ψ i j) ∈ z.G.FF :=
  coeff_onS_pullback_mem_FF₂ z π _ n

theorem coeff_delta_translate_mem_FF₂ {X : Ctx p} {M M' : Mod X} (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p])
    (r : Fin M'.R) (n : ℕ) : PowerSeries.coeff n (r1_δ p z π ψ r) ∈ z.G.FF := by
  rw [r1_δ, map_sub]
  refine sub_mem (coeff_onS_pullback_mem_FF₂ z π _ n) ?_
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem r1_T0_of (hEx : MarkedGroupDataExist p) (hU : ClassesEqOnTorsionTranslates p) (hUh : vanishingCombinationIsPullback p) {X : Ctx p} {M : Mod X} (z : Pt M)
    (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : Mod X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F)
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hcov : r1_Cov p k cm k' M' ψ v π) :
    (r1_T p z π ψ).map PowerSeries.constantCoeff * (r1_T p z π ψ).map PowerSeries.constantCoeff =
      (r1_T p z π ψ).map PowerSeries.constantCoeff := by
  obtain ⟨-, hV, hψ, -, -, -, -, hπ⟩ := hcov
  obtain ⟨c', ι, hwt, hind, hcι⟩ := r1_pt_forms hEx z k' π hV hπ
  let G' : GaussField₂ p (M'.d + 1) := (hEx.2.1 (M'.d + 1)).some
  let z'' : Pt M' := ⟨c', hwt, hind, G'⟩
  obtain ⟨act, c, up, U, -, -, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z'').2
  have hU1 := hUh X M M' z k' π hV hπ c' ι hwt hind hcι c hc
  obtain ⟨x, hx⟩ := hU (by have h1 := (Fact.out : p.Prime).two_le; have h2 : p ≠ 2 := X.hyp.1.1; omega) M'.d M'.e M'.R act c up U M'.T hB M.d z.G ι hU1
  obtain ⟨w, hw⟩ := hx (addCharBasisValues p ψ) ⟨k, fun i => hψ _⟩
  have hβ : beta p z.G.io z.G.θ (fun j => c (ι j)) = fun a => z.β (π a) := by
    funext a
    simp only [beta, Pt.β]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hc]
      change _ * z.G.io (form (c' (ι j)) a) = _
      rw [hcι, form_pullbackFormCoords]
  rw [hβ] at hw
  exact T0_idem _ _ x w hw.1

theorem r1_U_at (hEx : MarkedGroupDataExist p) (hU : ClassesEqOnTorsionTranslates p) (hUh : vanishingCombinationIsPullback p) {X : Ctx p} {M M' : Mod X} (z : Pt M)
    (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) :
    ∃ xs : Fin M'.R → z.G.CC, ∀ ζ : Fin M'.h → ℂ_[p], (∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) →
      ∃ w, EigBasis p (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) ζ)) xs w := by
  obtain ⟨c', ι, hwt, hind, hcι⟩ := r1_pt_forms hEx z k' π hV hπ
  let G' : GaussField₂ p (M'.d + 1) := (hEx.2.1 (M'.d + 1)).some
  let z'' : Pt M' := ⟨c', hwt, hind, G'⟩
  obtain ⟨act, c, up, U, -, -, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z'').2
  have hU1 := hUh X M M' z k' π hV hπ c' ι hwt hind hcι c hc
  obtain ⟨x, hx⟩ := hU (by have h1 := (Fact.out : p.Prime).two_le; have h2 : p ≠ 2 := X.hyp.1.1; omega)
    M'.d M'.e M'.R act c up U M'.T hB M.d z.G ι hU1
  have hβ : beta p z.G.io z.G.θ (fun j => c (ι j)) = fun a => z.β (π a) := by
    funext a
    simp only [beta, Pt.β]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hc]
      change _ * z.G.io (form (c' (ι j)) a) = _
      rw [hcι, form_pullbackFormCoords]
  refine ⟨x, fun ζ hζ => ?_⟩
  obtain ⟨w, hw⟩ := hx ζ hζ
  rw [hβ] at hw
  exact ⟨w, hw⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
