import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.LatticeMatricesAgree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.VanishingOnSubgroups

namespace AbsoluteGrothendieck.W80.Mu
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Fox AbsoluteGrothendieck.W72.Th AbsoluteGrothendieck.W71.Ex AbsoluteGrothendieck.W80.I
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hodgeTate_restrictToOpenSubgroup {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (h : openActionHodgeTateData p d e act c up) {G : Subgroup (padicInertiaSubgroup p)}
    (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (hle : G ≤ act.G) : openActionHodgeTateData p d e (restrictToOpenSubgroup act G hG hle) c up := by
  classical
  refine ⟨fun σ a ha i => ?_, fun a => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun σ hσ j a => ?_,
    fun σ hσ j a => ?_, h.2.2.2.2.2.2.2⟩
  · by_cases hσ : σ ∈ G
    · rw [restrictToOpenSubgroup_mem hσ]; exact h.1 σ a ha i
    · rw [restrictToOpenSubgroup_not hσ]; exact ha i
  · have : (fun σ => restrictToOpenSubgroup act G hG hle σ a) = (G : Set (padicInertiaSubgroup p)).piecewise (fun σ => act σ a) fun _ => a := by
      funext σ
      by_cases hσ : σ ∈ G
      · rw [restrictToOpenSubgroup_mem hσ, Set.piecewise_eq_of_mem _ _ _ hσ]
      · rw [restrictToOpenSubgroup_not hσ, Set.piecewise_eq_of_notMem _ _ _ hσ]; rfl
    rw [this]
    refine Continuous.piecewise (fun σ hσ => ?_) (h.2.1 a) continuous_const
    rw [IsClopen.frontier_eq ⟨G.isClosed_of_isOpen hG, hG⟩] at hσ
    exact hσ.elim
  · rw [restrictToOpenSubgroup_mem (show σ ∈ G from hσ)]; exact h.2.2.2.2.2.1 σ (hle hσ) j a
  · rw [restrictToOpenSubgroup_mem (show σ ∈ G from hσ)]; exact h.2.2.2.2.2.2.1 σ (hle hσ) j a

theorem exists_linearMap_prime_pow_smul_eq {h h' k : ℕ} (j : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h' → ℤ_[p]))
    (hj : ∀ a, ∃ t, (p : ℤ_[p]) ^ k • t = j a) :
    ∃ j0 : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h' → ℤ_[p]), ∀ a, (p : ℤ_[p]) ^ k • j0 a = j a := by
  choose t ht using fun i => hj (Pi.single i 1)
  exact ⟨_, fun a => LinearMap.congr_fun ((Pi.basisFun ℤ_[p] (Fin h)).ext
    (f₁ := (p : ℤ_[p]) ^ k • (Pi.basisFun ℤ_[p] (Fin h)).constr ℤ_[p] t) (f₂ := j) fun i => by
      rw [LinearMap.smul_apply, Module.Basis.constr_basis, ht, Pi.basisFun_apply]) a⟩

variable {X : Ctx p} {MA M M1 : Mod X} {k : ℕ}

theorem exists_scaled_isMod (hEx : GenusZeroDataExist p) (hV : MA.V = M.V) (hk : MA.IsModPowerKernel k M1.V) (π : MA.B →ₗ[ℤ_[p]] M.B)
    (hπ : ∀ v ∈ MA.V, M.ab v = π (MA.ab v)) : ∃ (ab : X.F → MA.B) (D : _) (T : _) (D0 : _) (T0 : _),
    (∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab v = MA.ab v) ∧ IsMod X M1.V MA.d MA.e M1.R M1.b ab D T ∧
      IsMod X M1.V M.d M.e M1.R M1.b (fun v => π (ab v)) D0 T0 := by
  obtain ⟨M', e, hF'⟩ := (hEx.2.2.2 X).1 _ M1.ex.1
  have hk' : MA.IsModPowerKernel k M'.V := e ▸ hk
  obtain ⟨πA, hA⟩ := ((hEx.2.2.2 X).2.2 MA).2.2.2.1 M' (fun v hv => ((hk' v).mp hv).1) hF'
  obtain ⟨π0, h0, h1⟩ := th_pi0 hk' hA
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := MA.ex
  obtain ⟨-, -, act2, c2, up2, U2, hP2, -, hB2⟩ := M.ex
  have hP0 := th_pair hk' hA h0 h1 hP hB.1.1
  rw [e] at hP0 hA
  have hab : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • π0 (M'.ab v) = MA.ab v := fun v hv => (h0 _).trans (hA v hv).symm
  have hle : M1.V ≤ MA.V := fun v hv => ((hk v).mp hv).1
  obtain ⟨D, T, hM⟩ := (hEx.2.2.2 X).2.1 M1.V MA.d MA.e M1.R M1.b act _ c up M1.ex.1 M1.ex.2.1 hP0 hB.1
  have hG : IsOpen ((act2.G ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := act2.G_open.inter act.G_open
  obtain ⟨D0, T0, hM0⟩ := (hEx.2.2.2 X).2.1 M1.V M.d M.e M1.R M1.b (restrictToOpenSubgroup act2 _ hG inf_le_left)
    (fun v => π (π0 (M'.ab v))) c2 up2 M1.ex.1 M1.ex.2.1 (by
      refine ⟨inf_le_left.trans hP2.1, fun σ hσ u => hP0.2.1 σ hσ.2 u, fun i => ⟨?_, fun x hx y hy => ?_⟩,
        fun a => ?_, fun σ hσ v hv i => ?_⟩
      · exact ((continuous_apply i).comp π.continuous_on_pi).comp_continuousOn
          (continuousOn_pi.mpr fun j => (hP0.2.2.1 j).1)
      · show π (π0 (M'.ab (x * y))) i = _
        rw [abelianCoords_mul hP0.2.2.1 hx hy, map_add, Pi.add_apply]
      · obtain ⟨v, hv, rfl⟩ := hP2.2.2.2.1 a
        obtain ⟨w, hw, e'⟩ := hP0.2.2.2.1 (MA.ab v)
        exact ⟨w, hw, (congrArg π e').trans (hπ v (hV ▸ hv)).symm⟩
      · have e' : ∀ u ∈ M1.V, (fun j => ((M.ab u j : ℤ_[p]) : ℚ_[p])) =
            (p : ℚ_[p]) ^ k • fun j => ((π (π0 (M'.ab u)) j : ℤ_[p]) : ℚ_[p]) := fun u hu =>
          funext fun j => by rw [hπ u (hle hu), ← hab u hu]; simp
        have := hP2.2.2.2.2 σ hσ.1 v (hV ▸ hle hv) i
        rw [e' v hv, map_smul, congrFun (e' _ ((hP0.2.1 σ hσ.2 v).mpr hv)) i] at this
        rw [restrictToOpenSubgroup_mem (show (σ : padicInertiaSubgroup p) ∈ act2.G ⊓ act.G from hσ)]
        exact smul_right_injective _ (pow_ne_zero k (NeZero.ne (p : ℚ_[p]))) this)
    (hodgeTate_restrictToOpenSubgroup hB2.1 hG inf_le_left)
  exact ⟨_, D, T, D0, T0, hab, hM, hM0⟩

abbrev scaledLatticeModule {ab : X.F → M.B} {D : X.F → Fin M1.R → padicIntMvPowerSeries p M.h} {T : Matrix (Fin M1.R) (Fin M1.R) (padicComplexPowerSeries p M.h)}
    (h : IsMod X M1.V M.d M.e M1.R M1.b ab D T) : Mod X := ⟨M1.V, M.d, M.e, M1.R, M1.b, ab, D, T, h⟩

theorem scaled_form_mem_weight_one (z : Pt M) (hle : M1.V ≤ M.V) {ab : X.F → M.B} (hab : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab v = M.ab v)
    (j : Fin (M.d + 1)) : (fun v : M1.V => form ((p : ℂ_[p]) ^ k • z.c j) (ab v)) ∈ HomsOfWeight₂ p X.ρ M1.V 1 := by
  have e : (fun v : M1.V => form ((p : ℂ_[p]) ^ k • z.c j) (ab v)) =
      fun v : M1.V => form (z.c j) (M.ab v) := funext fun v => by rw [th_form_smul, hab v v.2]
  rw [e]
  exact th_res hle (φ := fun v : M.V => form (z.c j) (M.ab v)) (z.c_wt j)

abbrev scaledLatticeModulePoint {ab : X.F → M.B} {D : X.F → Fin M1.R → padicIntMvPowerSeries p M.h} {T : Matrix (Fin M1.R) (Fin M1.R) (padicComplexPowerSeries p M.h)}
    (h : IsMod X M1.V M.d M.e M1.R M1.b ab D T) (z : Pt M) (hle : M1.V ≤ M.V)
    (hab : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab v = M.ab v) : Pt (scaledLatticeModule h) where
  c := fun j => (p : ℂ_[p]) ^ k • z.c j
  c_wt := fun j => by
    unfold Mod.FormHasWeight
    exact scaled_form_mem_weight_one z hle hab j
  c_ind := th_ind z k
  G := z.G

theorem scaledLatticePoint_beta {ab : X.F → M.B} {D : X.F → Fin M1.R → padicIntMvPowerSeries p M.h}
    {T : Matrix (Fin M1.R) (Fin M1.R) (padicComplexPowerSeries p M.h)}
    (h : IsMod X M1.V M.d M.e M1.R M1.b ab D T) (z : Pt M) (hle : M1.V ≤ M.V)
    (hab : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab v = M.ab v) (a : M.B) :
    (scaledLatticeModulePoint h z hle hab).β a = z.β ((p : ℤ_[p]) ^ k • a) :=
  Finset.sum_congr rfl fun j _ => congrArg (fun t => z.G.θ j * z.G.io t) (th_form_smul _ _ _)
end
end AbsoluteGrothendieck.W80.Mu
