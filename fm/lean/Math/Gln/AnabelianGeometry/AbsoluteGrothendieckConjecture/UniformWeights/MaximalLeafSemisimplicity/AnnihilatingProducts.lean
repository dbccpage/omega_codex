import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.LeafFunctional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.ActionOnJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.EigenvectorsModuloSubspaceKey

namespace AbsoluteGrothendieck.UniformWeights.LA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries
  Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def functionalsKilledByThetaProduct {K P W : Type} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup W] [Module K W]
    (Θ : Module.End K P) (J : P →ₗ[K] W) (Z : Submodule K P) : Submodule K (Module.Dual K W) where
  carrier := {l | ∃ s0 : Finset ℤ, ∀ s, s0 ⊆ s → ∀ z ∈ Z, l (J (Polynomial.aeval Θ (KoszulLine.integerRootPolynomial K s) z)) = 0}
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s ∪ t, fun u hu z hz => by
      rw [LinearMap.add_apply, hs u (Finset.subset_union_left.trans hu) z hz,
        ht u (Finset.subset_union_right.trans hu) z hz, add_zero]⟩
  zero_mem' := ⟨∅, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨s, hs⟩
    exact ⟨s, fun u hu z hz => by rw [LinearMap.smul_apply, hs u hu z hz, smul_zero]⟩

theorem mem_Gd_of_eigen_relation {K P W : Type} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup W] [Module K W]
    (Θ : Module.End K P) (J : P →ₗ[K] W) (Z : Submodule K P) (hZ : ∀ z ∈ Z, Θ z ∈ Z) (l : Module.Dual K W) (k : ℤ)
    (h : ∀ z ∈ Z, l (J (Θ z) - (k : K) • J z) = 0) : l ∈ functionalsKilledByThetaProduct Θ J Z :=
  ⟨{k}, fun s hs z hz => by
    rw [← Finset.insert_erase (hs (Finset.mem_singleton_self k)), KoszulLine.aeval_integerRootPolynomial_insert Θ _ k (Finset.notMem_erase k s),
      map_sub, map_smul]
    exact h _ (KoszulLine.k1_aeval_mem Θ Z hZ _ hz)⟩

def conjugateFunctional₂ {ι : Type} (W : Module.End ℂ_[p] (ι → ℂ_[p])) (σ : padicInertiaSubgroup p) (l : Module.Dual ℂ_[p] (ι → ℂ_[p])) :
    Module.Dual ℂ_[p] (ι → ℂ_[p]) where
  toFun t := σ⁻¹ • l (W (σ • t))
  map_add' a b := by simp only [inertia_smul_add_pi, inertia_smul_add_padicComplex₃, map_add]
  map_smul' a b := by simp only [inertia_smul_smul_pi, map_smul, smul_eq_mul, RingHom.id_apply, inertia_smul_mul_padicComplex₂, inertia_inv_smul_smul_padicComplex₂]

theorem apply_smul_eq_smul_conjugateFunctional {ι : Type} (W : Module.End ℂ_[p] (ι → ℂ_[p])) (σ : padicInertiaSubgroup p) (l : Module.Dual ℂ_[p] (ι → ℂ_[p]))
    (t : ι → ℂ_[p]) : l (W (σ • t)) = σ • conjugateFunctional₂ W σ l t := (smul_inv_smul σ _).symm

theorem exists_submodule_of_eigenfunctions {ι P Y : Type} [AddCommGroup P] [Module ℂ_[p] P] (Θ : Module.End ℂ_[p] P)
    (J : P →ₗ[ℂ_[p]] ι → ℂ_[p]) (W : padicInertiaSubgroup p → Module.End ℂ_[p] (ι → ℂ_[p])) (G : Subgroup (padicInertiaSubgroup p))
    (Q : Submodule ℂ_[p] (ι → ℂ_[p])) (hQ : ∀ σ ∈ G, ∀ y ∈ Q, W σ (σ • y) ∈ Q)
    (hS : ∀ Q : Submodule ℂ_[p] (ι → ℂ_[p]), (∀ σ ∈ G, ∀ y ∈ Q, W σ (σ • y) ∈ Q) →
      (∀ u, J u ∈ Q → J (Θ u) ∈ Q) ∧ ∀ (u : P) (w : ℤ),
        (∀ σ ∈ G, W σ (σ • J u) - chi p (σ : padicAbsGaloisGroup p) ^ w • J u ∈ Q) → J (Θ u) - (w : ℂ_[p]) • J u ∈ Q)
    (g : Y → ι → ℂ_[p]) (r : G → Y → Y) (hg : ∀ (σ : G) y, g (r σ y) - W σ ((σ : padicInertiaSubgroup p) • g y) ∈ Q)
    (B : Submodule ℂ_[p] (Y → ℂ_[p]))
    (hB : ∀ σ : G, ∀ f ∈ B, (fun y => AbsoluteGrothendieck.UniformWeights.Jet.inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (f (r σ y))) ∈ B) :
    ∃ Z : Submodule ℂ_[p] P,
      (∀ x, (∀ l : Module.Dual ℂ_[p] (ι → ℂ_[p]), (∀ t ∈ Q, l t = 0) → (fun y => l (g y)) ∈ B → l (J x) = 0) → x ∈ Z) ∧
      ∀ l : Module.Dual ℂ_[p] (ι → ℂ_[p]), (∀ t ∈ Q, l t = 0) →
        (fun y => l (g y)) ∈ Submodule.span ℂ_[p] {f : Y → ℂ_[p] | ∃ k : ℤ, ∀ σ : G,
          (fun y => (σ : padicInertiaSubgroup p)⁻¹ • f (r σ y) - cyclotomicCharPow p σ k * f y) ∈ B} → l ∈ functionalsKilledByThetaProduct Θ J Z := by
  let F : Module.Dual ℂ_[p] (ι → ℂ_[p]) →ₗ[ℂ_[p]] Y → ℂ_[p] :=
    { toFun := fun l y => l (g y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let A : G → (Y → ℂ_[p]) →+ (Y → ℂ_[p]) := fun σ =>
    { toFun := fun f y => AbsoluteGrothendieck.UniformWeights.Jet.inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (f (r σ y))
      map_zero' := by funext y; simp
      map_add' := fun f g => by funext y; simp }
  let E := Q.dualAnnihilator
  have hE : ∀ l, l ∈ E ↔ ∀ t ∈ Q, l t = 0 := fun l => Submodule.mem_dualAnnihilator l
  have hsE : ∀ σ : G, ∀ l ∈ E, conjugateFunctional₂ (W σ) σ l ∈ E := fun σ l hl => (hE _).2 fun t ht => by
    show (σ : padicInertiaSubgroup p)⁻¹ • l (W σ ((σ : padicInertiaSubgroup p) • t)) = 0
    rw [(hE l).1 hl _ (hQ σ σ.2 t ht), inertia_smul_zero_padicComplex₂]
  have hF : ∀ σ : G, ∀ l ∈ E, F (conjugateFunctional₂ (W σ) σ l) = A σ (F l) := fun σ l hl => funext fun y => by
    have := (hE l).1 hl _ (hg σ y)
    rw [map_sub, sub_eq_zero] at this
    show (σ : padicInertiaSubgroup p)⁻¹ • l (W σ ((σ : padicInertiaSubgroup p) • g y)) = (σ : padicInertiaSubgroup p)⁻¹ • l (g (r σ y))
    rw [this]
  let B' := E ⊓ B.comap F
  let Z' := B'.dualCoannihilator
  have hZ' : ∀ t, t ∈ Z' ↔ ∀ l ∈ B', l t = 0 := fun t => Submodule.mem_dualCoannihilator t
  have hst : ∀ σ ∈ G, ∀ t ∈ Z', W σ (σ • t) ∈ Z' := fun σ hσ t ht => (hZ' _).2 fun l hl => by
    have : conjugateFunctional₂ (W σ) σ l ∈ B' := ⟨hsE ⟨σ, hσ⟩ l hl.1, by
      show F _ ∈ B
      rw [hF ⟨σ, hσ⟩ l hl.1]; exact hB ⟨σ, hσ⟩ _ hl.2⟩
    rw [apply_smul_eq_smul_conjugateFunctional, (hZ' t).1 ht _ this, inertia_smul_zero_padicComplex₂]
  have hZ : ∀ z ∈ Z'.comap J, Θ z ∈ Z'.comap J := (hS Z' hst).1
  have hBG : ∀ l ∈ B', l ∈ functionalsKilledByThetaProduct Θ J (Z'.comap J) := fun l hl =>
    ⟨∅, fun s _ z hz => (hZ' _).1 (KoszulLine.k1_aeval_mem Θ _ hZ _ hz) l hl⟩
  have hev : ∀ l ∈ E, ∀ k : ℤ, (∀ σ : G, A σ (F l) - cyclotomicCharPow p σ k • F l ∈ B) → l ∈ functionalsKilledByThetaProduct Θ J (Z'.comap J) := by
    intro l hl k hk
    have h1 : ∀ σ ∈ G, ∀ t ∈ Z', l (W σ (σ • t)) = cyclotomicCharPow p σ k * σ • l t := fun σ hσ t ht => by
      have h2 := (hZ' t).1 ht (conjugateFunctional₂ (W σ) σ l - cyclotomicCharPow p σ k • l)
        ⟨sub_mem (hsE ⟨σ, hσ⟩ l hl) (E.smul_mem _ hl), by
          show F _ ∈ B
          rw [map_sub, map_smul, hF ⟨σ, hσ⟩ l hl]; exact hk ⟨σ, hσ⟩⟩
      rw [LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, smul_eq_mul] at h2
      rw [apply_smul_eq_smul_conjugateFunctional, h2, inertia_smul_mul_padicComplex₂, AbsoluteGrothendieck.UniformWeights.Jet.smul_eq_inertiaRingHom, AbsoluteGrothendieck.UniformWeights.Jet.T_chi]
    have h3 := hS (Z' ⊓ LinearMap.ker l) fun σ hσ t ht => ⟨hst σ hσ t ht.1, by
      have h0 : l t = 0 := ht.2
      show l _ = 0
      rw [h1 σ hσ t ht.1, h0, inertia_smul_zero_padicComplex₂, mul_zero]⟩
    refine mem_Gd_of_eigen_relation Θ J _ hZ l k fun z hz => ?_
    by_cases h0 : l (J z) = 0
    · have h4 : l (J (Θ z)) = 0 := (h3.1 z ⟨hz, h0⟩).2
      rw [map_sub, map_smul, h4, h0, smul_zero, sub_zero]
    · have hu : J ((l (J z))⁻¹ • z) ∈ Z' := (Z'.comap J).smul_mem _ hz
      have hu1 : l (J ((l (J z))⁻¹ • z)) = 1 := by rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ h0]
      have h4 : l _ = 0 := (h3.2 ((l (J z))⁻¹ • z) k fun σ hσ => ⟨sub_mem (hst σ hσ _ hu) (Z'.smul_mem _ hu), by
        show l _ = 0
        rw [map_sub, h1 σ hσ _ hu, map_smul l (chi p (σ : padicAbsGaloisGroup p) ^ k), hu1, AbsoluteGrothendieck.UniformWeights.Jet.smul_eq_inertiaRingHom, map_one, chiPow_eq, ← Sen.chi_inertia_eq,
          smul_eq_mul, sub_self]⟩).2
      rw [map_smul Θ, map_smul J, map_smul J, smul_comm, ← smul_sub, map_smul, smul_eq_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left (inv_ne_zero h0)
  refine ⟨Z'.comap J, fun x hx => (hZ' _).2 fun l hl => hx l ((hE l).1 hl.1) hl.2, fun l hl hf => ?_⟩
  have h5 := AbsoluteGrothendieck.UniformWeights.Jet.hodgeTateJets_keyQ A (fun σ => AbsoluteGrothendieck.UniformWeights.Jet.inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹)
    (fun σ c v => funext fun y => map_mul (AbsoluteGrothendieck.UniformWeights.Jet.inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹) _ _)
    (fun (k : ℤ) σ => cyclotomicCharPow p σ k) (E.map F) B
    (by rintro σ _ ⟨l, hl, rfl⟩; exact ⟨_, hsE σ l hl, hF σ l hl⟩) hB (F l) ⟨l, (hE l).2 hl, rfl⟩ hf
  have h6 : F l ∈ (E ⊓ functionalsKilledByThetaProduct Θ J (Z'.comap J)).map F ⊔ B := by
    refine sup_le_sup_right (Submodule.span_le.2 ?_) B h5
    rintro _ ⟨⟨l, hl, rfl⟩, k, hk⟩
    exact ⟨l, ⟨hl, hev l hl k hk⟩, rfl⟩
  obtain ⟨_, ⟨l1, h7, rfl⟩, β, hβ, e⟩ := Submodule.mem_sup.1 h6
  have h8 : l - l1 ∈ B' := ⟨sub_mem ((hE l).2 hl) h7.1, by
    show F _ ∈ B
    rw [map_sub, ← e, add_sub_cancel_left]; exact hβ⟩
  simpa using add_mem (hBG _ h8) h7.2

end
end AbsoluteGrothendieck.UniformWeights.LA
