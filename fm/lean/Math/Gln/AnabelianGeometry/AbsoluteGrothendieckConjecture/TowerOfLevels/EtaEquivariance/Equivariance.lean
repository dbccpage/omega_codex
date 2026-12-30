import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.ConjugateChain02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases

namespace AbsoluteGrothendieck.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Tw
variable {X : Ctx p} {A : Arith X}

theorem exists_basis_expansion_HC (X : Ctx p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ (h : ℕ) (a : Fin h → V) (π : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => π v i) ∧
      ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i) := by
  classical
  have hG := X.hyp.1
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p X.F hG.2.2.1 hG.2.2.2.1 V hV
  choose π hπ hπa using fun i => AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_free p ha) (Pi.single i 1)
  have ιc : Continuous (GaussFieldAbelConverse.zc p) := (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
  refine ⟨h, a, fun v i => π i v, hπ, fun ψ hψ => ?_⟩
  obtain ⟨f, -, hu⟩ := (free_basis_exists_homs p X.F V h a hV ha).2.2 1 ⟨IsLocallyConstant.const _, 0, fun _ => by simp⟩
    fun i => ψ (a i)
  have h1 := hu ψ ⟨⟨hψ.1, fun v w => by simpa using hψ.2 v w⟩, fun _ => rfl⟩
  have h2 := hu (fun v => ∑ i, GaussFieldAbelConverse.zc p (π i v) * ψ (a i)) ⟨⟨continuous_finsetSum _ fun i _ =>
    (ιc.comp (hπ i).1.domRestrict).mul continuous_const, fun v w => by
      simp only [Subgroup.coe_mul, (hπ _).2 _ v.2 _ w.2, map_add, add_mul, Finset.sum_add_distrib,
        MonoidHom.one_apply, Units.val_one, one_mul]⟩, fun j => by
      simp only [hπa, Pi.single_apply]
      rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]⟩
  exact congrFun (h1.trans h2.symm)

theorem zc_comp_isHom_mem_HC {V : Subgroup X.F} {l : X.F → ℤ_[p]} (hl : IsHom p V l) : (fun v : V => GaussFieldAbelConverse.zc p (l v)) ∈ ContinuousPadicComplexHoms p V :=
  ⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp hl.1.domRestrict, fun v w => by
    simp only [Subgroup.coe_mul, hl.2 _ v.2 _ w.2, map_add]⟩

theorem isHom_eq_sum_basis₂ {V : Subgroup X.F} {h : ℕ} {a : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i)) {l : X.F → ℤ_[p]} (hl : IsHom p V l)
    {v : X.F} (hv : v ∈ V) : l v = ∑ i, l (a i) * π v i := by
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  apply hinj
  rw [hb _ (zc_comp_isHom_mem_HC hl) ⟨v, hv⟩, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]

theorem hy_eq_sum_of_linear_relation (hy : EtaExistsUnique p) {g h h' : ℕ} (G : GaussField₂ p g) (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P)
    (P' : G.De → Fin h' → ℤ_[p]) (N : Matrix (Fin h') (Fin h) ℤ_[p])
    (he : G.HoldsOnOpenGaussSubgroup fun σ => ∀ i, P' σ i = ∑ s, N i s * P σ s) (i : Fin h') (k : Fin g) :
    G.hy P' i k = ∑ s, G.zp (N i s) * G.hy P s k := by
  obtain ⟨h1, h2⟩ := ((hy g h G).2.1 P hP).2.2.2.1 h' N.mulVecLin
  obtain ⟨T, h3, h4⟩ := he
  rw [(((hy g h' G).2.1 _ h1).2.1 P' ⟨T, h3, fun σ hσ => funext (h4 σ hσ)⟩).2, h2]
  simp

theorem isHom_comp_cj₄ {V : Subgroup X.F} (e : ArithSemidirectProduct₂ A) (he : ∀ v ∈ V, cj e v ∈ V) {l : X.F → ℤ_[p]} (hl : IsHom p V l) :
    IsHom p V fun v => l (cj e v) := by
  have hc : Continuous fun v => cj e v :=
    (continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  refine ⟨hl.1.comp hc.continuousOn he, fun x hx y hy => ?_⟩
  rw [← hl.2 _ (he x hx) _ (he y hy)]
  congr 1
  simp [cj, mul_assoc]

theorem cj_cj_inv_apply (e : ArithSemidirectProduct₂ A) (v : X.F) : cj e (cj e⁻¹ v) = v := by
  rw [← cj_mul_apply₃, mul_inv_cancel]
  simp [cj]

variable {Φ : Fam A} {a : Φ.J 0} {T : Pre0 A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0}
  {q : (Φ.z 0).G.De → X.F}

theorem eta_cocycle_chi_equivariant (hI : In p) (hq : Φ.IsLiftingSection T τ q) {V : Subgroup X.F} {h : ℕ} {b : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hπ : ∀ i, IsHom p V fun v => π v i) (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (b i))
    (hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ V) (hG : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => π (q σ))
    (γ : RingAut (Φ.C 0)) (e : T.E) (hγ : (Φ.z 0).G.IsIsometricAutomorphismOver γ (gl (e : ArithSemidirectProduct₂ A))) (hτ : ∀ u, γ (τ u) = τ (T.act e u))
    (hV : ∀ v ∈ V, cj (e : ArithSemidirectProduct₂ A)⁻¹ v ∈ V) (φ : V → ℂ_[p]) (hφ : φ ∈ ContinuousPadicComplexHoms p V)
    (hw : ∀ v : V, gl (e : ArithSemidirectProduct₂ A) • φ ⟨_, hV v v.2⟩ = φ v) (k : Φ.J 0) :
    γ (∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k) =
      (Φ.z 0).G.io (chi p (gl (e : ArithSemidirectProduct₂ A))) * ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k := by
  classical
  obtain ⟨⟨r, hr⟩, h2⟩ := hI.hyN _ _ h (Φ.z 0).G (Φ.z 0).G (gl (e : ArithSemidirectProduct₂ A)) 1 γ.toRingHom hγ.1 hγ.2.1 fun k => by
    simp [Matrix.one_apply, apply_ite, hγ.2.2]
  have h3 := fun s => (h2 r hr _ hG).2 s k
  have h4 : ∀ σ, Φ.Cov T τ σ (q σ) → q (r σ) = cj (e : ArithSemidirectProduct₂ A)⁻¹ (q σ) := fun σ hσ => by
    have m1 : SemidirectProduct.inl (cj (e : ArithSemidirectProduct₂ A)⁻¹ (q σ)) ∈ T.E := by
      rw [inl_cj_eq_conj₃]
      exact mul_mem (mul_mem (inv_mem e.2) hσ.1) (inv_mem (inv_mem e.2))
    have c1 : Φ.Cov T τ (r σ) (cj (e : ArithSemidirectProduct₂ A)⁻¹ (q σ)) := ⟨m1, fun u => γ.injective (by
      have e1 : e * ⟨_, m1⟩ = ⟨_, (hσ.1 : SemidirectProduct.inl (q σ) ∈ T.E)⟩ * e := Subtype.ext (by
        simp only [Subgroup.coe_mul, inl_cj_eq_conj₃]
        group)
      refine (hr σ (τ u)).trans ?_
      change σ.1 (γ (τ u)) = _
      rw [hτ, hτ, hσ.2, tw_a_mem hσ.1, tw_a_mem (show _ ∈ T.D from m1), ← RingAut.mul_apply, ← RingAut.mul_apply,
        ← map_mul, ← map_mul, e1])⟩
    exact tw_cov_uniq Φ T τ (hq _ ⟨_, c1⟩) c1
  obtain ⟨S, s1, s2⟩ := hev
  have h5 := fun s => hy_eq_sum_of_linear_relation hI.hy (Φ.z 0).G _ hG (fun σ => π (q (r σ)))
    (Matrix.of fun s s' => π (cj (e : ArithSemidirectProduct₂ A)⁻¹ (b s')) s) ⟨S, s1, fun σ hσ i => by
      rw [h4 σ (s2 σ hσ).1]
      exact isHom_eq_sum_basis₂ hb (isHom_comp_cj₄ _ hV (hπ i)) (s2 σ hσ).2⟩ s k
  have h6 : ∀ s, γ ((Φ.z 0).G.hy (fun σ => π (q σ)) s k) = (Φ.z 0).G.io (chi p (gl (e : ArithSemidirectProduct₂ A))) *
      ∑ s', (Φ.z 0).G.zp (π (cj (e : ArithSemidirectProduct₂ A)⁻¹ (b s')) s) * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k := fun s => by
    have := h3 s
    rw [h5 s] at this
    rw [show (∑ s', (Φ.z 0).G.zp (π (cj (e : ArithSemidirectProduct₂ A)⁻¹ (b s')) s) * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k) = _ from rfl]
    refine Eq.trans ?_ this.symm
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, map_zero, mul_zero]) (by simp),
      Matrix.one_apply_eq, map_one, mul_one]
    rfl
  have h7 : ∀ s', φ (b s') = ∑ s, gl (e : ArithSemidirectProduct₂ A) • φ (b s) * GaussFieldAbelConverse.zc p (π (cj (e : ArithSemidirectProduct₂ A)⁻¹ (b s')) s) := fun s' => by
    rw [← hw (b s'), hb φ hφ ⟨_, hV _ (b s').2⟩, padicAbsGalois_smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [padicAbsGalois_smul_mul₂, mul_comm]
    congr 1
    exact padicAbsGalois_smul_algebraMap _ _
  rw [map_sum]
  simp only [map_mul, h6, hγ.2.1]
  have h8 := fun s' => congrArg (Φ.z 0).G.io (h7 s')
  simp only [map_sum, map_mul] at h8
  rw [Finset.sum_congr rfl fun s' _ => congrArg (· * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k) (h8 s')]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
    simp only [GaussField₂.zp, RingHom.comp_apply]
    ring

end
end AbsoluteGrothendieck.LevelTower.Xx
