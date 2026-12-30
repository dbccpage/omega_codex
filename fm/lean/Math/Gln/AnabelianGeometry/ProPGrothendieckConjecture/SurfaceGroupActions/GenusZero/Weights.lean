import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.CocycleLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
theorem exists_integralFamily_comp_frame_map_eq {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X) (rp : FamiliesFromGenerators₂) {σ n : Type} [Finite σ] [Fintype n] [DecidableEq n] {ρ : M.B.Q →* Matrix n n (PS p σ)} (a : IsIntegralFamily₂ ρ) (b : HasFiniteImageAtOrigin₂ ρ) :
    ∃ ρ' : X.Q →* Matrix n n (PS p σ), IsIntegralFamily₂ ρ' ∧ HasFiniteImageAtOrigin₂ ρ' ∧ ρ'.comp M.f = ρ := by
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := rp.1 p X σ n (Sum.elim (fun c => ρ (M.B.z (M.e' c))) (fun _ => ρ 1) ∘ M.e.symm) fun i k l I => by
    obtain ⟨c | c, rfl⟩ := M.e.surjective i <;> simp only [Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> exact (a k l I).2 _
  have r3 : ∀ c, r (X.z (M.e (.inl c))) = ρ (M.B.z (M.e' c)) := fun c => by simpa using congrFun r2 (M.e (.inl c))
  have r4 : ∀ c, r (X.z (M.e (.inr c))) = 1 := fun c => by simpa using congrFun r2 (M.e (.inr c))
  refine ⟨r, r1, ?_, (rp.1 p M.B σ n (ρ ∘ M.B.z) fun i k l I => (a k l I).2 _).unique ⟨fun k l I => ⟨(r1 k l I).1.comp M.con.2.1, fun q => (r1 k l I).2 _⟩, funext fun i => ?_⟩ ⟨a, rfl⟩⟩
  · let c : Matrix n n (PS p σ) →* Matrix n n ℂ_[p] := (MvPowerSeries.constantCoeff : PS p σ →+* ℂ_[p]).mapMatrix.toMonoidHom
    have o : IsOpen ((c.comp ρ).ker : Set M.B.Q) := by
      convert isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l => (b k l).isOpen_fiber ((1 : Matrix n n ℂ_[p]) k l)
      ext q
      simp only [Set.mem_iInter]
      exact Matrix.ext_iff.symm
    obtain ⟨t, t1, t2, t3⟩ := exists_locallyConstant_retraction_mod_open_normal M _ o
    have l := t1.comp (QuotientGroup.lift _ (c.comp ρ) fun _ h => h)
    have e := mem_closed_submonoid_of_generators₂ X.pro X.fr (MonoidHom.eqLocusM (c.comp r) ((QuotientGroup.lift _ (c.comp ρ) fun _ h => h).comp t))
      (isClosed_eq (continuous_matrix fun k l => (r1 k l 0).1) l.continuous) fun i => show c (r _) = QuotientGroup.lift _ _ le_rfl (t _) by
        obtain ⟨d | d, rfl⟩ := M.e.surjective i
        · rw [r3, ← (M.gen.1 d).1, t2]; rfl
        · rw [r4, t3, map_one, map_one]
    intro k m
    convert l.comp (· k m) using 1
    exact funext fun q => congrFun (congrFun (e q) k) m
  · obtain ⟨d, rfl⟩ := M.e'.surjective i
    simpa [(M.gen.1 d).1] using r3 d
theorem WZ_of_RP_OP_JD_HA_UU_TZ_NZ_TT_OZ_RZ : FamiliesFromGenerators₂ → FamilyOperatorExists → JordanDecomposition₂ → LayerCohomologyBasis → TraceVanishingOfRigid → OperatorKillsTraces → TraceKillingKillsHoms → TT → MarkedLoopsGood → VanishingTracesOperatorProperty → MarkedLineWeightsZeroOne := by
  intro rp op jd ha uu tz nz tt oz rz p _ X M H s Θ Θ' pt rg pt' rg' ι _ _ ρ φ O tf hm
  obtain ⟨ν, n1, n2, n3⟩ := jd p X Θ pt.2.2.2.1
  obtain ⟨ν', m1, m2, -⟩ := jd p M.B Θ' pt'.2.2.2.1
  obtain ⟨T, o, -⟩ := op p X 0 ν n2
  obtain ⟨T', o', -⟩ := op p M.B 0 ν' m2
  obtain ⟨st, i, g, u⟩ := ha.2 p M.B ι ρ φ O tf hm
  have k := fun f => nz p M.B 0 ν' T' O f m2 o' (fun n _ _ _ r a' b' y => by
    obtain ⟨r, a, b, rfl⟩ := exists_integralFamily_comp_frame_map_eq M rp a' b'
    obtain ⟨N, h⟩ := (rp.2 p X Unit n r a).2.2.2.1 b
    rw [← tz p X Unit n r a M ν T n2 (n3 rg) o b y]
    congr 1
    exact Matrix.ext fun k l => funext fun I => congrFun (tt p X M H s Θ Θ' pt rg pt' rg' ν ν' T T' _ _ _ n1 m1 o o' N.isOpen (h k l I)) y) st (u _ M.auxiliaryFullCondition.1).1
  have z : ν' ι ρ = 0 := toLin'.injective (LinearMap.ext fun c => i (by
    rw [toLin'_apply, ← o' ι ρ φ tf, k _ ((g _).1 ⟨c, rfl⟩), map_zero]; exact (ntL φ).map_zero.symm))
  have ss := (m1 ι ρ).2.2
  rw [z, sub_zero] at ss
  have w := rz p X M Θ' pt'.2.2.2.1 (uu p M.B H _ Θ' pt' _ _ M.auxiliaryFullCondition.1 rg' (oz p X M)) ι ρ φ O tf hm
  generalize Θ' ι ρ = A at ss w
  refine toLin'.injective (LinearMap.ext fun c => ?_)
  refine (ss.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v h => ?_) : ⊤ ≤ LinearMap.eqLocus _ _) trivial
  rcases eq_or_ne v 0 with rfl | v0
  · exact zero_mem _
  have e : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 h
  have := w μ (by rw [← charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]; exact Module.End.hasEigenvalue_of_hasEigenvector ⟨h, v0⟩)
  change (A * A) *ᵥ v = (-A) *ᵥ v
  rw [← mulVec_mulVec, neg_mulVec, e, mulVec_smul, e]
  rcases this with rfl | rfl <;> simp
end ProPGrothendieck.SurfaceGroupOuterActions.K
