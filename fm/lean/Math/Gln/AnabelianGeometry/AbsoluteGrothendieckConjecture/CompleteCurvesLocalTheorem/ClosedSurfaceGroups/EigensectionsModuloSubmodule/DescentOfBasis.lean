import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.EigensectionsModuloSubmodule.MinimalFamily

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {W : Matrix (Fin R) (Fin q) (PowerSeries CC)}
  {La : Matrix (Fin m) (Fin R) (PowerSeries CC)} {La' : Matrix (Fin q) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

def eigensectionsInSpan₂ (hB : EigBasis p β T xs ws) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (W : Matrix (Fin R) (Fin q) (PowerSeries CC)) (La : Matrix (Fin m) (Fin R) (PowerSeries CC))
    (La' : Matrix (Fin q) (Fin R) (PowerSeries CC)) (g : PowerSeries CC) (x : CC) :
    Submodule CC (Fin R → PowerSeries CC) where
  carrier := {v | IsEigensectionInSpan p β T E W La La' g x v}
  add_mem' := fun {a b} ha hb => ⟨((hB.2.2.2.2 x).2.1 _).1 (add_mem (((hB.2.2.2.2 x).2.1 _).2 ha.1)
    (((hB.2.2.2.2 x).2.1 _).2 hb.1)), by
      rw [smul_add, ha.2, hb.2]; simp only [Matrix.mulVec_add]; abel⟩
  zero_mem' := ⟨((hB.2.2.2.2 x).2.1 _).1 (zero_mem _), by simp⟩
  smul_mem' := fun c a ha => ⟨((hB.2.2.2.2 x).2.1 _).1 (Submodule.smul_mem _ c (((hB.2.2.2.2 x).2.1 _).2 ha.1)),
    by rw [smul_comm, ha.2]; simp only [Matrix.mulVec_smul, smul_add]⟩

theorem isEigensectionInSpan_map₂ (σ : CC →+* CC) (hn : ∀ a, ‖σ a‖ = ‖a‖) (hβ : ∀ a, σ (β a) = β a)
    (hT : ∀ i j, PowerSeries.map σ (T i j) = T i j) (hE : ∀ i j, PowerSeries.map σ (E i j) = E i j)
    (hW : ∀ i j, PowerSeries.map σ (W i j) = W i j) (hL : ∀ i j, PowerSeries.map σ (La i j) = La i j)
    (hL' : ∀ i j, PowerSeries.map σ (La' i j) = La' i j) (hg : PowerSeries.map σ g = g) {x : CC}
    {v : Fin R → PowerSeries CC} (hv : IsEigensectionInSpan p β T E W La La' g x v) :
    IsEigensectionInSpan p β T E W La La' g (σ x) fun r => PowerSeries.map σ (v r) := by
  refine ⟨⟨fun i => hol_powerSeries_map σ hn hβ (hv.1.1 i), fun i => ?_⟩, ?_⟩
  · have := congrArg (PowerSeries.map σ) (hv.1.2 i)
    simp only [ThetaConnection, map_add, map_mul, PowerSeries.map_X, PowerSeries.map_C, map_one, powerSeries_map_derivative] at this ⊢
    rw [← this, ← powerSeries_map_mulVec σ T hT]
  · rw [← powerSeries_map_mulVec σ La hL, ← powerSeries_map_mulVec σ La' hL', ← powerSeries_map_mulVec σ E hE, ← powerSeries_map_mulVec σ W hW]
    funext r
    have := congrArg (PowerSeries.map σ) (congrFun hv.2 r)
    simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_add, hg] using this

theorem sc_desc [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] (H : holomorphicClosureProperties₂ β) (S : gaussFieldSetting p CC)
    (hB : EigBasis p β T xs ws) (hβ : ∀ a, β a ∈ S.FF) (hneg : ∀ a, β (-a) = - β a)
    (hT : ∀ i j n, PowerSeries.coeff n (T i j) ∈ S.FF) (hE : ∀ i j n, PowerSeries.coeff n (E i j) ∈ S.FF)
    (hW : ∀ i j n, PowerSeries.coeff n (W i j) ∈ S.FF) (hL : ∀ i j n, PowerSeries.coeff n (La i j) ∈ S.FF)
    (hL' : ∀ i j n, PowerSeries.coeff n (La' i j) ∈ S.FF)
    (hg : ∀ n, PowerSeries.coeff n g ∈ S.FF) (x : CC) (hx : ∀ σ : isometricAutFixing S.FF, Eqv β x (σ.1 x))
    (h0 : ∃ v, La.mulVec v ≠ 0 ∧ IsEigensectionInSpan p β T E W La La' g x v) :
    ∃ (μ : ℕ) (w : Fin μ → Fin R → PowerSeries CC), 0 < μ ∧ (∀ k, IsEigensectionInSpan p β T E W La La' g x (w k)) ∧
      (∀ k r n, PowerSeries.coeff n (es (-x) * La.mulVec (w k) r) ∈ S.FF) ∧
      (∀ c : Fin μ → CC, ∑ k, c k • La.mulVec (w k) = 0 → c = 0) ∧
      ∀ v, IsEigensectionInSpan p β T E W La La' g x v → ∃ c : Fin μ → CC, La.mulVec v = ∑ k, c k • La.mulVec (w k) := by
  let K := eigensectionsInSpan₂ hB E W La La' g x
  haveI := (hB.2.2.2.2 x).2.2.1
  haveI : FiniteDimensional CC K := Submodule.finiteDimensional_of_le (S₂ := Eig β T x)
    fun v hv => ((hB.2.2.2.2 x).2.1 _).2 hv.1
  let ℓ : (Fin R → PowerSeries CC) →ₗ[CC] Fin m → PowerSeries CC := La.mulVecLin.restrictScalars CC
  let V := K.map ℓ
  let φ : Fin m × ℕ → (Fin m → PowerSeries CC) →ₗ[CC] CC := fun i =>
    (PowerSeries.coeff i.2).comp ((LinearMap.mulLeft CC (es (-x))).comp (LinearMap.proj i.1))
  have hφ : ∀ i v, φ i v = PowerSeries.coeff i.2 (es (-x) * v i.1) := fun _ _ => rfl
  obtain ⟨ι, b, hb, hδ, hsp⟩ := exists_echelon_basis₂ V φ (fun w _ hw => by
    funext r
    have : es (-x) * w r = 0 := by ext n; exact hw (r, n)
    exact (mul_eq_zero.1 this).resolve_left (exp_series_ne_zero _)) _ rfl
  choose w hw hwb using hb
  have hwb : ∀ k, La.mulVec (w k) = b k := hwb
  refine ⟨_, w, ?_, hw, fun k r n => ?_, fun c hc => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv0, hv⟩ := h0
    refine Nat.pos_of_ne_zero fun h1 => hv0 ?_
    have h2 : La.mulVec v ∈ V := ⟨v, hv, rfl⟩
    rwa [Submodule.finrank_eq_zero.1 h1] at h2
  · rw [hwb]
    obtain ⟨y, hy, hn⟩ := axLemmaBaseField_holds S (PowerSeries.coeff n (es (-x) * b k r)) 0 (fun σ => by
      have hfix : ∀ f : PowerSeries CC, (∀ n, PowerSeries.coeff n f ∈ S.FF) → PowerSeries.map σ.1.toRingHom f = f :=
        fun f hf => by ext n; rw [PowerSeries.coeff_map]; exact σ.2.2 _ (hf n)
      obtain ⟨a, ha⟩ := hx σ
      have h1 := isEigensectionInSpan_map₂ σ.1.toRingHom σ.2.1 (fun a => σ.2.2 _ (hβ a)) (fun i j => hfix _ (hT i j))
        (fun i j => hfix _ (hE i j)) (fun i j => hfix _ (hW i j)) (fun i j => hfix _ (hL i j))
        (fun i j => hfix _ (hL' i j)) (hfix _ hg) (hw k)
      have ha' : σ.1.toRingHom x = x + β a := ha
      have h2 : (es (β (-a)) • fun r => PowerSeries.map σ.1.toRingHom (b k r)) ∈ V := by
        refine ⟨es (β (-a)) • fun r => PowerSeries.map σ.1.toRingHom (w k r), ⟨?_, ?_⟩, ?_⟩
        · have := isEig_add_expSeries_smul H h1.1 a _ (H.es (-a))
          rwa [ha', hneg, add_neg_cancel_right, ← hneg] at this
        · rw [smul_comm, h1.2]; simp only [Matrix.mulVec_smul, smul_add]
        · show La.mulVec _ = _
          rw [Matrix.mulVec_smul, ← powerSeries_map_mulVec σ.1.toRingHom La fun i j => hfix _ (hL i j), hwb]
      have h3 : ∀ i, φ i (es (β (-a)) • fun r => PowerSeries.map σ.1.toRingHom (b k r)) = σ.1 (φ i (b k)) := by
        intro i
        rw [hφ, hφ]
        show _ = σ.1.toRingHom _
        rw [← PowerSeries.coeff_map, map_mul (PowerSeries.map _), map_expSeries_eq, map_neg, ha', neg_add, expSeries_add₅, hneg, mul_assoc]
        rfl
      have h4 := hsp _ h2
      simp only [h3, hδ, apply_ite σ.1, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h4
      have h5 := h3 (r, n)
      rw [h4] at h5
      rw [← hφ (r, n), ← h5, sub_self, norm_zero])
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
    rwa [hn]
  · funext l
    have := congrArg (φ (ι l)) hc
    simpa only [hwb, map_sum, map_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, map_zero, Pi.zero_apply] using this
  · simp only [hwb]
    exact ⟨_, hsp _ ⟨v, hv, rfl⟩⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
