import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.LinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {La : Matrix (Fin m) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

theorem map_expSeries_eq (σ : CC →+* CC) (y : CC) : PowerSeries.map σ (es y) = es (σ y) := by
  ext n
  simp only [es, PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_mul, map_pow,
    map_div₀, map_one, map_natCast]

theorem expSeries_neg_mul_expSeries (y : CC) : es (-y) * es y = 1 := by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]

theorem powerSeries_map_derivative (σ : CC →+* CC) (f : PowerSeries CC) : PowerSeries.map σ (∂ f) = ∂ (PowerSeries.map σ f) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one]

theorem hol_powerSeries_map (σ : CC →+* CC) (hn : ∀ a, ‖σ a‖ = ‖a‖) (hβ : ∀ a, σ (β a) = β a) {f : PowerSeries CC}
    (hf : Hol β f) : Hol β (PowerSeries.map σ f) := by
  intro r hr
  obtain ⟨T, g, h1, h2⟩ := hf r hr
  refine ⟨T, fun a => PowerSeries.map σ (g a), ?_, fun a ha => ?_⟩
  · rw [h1, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_expSeries_eq, hβ]
  · simpa only [Conv, PowerSeries.coeff_map, hn] using h2 a ha

theorem isEig_add_expSeries_smul (H : holomorphicClosureProperties₂ β) {x : CC} {v : Fin R → PowerSeries CC} (hv : IsEig β T x v) (a : Fin h → ℤ_[p])
    (y : CC) (hy : Hol β (es y)) : IsEig β T (x + y) (es y • v) := by
  refine ⟨fun i => H.mul hy (hv.1 i), fun i => ?_⟩
  rw [Th_smul_leibniz]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.2 i, derivative_expSeries_eq, map_add]
  ring

def eigensectionSubmodule₂ (hB : EigBasis p β T xs ws) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (La : Matrix (Fin m) (Fin R) (PowerSeries CC)) (g : PowerSeries CC) (x : CC) :
    Submodule CC (Fin R → PowerSeries CC) where
  carrier := {v | IsEigensectionInSubspace p β T E La g x v}
  add_mem' := fun {a b} ha hb => ⟨((hB.2.2.2.2 x).2.1 _).1 (add_mem (((hB.2.2.2.2 x).2.1 _).2 ha.1)
    (((hB.2.2.2.2 x).2.1 _).2 hb.1)), by rw [smul_add, ha.2, hb.2, Matrix.mulVec_add, Matrix.mulVec_add]⟩
  zero_mem' := ⟨((hB.2.2.2.2 x).2.1 _).1 (zero_mem _), by simp⟩
  smul_mem' := fun c a ha => ⟨((hB.2.2.2.2 x).2.1 _).1 (Submodule.smul_mem _ c (((hB.2.2.2.2 x).2.1 _).2 ha.1)),
    by rw [smul_comm, ha.2, Matrix.mulVec_smul, Matrix.mulVec_smul]⟩

theorem powerSeries_map_mulVec {n n' : ℕ} (σ : CC →+* CC) (A : Matrix (Fin n) (Fin n') (PowerSeries CC))
    (hA : ∀ i j, PowerSeries.map σ (A i j) = A i j) (v : Fin n' → PowerSeries CC) :
    (fun i => PowerSeries.map σ (A.mulVec v i)) = A.mulVec fun j => PowerSeries.map σ (v j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hA]

theorem isEigensectionInSubspace_map (σ : CC →+* CC) (hn : ∀ a, ‖σ a‖ = ‖a‖) (hβ : ∀ a, σ (β a) = β a)
    (hT : ∀ i j, PowerSeries.map σ (T i j) = T i j) (hE : ∀ i j, PowerSeries.map σ (E i j) = E i j)
    (hL : ∀ i j, PowerSeries.map σ (La i j) = La i j) (hg : PowerSeries.map σ g = g) {x : CC}
    {v : Fin R → PowerSeries CC} (hv : IsEigensectionInSubspace p β T E La g x v) :
    IsEigensectionInSubspace p β T E La g (σ x) fun r => PowerSeries.map σ (v r) := by
  refine ⟨⟨fun i => hol_powerSeries_map σ hn hβ (hv.1.1 i), fun i => ?_⟩, ?_⟩
  · have := congrArg (PowerSeries.map σ) (hv.1.2 i)
    simp only [ThetaConnection, map_add, map_mul, PowerSeries.map_X, PowerSeries.map_C, map_one, powerSeries_map_derivative] at this ⊢
    rw [← this, ← powerSeries_map_mulVec σ T hT]
  · rw [← powerSeries_map_mulVec σ La hL, ← powerSeries_map_mulVec σ E hE, ← hv.2]
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hg]

theorem exists_eigensection_basis_coeff_mem [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] (H : holomorphicClosureProperties₂ β) (S : gaussFieldSetting p CC)
    (hB : EigBasis p β T xs ws) (hβ : ∀ a, β a ∈ S.FF) (hneg : ∀ a, β (-a) = - β a)
    (hT : ∀ i j n, PowerSeries.coeff n (T i j) ∈ S.FF)
    (hE : ∀ i j n, PowerSeries.coeff n (E i j) ∈ S.FF) (hL : ∀ i j n, PowerSeries.coeff n (La i j) ∈ S.FF)
    (hg : ∀ n, PowerSeries.coeff n g ∈ S.FF) (x : CC) (hx : ∀ σ : isometricAutFixing S.FF, Eqv β x (σ.1 x))
    (h0 : ∃ v, v ≠ 0 ∧ IsEigensectionInSubspace p β T E La g x v) :
    ∃ (μ : ℕ) (w : Fin μ → Fin R → PowerSeries CC), 0 < μ ∧ (∀ k, IsEigensectionInSubspace p β T E La g x (w k)) ∧
      (∀ k r n, PowerSeries.coeff n (es (-x) * w k r) ∈ S.FF) ∧
      (∀ c : Fin μ → CC, ∑ k, c k • w k = 0 → c = 0) ∧
      ∀ v, IsEigensectionInSubspace p β T E La g x v → ∃ c : Fin μ → CC, v = ∑ k, c k • w k := by
  let W := eigensectionSubmodule₂ hB E La g x
  haveI := (hB.2.2.2.2 x).2.2.1
  haveI : FiniteDimensional CC W := Submodule.finiteDimensional_of_le (S₂ := Eig β T x)
    fun v hv => ((hB.2.2.2.2 x).2.1 _).2 hv.1
  let φ : Fin R × ℕ → (Fin R → PowerSeries CC) →ₗ[CC] CC := fun i =>
    (PowerSeries.coeff i.2).comp ((LinearMap.mulLeft CC (es (-x))).comp (LinearMap.proj i.1))
  have hφ : ∀ i v, φ i v = PowerSeries.coeff i.2 (es (-x) * v i.1) := fun _ _ => rfl
  obtain ⟨ι, b, hb, hδ, hsp⟩ := exists_echelon_basis₂ W φ (fun w _ hw => by
    funext r
    have : es (-x) * w r = 0 := by ext n; exact hw (r, n)
    exact (mul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul_eq_one (expSeries_neg_mul_expSeries x))) _ rfl
  refine ⟨_, b, ?_, hb, fun k r n => ?_, fun c hc => ?_, fun v hv => ⟨_, hsp v hv⟩⟩
  · obtain ⟨v, hv0, hv⟩ := h0
    refine Nat.pos_of_ne_zero fun h1 => hv0 ?_
    have h2 : v ∈ W := hv
    rwa [Submodule.finrank_eq_zero.1 h1] at h2
  · obtain ⟨y, hy, hn⟩ := axLemmaBaseField_holds S (PowerSeries.coeff n (es (-x) * b k r)) 0 (fun σ => by
      have hfix : ∀ f : PowerSeries CC, (∀ n, PowerSeries.coeff n f ∈ S.FF) → PowerSeries.map σ.1.toRingHom f = f :=
        fun f hf => by ext n; rw [PowerSeries.coeff_map]; exact σ.2.2 _ (hf n)
      obtain ⟨a, ha⟩ := hx σ
      have h1 := isEigensectionInSubspace_map σ.1.toRingHom σ.2.1 (fun a => σ.2.2 _ (hβ a)) (fun i j => hfix _ (hT i j))
        (fun i j => hfix _ (hE i j)) (fun i j => hfix _ (hL i j)) (hfix _ hg) (hb k)
      have ha' : σ.1.toRingHom x = x + β a := ha
      have h2 : (es (β (-a)) • fun r => PowerSeries.map σ.1.toRingHom (b k r)) ∈ W := by
        refine ⟨?_, by rw [smul_comm, h1.2, Matrix.mulVec_smul, Matrix.mulVec_smul]⟩
        have := isEig_add_expSeries_smul H h1.1 a _ (H.es (-a))
        rwa [ha', hneg, add_neg_cancel_right, ← hneg] at this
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
    simpa only [map_sum, map_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, map_zero, Pi.zero_apply] using this

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
