import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetExtension.SeriesLinearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetExtension.FoxDerivatives

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section

theorem isNilpotentPartModulo_sub_mem {K M : Type} [Field K] [AddCommGroup M] [Module K M] {Θ N N' : Module.End K M}
    {Z Z' : Submodule K M} {m m' : ℕ} (h : IsNilpotentPartModulo Θ Z m N) (h' : IsNilpotentPartModulo Θ Z' m' N') (hle : Z' ≤ Z) (v : M) :
    N' v - N v ∈ Z := by
  obtain ⟨u, rfl, hu⟩ := h'.spn v
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun w _ => ?_
  obtain ⟨L, hL⟩ := hu w
  have := sub_mem (hle (h'.wt _ _ ⟨L, hL⟩)) (h.wt _ _ ⟨L, hle hL⟩)
  rwa [sub_sub_sub_cancel_right] at this

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {S : Set (Fin R → padicIntMvPowerSeries p h)} {ζ : Fin h → ℂ_[p]}
  {δ : Fin R → Fin h → ℤ_[p]} {la : padicComplexPowerSeries p h}

theorem vanishing_succ_le (k : ℕ) : as_Z S ζ (k + 1) ≤ as_Z S ζ k :=
  sup_le_sup_left (fun _ hv r _ I hI => hv r trivial I (Nat.le_succ_of_le hI)) _

def agreementSubmoduleModulo {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] (Z : Submodule A M) (N : Module.End K M) (hN : ∀ f, f ∈ commutingScalarsModulo Z N) (B : M →ₗ[A] M) :
    Submodule A M where
  carrier := {v | N v - B v ∈ Z}
  add_mem' {a b} ha hb := by
    have := Z.add_mem ha hb
    rwa [sub_add_sub_comm, ← map_add, ← map_add] at this
  zero_mem' := by simp
  smul_mem' f v hv := by
    have := add_mem (hN f v) (Z.smul_mem f hv)
    rwa [smul_sub, sub_add_sub_cancel, ← map_smul] at this

theorem mem_of_forall_single_mem {Y : Submodule (padicComplexPowerSeries p h) (Fin R → padicComplexPowerSeries p h)} (H : ∀ r, Pi.single r 1 ∈ Y)
    (v : Fin R → padicComplexPowerSeries p h) : v ∈ Y := by
  rw [pi_eq_sum_univ' v]
  exact sum_mem fun r _ => Y.smul_mem _ (H r)

theorem exists_uniform_vector_nilpotentPart {G : Type} [Group G] {c : Fin R → G}
    (X : CrossedHomWithCharacter G (padicComplexPowerSeries p h) c fun r => shift p ζ (TransportRankOne.iA p (th p (δ r))) - 1)
    {Θ : Module.End ℂ_[p] (Fin R → padicComplexPowerSeries p h)} {N : ℕ → Module.End ℂ_[p] (Fin R → padicComplexPowerSeries p h)}
    (hN : ∀ k, IsNilpotentPartModulo Θ ((as_Z S ζ k).restrictScalars ℂ_[p]) (k + 1) (N k))
    (hB : ∀ k f, f ∈ commutingScalarsModulo (as_Z S ζ k) (N k)) {n : ℕ} (hn : n ≠ 0) {y : Fin R → padicComplexPowerSeries p h}
    (hy : ∀ k v, N k (X.j (v ^ n)) - Nil p δ ζ la y (X.j (v ^ n)) ∈ as_Z S ζ k) :
    ∃ y' : Fin R → padicComplexPowerSeries p h, ∀ k v, N k v - Nil p δ ζ la y' v ∈ as_Z S ζ k := by
  have hg := fun k => crossedHom_mem_of_constantCoeff_eq_one X (agreementSubmoduleModulo _ _ (hB k) (as_N δ ζ la y)) hn (hy k)
  obtain ⟨d, hd⟩ : ∃ d : Fin R → padicComplexPowerSeries p h, d = fun r => shift p ζ (TransportRankOne.iA p (th p (δ r))) - 1 := ⟨_, rfl⟩
  have hval : ∀ r, d r = X.ψ (c r) - 1 := fun r => by rw [hd]; exact X.val r
  have hdz : ∀ r, as_d δ ζ (Pi.single r 1) = d r := fun r => by
    show dz p δ ζ _ = _
    simp [dz, hd, Pi.single_apply]
  by_cases h0 : ∀ r, MvPowerSeries.constantCoeff (d r) = 0
  · refine ⟨y, fun k => mem_of_forall_single_mem (Y := agreementSubmoduleModulo _ _ (hB k) (as_N δ ζ la y)) fun r => ?_⟩
    rw [← X.bas]
    refine hg k _ ?_
    have := h0 r
    rwa [hval, map_sub, map_one, sub_eq_zero] at this
  obtain ⟨r0, hr0⟩ := not_forall.1 h0
  obtain ⟨u, hu⟩ := MvPowerSeries.isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ hr0)
  obtain ⟨e, he⟩ : ∃ e : Fin R → padicComplexPowerSeries p h, e = (↑u⁻¹ : padicComplexPowerSeries p h) • Pi.single r0 1 := ⟨_, rfl⟩
  have he1 : dz p δ ζ e = 1 := by
    show as_d δ ζ e = 1
    rw [he, map_smul, hdz, ← hu, smul_eq_mul, Units.inv_mul]
  obtain ⟨y', hy'⟩ := exists_limit_of_sub_mem_vanishing (S := S) (ζ := ζ) (fun k => N k e + la • e) fun k => by
    rw [add_sub_add_right_eq_sub]
    exact isNilpotentPartModulo_sub_mem (hN k) (hN (k + 1)) (vanishing_succ_le k) e
  refine ⟨y', fun k => mem_of_forall_single_mem (Y := agreementSubmoduleModulo _ _ (hB k) (as_N δ ζ la y')) fun r => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = agreementSubmoduleModulo _ _ (hB k) (as_N δ ζ la y') := ⟨_, rfl⟩
  have h1 : e ∈ Y := by
    rw [hY]
    show N k e - Nil p δ ζ la y' e ∈ as_Z S ζ k
    convert neg_mem (hy' k) using 1
    rw [Nil, he1, one_smul]; abel
  have h2 : Pi.single r0 1 ∈ Y := by
    have := Y.smul_mem (↑u) h1
    rwa [he, smul_smul, Units.mul_inv, one_smul] at this
  have h3 : d r0 • Pi.single r 1 - d r • Pi.single r0 1 ∈ Y := by
    obtain ⟨a1, a2⟩ := foxDerivative_commutator X r0 r
    have a3 := hg k _ (by rw [a1, map_one])
    rw [a2] at a3
    have a4 : dz p δ ζ (d r0 • Pi.single r 1 - d r • Pi.single r0 1) = 0 := by
      show as_d δ ζ _ = 0
      rw [map_sub, map_smul, map_smul, hdz, hdz, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rw [hY]
    show N k _ - Nil p δ ζ la y' _ ∈ as_Z S ζ k
    have a5 : N k (d r0 • Pi.single r 1 - d r • Pi.single r0 1) -
        Nil p δ ζ la y (d r0 • Pi.single r 1 - d r • Pi.single r0 1) ∈ as_Z S ζ k := by rw [hd]; exact a3
    rw [Nil, a4, zero_smul] at a5 ⊢
    exact a5
  have h4 := Y.smul_mem (↑u⁻¹) (add_mem h3 (Y.smul_mem (d r) h2))
  rwa [sub_add_cancel, smul_smul, ← hu, Units.inv_mul, one_smul, hY] at h4

end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
