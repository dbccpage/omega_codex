import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Existence

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {k R K : Type} [Field k] [Field R] [Field K] [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
  (M : IntermediateField R K) {m : ℕ}

theorem isScalarTower_intermediate : IsScalarTower k M K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one c]; rfl

def subfieldInclusionLinearMap : M →ₗ[k] K := { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem linearIndependent_coe_intermediate (g : Fin m → M) (hg : LinearIndependent k g) : LinearIndependent k fun i => (g i : K) :=
  hg.map' (subfieldInclusionLinearMap (k := k) M) (LinearMap.ker_eq_bot.2 Subtype.val_injective)

theorem coe_sum_smul_intermediate (β : Fin m → k) (g : Fin m → M) : ((∑ i, β i • g i : M) : K) = ∑ i, β i • (g i : K) :=
  (map_sum (subfieldInclusionLinearMap (k := k) M) (fun i => β i • g i) Finset.univ).trans
    (Finset.sum_congr rfl fun i _ => (subfieldInclusionLinearMap (k := k) M).map_smul (β i) (g i))
end

variable {X : Ctx p} {A : Arith X}

theorem exists_form_simple_poles_residues (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut p) (hDe : DifferentialOfPadicHom₄ p) (T : Pre A)
    {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F)) {R : ℕ}
    {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinates V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) :
    ∃ g0 : T.M V, LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![(g0 : T.KK)] ∧
      ∀ (y : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = y.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ y g0 ∧ algebraMap (Qb p) ℂ_[p] (placeResidue y g0) = w ν := by
  obtain ⟨m, g, hg, ho, -, -, hl⟩ := hDe X A T V hV
  choose a ha hr using fun j => hl _ (hb.2.1 j)
  have H := logFormPullbackAt_sum hH ha fun j => w (b j)
  have hg' : LinearIndependent (Qb p) fun i => (g i : T.KK) := linearIndependent_coe_intermediate (T.M V) g hg
  choose β hβ using logForm_coeff_mem_range_algebraMap hH hE hN hP T.toPre0 hV hb hw hg' H
  rw [← funext hβ] at H
  refine ⟨∑ i, β i • g i, ?_, fun y O ν h1 h2 => ⟨neg_one_le_ordw_sum_smul y β g fun i => ho i y, ?_⟩⟩
  · have e : ((∑ i, β i • g i : T.M V) : T.KK) = ∑ i, β i • (g i : T.KK) := coe_sum_smul_intermediate (T.M V) β g
    rw [e]
    exact logFormPullbackAt_single_sum_smul H
  · have hν : ν ∈ V := ((h2.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).1
    have h3 : ∀ j, GaussFieldAbelConverse.zc p (P0 ν j) = ∑ i, a j i * algebraMap (Qb p) ℂ_[p] (placeResidue y (g i)) :=
      fun j => (hr j y O ν h1 h2).symm
    rw [resF_sum_smul, hb.2.2 w hw.1 hw.2.1 ν hν, form]
    simp only [map_sum, map_mul, hβ, h3, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
