import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open MvPowerSeries TrivSqZeroExt Topology
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {I : Type}
variable (p) in
def dualNumberToCompletion : DualNumber (PadicAlgCl p) →+* DualNumber ℂ_[p] where
  toFun z := (algebraMap _ _ z.fst, algebraMap _ _ z.snd)
  map_one' := TrivSqZeroExt.ext (map_one (algebraMap _ ℂ_[p])) (map_zero (algebraMap _ ℂ_[p]))
  map_zero' := TrivSqZeroExt.ext (map_zero (algebraMap _ ℂ_[p])) (map_zero (algebraMap _ ℂ_[p]))
  map_add' u v := TrivSqZeroExt.ext (map_add (algebraMap _ ℂ_[p]) _ _) (map_add (algebraMap _ ℂ_[p]) _ _)
  map_mul' u v := TrivSqZeroExt.ext (map_mul (algebraMap _ ℂ_[p]) _ _) (by
    simp only [DualNumber.snd_mul, snd_mk, map_add, map_mul]
    exact (DualNumber.snd_mul (_, _) (_, _)).symm)
theorem e0_fst (z) : (dualNumberToCompletion p z).fst = algebraMap _ _ z.fst := rfl
theorem e0_snd (z) : (dualNumberToCompletion p z).snd = algebraMap _ _ z.snd := rfl
theorem e0_iso : Isometry (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.coe_isometry
theorem e0_emb : IsEmbedding (dualNumberToCompletion p) := by
  have : ⇑(dualNumberToCompletion p) = Prod.map (algebraMap (PadicAlgCl p) ℂ_[p]) (algebraMap (PadicAlgCl p) ℂ_[p]) := funext fun z => Prod.ext (e0_fst z) (e0_snd z)
  rw [this]
  exact e0_iso.isEmbedding.prodMap e0_iso.isEmbedding
theorem e0_mem {z : DualNumber ℂ_[p]} (a : z.fst ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range) (b : z.snd ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range) : z ∈ (dualNumberToCompletion p).range := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  exact ⟨(u, v), TrivSqZeroExt.ext ((e0_fst _).trans hu) ((e0_snd _).trans hv)⟩
theorem e0_lift [Finite I] (ev : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p]) (c : Continuous ev) (h : ∀ i, ev (X i) ∈ (dualNumberToCompletion p).range) :
    ∃ e : MvPowerSeries I ℤ_[p] →+* DualNumber (PadicAlgCl p), Continuous e ∧ (dualNumberToCompletion p).comp e = ev := by
  choose a ha using h
  let S : Set ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p] '' (Set.range (fun i => (a i).fst) ∪ Set.range fun i => (a i).snd)
  have : Finite S := (((Set.finite_range _).union (Set.finite_range _)).image _).to_subtype
  let L := IntermediateField.adjoin ℚ_[p] S
  have : FiniteDimensional ℚ_[p] L.toSubmodule := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨z, -, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z).algebraMap)
  have cl : IsClosed (L : Set ℂ_[p]) := L.toSubmodule.closed_of_finiteDimensional
  have le : L ≤ (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).fieldRange := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩)
  let T : Subring (DualNumber ℂ_[p]) :=
    { carrier := {z | z.fst ∈ L ∧ z.snd ∈ L}
      mul_mem' := fun u v => ⟨mul_mem u.1 v.1, by rw [DualNumber.snd_mul]; exact add_mem (mul_mem u.1 v.2) (mul_mem u.2 v.1)⟩
      one_mem' := ⟨one_mem _, zero_mem _⟩
      add_mem' := fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      neg_mem' := fun u => ⟨neg_mem u.1, neg_mem u.2⟩ }
  have cT : IsClosed {f | ev f ∈ T} := ((cl.preimage TrivSqZeroExt.continuous_fst).inter (cl.preimage TrivSqZeroExt.continuous_snd)).preimage c
  have m (f) : ev f ∈ T := by
    refine WithPiTopology.denseRange_toMvPowerSeries.induction_on f cT fun q => ?_
    induction q using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.coe_C]
      exact PadicInt.denseRange_intCast.induction_on r (cT.preimage WithPiTopology.continuous_C) fun n => by simp
    | add u v a b => rw [MvPolynomial.coe_add, map_add]; exact add_mem a b
    | mul_X u i b =>
      rw [MvPolynomial.coe_mul, map_mul, MvPolynomial.coe_X, ← ha]
      exact mul_mem b ⟨IntermediateField.subset_adjoin _ _ ⟨_, .inl ⟨i, rfl⟩, (e0_fst _).symm⟩, IntermediateField.subset_adjoin _ _ ⟨_, .inr ⟨i, rfl⟩, (e0_snd _).symm⟩⟩
  choose e he using fun f => e0_mem (le (m f).1) (le (m f).2)
  have j := (e0_emb (p := p)).injective
  exact ⟨{ toFun := e
           map_one' := j (by rw [he, map_one, map_one])
           map_zero' := j (by rw [he, map_zero, map_zero])
           map_add' := fun u v => j (by rw [map_add, he, he, he, map_add])
           map_mul' := fun u v => j (by rw [map_mul, he, he, he, map_mul]) }, e0_emb.continuous_iff.2 (c.congr fun f => (he f).symm), RingHom.ext he⟩
theorem e0_holds : E0 := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 O h x χ hO hx ψ c
  obtain ⟨ev, d, e⟩ := (foxVectorStatement_holds p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx).2.2.1 ((dualNumberToCompletion p).toMonoidHom.comp ψ) (e0_emb.continuous.comp c)
  have e' y : ev (χ y) = dualNumberToCompletion p (ψ y) := DFunLike.congr_fun e y
  obtain ⟨f, k, rfl⟩ := e0_lift ev d fun i => ⟨ψ (x i) - 1, by rw [map_sub, ← e', hx.2.2.2]; simp⟩
  exact ⟨f, k, MonoidHom.ext fun y => e0_emb.injective (e' y)⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
