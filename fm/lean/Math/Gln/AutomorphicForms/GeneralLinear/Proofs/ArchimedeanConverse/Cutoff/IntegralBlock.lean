import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.TwistedWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.FinitelyManyClasses

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem supportedOn_adelicBlockEmbed (hM : MatApi (Ad k) (m + 1)) {T : Finset (Pl k)} {x : G k m} (hx : IsTrivialOffPlaces T x) : IsTrivialOffPlaces T (uh x) := by
  refine ⟨?_, fun v hv => ?_⟩
  · show GeneralLinearGroup.map pinf _ = _
    rw [(hM.map _ pinf).2.1, show GeneralLinearGroup.map pinf x = 1 from hx.1, map_one]
  · show GeneralLinearGroup.map (pv v) _ = _
    rw [(hM.map _ (pv v)).2.1, show GeneralLinearGroup.map (pv v) x = 1 from hx.2 v hv, map_one]

theorem gv_col_mul_uh (hM : MatApi (Ad k) (m + 1)) (v : Pl k) (b : Fin m → Ad k) (x : G k m) : gv v (RankinSelbergDefinitions.col m b * uh x : G k (m + 1)) = RankinSelbergDefinitions.col m (pv v ∘ b) * up m.le_succ (gv v x) := by
  rw [map_mul]
  show GeneralLinearGroup.map (pv v) _ * GeneralLinearGroup.map (pv v) _ = _
  rw [(hM.map _ (pv v)).1, (hM.map _ (pv v)).2.1]; rfl

theorem ginf_col_mul_uh (hM : MatApi (Ad k) (m + 1)) (b : Fin m → Ad k) (x : G k m) : glInfiniteComponent (RankinSelbergDefinitions.col m b * uh x : G k (m + 1)) = RankinSelbergDefinitions.col m (pinf ∘ b) * up m.le_succ (glInfiniteComponent x) := by
  rw [map_mul]
  show GeneralLinearGroup.map pinf _ * GeneralLinearGroup.map pinf _ = _
  rw [(hM.map _ pinf).1, (hM.map _ pinf).2.1]; rfl

theorem on_dec (hM : MatApi (Ad k) (m + 1)) {u u' : Pl k} {b : Fin m → Ad k} {x : G k m} (h : IsTrivialOffPlaces {u, u'} (RankinSelbergDefinitions.col m b * uh x : G k (m + 1))) : Sp u u' b ∧ IsTrivialOffPlaces {u, u'} x := by
  have h0 := eq_of_col_mul_blockEmbed_eq_one ((ginf_col_mul_uh hM b x).symm.trans h.1)
  have hv : ∀ v, v ∉ ((({u, u'} : Finset (Pl k)) : Finset (Pl k)) : Set (Pl k)) → pv v ∘ b = 0 ∧ gv v x = 1 := fun v hv => eq_of_col_mul_blockEmbed_eq_one ((gv_col_mul_uh hM v b x).symm.trans (h.2 v hv))
  exact ⟨fun i => ⟨congrFun h0.1 i, fun v h1 h2 => congrFun (hv v (by simp [h1, h2])).1 i⟩, h0.2, fun v e => (hv v e).2⟩

theorem unipotent_localComponent {y : G k n} (h : Uni y) (v : Pl k) : Uni (gv v y) := fun a b hab => by
  show pv v (y.val a b) = _
  rw [h a b hab]; split_ifs <;> simp

theorem unipotent_archComponent₂ {y : G k n} (h : Uni y) : Uni (glInfiniteComponent y) := fun a b hab => by
  show pinf (y.val a b) = _
  rw [h a b hab]; split_ifs <;> simp

theorem uni_of (B : AdeleComponentProperties k) {y : G k n} (h0 : Uni (glInfiniteComponent y)) (h : ∀ v, Uni (gv v y)) : Uni y := fun a b hab => by
  refine B.ext _ _ ?_ fun v => ?_
  · rw [show pinf (y.val a b) = (glInfiniteComponent y).val a b from rfl, h0 a b hab]; split_ifs <;> simp
  · rw [show pv v (y.val a b) = (gv v y).val a b from rfl, h v a b hab]; split_ifs <;> simp

theorem mem_Om_of_near_col_mul (hblk : St_blk) (hM : MatApi (Ad k) (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (C' : AdelicGLComponentProperties k m) {T : Set (Pl k)} {M₀ : (Ad k)ˣ} (hM₀ : IsIntegralAdele₂ M₀.val) {x : Fin m → Ad k} {η₁ : G k m}
    (h : Near T 0 M₀ (RankinSelbergDefinitions.col m x * uh η₁ : G k (m + 1))) : η₁ ∈ (BoundedEntriesSet₂ 1 : Set (G k m)) := by
  refine GeneralLinearForms.Proofs₂.OpenFinitePart.mem_Om_one_of_near C' η₁ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  · have := (eq_of_col_mul_blockEmbed_eq_one ((ginf_col_mul_uh hM x η₁).symm.trans (archComponent_eq_one_of_near₃ h))).2
    simp [this]
  have e := gv_col_mul_uh hM v x η₁
  have hk := (C.ko v _).1 (h.2.2 v).1
  refine ⟨(C'.ko v _).2 fun a b => ⟨?_, ?_⟩, fun a b => ?_⟩
  · have := (hk a.castSucc b.castSucc).1
    rwa [e, col_mul_blockEmbed_castSucc] at this
  · have := (hk a.castSucc b.castSucc).2
    have e2 : (gv v (RankinSelbergDefinitions.col m x * uh η₁ : G k (m + 1)))⁻¹ = up m.le_succ (gv v η₁)⁻¹ * RankinSelbergDefinitions.col m (-(pv v ∘ x)) := by
      rw [e, _root_.mul_inv_rev, ← map_inv, (hblk _ m (gv v η₁) 0 (pv v ∘ x)).2.2.2.1]
    have e3 : (gv v (RankinSelbergDefinitions.col m x * uh η₁ : G k (m + 1))).inv a.castSucc b.castSucc = (gv v η₁).inv a b := by
      show ((gv v (RankinSelbergDefinitions.col m x * uh η₁ : G k (m + 1)))⁻¹).val a.castSucc b.castSucc = ((gv v η₁)⁻¹).val a b
      rw [e2, blockEmbed_mul_col_castSucc]
    rwa [e3] at this
  · have := (h.2.2 v).2 a.castSucc b.castSucc
    rw [e, Matrix.sub_apply, col_mul_blockEmbed_castSucc] at this
    rw [Matrix.sub_apply]
    have e1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) a.castSucc b.castSucc = (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) a b := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [e1] at this
    refine this.trans ((hM₀ v).trans ?_)
    simp

end GeneralLinearForms.Proofs₂.CutoffFinitePlaces
