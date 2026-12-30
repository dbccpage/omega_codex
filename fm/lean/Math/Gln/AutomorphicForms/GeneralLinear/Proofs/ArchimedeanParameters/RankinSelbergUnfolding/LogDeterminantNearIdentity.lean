import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem uni_inv {R : Type} [CommRing R] (hm : MatApi R m) (y : GL (Fin m) R) (h : Uni y) : Uni y⁻¹ :=
  (hm.z0 _).2.1.2 ((hm.zs 0).2.2 _ ((hm.z0 _).2.1.1 h))

theorem uni_mul {R : Type} [CommRing R] (hm : MatApi R m) (y z : GL (Fin m) R) (h : Uni y) (h' : Uni z) : Uni (y * z) :=
  (hm.z0 _).2.1.2 ((hm.zs 0).2.1 _ _ ((hm.z0 _).2.1.1 h) ((hm.z0 _).2.1.1 h'))

theorem unipotent_local_component (v : Pl k) (y : G k m) (h : Uni y) : Uni (gv v y) := fun a b hab => by
  have : (gv v y).val a b = pv v (y.val a b) := rfl
  rw [this, h a b hab]
  split_ifs <;> simp

theorem norm_sub_one_le_one_of_mem_integral (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) (h : x ∈ KO v m) (a b : Fin m) :
    ‖(x.val - 1) a b‖ ≤ 1 := by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine ((hb.nrm v _).2.2 _).2.trans (max_le (((hc.ko v _).1 h) a b).1 ?_)
  rw [norm_neg, Matrix.one_apply]
  split_ifs <;> simp

theorem dec (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hm : St_mat) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) (g : G k m)
    (h1 : ∀ v ∉ S, NK v g) (h2 : ∀ u ∈ S, ∃ y, ∃ σ : G k m, Uni y ∧ Near S 0 M σ ∧ gv u g = y * gv u σ) :
    ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ := by
  have key : ∀ v : Pl k, ∃ y : GL (Fin m) (v.adicCompletion k), Uni y ∧ y * gv v g ∈ KO v m ∧
      (∀ a b, ‖((y * gv v g).val - 1) a b‖ ≤ ‖pv v M.val‖) ∧ (gv v g ∈ KO v m → v ∉ S → y = 1) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨y, σ, hy, hσ, e⟩ := h2 v hv
      refine ⟨y⁻¹, uni_inv (hm _ m) y hy, ?_, ?_, fun _ h => absurd hv h⟩
      · rw [e, inv_mul_cancel_left]; exact (hσ.2.2 v).1
      · rw [e, inv_mul_cancel_left]; exact (hσ.2.2 v).2
    · have hn : ‖pv v M.val‖ = 1 := hM.2.2 v (by simpa using hv)
      by_cases hk : gv v g ∈ KO v m
      · refine ⟨1, uni_one, by simpa using hk, fun a b => ?_, fun _ _ => rfl⟩
        rw [hn, one_mul]; exact norm_sub_one_le_one_of_mem_integral hb hc v _ hk a b
      · obtain ⟨y, hy, hyk⟩ := h1 v hv
        exact ⟨y, hy, hyk, fun a b => by rw [hn]; exact norm_sub_one_le_one_of_mem_integral hb hc v _ hyk a b, fun h => absurd h hk⟩
  choose f hf1 hf2 hf3 hf4 using key
  obtain ⟨Y, hY1, hY2⟩ := hc.ex 1 (fun v => (f v)⁻¹) (by
    filter_upwards [hc.ae g, S.finite_toSet.eventually_cofinite_notMem] with v hv hvS
    rw [hf4 v hv (by simpa using hvS)]; simp [(KO v m).one_mem])
  obtain ⟨σ, hσ1, hσ2⟩ := hc.ex 1 (fun v => f v * gv v g) (Eventually.of_forall hf2)
  refine ⟨Y, glInfiniteComponent g, σ, uni_of hb Y hY1 fun v => by rw [hY2]; exact uni_inv (hm _ m) _ (hf1 v), ⟨by rw [hσ1]; simp, fun v hv => absurd trivial hv,
    fun v => by rw [hσ2]; exact ⟨hf2 v, hf3 v⟩⟩, hc.ext _ _ ?_ fun v => ?_⟩
  · rw [map_mul, map_mul, hY1, hσ1, (hc.jE _).1]; simp
  · rw [map_mul, map_mul, hY2, hσ2, (hc.jE _).2 v]; simp

theorem NK_unipotent_mul (hm : St_mat) (v : Pl k) (y g : G k m) (hy : Uni y) (h : NK v g) : NK v (y * g) := by
  obtain ⟨z, hz, hk⟩ := h
  refine ⟨z * (gv v y)⁻¹, uni_mul (hm _ m) _ _ hz (uni_inv (hm _ m) _ (unipotent_local_component v y hy)), ?_⟩
  rw [map_mul]; simpa [mul_assoc] using hk

theorem NK_unipotent_mul_iff (hm : St_mat) (v : Pl k) (y g : G k m) (hy : Uni y) : NK v (y * g) ↔ NK v g :=
  ⟨fun h => by simpa using NK_unipotent_mul hm v y⁻¹ (y * g) (uni_inv (hm _ m) y hy) h, NK_unipotent_mul hm v y g hy⟩

theorem log_norm_det_unipotent_mul (hm : St_mat) (hl : AllIdeleLogNormProperties) (y g : G k m) (hy : Uni y) : lnd (y * g) = lnd g := by
  have h1 : lnd (1 : G k m) = 0 := by have := GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hl (1 : G k m) 1; rw [mul_one] at this; linarith
  have h2 : lnd y = 0 := by
    have : lnd y = lnd (1 : G k m) := by unfold lnd; rw [((hm _ m).z0 y).2.2.2.2.2.2 hy, map_one]
    rw [this, h1]
  rw [GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hl, h2, zero_add]

theorem log_norm_det_arch_embedding (hc : AdelicGLComponentProperties k m) (x : GL (Fin m) (EE k)) : lnd (jE x : G k m) = Real.log (mixedEmbedding.norm x.val.det) := by
  unfold lnd ln
  rw [infinitePart_det₃, (hc.jE x).1]
  have : ∀ v : Pl k, ‖pv v (GeneralLinearGroup.det (jE x : G k m)).val‖ = 1 := fun v => by rw [localPart_det, (hc.jE x).2 v]; simp
  simp only [this, finprod_one, mul_one]

theorem log_norm_det_eq_zero_of_near (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (M : (Ad k)ˣ) (σ : G k m) (h : Near Set.univ 0 M σ) : lnd σ = 0 :=
  logNormDet_eq_zero_of_integral hb hl σ (by
    have := h.1
    have h0 : (glInfiniteComponent σ).val - 1 = 0 := norm_le_zero_iff.1 this
    exact Units.ext (sub_eq_zero.1 h0)) fun v => (h.2.2 v).1

end GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity
