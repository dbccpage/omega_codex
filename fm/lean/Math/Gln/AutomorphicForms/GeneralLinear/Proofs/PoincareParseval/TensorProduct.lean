import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParsevalTensor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open scoped Pointwise

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.TensorProductAdapted := by
  intro hψ hl hM hP k _ _ K _ P m D b f a0 a1 a2 hb
  have A := hP k K P m
  have M := hM (Ad k) m
  have um : ∀ y y' : G k m, Uni y → Uni y' → Uni (y * y') := fun y y' h h' => (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 h) ((M.z0 _).1.1 h'))
  have rt : ∀ u, P.IsAwayFromPlace u → ∀ g x, P.placeTensor f b (g * finitePlaceEmbedding u x) = f (P.π g) * b (P.off g * finitePlaceEmbedding u x) := fun u hu g x => by
    rw [AdelicFactorPlace.placeTensor, map_mul, (A.ap u hu).2, mul_one, A.off.1, A.off.2.2.2.1 _ ((A.ap u hu).2 x)]
  have go : ∀ g : G k m, gv D.u₂ (P.off g) = gv D.u₂ g := fun g => by
    rw [AdelicFactorPlace.off, map_mul, map_inv, (A.ap _ a2).1, inv_one, mul_one]
  have oo : ∀ y g : G k m, P.off (y * P.off g) = P.off y * P.off g := fun y g => by
    rw [A.off.1, A.off.2.2.2.1 _ (A.off.2.1 g)]
  obtain ⟨Ω, hΩ, hc⟩ := hb.cn
  refine ⟨fun h1 h2 ⟨Ω', hΩ', h3⟩ => ⟨(h1.comp A.cont.2.1).mul (hb.cont.comp A.cont.2.2), fun y g hy => ?_, ⟨P.off '' Ω * P.j '' Ω', (hΩ.image A.cont.2.2).mul (hΩ'.image A.cont.1), fun g hg => ?_⟩,
    fun hm u x g hx => ?_, fun x hx d hd h y => ?_, fun g hg => ?_, fun κ hκ g => ?_⟩, fun t => funext fun g => ?_, ?_⟩
  · obtain ⟨e1, e2, e3⟩ := A.uni.2 y hy
    rw [AdelicFactorPlace.placeTensor, AdelicFactorPlace.placeTensor, map_mul, h2 _ _ e1, A.off.1, hb.ne _ _ e2, map_one, one_mul, one_mul, e3, (hψ k).1]
    ring
  · obtain ⟨y, hy, e⟩ := hc _ (right_ne_zero_of_mul hg)
    obtain ⟨y', hy', e'⟩ := h3 _ (left_ne_zero_of_mul hg)
    refine ⟨P.off y * P.j y', um _ _ (A.uni.2 y hy).2.1 (A.uni.1 y' hy').1, _, ⟨_, e, rfl⟩, _, ⟨_, e', rfl⟩, ?_⟩
    show _ * _ = _
    rw [oo, map_mul, mul_assoc, ← mul_assoc (P.off g), A.commuteOfProjEqOne _ _ (A.off.2.1 g), mul_assoc, A.off.2.2.2.2, mul_assoc]
  · rw [rt _ a0, hb.t0 hm u x _ hx, AdelicFactorPlace.placeTensor]; ring
  · rw [rt _ a1, hb.t1 x hx d hd h, AdelicFactorPlace.placeTensor]; ring
  · obtain ⟨y, hy, e⟩ := hb.t2.1 _ (right_ne_zero_of_mul hg)
    exact ⟨y, hy, by rwa [go] at e⟩
  · rw [rt _ a2, hb.t2.2 κ hκ, AdelicFactorPlace.placeTensor]
  · simp only [unipotentSaturationCutoff, AdelicFactorPlace.placeTensor, go]
    split_ifs <;> simp
  · have c : Continuous fun g : G k m => lnd (P.off g) := (hl k).cont.comp (GeneralLinearGroup.continuous_det.comp A.cont.2.2)
    obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn c.continuousOn
    refine ⟨B, fun h hh => ?_⟩
    obtain ⟨y, hy, e⟩ := hc _ hh
    have := hB _ e
    rwa [oo, lnd, map_mul, (M.z0 _).2.2.2.2.2.2 (A.uni.2 y hy).2.1, one_mul] at this

end GeneralLinearForms.Proofs₂.PoincareParsevalTensor
