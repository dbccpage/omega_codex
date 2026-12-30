import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Theorem
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace CuspidalVectorTemperedness
open GeneralLinearForms.KunzeStein GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
omit [AdeleTopologyProperties k] in
theorem core (h : Spectrum.End) {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (hk : KunzeSteinSpecialLinear K n)
    {j : GL (Fin (n + 1)) K →* G k (n + 1)} (hj : Continuous j) (pl : ∀ φ, IsCuspForm φ → HasAlmostSquareIntegrableCoefficient j φ)
    {μ : Measure (G k (n + 1) ⧸ RationalTimesCentre k (n + 1))} {f : G k (n + 1) → ℂ} (hμ : IsInvariant μ) (hη : IsUnitary η) (hf : IsL2Cusp μ η f) : HasAlmostSquareIntegrableCoefficient j f := by
  obtain ⟨u, -, e⟩ := h k _ n.succ_pos
  obtain ⟨s, X, _, _, _, U, J, hs, cU, d, -⟩ := e μ η hμ hη
  have co : ∀ f, IsL2Cusp μ η f → ∀ y, ⟪J f, U y (J f)⟫_ℂ = ∫ x, f (x.out⁻¹ * y) * star (f x.out⁻¹) ∂μ := fun f a y => by
    rw [(hs.act f y a).2, hs.product _ _ (hs.act f y a).1 a]
  refine ⟨μ, hμ.1, hμ.2, fun ν hν p hp => ?_⟩
  obtain ⟨_, ks⟩ := hk ν hν
  have := allCoefficients _ ν ks X (U.comp (j.comp (SL (n + 1) K).subtype)) (fun ξ => (cU ξ).comp (hj.comp continuous_subtype_val)) ?_ (J f) (J f) p hp
  · exact (funext fun s : SL (n + 1) K => co f hf (j s.1)) ▸ this
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← d.hilbertSum.2]
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun π => Submodule.topologicalClosure_mono (Submodule.span_mono ?_)) (Submodule.isClosed_topologicalClosure _)
  obtain ⟨⟨_, ψ, i, rfl⟩, c⟩ := π
  rintro _ ⟨φ, m, rfl⟩ q hq
  obtain ⟨μ', a, b, l⟩ := pl φ m.1
  obtain rfl := u.unique hμ ⟨a, b⟩
  exact (funext fun t : SL (n + 1) K => co φ ((s.forms φ).1 ⟨m.1, c φ m⟩).1 (j t.1)).symm ▸ l ν hν q hq
end CuspidalVectorTemperedness

open GeneralLinearForms.KunzeStein (kunzeStein lfR) in
theorem cuspidal_vectors_tempered (h : End) : St_ram := by
  intro k _ _ pl n μ η f hn hμ hη hf
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := s_Ra_adelesLocallyCompact k
  have pl : ∀ φ : G k (n + 1) → ℂ, IsCuspForm φ → (∀ v, HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) φ) ∧ (∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivRealOfIsReal hw)) φ) ∧
    ∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)) φ := fun φ c => pl ⟨n + 1, hn, φ, c⟩
  refine ⟨fun v => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨P, -, p, -⟩ := s_PoincareParseval_St_pcF k v
    obtain ⟨_, ⟨τ, hτ⟩, -⟩ := s_GodementJacquet_St_lcF k v
    have L := s_GodementJacquet_St_lcF2 k v τ hτ
    have L2 := s_GodementJacquet_St_lc2.2 k v
    refine CuspidalVectorTemperedness.core h (kunzeStein _ τ 1 (KO v) ⟨hτ, one_pos, L.null, by simpa using L.scal, L2.nt, fun n => ?_,
      fun n => ⟨(L.cpt n).1, fun κ hκ => ⟨((L.cpt n).2 κ hκ).1, ((L.cpt n).2 κ hκ).2.1⟩⟩, L.iw, local_cartan_decomposition k v, L2.perm, L2.up⟩ n)
      ((p _).1 ▸ (poincare_parseval_aux_one k _ P (n + 1)).cont.1) (fun φ c => (pl φ c).1 v) hμ hη hf
    obtain ⟨a, -, b, c⟩ := (s_GodementJacquet_St_lin _ τ _ _ L).2 n n
    exact ⟨a, by simpa using b, by simpa using c⟩
  · obtain ⟨P, -, -, p⟩ := (s_PoincareParseval_St_pcI k x x.embedding x.mk_embedding).1 (InfinitePlace.Completion.ringEquivRealOfIsReal hx)
    obtain ⟨τ, d, Kp, L⟩ := lfR ℝ
    exact CuspidalVectorTemperedness.core h (kunzeStein _ τ d Kp L n) (p _ ▸ (poincare_parseval_aux_one k _ P (n + 1)).cont.1) (fun φ c => (pl φ c).2.1 x hx) hμ hη hf
  · obtain ⟨P, -, -, p⟩ := (s_PoincareParseval_St_pcI k x x.embedding x.mk_embedding).2 (InfinitePlace.Completion.ringEquivComplexOfIsComplex hx)
      (InfinitePlace.Completion.isometry_extensionEmbedding x).continuous fun y => InfinitePlace.Completion.extensionEmbedding_coe x _
    obtain ⟨τ, d, Kp, L⟩ := lfR ℂ
    exact CuspidalVectorTemperedness.core h (kunzeStein _ τ d Kp L n) (p _ ▸ (poincare_parseval_aux_one k _ P (n + 1)).cont.1) (fun φ c => (pl φ c).2.2 x hx) hμ hη hf
end GeneralLinearForms.Spectrum
