import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.PeriodAsResidue
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.KirillovConvergence
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Places
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Asai
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.SlabMeasure
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.CuspidalMembership
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonProduct
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.MemberComponents
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.A12.Per
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinGalois.AutomorphicHeckeAnalysis.Mz (IsVectorOfMember InMod WhittakerFactorsOverFinitePlaces ArF)
open ArtinSoluble.X.A12.Norm (above)
open RamanujanSelberg.AdelicModelIsomorphism (e)

theorem isOpen_of_hom {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] {F : G → ℂ} {W : H → ℂ}
    (o : {x | ∀ y, W (y * x) = W y} ∈ 𝓝 1) (f : G →* H) (c : Continuous f) (h : ∀ x, W (f x) = F x) : IsOpen {x | ∀ y, F (y * x) = F y} :=
  Subgroup.isOpen_of_mem_nhds (g := 1) ⟨⟨⟨{x | ∀ y, F (y * x) = F y}, fun a b y => by rw [← mul_assoc, b, a]⟩, fun y => by rw [mul_one]⟩,
    fun {x} a y => by rw [← a, inv_mul_cancel_right]⟩ (mem_of_superset (mem_map.1 (c.tendsto' 1 1 f.map_one o)) fun x a y => by rw [← h, map_mul, a, h])

theorem stabilizer_mem_nhds_of_mem_whittakerModel {x : LocalCorrespondence.LF} {n} {σ : LocalCorrespondence.Irr x n} {ψ W} (h : W ∈ σ.Wh ψ) : {x | ∀ y, W (y * x) = W y} ∈ 𝓝 1 := by
  obtain ⟨Λ, a, -, rfl⟩ := h
  exact mem_of_superset ((σ.smooth a).mem_nhds (by simp)) fun x (h : _ = a) y => by simp [h]

theorem nhds_of_wh' {K : Type} [Field K] [NumberField K] {n} (w : RamanujanSelberg.Pl K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (ψ) (W : GL (Fin n) (w.adicCompletion K) → ℂ) (h : W ∈ σ.Wh ψ) :
    {x | ∀ y, W (y * x) = W y} ∈ 𝓝 1 := stabilizer_mem_nhds_of_mem_whittakerModel (σ := σ) h

theorem zeta_zero {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n} (W : ∀ w : RamanujanSelberg.Pl L, AutomorphicComparison.GLv (Fin (n + 1)) w → ℂ) (w) (z : W w = 0) :
    Per.zeta (rs W (w.under (𝓞 K))) 1 = 0 := by
  have h : ∀ x, rs W (w.under (𝓞 K)) x = 0 := fun x => by
    rw [rs, Finset.prod_eq_zero_iff]; exact ⟨⟨w, CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl⟩, Finset.mem_univ _, congrFun z _⟩
  simp only [Per.zeta, h, LocalPeriod₂.zetaIntegral_eq_tsum, LocalPeriod₂.coef, integral_zero, mul_zero, zero_mul, tsum_zero]

theorem ψl_eq {K : Type} [Field K] [NumberField K] {Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K 2} {a} (h : Norm.chi Z = _root_.CMBaseChange.χa a) (w) : ψd a w = Z.ψl w := by
  refine DFunLike.ext _ _ fun y => ?_
  obtain ⟨u, rfl⟩ : ∃ u : AutomorphicComparison.GLv (Fin 2) w, SymplecticTransfer.supA u.val = y := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, y; 0, 1] (by simp), by
    show SymplecticTransfer.supA !![1, y; 0, 1] = y
    simp only [Norm.superdiagonalSum_eq, Fin.sum_univ_two]; simp⟩
  exact Circle.ext ((globalCharacter_superdiagonalSum_local w u).symm.trans (h ▸ Norm.character_superdiagonalSum_local Z w u))

variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K} {Sg : Finset (places k).V} {n : ℕ} {Tw : Tower2 k}

theorem isOpen_of_bar {w : RamanujanSelberg.Pl k} {Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin n) (w.adicCompletion k) → ℂ} (o : {x | ∀ y, ConjugateWhittakerFunction w Wf (y * x) = ConjugateWhittakerFunction w Wf y} ∈ 𝓝 1) :
    IsOpen {x | ∀ y, Wf (conjOf w) (y * x) = Wf (conjOf w) y} := by
  obtain ⟨c, h, t⟩ := Norm.exists_local_conjugation w
  refine isOpen_of_hom o (Matrix.GeneralLinearGroup.map c.toRingHom) (Continuous.units_map _ (continuous_id.matrix_map (AddMonoidHomClass.isometry_of_norm c t.nrm).continuous)) fun x => ?_
  simp only [ConjugateWhittakerFunction, h]
  exact congrArg _ (Units.ext (Matrix.ext fun i j => c.symm_apply_apply _))

theorem exists_cusp_of_inSp {i} {τ : ArtinGalois.PW.Mem Tw i} {φ : RankinSelbergTheory.G k (2 * n + 1) → ℂ} (h : IsVectorOfMember τ fun y => φ (e y)) (ne : (fun y => φ (e y)) ≠ 0) :
    RamanujanSelberg.Cb φ ∧ ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)), AutomorphicRepresentationsGL.Cen π.1 0 ∧ φ ∈ π.1 ∧ ∀ w (hw : w ∉ Tw.S), ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α ∧ τ.1 ⟨w, hw⟩ = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨f, ⟨cf, ⟨-, -, -, ra, conjSelfDual₂⟩, -, sat, -⟩, sp⟩ := h
  have c := (Norm.cuspidal_satake_of_mem_space (Nat.succ_pos _) cf (Tw.S.eventually_cofinite_notMem.mono fun w m => ⟨_, sat ⟨w, m⟩⟩) sp).1 ne
  obtain ⟨π, -, rc, s, -⟩ := AutomorphyLifting.AdequacyTraceCongruence.model _ ra conjSelfDual₂
  replace s (w) (m : w ∉ Tw.S) : (π.loc w).Sph ∧ RamanujanSelberg.satR π w = τ.1 ⟨w, m⟩ := s w _ (sat ⟨w, m⟩)
  refine ⟨Norm.cb_of_isCuspForm_comp c, π, UnitaryTraceComparison.Arc.central_exponent_zero_of_RACSDC rc, RamanujanSelberg.CuspFormDictionary.mem_of_sat RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv (Nat.succ_pos _) c ?_, fun w m => ?_⟩
  · filter_upwards [ArtinGaloisProofs.B3span.eventually_satake_of_mem_spanOfForm sp, Tw.S.eventually_cofinite_notMem] with w z m
    exact (congrArg _ (s w m).2).mpr (z _ (sat ⟨w, m⟩))
  obtain ⟨-, -, a, b⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k _ π w
  obtain ⟨α, p⟩ := a.1 (s w m).1
  exact ⟨α, p, (s w m).2.symm.trans (b α p)⟩

theorem smooth_of_inMod (H : Hyps) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {g : GlobalChoices k} (hn : 1 ≤ n) (hN : Tw.N = 2 * n + 1) {i} {τ : ArtinGalois.PW.Mem Tw i} {Wf}
    (h : InMod (n := n) g Sg τ Wf) (w) : IsOpen {x | ∀ y, Wf w (y * x) = Wf w y} := by
  let P (w) := IsOpen {x | ∀ y, Wf w (y * x) = Wf w y}
  have O (w) (o : {x | ∀ y, Wf w (y * x) = Wf w y} ∈ 𝓝 1) : P w := isOpen_of_hom o (.id _) continuous_id fun _ => rfl
  suffices A : ∀ v ∈ Sg, P v.1 ∧ P (conjOf v.1) from by_contra fun z : ¬ P w => z (O w (mem_of_superset ((RamanujanSelberg.hkL k _ w).2.1.mem_nhds (one_mem _))
    (h.1 w fun v m => ⟨fun q => z (q ▸ (A v m).1), fun q => z (q ▸ (A v m).2)⟩).2))
  intro v m
  have C := ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.memberLocalComponentsExist_holds H k k' L K hS T gc hk g n 0 hn Tw hN i τ v
  by_cases s : (places k).split v
  · obtain ⟨φ, σ, σ', a, b, c⟩ := C.1 s
    obtain ⟨p, q⟩ := (h.2 v m).1 s φ σ σ' a b c
    rw [← (g.hs v s).1]
    have N := nhds_of_wh' (n := 2 * n + 1) (g.Qs v s).w
    exact ⟨O (g.Qs v s).w (N σ (g.Qs v s).D.ψ (Wf _) p), isOpen_of_bar (w := (g.Qs v s).w) (Wf := Wf) (N σ' (g.Qs v s).D.ψ⁻¹ (ConjugateWhittakerFunction _ Wf) q)⟩
  · obtain ⟨φ, σ, a, b⟩ := C.2 s
    rw [show conjOf v.1 = v.1 from not_not.1 s, and_self, ← (g.hi v s).1]
    exact O (g.Qi v s).w (nhds_of_wh' (g.Qi v s).w σ (g.Qi v s).Dx.ψ (Wf _) ((h.2 v m).2 s φ σ a b))

theorem period_eq_asai_mul_prod_localPeriod (H : Hyps) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {g : GlobalChoices k} (hn : 1 ≤ n) (hN : Tw.N = 2 * n + 1)
    (ex : ∃ E : _root_.CMBaseChange.Emb (maximalRealSubfield k) k, ∀ r, Norm.chi (g.Z r) = _root_.CMBaseChange.χa E.δ) (sub : (W0 T Tw n gc).S ⊆ Sg) (unr : (g.Z 2).Unr (above Sg))
    (d : UnfoldingMeasureData g (2 * n + 1)) (hd : d.IsAdmissibleMeasureData) : ∃ c : ArF k (2 * n + 1) → ℂ, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
      InMod g Sg τ Wf → globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) Sg 1 π 0 * ∏ v ∈ Sg, locPer g v Wf := by
  obtain ⟨E, hE⟩ := ex
  have mem {w : RamanujanSelberg.Pl k} := mem_below (Sg := Sg) (w := w) (CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl)
  obtain ⟨μ, D, c₁, _, fd, h₁⟩ := slabPeriod_eq_normOne_period H E hd
  obtain ⟨c₂, h₂⟩ := prod_locPer g n Sg
  choose c hc using exists_ratio E fd (split_or_inert₂ g) (below Sg)
  refine ⟨fun Wi => c₁ * (if Norm.infFun Wi = 0 then 0 else c (Norm.infFun Wi)) * 2 * c₂, fun i τ π φ Wi Wf M iso fac md => ?_⟩
  beta_reduce
  obtain rfl | ne := eq_or_ne φ 0
  · rw [show globalPeriod d 0 = 0 by simp [globalPeriod], mul_right_comm _ c₂, mul_assoc _ c₂, ← h₂]
    obtain z | ⟨w, m, z⟩ := Norm.factor_eq_zero_of_factorizable_zero fac md.1
    · simp [z]
    rw [Finset.prod_eq_zero (mem.2 m), mul_zero]
    exact zeta_zero Wf w z
  obtain ⟨φ, rfl⟩ : ∃ ψ : RankinSelbergTheory.G k (2 * n + 1) → ℂ, φ = fun y => ψ (e y) := ⟨fun y => φ (e.symm y), by simp⟩
  obtain ⟨cb, ρ, cen, hφ, sat⟩ := exists_cusp_of_inSp iso ne
  have q := Norm.pure_of_bounded_factorizable_whittaker cb fac md.1
  have p : Per.Pure E.δ φ (Norm.infFun Wi) Wf := ⟨cb, hE (2 * n + 1) ▸ q.5, q.4, smooth_of_inMod H hk T gc hn hN md⟩
  choose! β hβ eβ using sat
  have u : ρ.Unitary := ⟨0, rfl, cen⟩
  have cen (t : ℝ) (x) : φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) = φ x := by simpa using cen φ hφ t x
  obtain ⟨α, Λ, hα, an, Λ1, Λ0, hp⟩ := exists_asai H hk g hn hN sub M
  have same (w) (hw : w ∉ above Sg) : AutomorphicRepresentationsGL.ms (β w) = AutomorphicRepresentationsGL.ms (α w) := let ⟨_, h, q⟩ := hα w hw; (eβ w h).symm.trans q
  suffices dat : Per.Data E (below Sg) ρ (Λ 1) Wf by
    rw [if_neg fun z => q.exists_ne.elim fun x h => h (by simp [z, RankinSelbergTheory.pW]), h₁ φ cb cen, hc _ φ ρ _ Wf p cen dat Λ0, h₂, Λ1]; ring
  refine ⟨u, sharp u _, ⟨β, Λ, fun w hw => ?_, an, rfl, fun s hs => (hp s hs).congr_fun fun v => ?_⟩, p.factor_mem_whittakerModel_of_pure u hφ, fun w hw => ?_⟩
  · have hw := mt mem.2 hw
    refine ⟨(congrArg (SymplecticTransfer.Unram w) (ψl_eq (hE 2) w)).mpr (Norm.unram_of_unr unr hw), hβ w (hα w hw).2.1, fun j => ?_⟩
    have : β w j ∈ AutomorphicRepresentationsGL.ms (α w) := same w hw ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    obtain ⟨l, -, q⟩ := Multiset.mem_map.1 this
    exact q ▸ (hα w hw).1 l
  · have q (w) (hw : w ∈ AutomorphicRepresentationsGL.placesOver₃ k v.1) := same w (mt (mem_below hw).2 v.2)
    unfold asai CMBaseChange.asaiEulerPolynomial; congr 2
    split_ifs with h
    · beta_reduce
      rw [q _ (h.choose_spec.2.ge (Finset.mem_insert_self ..)), q _ (h.choose_spec.2.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))]
    · exact Finset.prod_congr rfl fun w hw => congrArg _ (q w hw)
  · rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact md.1 w (Norm.notMem_above.1 (mt mem.2 hw))

end ArtinSoluble.X.A12.Per
