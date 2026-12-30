import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.FiniteVolumeStatement
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.CentralCharacters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Transpose
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PeterssonAdjoint
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

abbrev eI : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N := RamanujanSelberg.AdelicModelIsomorphism.e

theorem isE_eI : RamanujanSelberg.IsAdelicModelComparison (eI (k := k) (N := N)) := RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv

theorem ab_eq (x : RamanujanSelberg.G k N) : ab x = AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (eI x)) := by
  obtain ⟨-, h2, h3⟩ := isE_eI x
  have : IsEmpty (AutomorphicRepresentationsGL.RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have ec : ∀ w : AutomorphicRepresentationsGL.CP k, ((AutomorphicRepresentationsGL.adelicDet (eI x)).1.2 w : ℂ) = (cI w.1 x).det := fun w => by
    show ((eI x).1.2 w).val.det = _
    rw [h2 w]
    rfl
  have ef : ∀ v : RamanujanSelberg.Pl k, ‖AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.adelicDet (eI x)).2.val‖ = localAbsDet x v := fun v => by
    show ‖AutomorphicRepresentationsGL.ev v ((eI x).2).val.det‖ = _
    rw [h3, RingHom.map_det]
    rfl
  unfold ab AutomorphicRepresentationsGL.abI
  rw [Finset.prod_eq_one (f := fun w : AutomorphicRepresentationsGL.RP k => |((AutomorphicRepresentationsGL.adelicDet (eI x)).1.1 w : ℝ)|) fun w _ => (IsEmpty.false w).elim, one_mul,
    mul_comm, finprod_congr ef]
  congr 1
  simp only [ec]
  exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w)
    (fun w : AutomorphicRepresentationsGL.CP k => ‖(cI w.1 x).det‖ ^ 2) _ fun w => rfl).symm

theorem ab_mul (x y : RamanujanSelberg.G k N) : ab (x * y) = ab x * ab y := by
  rw [ab_eq, ab_eq, ab_eq, map_mul, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃]

theorem ab_pos (x : RamanujanSelberg.G k N) : 0 < ab x := by rw [ab_eq]; exact AutomorphicRepresentationsGL.ideleNorm_pos₂ _

theorem absDet_rationalPoints_mul {γ : RamanujanSelberg.G k N} (h : γ ∈ RationalGeneralLinear k N) (x : RamanujanSelberg.G k N) : ab (γ * x) = ab x := by
  obtain ⟨γ, rfl⟩ := h
  rw [ab_mul, ab_eq, (RamanujanSelberg.isoB k N _ isE_eI).1 γ, AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, one_mul]

theorem ab_cont : Continuous (ab (k := k) (r := N)) := by
  rw [show (ab (k := k) (r := N)) = fun x => AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (eI x)) from funext ab_eq]
  exact AutomorphicRepresentationsGL.abDet_cont.comp eI.continuous

theorem measurableSet_slab₄ : MeasurableSet (determinantSlab₂ : Set (RamanujanSelberg.G k N)) :=
  ((isClosed_le continuous_const ab_cont).inter (isClosed_le ab_cont continuous_const)).measurableSet

theorem ex_cen (hN : 0 < N) (a : ℝ) (ha : 0 < a) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, ab (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = a := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨z, hz⟩ := (RamanujanSelberg.isoB k N _ isE_eI).2.2.2.2.1 (AutomorphicRepresentationsGL.aI (Real.log a / RankinSelbergTheory.nd k (Fin N)))
  refine ⟨z, ?_⟩
  rw [ab_eq, hz]
  show RankinSelbergTheory.ad _ = a
  rw [RankinSelbergTheory.ad_a, mul_div_cancel₀ _ RankinSelbergTheory.archimedeanDimension_pos.ne', Real.exp_log ha]

theorem integral_slab_mul_right (g : GlobalChoices k) (hN : 0 < N) {F : RamanujanSelberg.G k N → ℂ} (hF : ∀ (a : RationalGeneralLinear k N) x, F (a.1 * x) = F x)
    (hz : ∀ z : (RamanujanSelberg.Ad k)ˣ, ∀ x, F (RamanujanSelberg.blockScalarDiagonal N z * x) = F x) (c : RamanujanSelberg.G k N) :
    ∫ x in (g.Z N).D ∩ determinantSlab₂, F (x * c) ∂(g.Z N).μ = ∫ x in (g.Z N).D ∩ determinantSlab₂, F x ∂(g.Z N).μ := by
  obtain ⟨z, ez⟩ := ex_cen (k := k) hN (ab c) (ab_pos c)
  let G : RamanujanSelberg.G k N → ℂ := fun y => (determinantSlab₂ : Set (RamanujanSelberg.G k N)).indicator (fun x => F (x * c)) (y * c⁻¹)
  have hG : ∀ (a : RationalGeneralLinear k N) y, G (a.1 * y) = G y := fun a y => by
    have es : a.1 * y * c⁻¹ ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ y * c⁻¹ ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) := by
      show (1 ≤ ab (a.1 * y * c⁻¹) ∧ _) ↔ _
      rw [mul_assoc, absDet_rationalPoints_mul a.2]
      rfl
    simp only [G, Set.indicator_apply, es, inv_mul_cancel_right, hF]
  have e1 : ∀ x, G (x * c) = (determinantSlab₂ : Set (RamanujanSelberg.G k N)).indicator (fun x => F (x * c)) x := fun x => by
    simp only [G, mul_inv_cancel_right]
  have ec : ab c * ab c⁻¹ = 1 := by
    have h1 : ab (1 : RamanujanSelberg.G k N) = 1 := by
      have := ab_mul (k := k) (N := N) 1 1
      rw [one_mul] at this
      exact (mul_left_eq_self₀.1 this.symm).resolve_right (ab_pos 1).ne'
    rw [← ab_mul, mul_inv_cancel, h1]
  have e2 : ∀ x, G (x * RamanujanSelberg.blockScalarDiagonal N z) = (determinantSlab₂ : Set (RamanujanSelberg.G k N)).indicator F x := fun x => by
    have es : x * RamanujanSelberg.blockScalarDiagonal N z * c⁻¹ ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) := by
      show (1 ≤ ab (x * RamanujanSelberg.blockScalarDiagonal N z * c⁻¹) ∧ _) ↔ _
      rw [ab_mul, ab_mul, ez, mul_assoc, ec, mul_one]
      rfl
    simp only [G, Set.indicator_apply, es, inv_mul_cancel_right]
    rw [← ArtinGaloisProofs.TranslatesRemainSquareIntegrable.scalarMatrix_mul_comm N z x, hz]
  have := ArtinGaloisProofs.TranslatesRemainSquareIntegrable.integral_rightTranslate_eq (g.Z N) G hG c
  rw [← ArtinGaloisProofs.TranslatesRemainSquareIntegrable.integral_rightTranslate_eq (g.Z N) G hG (RamanujanSelberg.blockScalarDiagonal N z)] at this
  simp only [e1, e2, setIntegral_indicator measurableSet_slab₄] at this
  exact this

theorem unitary {φ : RamanujanSelberg.G k N → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {z : (RamanujanSelberg.Ad k)ˣ} {c : ℂ}
    (hc : ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x) : ‖c‖ = 1 := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨g1, hg⟩ : ∃ x, φ x ≠ 0 := Function.ne_iff.1 h.ne
  have hc0 : c ≠ 0 := fun h0 => hg (by
    have := hc ((RamanujanSelberg.blockScalarDiagonal N z)⁻¹ * g1)
    rwa [mul_inv_cancel_left, h0, zero_mul] at this)
  have hi : ∀ x, φ ((RamanujanSelberg.blockScalarDiagonal N z)⁻¹ * x) = c⁻¹ * φ x := fun x => by
    have := hc ((RamanujanSelberg.blockScalarDiagonal N z)⁻¹ * x)
    rw [mul_inv_cancel_left] at this
    rw [this, inv_mul_cancel_left₀ hc0]
  have p1 : ∀ m : ℕ, φ ((RamanujanSelberg.blockScalarDiagonal N z) ^ m * g1) = c ^ m * φ g1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, hc, ih, pow_succ']; ring
  have p2 : ∀ m : ℕ, φ ((RamanujanSelberg.blockScalarDiagonal N z)⁻¹ ^ m * g1) = c⁻¹ ^ m * φ g1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, hi, ih, pow_succ']; ring
  have hn : 0 < ‖φ g1‖ := norm_pos_iff.2 hg
  refine ArtinGaloisProofs.TranslatesRemainSquareIntegrable.unit_of_bdd hc0 (B := C / ‖φ g1‖) (fun m => ?_) (fun m => ?_)
  · rw [le_div_iff₀ hn, ← norm_pow, ← norm_mul, ← p1]; exact hC _
  · rw [le_div_iff₀ hn, ← norm_pow, ← norm_mul, ← p2]; exact hC _

theorem pair_inv {φ ψ : RamanujanSelberg.G k N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (hψ : RamanujanSelberg.IsCuspForm ψ)
    (hs : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.SameCen φ ψ) (s t : RamanujanSelberg.G k N) :
    (∀ (a : RationalGeneralLinear k N) x, φ (a.1 * x * s) * conj (ψ (a.1 * x * t)) = φ (x * s) * conj (ψ (x * t))) ∧
      ∀ z : (RamanujanSelberg.Ad k)ˣ, ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x * s) * conj (ψ (RamanujanSelberg.blockScalarDiagonal N z * x * t)) = φ (x * s) * conj (ψ (x * t)) := by
  refine ⟨fun a x => ?_, fun z x => ?_⟩
  · obtain ⟨γ, e⟩ := a.2
    rw [mul_assoc, mul_assoc, ← e, hφ.inv, hψ.inv]
  · obtain ⟨c, hc⟩ := hs z
    have h1 : c * conj c = 1 := by
      rw [Complex.mul_conj', unitary hφ fun x => (hc x).1]; simp
    rw [mul_assoc, mul_assoc, (hc _).1, (hc _).2, map_mul, mul_mul_mul_comm, h1, one_mul]

theorem int_pair (hF : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB) (g : GlobalChoices k) {φ ψ : RamanujanSelberg.G k N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (hψ : RamanujanSelberg.IsCuspForm ψ) (s t : RamanujanSelberg.G k N) :
    Integrable (fun x => φ (x * s) * conj (ψ (x * t))) ((g.Z N).μ.restrict ((g.Z N).D ∩ determinantSlab₂)) := by
  have : IsFiniteMeasure ((g.Z N).μ.restrict ((g.Z N).D ∩ determinantSlab₂)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hF k g N⟩
  obtain ⟨C, hC⟩ := hφ.bdd
  obtain ⟨C', hC'⟩ := hψ.bdd
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) (C * C') (ae_of_all _ fun x => ?_)
  · exact (hφ.cont.comp (continuous_mul_const s)).mul
      (Complex.continuous_conj.comp (hψ.cont.comp (continuous_mul_const t)))
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem adj (hF : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB) (g : GlobalChoices k) (hN : 0 < N) {φ ψ : RamanujanSelberg.G k N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (hψ : RamanujanSelberg.IsCuspForm ψ) (hs : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.SameCen φ ψ) {v : RamanujanSelberg.Pl k}
    (kf : ∀ u ∈ RamanujanSelberg.KO v N, ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v u) = φ x) (kf' : ∀ u ∈ RamanujanSelberg.KO v N, ∀ x, ψ (x * RamanujanSelberg.finitePlaceEmbedding v u) = ψ x)
    (t : GL (Fin N) (v.adicCompletion k)) :
    peterssonProduct g (RamanujanSelberg.hecke v t φ) ψ = peterssonProduct g φ (RamanujanSelberg.hecke v t⁻¹ ψ) := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := N) (v := v) t
  obtain ⟨J', hJ'⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := N) (v := v) t⁻¹
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ hJ'
  have e1 : ∀ x, RamanujanSelberg.hecke v t φ x = ∑ c ∈ J, φ (x * RamanujanSelberg.finitePlaceEmbedding v c) := fun x =>
    ArtinGaloisProofs.a12_satake.hecke_J kf (one_mem _) (one_mem _) (show t = 1 * t * 1 by group) hJ x
  have e2 : ∀ x, RamanujanSelberg.hecke v t⁻¹ ψ x = ∑ b ∈ J', ψ (x * RamanujanSelberg.finitePlaceEmbedding v b) := fun x =>
    ArtinGaloisProofs.a12_satake.hecke_J kf' (one_mem _) (one_mem _) (show t⁻¹ = 1 * t⁻¹ * 1 by group) hJ' x
  set S := (g.Z N).D ∩ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) with eS
  set Φ : GL (Fin N) (v.adicCompletion k) → ℂ := fun y => ∫ x in S, φ x * conj (ψ (x * RamanujanSelberg.finitePlaceEmbedding v y)) ∂(g.Z N).μ with eΦ
  have Φr : ∀ y, ∀ u ∈ RamanujanSelberg.KO v N, Φ (y * u) = Φ y := fun y u hu => by
    simp only [Φ, map_mul, ← mul_assoc, kf' u hu]
  have mv : ∀ s y, ∫ x in S, φ (x * RamanujanSelberg.finitePlaceEmbedding v s) * conj (ψ (x * RamanujanSelberg.finitePlaceEmbedding v y)) ∂(g.Z N).μ = Φ (s⁻¹ * y) := fun s y => by
    have h := pair_inv hφ hψ hs 1 (RamanujanSelberg.finitePlaceEmbedding v (s⁻¹ * y))
    simp only [mul_one] at h
    have := integral_slab_mul_right g hN (F := fun x => φ x * conj (ψ (x * RamanujanSelberg.finitePlaceEmbedding v (s⁻¹ * y)))) h.1 h.2 (RamanujanSelberg.finitePlaceEmbedding v s)
    simp only [mul_assoc, ← map_mul, mul_inv_cancel_left] at this
    exact this
  have Φl : ∀ y, ∀ u ∈ RamanujanSelberg.KO v N, Φ (u * y) = Φ y := fun y u hu => by
    have := mv u⁻¹ y
    rw [inv_inv] at this
    rw [← this]
    simp only [kf _ (inv_mem hu), Φ]
  have Φc : ∀ y, (∃ u ∈ RamanujanSelberg.KO v N, ∃ w ∈ RamanujanSelberg.KO v N, y = u * t⁻¹ * w) → Φ y = Φ t⁻¹ := by
    rintro y ⟨u, hu, w, hw, rfl⟩
    rw [Φr _ _ hw, Φl _ _ hu]
  have L : peterssonProduct g (RamanujanSelberg.hecke v t φ) ψ = ∑ c ∈ J, Φ c⁻¹ := by
    unfold peterssonProduct
    simp_rw [e1, Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => by simpa using int_pair hF g hφ hψ (RamanujanSelberg.finitePlaceEmbedding v c) 1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simpa using mv c 1
  have R : peterssonProduct g φ (RamanujanSelberg.hecke v t⁻¹ ψ) = ∑ b ∈ J', Φ b := by
    unfold peterssonProduct
    simp_rw [e2, map_sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun b _ => by simpa using int_pair hF g hφ hψ 1 (RamanujanSelberg.finitePlaceEmbedding v b)]
  rw [L, R, Finset.sum_congr rfl fun c hc => Φc c⁻¹ (by
      obtain ⟨u, hu, w, hw, e⟩ := hJ.1 c hc
      exact ⟨w⁻¹, inv_mem hw, u⁻¹, inv_mem hu, by rw [e]; group⟩),
    Finset.sum_congr rfl fun b hb => Φc b (hJ'.1 b hb), Finset.sum_const, Finset.sum_const,
    ArtinGaloisProofs.HeckeSpectralMeasurePair.card_inv v hJ hJ']

end ArtinGaloisProofs.PeterssonAdjoint
