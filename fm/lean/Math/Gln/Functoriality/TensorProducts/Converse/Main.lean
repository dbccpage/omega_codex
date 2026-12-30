import Gln.Functoriality.TensorProducts.Converse.EulerProducts
import Gln.Functoriality.TensorProducts.Converse.AutomorphicFunction
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.ConverseAutomorphicFunction
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open RankinSelbergTheory (em iT ad χb)
open SymplecticTransfer (rt)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem tendstoLocallyUniformly_of_locallyUniformAbsConv {ι X : Type} [TopologicalSpace X] {f : ι → X → ℂ} (h : LocallyUniformAbsConv f) :
    TendstoLocallyUniformly (fun (t : Finset ι) x => ∑ i ∈ t, f i x) (fun x => ∑' i, f i x) atTop := by
  obtain ⟨s, hs⟩ := h
  have sm : ∀ a, HasSum (fun i => ‖f i a‖) (s a) := fun a => hs.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ a)
  rw [Metric.tendstoLocallyUniformly_iff] at hs ⊢
  intro ε hε x
  obtain ⟨U, hU, e⟩ := hs ε hε x
  refine ⟨U, hU, e.mono fun t ht y hy => lt_of_le_of_lt ?_ (ht y hy)⟩
  have s1 := (sm y).summable
  have a := s1.of_norm.sum_add_tsum_compl (s := t)
  have b := s1.sum_add_tsum_compl (s := t)
  rw [dist_eq_norm, ← a, add_sub_cancel_left, ← (sm y).tsum_eq, ← b, Real.dist_eq, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (s1.subtype _)).trans (le_abs_self _)
theorem hasDerivAt_tsum_of_locallyUniformAbsConv {ι : Type} {f f' : ι → ℝ → ℂ} (hd : ∀ i t, HasDerivAt (f i) (f' i t) t) (hs : ∀ t, Summable fun i => f i t)
    (hl : LocallyUniformAbsConv f') (t : ℝ) : HasDerivAt (fun t => ∑' i, f i t) (∑' i, f' i t) t :=
  hasDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) (f := fun (T : Finset ι) x => ∑ i ∈ T, f i x)
    (f' := fun (T : Finset ι) x => ∑ i ∈ T, f' i x) (g' := fun x => ∑' i, f' i x) isOpen_univ
    (tendstoLocallyUniformly_of_locallyUniformAbsConv hl).tendstoLocallyUniformlyOn (.of_forall fun T x _ => HasDerivAt.fun_sum fun i _ => hd i x)
    (fun x _ => (hs x).hasSum) (Set.mem_univ t)
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n} {L : D.L} {W W' : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem memLocalCompactSubgroups_mul_of_snd_eq_one {g h : G k (n + 1)} (hg : MemLocalCompactSubgroups L g) (e : h.2 = 1) : MemLocalCompactSubgroups L (g * h) := fun u hu => by
  rw [Prod.snd_mul, e, mul_one]; exact hg u hu
theorem ser_inf (ξ) (x : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1)) (g) :
    ser (GlobalPureWhittaker L true (rt x W) ξ) g = ser (GlobalPureWhittaker L true W ξ) (g * ((x, 1) : G k (n + 1))) := by
  unfold ser GlobalPureWhittaker
  refine tsum_congr fun q => ?_
  simp only [SymplecticTransfer.rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul, mul_one, mul_assoc]
theorem phi_inf (H : Ctx L W) {x} (H' : Ctx L (rt x W)) {ξ} (hξ : ξ ∈ Pif D.d.P) (g) :
    Phi L (rt x W) ξ g = Phi L W ξ (g * ((x, 1) : G k (n + 1))) := by
  obtain ⟨γ, hγ⟩ := exists_rat_inv_mul_memLocalCompactSubgroups L g
  rw [phi_eq H' hξ γ g hγ, phi_eq H hξ γ _ (by rw [← mul_assoc]; exact memLocalCompactSubgroups_mul_of_snd_eq_one hγ rfl), ser_inf, mul_assoc]
theorem phi_fix (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) :
    ∃ U : Subgroup (RankinSelbergTheory.GF k (n + 1)), IsOpen (U : Set (RankinSelbergTheory.GF k (n + 1))) ∧ RankinSelbergTheory.Fix U (Phi L W ξ) := by
  obtain ⟨U, o, f⟩ := (H.gt ξ hξ).lev
  let V : Subgroup (RankinSelbergTheory.GF k (n + 1)) :=
    { carrier := {x | ∀ u ∈ D.S, cp u x ∈ (L u).K'}
      one_mem' := fun u _ => by rw [map_one]; exact one_mem _
      mul_mem' := fun a b u hu => by rw [map_mul]; exact mul_mem (a u hu) (b u hu)
      inv_mem' := fun a u hu => by rw [map_inv]; exact inv_mem (a u hu) }
  refine ⟨U ⊓ V, o.inter (isOpen_S L), fun h hh g => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_rat_inv_mul_memLocalCompactSubgroups L g
  have k1 : MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * (g * ((1, h) : G k (n + 1)))) := fun u hu => by
    rw [← mul_assoc, Prod.snd_mul, map_mul]; exact mul_mem (hγ u hu) (hh.2 u hu)
  rw [phi_eq H hξ γ g hγ, phi_eq H hξ γ _ k1]
  unfold ser
  refine tsum_congr fun q => ?_
  rw [← mul_assoc (rationalToAdelicGL₄ k _ γ)⁻¹, ← mul_assoc]
  exact f h hh.1 _
theorem phi_der (hC : UnitaryConverseTheorem.Cp.Conv) (H : Ctx L W) (H' : Ctx L W') {ξ} (hξ : ξ ∈ Pif D.d.P) {c : ℝ → G k (n + 1)} (cc : Continuous c)
    (c2 : ∀ t, (c t).2 = 1) (c0 : c 0 = 1) (ca : ∀ s t, c (s + t) = c s * c t)
    (d : ∀ g, HasDerivAt (fun t : ℝ => W (g * (c t).1)) (W' g) 0) (g) :
    HasDerivAt (fun t : ℝ => Phi L W ξ (g * c t)) (Phi L W' ξ g) 0 := by
  have hn : 1 ≤ n := by have := D.hn; omega
  obtain ⟨γ, hγ⟩ := exists_rat_inv_mul_memLocalCompactSubgroups L g
  set y := (rationalToAdelicGL₄ k _ γ)⁻¹ * g with hy
  have e : (fun t : ℝ => Phi L W ξ (g * c t)) = fun t => ∑' q : RationalUnipotentQuotient k n, GlobalPureWhittaker L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * (y * c t)) :=
    funext fun t => by
      rw [phi_eq H hξ γ _ (by rw [← mul_assoc]; exact memLocalCompactSubgroups_mul_of_snd_eq_one hγ (c2 t)), ← mul_assoc]; rfl
  have key := hasDerivAt_tsum_of_locallyUniformAbsConv (f := fun (q : RationalUnipotentQuotient k n) t => GlobalPureWhittaker L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * (y * c t)))
    (f' := fun (q : RationalUnipotentQuotient k n) t => GlobalPureWhittaker L true W' ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * (y * c t))) (fun q s => ?_)
    (fun t => summable_of_locallyUniformAbsConv (hC k n hn true _ (H.gt ξ hξ)).1 _) (by
      obtain ⟨s, hs⟩ := (hC k n hn true _ (H'.gt ξ hξ)).1
      exact ⟨_, hs.comp (fun t => y * c t) (continuous_const.mul cc)⟩) 0
  · rw [e, phi_eq H' hξ γ g hγ]
    simp only [c0, mul_one] at key
    exact key
  · set z := em n.le_succ (rationalToAdelicGL₄ k _ q.out) * y with hz
    have h := d (z * c s).1
    rw [← sub_self s] at h
    have h2 := (h.comp_sub_const s s).mul_const (ξ z.2 * ∏ u ∈ D.S, (L u).w true (cp u z.2))
    have v : ∀ (V : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) t, GlobalPureWhittaker L true V ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * (y * c t)) =
        V (z * c t).1 * (ξ z.2 * ∏ u ∈ D.S, (L u).w true (cp u z.2)) := fun V t => by
      rw [← mul_assoc, ← hz, GlobalPureWhittaker, Prod.snd_mul, c2, mul_one, mul_assoc]
    simp only [v]
    refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show _ = W ((z * c s).1 * (c (t - s)).1) * _
    rw [← Prod.fst_mul, mul_assoc z, ← ca, add_sub_cancel]
theorem tMap (hL : LocalFactsForAllData) (hG : WhittakerGaugeBounds₄) (hC : UnitaryConverseTheorem.Cp.Conv) (hV : UV) (hIn : In) (D : ConverseTheoremStandardData k n) (L : D.L) :
    ∃ T, EquivariantAutomorphicBilinearMap D.S D.𝒲 D.d.P T := by
  have F := hL hIn k n D
  obtain ⟨C, hCuv⟩ := hV hIn k n D L
  have H : ∀ W ∈ D.𝒲, Ctx L W := fun W hW => ⟨hW, F.cc, F.lf, fun ξ hξ => (hG hIn k n D L W hW ξ hξ true).1,
    fun ξ hξ => (hG hIn k n D L W hW ξ hξ false).2, ⟨C, fun ξ hξ g hg => hCuv W hW ξ hξ g hg⟩⟩
  have hn : 1 ≤ n := by have := D.hn; omega
  have cv := fun W (hW : W ∈ D.𝒲) ξ (hξ : ξ ∈ Pif D.d.P) => hC k n hn true _ ((H W hW).gt ξ hξ)
  have ex : ∀ W ∈ D.𝒲, ∃ Ψ : (GLFiniteAdeles k (n + 1) → ℂ) →ₗ[ℂ] (G k (n + 1) → ℂ), ∀ ξ ∈ Pif D.d.P, Ψ ξ = Phi L W ξ := fun W hW => by
    have hadd : ∀ ξ ∈ Pif D.d.P, ∀ η ∈ Pif D.d.P, ∀ g, ser (GlobalPureWhittaker L true W (ξ + η)) g =
        ser (GlobalPureWhittaker L true W ξ) g + ser (GlobalPureWhittaker L true W η) g := fun ξ hξ η hη g => by
      unfold ser
      simp only [globalPureWhittaker_add_apply]
      exact (summable_of_locallyUniformAbsConv (cv W hW ξ hξ).1 g).tsum_add (summable_of_locallyUniformAbsConv (cv W hW η hη).1 g)
    have hsmul : ∀ (c : ℂ) ξ g, ser (GlobalPureWhittaker L true W (c • ξ)) g = c * ser (GlobalPureWhittaker L true W ξ) g := fun c ξ g => by
      unfold ser
      simp only [globalPureWhittaker_smul_apply]
      exact tsum_mul_left
    let L' : Pif D.d.P →ₗ[ℂ] (G k (n + 1) → ℂ) :=
      { toFun := fun ξ => Phi L W ξ.1
        map_add' := fun ξ η => funext fun g => hadd ξ.1 ξ.2 η.1 η.2 _
        map_smul' := fun c ξ => funext fun g => hsmul c ξ.1 _ }
    obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend L'
    exact ⟨Ψ, fun ξ hξ => congrArg (fun f => f ⟨ξ, hξ⟩) hΨ⟩
  choose! T hT using ex
  have inf : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif D.d.P, ∀ x, T (rt x W) ξ = rt ((x, 1) : G k (n + 1)) (T W ξ) := fun W hW ξ hξ x => by
    rw [hT _ (D.fam.rt W hW x) ξ hξ, hT W hW ξ hξ]
    exact funext fun g => phi_inf (H W hW) (H _ (D.fam.rt W hW x)) hξ g
  have der : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GL (Fin (n + 1)) 𝕜 →* G k (n + 1)), Continuous j → (∀ x, (j x).2 = 1) →
      ∀ X, ∀ W ∈ D.𝒲, ∀ W' ∈ D.𝒲, Der j X W W' → ∀ ξ ∈ Pif D.d.P, ∀ g,
        HasDerivAt (fun t : ℝ => T W ξ (g * j (matrixExpGL X t))) (T W' ξ g) 0 := fun 𝕜 _ j cj j2 X W hW W' hW' d ξ hξ g => by
    rw [hT W hW ξ hξ, hT W' hW' ξ hξ]
    exact phi_der hC (H W hW) (H W' hW') hξ (c := fun t => j (matrixExpGL X t)) (cj.comp (AutomorphicRepresentationsGL.Loc.continuous_expG X)) (fun t => j2 _)
      (by rw [AutomorphicRepresentationsGL.Loc.expG_zero, map_one]) (fun s t => by rw [AutomorphicRepresentationsGL.Loc.expG_add, map_mul]) d g
  refine ⟨T, fun W hW W' hW' h ξ hξ => ?_, fun c W hW h ξ hξ => ?_, fun W hW ξ hξ => ?_, inf, fun W hW ξ hξ h hh => ?_,
    ⟨fun w => der ℝ _ (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) fun _ => rfl, fun w => ⟨der ℂ _ (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) fun _ => rfl,
      der ℂ _ ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp (Continuous.units_map _ (continuous_id.matrix_map (continuous_star (R := ℂ))))) fun _ => rfl⟩⟩, fun W hW W0 => ?_⟩
  · rw [hT _ h ξ hξ, hT W hW ξ hξ, hT W' hW' ξ hξ]
    funext g
    have : ∀ y, GlobalPureWhittaker L true (W + W') ξ y = GlobalPureWhittaker L true W ξ y + GlobalPureWhittaker L true W' ξ y := fun y => by simp only [GlobalPureWhittaker, Pi.add_apply]; ring
    simp only [Phi, ser, Pi.add_apply, this]
    exact (summable_of_locallyUniformAbsConv (cv W hW ξ hξ).1 _).tsum_add (summable_of_locallyUniformAbsConv (cv W' hW' ξ hξ).1 _)
  · rw [hT _ h ξ hξ, hT W hW ξ hξ]
    funext g
    have : ∀ y, GlobalPureWhittaker L true (c • W) ξ y = c * GlobalPureWhittaker L true W ξ y := fun y => by simp only [GlobalPureWhittaker, Pi.smul_apply, smul_eq_mul]; ring
    simp only [Phi, ser, Pi.smul_apply, this, smul_eq_mul]
    exact tsum_mul_left
  · rw [hT W hW ξ hξ]
    exact ⟨⟨phi_cont (H W hW) hξ (cv W hW ξ hξ).2.1, fun γ a => phi_rat (H W hW) hξ γ (exists_rat_inv_mul_memLocalCompactSubgroups L a)⟩,
      phi_moderateGrowth₂ (H W hW) hξ (cv W hW ξ hξ).2.2, phi_fix (H W hW) hξ⟩
  · rw [hT W hW _ (rInv_Pif_of_locFam F.lf h ξ hξ), hT W hW ξ hξ]
    funext g
    rw [phi_rightTranslate₂ (H W hW) hξ hh (exists_rat_inv_mul_memLocalCompactSubgroups L g), SymplecticTransfer.rightTranslate_apply₂]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 W0
    have m := D.fam.rt W hW x
    by_contra hcon
    push Not at hcon
    refine nz0 (H _ m) hn (by simpa [SymplecticTransfer.rightTranslate_apply₂] using hx) (fun ξ hξ => (cv _ m ξ hξ).1) fun ξ hξ g hg => ?_
    rw [← phi_eq_series_globalPureWhittaker (H _ m) hξ g hg, ← hT _ m ξ hξ, inf W hW ξ hξ, hcon ξ hξ]
    rfl
end FontaineMazurTheory.Cp.ConverseAutomorphicFunction
namespace FontaineMazurTheory
open Cp
theorem autX_holds : StandardModuleConverseTheorem := fun S I k _ n D => by
  have l := localFactsForAllData_of S
  have g := gaugeBoundsOfLocalFacts_holds l
  have L : D.L := fun u => (UnitaryConverseTheorem.Cp.locS SimpleTraceFormula.simpleSupercuspidal_types k n (by have := D.hn; omega) D.hn u (D.t u) (BaseChangeAndInduction.lch D.ω u) (D.f u)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.continuous_localChar _ _)).some
  exact ⟨(l I k n D).lf, ConverseAutomorphicFunction.tMap l g UnitaryConverseTheorem.Cp.conv (tUV l g UnitaryConverseTheorem.Cp.conv (UnitaryConverseTheorem.Cp.unfoldingOfConvergence UnitaryConverseTheorem.Cp.conv) UnitaryConverseTheorem.Cp.mellinInversion_holds UnitaryConverseTheorem.Cp.spec
    (tEul SimpleTraceFormula.simpleSupercuspidal_types l g (UnitaryConverseTheorem.Cp.unfoldingOfConvergence UnitaryConverseTheorem.Cp.conv))) I D L⟩
end FontaineMazurTheory
