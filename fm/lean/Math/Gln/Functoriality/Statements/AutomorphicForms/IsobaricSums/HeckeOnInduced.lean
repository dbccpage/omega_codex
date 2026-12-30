import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace InducedHeckeEigenvalues
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
variable {K : Type} [Field K] [NumberField K]
theorem commute_localInclusion_of_component_eq_one {n : ℕ} (v : Pl K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ha : LocalHarmonicAnalysis.NumberFieldFlath.cA v a = 1)
    (x : GL (Fin n) (AdelicSymplecticBasics.Fv K v)) : a * finitePlaceEmbeddingGL v x = finitePlaceEmbeddingGL v x * a :=
  LocalHarmonicAnalysis.NumberFieldFlath.adelicGL_ext₃ (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) fun w => by
    by_cases e : w = v
    · subst e; simp [map_mul, ha, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self]
    · simp [map_mul, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_one_of_ne e]
variable {r : ℕ} {m : Fin r → ℕ}
theorem levi_one {A : Type} [CommRing A] : HasLeviBlocks (m := m) (1 : GL (Fin (∑ i, m i)) A) (fun i => 1) := by
  refine ⟨Matrix.blockTriangular_one, fun i a b => ?_⟩
  simp only [Units.val_one, Matrix.one_apply, finSigmaFinEquiv.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and]
theorem update_place_zero_zero (v : Pl K) : AutomorphicRepresentationsGL.upd v (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) (0 : AdelicSymplecticBasics.Fv K v) = 0 :=
  AutomorphicRepresentationsGL.ext_ev fun w => by
    by_cases e : w = v
    · subst e; simp [AutomorphicRepresentationsGL.ev_update_self]
    · simp [AutomorphicRepresentationsGL.ev_update_ne e]
theorem adelicLevi_localInclusion (v : Pl K) (x : GL (Fin (∑ i, m i)) (AdelicSymplecticBasics.Fv K v)) (l : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v))
    (hx : HasLeviBlocks x l) : HasAdelicLeviComponent (finitePlaceEmbeddingGL v x) (fun i => finitePlaceEmbeddingGL v (l i)) := by
  refine ⟨fun w => ?_, fun w => ?_, ?_⟩
  · simp only [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]; exact levi_one
  · simp only [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]; exact levi_one
  · refine ⟨fun a b hab => ?_, fun i a b => ?_⟩
    · show AutomorphicRepresentationsGL.upd v _ _ = 0
      rw [hx.1 hab, Matrix.one_apply_ne (fun e => (e ▸ hab).false)]
      exact update_place_zero_zero v
    · show AutomorphicRepresentationsGL.upd v _ _ = AutomorphicRepresentationsGL.upd v _ _
      rw [hx.2 i a b, Matrix.one_apply, Matrix.one_apply]
      simp only [finSigmaFinEquiv.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and]
theorem ideleNorm_det_localInclusion (v : Pl K) {k : ℕ} (l : GL (Fin k) (AdelicSymplecticBasics.Fv K v)) : abI (adelicDet (finitePlaceEmbeddingGL v l)) = ‖l.val.det‖ := by
  rw [AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.Loc.ideleNorm_localEmbedding]; rfl
theorem fin_of_span {n : ℕ} (π : Cusp K (Fin n)) {φ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (h : φ ∈ Submodule.span ℂ π.fin) :
    φ ∈ π.fin := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨zero_mem _, ?_⟩
    unfold AutomorphicRepresentationsGL.IsRightTranslationFinite
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, -, rfl⟩
    exact (Submodule.mem_bot ℂ).2 rfl
  | add x y _ _ hx hy =>
    refine ⟨add_mem hx.1 hy.1, ?_⟩
    have := hx.2; have := hy.2
    unfold AutomorphicRepresentationsGL.IsRightTranslationFinite at *
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k x) '' (StandardMaximalCompactAdelic K n : Set _)) ⊔
      Submodule.span ℂ ((fun k => SymplecticTransfer.rt k y) '' (StandardMaximalCompactAdelic K n : Set _))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩))
  | smul c x _ hx =>
    refine ⟨Submodule.smul_mem _ c hx.1, ?_⟩
    have := hx.2
    unfold AutomorphicRepresentationsGL.IsRightTranslationFinite at *
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k x) '' (StandardMaximalCompactAdelic K n : Set _)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem slice_mem {H : Fin r → Type} (W : ∀ i, Submodule ℂ (H i → ℂ)) {Ψ : (∀ i, H i) → ℂ}
    (hΨ : Ψ ∈ prods fun i => (W i : Set (H i → ℂ))) (z : ∀ i, H i) (j : Fin r) :
    (fun a => Ψ (Function.update z j a)) ∈ W j := by
  induction hΨ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    have e : (fun a => ∏ i, φ i (Function.update z j a i)) =
        (∏ i ∈ Finset.univ.erase j, φ i (z i)) • φ j := by
      funext a
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [e]; exact Submodule.smul_mem _ _ (hφ j)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx
theorem slice_fin (π : ∀ i, Cusp K (Fin (m i))) {Ψ : (∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i))) → ℂ}
    (hΨ : Ψ ∈ prods fun i => (π i).fin) (z : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i))) (j : Fin r) :
    (fun a => Ψ (Function.update z j a)) ∈ (π j).fin := by
  refine fin_of_span _ (slice_mem (fun i => Submodule.span ℂ (π i).fin) ?_ z j)
  refine Submodule.span_mono ?_ hΨ
  rintro x ⟨φ, hφ, e⟩
  exact ⟨φ, fun i => Submodule.subset_span (hφ i), e⟩
end InducedHeckeEigenvalues
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace InducedHeckeEigenvalues
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def modulusFactor (m : Fin r → ℕ) (y : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i))) : ℝ := ∏ i, abI (adelicDet (y i)) ^ rho m i
theorem modulusFactor_pos (y : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i))) : 0 < modulusFactor m y :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ideleNorm_pos₂ _) _
theorem modulusFactor_mul (y w : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i))) : modulusFactor m (y * w) = modulusFactor m y * modulusFactor m w := by
  unfold modulusFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, adelicDet_mul, ideleNorm_mul₃, Real.mul_rpow (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le]
theorem modulusFactor_localInclusion (v : Pl K) (l : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)) :
    modulusFactor m (fun i => finitePlaceEmbeddingGL v (l i)) = ∏ i, ‖(l i).val.det‖ ^ rho m i := by
  unfold modulusFactor
  exact Finset.prod_congr rfl fun i _ => by rw [ideleNorm_det_localInclusion]
theorem ideleNorm_det_of_mem_maximalCompact (b : IsobaricSumTheory.Bas) {n : ℕ} {k : AutomorphicRepresentationsGL.GA K (Fin n)} (hk : k ∈ StandardMaximalCompactAdelic K n) : abI (adelicDet k) = 1 := by
  have e : LogAbsDet k = 0 := (b K n).2.2.2.1 k hk
  exact Real.eq_one_of_pos_of_log_eq_zero (ideleNorm_pos₂ _) e
theorem modulusFactor_of_mem_maximalCompact (b : IsobaricSumTheory.Bas) (w : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i))) (hw : ∀ i, w i ∈ StandardMaximalCompactAdelic K (m i)) : modulusFactor m w = 1 := by
  unfold modulusFactor
  exact Finset.prod_eq_one fun i _ => by rw [ideleNorm_det_of_mem_maximalCompact b (hw i), Real.one_rpow]
end InducedHeckeEigenvalues
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace InducedHeckeEigenvalues
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI hk)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
theorem core (b : IsobaricSumTheory.Bas) (lv : IsobaricSumTheory.Lev) (hl : IsobaricSumTheory.LocalHeckeAction₂) (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ)
    (hm : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (v : Pl K) (α : ∀ i, Fin (m i) → ℂ)
    (hα : ∀ i, AutomorphicRepresentationsGL.HeckeM ((π i).loc v) (α i)) (f : Fa K (∑ i, m i)) (hf : InIndI π f) (hv : IsSphericalAtPlace v f)
    (ϖ : (AdelicSymplecticBasics.Fv K v)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) (i : ℕ) (hi : i ≤ ∑ i, m i) (g : AutomorphicRepresentationsGL.GA K (Fin (∑ i, m i))) :
    hk v (RamanujanSelberg.blockScalarDiagonal i ϖ) f g = (√(RamanujanSelberg.q v) : ℂ) ^ (i * (∑ i, m i - i)) * (∑ j, AutomorphicRepresentationsGL.ms (α j)).esymm i * f g := by
  obtain ⟨hLevG, hLmul, -, -, hLImul, -, -, hKA, hdec, -, -, hjF, -, -⟩ := lv b K r m hm
  have hKO : ∀ n, RamanujanSelberg.KO v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun n => (RamanujanSelberg.hkL K n v).1
  obtain ⟨p, y, k, hkK, hpy, rfl⟩ := hdec g
  set kv := LocalHarmonicAnalysis.NumberFieldFlath.cA v k with ekv
  have hkv : kv ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)) := (LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components.1 hkK).2 v
  set k0 := k * (finitePlaceEmbeddingGL v kv)⁻¹ with ek0
  have hk0 : k0 ∈ StandardMaximalCompactAdelic K _ := mul_mem hkK (inv_mem (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hkv))
  have hk0v : LocalHarmonicAnalysis.NumberFieldFlath.cA v k0 = 1 := by simp [k0, map_mul, map_inv, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self, kv]
  have ek : k = k0 * finitePlaceEmbeddingGL v kv := by simp [k0]
  obtain ⟨Ψ, hΨ, hfΨ⟩ := hf.2 k0 hk0
  have hΨeq : ∀ y', Ψ y' = ((modulusFactor m y' : ℝ) : ℂ)⁻¹ * f (adelicBlockDiagonal y' * k0) := fun y' => by
    have hne : ((∏ i, abI (adelicDet (y' i)) ^ rho m i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (modulusFactor_pos (m := m) y').ne'
    unfold modulusFactor
    rw [hfΨ _ y' (hLevG y'), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  let Φ : GL (Fin (∑ i, m i)) (AdelicSymplecticBasics.Fv K v) → ℂ := fun x => f (p * k0 * finitePlaceEmbeddingGL v x)
  let φ : (∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)) → ℂ := fun l => ((modulusFactor m y : ℝ) : ℂ) * Ψ (y * fun i => finitePlaceEmbeddingGL v (l i))
  have hcard : ∀ j, (AutomorphicRepresentationsGL.ms (α j)).card = m j := fun j => by simp [AutomorphicRepresentationsGL.ms]
  have hKinv : ∀ x, ∀ kk ∈ RamanujanSelberg.KO v _, Φ (x * kk) = Φ x := fun x kk hkk => by
    have := congrFun (hv kk (hKO _ ▸ hkk)) (p * k0 * finitePlaceEmbeddingGL v x)
    simpa [Φ, SymplecticTransfer.rt, map_mul, mul_assoc] using this
  have hLevi : ∀ p' l, HasLeviBlocks p' l → Φ p' = (∏ i, ‖(l i).val.det‖ ^ rho m i : ℝ) * φ l := by
    intro p' l hl'
    have e := hfΨ (p * finitePlaceEmbeddingGL v p') (y * fun i => finitePlaceEmbeddingGL v (l i)) (hLImul _ _ _ _ hpy (adelicLevi_localInclusion v p' l hl'))
    have e2 : modulusFactor m (y * fun i => finitePlaceEmbeddingGL v (l i)) = modulusFactor m y * ∏ i, ‖(l i).val.det‖ ^ rho m i := by rw [modulusFactor_mul, modulusFactor_localInclusion]
    show f (p * k0 * finitePlaceEmbeddingGL v p') = _
    rw [mul_assoc, commute_localInclusion_of_component_eq_one v k0 hk0v p', ← mul_assoc, e]
    change ((modulusFactor m (y * fun i => finitePlaceEmbeddingGL v (l i)) : ℝ) : ℂ) * _ = _
    rw [e2]; simp only [φ]; push_cast; ring
  have hblock : ∀ j (l : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)), ∀ i ≤ m j,
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v (m j)) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin (m j)) _) : _ ⧸ RamanujanSelberg.KO v (m j)),
        φ (l * Pi.mulSingle j h.out) = (√(RamanujanSelberg.q v) : ℂ) ^ (i * (m j - i)) * (AutomorphicRepresentationsGL.ms (α j)).esymm i * φ l := by
    intro j l i' hi'
    let z : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i)) := y * fun i => finitePlaceEmbeddingGL v (l i)
    let s : AutomorphicRepresentationsGL.GA K (Fin (m j)) → ℂ := fun a => Ψ (Function.update z j a)
    have hs : s ∈ (π j).fin := slice_fin π hΨ z j
    have hfix : ∀ kk ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (m j)), rt (finitePlaceEmbeddingGL v kk) s = s := by
      intro kk hkk
      funext a
      let w : ∀ i, AutomorphicRepresentationsGL.GA K (Fin (m i)) := Pi.mulSingle j (finitePlaceEmbeddingGL v kk)
      let L : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v) := Pi.mulSingle j kk
      have hw : ∀ i, w i ∈ StandardMaximalCompactAdelic K (m i) := fun i => by
        by_cases e : i = j
        · subst e; simpa [w] using LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hkk
        · simp only [w, Pi.mulSingle_eq_of_ne e]; exact one_mem _
      have hu : Function.update z j (a * finitePlaceEmbeddingGL v kk) = Function.update z j a * w := by
        funext i; by_cases e : i = j
        · subst e; simp [w]
        · simp [w, Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
      have hlw : adelicBlockDiagonal w = finitePlaceEmbeddingGL v (blockDiagonalGL₄ L) := by
        rw [hjF]; congr 1; funext i; by_cases e : i = j
        · subst e; simp [w, L]
        · simp [w, L, Pi.mulSingle_eq_of_ne e]
      have hX : blockDiagonalGL₄ L ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)) := by
        have h1 := hKA w hw
        rw [hlw] at h1
        have h2 := (LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components.1 h1).2 v
        rwa [LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self] at h2
      show Ψ (Function.update z j (a * finitePlaceEmbeddingGL v kk)) = Ψ (Function.update z j a)
      rw [hΨeq, hΨeq (Function.update z j a), hu, modulusFactor_mul, modulusFactor_of_mem_maximalCompact b w hw, mul_one, hLmul, hlw,
        mul_assoc (adelicBlockDiagonal _), ← commute_localInclusion_of_component_eq_one v k0 hk0v, ← mul_assoc]
      congr 1
      exact congrFun (hv _ hX) _
    have up := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K (m j) (π j) v (α j) (hα j) s hs hfix ϖ hϖ i' hi' (z j)
    have e3 : ∀ h : GL (Fin (m j)) (AdelicSymplecticBasics.Fv K v),
        φ (l * Pi.mulSingle j h) = ((modulusFactor m y : ℝ) : ℂ) * s (z j * finitePlaceEmbeddingGL v h) := fun h => by
      simp only [φ, s]; congr 2; funext i; by_cases e : i = j
      · subst e; simp [z, mul_assoc]
      · simp [z, Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
    rw [finsum_mem_congr rfl fun h _ => e3 h.out, ← mul_finsum_mem, up]
    have e4 : s (z j) = Ψ z := by simp [s]
    simp only [φ]; rw [e4]; ring
  have key := hl K r m hm v ϖ (fun j => AutomorphicRepresentationsGL.ms (α j)) Φ φ hϖ hcard hKinv hLevi hblock i hi kv
  have e1 : hk v (RamanujanSelberg.blockScalarDiagonal i ϖ) f (p * k) = ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v (∑ i, m i))
      ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin (∑ i, m i)) _) : _ ⧸ RamanujanSelberg.KO v (∑ i, m i)), Φ (kv * h.out) := by
    unfold hk
    exact finsum_mem_congr rfl fun h _ => by simp only [Φ, ek, map_mul, mul_assoc]
  have e2 : Φ kv = f (p * k) := by simp only [Φ, ek, mul_assoc]
  rw [e1, key, e2]
end InducedHeckeEigenvalues
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
theorem induced_hecke_eigenvalues_of_basics : IsobaricSumTheory.InducedHeckeEigenvaluesOfBasics := fun b lv bg hl K _ _ r m π hm v hsph => by
  have hex : ∀ i, ∃ α, AutomorphicRepresentationsGL.HeckeM ((π i).loc v) α := fun i => (RamanujanSelberg.satakeLocalComponentProperties_holds K (m i) (π i) v).2.2.1.1 (hsph i)
  choose α hα using hex
  have hsat : ∀ i, RamanujanSelberg.satR (π i) v = AutomorphicRepresentationsGL.ms (α i) := fun i => (RamanujanSelberg.satakeLocalComponentProperties_holds K (m i) (π i) v).2.2.2 _ (hα i)
  refine ⟨?_, fun f hf hv ϖ hϖ i hi => ?_⟩
  · simp only [hsat]
    rw [Multiset.card_sum]
    simp [AutomorphicRepresentationsGL.ms]
  · funext g
    simp only [hsat, Pi.smul_apply, smul_eq_mul]
    exact InducedHeckeEigenvalues.core b lv hl K r m hm π v α hα f hf hv ϖ hϖ i hi g
end IsobaricSumTheory
end
end
