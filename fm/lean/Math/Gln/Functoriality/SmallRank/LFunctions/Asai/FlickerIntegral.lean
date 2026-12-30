import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.SatakeMultisets
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.BochnerFactorisation
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MinimalVectorTransference
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.MeasurableEntireFamilies
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.HolomorphyRightOfOne
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.KirillovKernel
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
def DominatedFamilyContinuation : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁
  (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [SFinite ν]
  (F : Y → G K n → ℂ) (Φ : Y → AdelicRowVector K (Fin n) → ℂ) (z : ℂ) (L : ℕ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → 0 < L → z.re = 0 → (Continuous fun p : Y × G K n => F p.1 p.2) →
  (Continuous fun p : Y × AdelicRowVector K (Fin n) => Φ p.1 p.2) → (∀ y γ g, F y (rationalToAdelicGL₄ K _ γ * g) = F y g) →
  (∀ y (τ : ℝ) g, F y (scA (aI τ) * g) = Complex.exp (z * τ) * F y g) → (∀ y, RapidDecayWithFourier (Φ y) ∧ Φ y 0 = 0) →
  (∀ k : ℕ, ∃ α β : Y → ℝ, Integrable (fun y => β y * α y) ν ∧ ∀ y, (∀ g, ‖F y g‖ ≤ β y * m1 g ^ k) ∧
    Bd L k (α y) (Φ y) ∧ Bd L k (α y) (FT (Φ y))) →
  ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ (∀ s : ℂ, 1 < s.re →
      IntegrableOn (fun g => (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s) DP μ ∧
      I s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s ∂μ) ∧
    ((∀ y, ∫ g in D₁, F y g.1 ∂μ₁ = 0) → I (1 - z / nd K (Fin n)) = 0)
def Per {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : Emb K L) {n : ℕ} (π : Cusp L (Fin n)) : Prop :=
  ∃ (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n))), μ₁.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ ∧
    ∃ ψ ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ ∧ ∫ g in D₁, ψ (E.ι g.1) ∂μ₁ ≠ 0
def FlickerIntegralContinuation : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ (n : ℕ) (π : Cusp L (Fin (n + 1))) (z : ℂ), z.re = 0 → Cen π.1 z →
  ∀ (μ : Measure (G K (n + 1))) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ L (n + 1)),
  ∃ f, IsKirillovTestFunction Ω f ∧ ∀ W (Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ), Adm true π W → AdmΦ Φ → ∃ I : ℂ → ℂ,
    Differentiable ℂ I ∧ (∀ s : ℂ, 1 < s.re →
      IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ →
      I s = (nd K (Fin (n + 1)) * (s - 1) + z) * ∫ g in DN, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g ∂μ) ∧
    (I (1 - z / nd K (Fin (n + 1))) ≠ 0 → Per E π)
def HkE : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : Pl K) α, 0 < n → π.Unitary → HeckeM (π.loc v) α →
  ∀ ψ ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt (finitePlaceEmbeddingGL v k) ψ = ψ) → ∀ ϖ : (Fv K v)ˣ, ‖(ϖ : Fv K v)‖ = (SymplecticTransfer.qv v)⁻¹ → ∀ i ≤ n, ∀ g,
    ∑ᶠ h ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ((SymplecticTransfer.dg fun a : Fin n => if a.val < i then ϖ else 1 : GLv (Fin n) v) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin n)),
      ψ (g * finitePlaceEmbeddingGL v h.out) = (√(SymplecticTransfer.qv v) : ℂ) ^ (i * (n - i)) * (ms α).esymm i * ψ g
def Dist : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ (n : ℕ) (π : Cusp L (Fin n)) (z : ℂ), 0 < n → z.re = 0 → Cen π.1 z → Per E π →
  ∀ᶠ v : Pl K in cofinite, Spl L v → ∀ w ∈ placesOver₃ L v, ∀ w' ∈ placesOver₃ L v, w ≠ w' → ∀ α β, HeckeM (π.loc w) α → HeckeM (π.loc w') β →
    ms β = (ms α).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-(z / nd K (Fin n))) * a⁻¹
end CyclicBaseChange.A
end
end
section
open Matrix Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.A.DistinguishedPeriods
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.Sph (es)
section abs
variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {K : Subgroup Γ} {K' : Subgroup Γ'}
theorem out_mem {t : Γ} {h : Γ ⧸ K} (hh : h ∈ MulAction.orbit K ((t : Γ) : Γ ⧸ K)) :
    ∃ a ∈ K, ∃ b ∈ K, h.out = a * t * b := by
  obtain ⟨k, rfl⟩ := hh
  show ∃ a ∈ K, ∃ b ∈ K, (((k.1 * t : Γ) : Γ ⧸ K)).out = a * t * b
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul K (k.1 * t)
  exact ⟨k.1, k.2, b.1, b.2, hb⟩
theorem mem_orb {t : Γ} {a b : Γ} (ha : a ∈ K) (hb : b ∈ K) :
    ((a * t * b : Γ) : Γ ⧸ K) ∈ MulAction.orbit K ((t : Γ) : Γ ⧸ K) := by
  refine ⟨⟨a, ha⟩, ?_⟩
  show ((a * t : Γ) : Γ ⧸ K) = _
  exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)
theorem card_congr (φ : Γ ≃ Γ') {t : Γ} {t' : Γ'} (h1 : ∀ x y, x⁻¹ * y ∈ K ↔ (φ x)⁻¹ * φ y ∈ K')
    (h2 : ∀ g, (∃ a ∈ K, ∃ b ∈ K, g = a * t * b) ↔ ∃ a ∈ K', ∃ b ∈ K', φ g = a * t' * b) :
    (MulAction.orbit K ((t : Γ) : Γ ⧸ K)).ncard = (MulAction.orbit K' ((t' : Γ') : Γ' ⧸ K')).ncard := by
  refine Set.ncard_congr (fun x _ => ((φ x.out : Γ') : Γ' ⧸ K')) ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, ha, b, hb, e⟩ := out_mem hx
    obtain ⟨a', ha', b', hb', e'⟩ := (h2 _).1 ⟨a, ha, b, hb, e⟩
    show ((φ x.out : Γ') : Γ' ⧸ K') ∈ _
    rw [e']
    exact mem_orb ha' hb'
  · intro x y hx hy e
    have e2 := (h1 _ _).2 (QuotientGroup.eq.1 e)
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
    exact QuotientGroup.eq.2 e2
  · intro y hy
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨a, ha, b, hb, e⟩ := (h2 (φ.symm (k.1 * t'))).2 ⟨k.1, k.2, 1, one_mem _, by simp⟩
    refine ⟨((φ.symm (k.1 * t') : Γ) : Γ ⧸ K), ?_, ?_⟩
    · rw [e]; exact mem_orb ha hb
    · show _ = ((k.1 * t' : Γ') : Γ' ⧸ K')
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K (φ.symm (k.1 * t'))
      have m : (φ.symm (k.1 * t'))⁻¹ * (φ.symm (k.1 * t') * c.1) ∈ K := by simp
      have := (h1 _ _).1 m
      show ((φ (QuotientGroup.mk (φ.symm (k.1 * t')) : Γ ⧸ K).out : Γ') : Γ' ⧸ K') = _
      rw [hc]
      refine (QuotientGroup.eq.2 ?_).symm
      simpa using this
theorem orbit_fin [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hc : IsCompact (K : Set Γ)) (ho : IsOpen (K : Set Γ)) (t : Γ) :
    (MulAction.orbit K ((t : Γ) : Γ ⧸ K)).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  have hs : IsOpen ((MulAction.stabilizer K ((t : Γ) : Γ ⧸ K) : Subgroup K) : Set K) := by
    have e : ((MulAction.stabilizer K ((t : Γ) : Γ ⧸ K) : Subgroup K) : Set K) =
        (fun k : K => t⁻¹ * k.1 * t) ⁻¹' (K : Set Γ) := by
      ext k
      show (((k.1 * t : Γ) : Γ ⧸ K) = _) ↔ _
      rw [QuotientGroup.eq]
      simp only [_root_.mul_inv_rev, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · intro h
        have := inv_mem h
        simpa [mul_assoc] using this
      · intro h
        have := inv_mem h
        simpa [mul_assoc] using this
    rw [e]
    exact ho.preimage (by fun_prop)
  have := Subgroup.quotient_finite_of_isOpen _ hs
  have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K ((t : Γ) : Γ ⧸ K)).symm
  exact Set.toFinite _
theorem sum_orbit {t : Γ} (hf : (MulAction.orbit K ((t : Γ) : Γ ⧸ K)).Finite) (f : Γ → ℂ)
    (hl : ∀ a ∈ K, ∀ g, f (a * g) = f g) (hr : ∀ b ∈ K, ∀ g, f (g * b) = f g) :
    ∑ h ∈ hf.toFinset, f h.out = ((MulAction.orbit K ((t : Γ) : Γ ⧸ K)).ncard : ℂ) * f t := by
  rw [Finset.sum_congr rfl (g := fun _ => f t) fun h hh => ?_, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨a, ha, b, hb, e⟩ := out_mem (hf.mem_toFinset.1 hh)
  rw [e, hr b hb, hl a ha]
end abs
section sym
variable {n : ℕ}
theorem esymm_card_eq_prod₃ (β : Fin n → ℂ) : es n β = ∏ a, β a := by
  have : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [es, this]
theorem esymm_mul_inv_mul_esymm_card (β : Fin n → ℂ) (hβ : ∀ a, β a ≠ 0) (Y : ℂ) {i : ℕ} (hi : i ≤ n) :
    es i (fun a => Y * (β a)⁻¹) * es n β = Y ^ i * es (n - i) β := by
  rw [esymm_card_eq_prod₃, es, es, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ (by simp) (by simp) ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [← Finset.prod_mul_prod_compl S β, Finset.prod_mul_distrib, Finset.prod_const, hS.2, Finset.prod_inv_distrib]
    have : ∏ a ∈ S, β a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hβ a
    field_simp
theorem multiset_eq_map_inv_of_esymm (α β : Fin n → ℂ) (hβ : ∀ a, β a ≠ 0) {Y : ℂ} (hY : Y ≠ 0)
    (h : ∀ i ≤ n, es i α * es n β = Y ^ i * es (n - i) β) : ms β = (ms α).map fun a => Y * a⁻¹ := by
  have e0 : es n β ≠ 0 := by rw [esymm_card_eq_prod₃]; exact Finset.prod_ne_zero_iff.2 fun a _ => hβ a
  have e1 : ms α = ms fun a => Y * (β a)⁻¹ := RankinSelbergTheory.HeckeEigenvalueBound.multiset_eq_of_esymm_eq₂ fun k hk =>
    mul_right_cancel₀ e0 ((h k hk).trans (esymm_mul_inv_mul_esymm_card β hβ Y hk).symm)
  rw [e1, ms, ms, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]
  field_simp [hβ a]
end sym
end CyclicBaseChange.A.DistinguishedPeriods
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsArchimedeanUnitriangular psi GG)
section mat
variable {a b k : ℕ}
def IsInterleaving (σ : Fin a ⊕ Fin b ≃ Fin k) : Prop := (∀ i, (σ (.inl i)).val + 2 * a = k + 2 * i.val + 1) ∧
  ∀ j, (σ (.inr j)).val + 2 * b = k + 2 * j.val
def BlockEmbedding {A : Type} [CommRing A] (σ : Fin a ⊕ Fin b ≃ Fin k) (g : GL (Fin a) A) (g' : GL (Fin b) A) : GL (Fin k) A :=
  ⟨reindex σ σ (fromBlocks g.val 0 0 g'.val), reindex σ σ (fromBlocks g⁻¹.val 0 0 g'⁻¹.val),
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
def ev2 (μ : Fin k → ℤ) : ℤ := ∑ i with Odd i.val, μ i
def lam (α : Fin k → ℂ) (z : ℂ) : ℂ := ∏ i, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * z)
end mat
section defs
variable {K : Type} [Field K] [NumberField K] {a b k n : ℕ}
def AdelicBlockEmbedding (σ : Fin a ⊕ Fin b ≃ Fin k) (g : G K a) (g' : G K b) : G K k := LocalHarmonicAnalysis.FlathNumberField.tG (BlockEmbedding σ (jG g) (jG g'))
def InfiniteBlockEmbedding (σ : Fin a ⊕ Fin b ≃ Fin k) (h : ArchimedeanGL₃ K a) (h' : ArchimedeanGL₃ K b) : ArchimedeanGL₃ K k := (AdelicBlockEmbedding (K := K) σ (h, 1) (h', 1)).1
def IsUnitaryHeckeCharacter₃ (χ : Hecke K) : Prop := ∀ x, ‖(χ.χ x : ℂ)‖ = 1
def cD (χ : Hecke K) (g : G K n) : ℂ := χ.χ (adelicDet g)
def cL (χ : Hecke K) (v : Pl K) (x : (Fv K v)ˣ) : ℂ := χ.χ (localIdeleEmbedding₂ v x)
def lg (g : G K n) : ℝ := Real.log (ad g) / nd K (Fin n)
def Fl (σ : Fin a ⊕ Fin b ≃ Fin k) {v : Pl K} (W : GLv (Fin k) v → ℂ) (Φ : (Fin a → Fv K v) → ℂ) (c : (Fv K v)ˣ → ℂ) (s t : ℂ)
    (p : GLv (Fin a) v × GLv (Fin b) v) : ℂ := W (BlockEmbedding σ p.1 p.2) * Φ (SymplecticTransfer.eA a _ ᵥ* p.1.val) * ((‖p.1.val.det‖ : ℝ) : ℂ) ^ s *
  (c (GeneralLinearGroup.det p.2) * ((‖p.2.val.det‖ : ℝ) : ℂ) ^ t)
def fI (σ : Fin a ⊕ Fin b ≃ Fin k) (f : ArchimedeanGL₃ K k → ℂ) (χ : Hecke K) (s t : ℂ) (p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) : ℂ :=
  f (InfiniteBlockEmbedding σ p.1 p.2) * (adI p.1 : ℂ) ^ s * (cD χ ((p.2, 1) : G K b) * (adI p.2 : ℂ) ^ t)
def pairPureTensor (f : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ℂ) (F : ∀ v : Pl K, GLv (Fin a) v × GLv (Fin b) v → ℂ) (p : G K a × G K b) : ℂ :=
  f (p.1.1, p.2.1) * ∏ᶠ v, F v (cp v p.1.2, cp v p.2.2)
abbrev localPairMeasure (a b : ℕ) (v : Pl K) : Measure (GLv (Fin a) v × GLv (Fin b) v) := (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN a v).prod (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN b v)
def Sp2 {v : Pl K} (F : GLv (Fin a) v × GLv (Fin b) v → ℂ) : Prop := F 1 = 1 ∧
  ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin a), ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin b), ∀ p, F (p * (x, y)) = F p
end defs
def AllJ (P : ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ), (Fin a ⊕ Fin b ≃ Fin k) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ) (σ : Fin a ⊕ Fin b ≃ Fin k), IsInterleaving σ → P K a b k σ
def InterleavingExists : Prop := (∀ a b, a = b ∨ a = b + 1 → ∃ σ : Fin a ⊕ Fin b ≃ Fin (a + b), IsInterleaving σ) ∧
  ∀ a b k (σ : Fin a ⊕ Fin b ≃ Fin k), IsInterleaving σ → k = a + b ∧ (a = b ∨ a = b + 1)
def CmM : Prop := ∀ (A : Type) [CommRing A] (a b k : ℕ) (σ : Fin a ⊕ Fin b ≃ Fin k), IsInterleaving σ →
  (∀ (g h : GL (Fin a) A) (g' h' : GL (Fin b) A), BlockEmbedding σ (g * h) (g' * h') = BlockEmbedding σ g g' * BlockEmbedding σ h h') ∧
  BlockEmbedding σ (1 : GL (Fin a) A) (1 : GL (Fin b) A) = 1 ∧
  (∀ (g : GL (Fin a) A) (g' : GL (Fin b) A), (BlockEmbedding σ g g').val.det = g.val.det * g'.val.det ∧
    (0 < a → SymplecticTransfer.eA k A ᵥ* (BlockEmbedding σ g g').val = fun r => Sum.elim (SymplecticTransfer.eA a A ᵥ* g.val) 0 (σ.symm r))) ∧
  ∀ (u : GL (Fin a) A) (u' : GL (Fin b) A), SymplecticTransfer.UniT u → SymplecticTransfer.UniT u' → SymplecticTransfer.UniT (BlockEmbedding σ u u') ∧ SymplecticTransfer.supA (BlockEmbedding σ u u').val = 0
def CmG : Prop := AllJ fun K _ _ a b k σ => (Continuous fun p : G K a × G K b => AdelicBlockEmbedding σ p.1 p.2) ∧
  (∀ (g h : G K a) (g' h' : G K b), AdelicBlockEmbedding σ (g * h) (g' * h') = AdelicBlockEmbedding σ g g' * AdelicBlockEmbedding σ h h') ∧ AdelicBlockEmbedding σ (1 : G K a) (1 : G K b) = 1 ∧
  (∀ γ γ', AdelicBlockEmbedding σ (rationalToAdelicGL₄ K (Fin a) γ) (rationalToAdelicGL₄ K (Fin b) γ') = rationalToAdelicGL₄ K _ (BlockEmbedding σ γ γ')) ∧
  (∀ z : IdeleGroup₃ K, AdelicBlockEmbedding σ (scA z : G K a) (scA z : G K b) = scA z) ∧
  (∀ (g : G K a) (g' : G K b), ad (AdelicBlockEmbedding σ g g') = ad g * ad g' ∧ iT (AdelicBlockEmbedding σ g g') = AdelicBlockEmbedding σ (iT g) (iT g') ∧ (AdelicBlockEmbedding σ g g').1 = InfiniteBlockEmbedding σ g.1 g'.1 ∧
    (∀ v, cp v (AdelicBlockEmbedding σ g g').2 = BlockEmbedding σ (cp v g.2) (cp v g'.2)) ∧ (0 < a → lr (AdelicBlockEmbedding σ g g') = fun r => Sum.elim (lr g) 0 (σ.symm r)) ∧
    (0 < a → mv (AdelicBlockEmbedding σ g g') ≤ mv g) ∧ (0 < b → mv (AdelicBlockEmbedding σ g g') ≤ mv g')) ∧
  (∀ N e (x : AdelicRowVector K (Fin a)), wt N e (fun r => Sum.elim x 0 (σ.symm r) : AdelicRowVector K (Fin k)) = wt N e x) ∧
  (∀ (u : ArchimedeanGL₃ K a) (u' : ArchimedeanGL₃ K b), IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular u' → IsArchimedeanUnitriangular (InfiniteBlockEmbedding σ u u') ∧ cb true (InfiniteBlockEmbedding σ u u') = 1) ∧
  ∀ (χ : Hecke K), Continuous (cD χ : G K b → ℂ) ∧ (∀ g h : G K b, cD χ (g * h) = cD χ g * cD χ h) ∧ (∀ γ, cD χ (rationalToAdelicGL₄ K (Fin b) γ) = 1) ∧
    (∀ u : G K b, SymplecticTransfer.UniT (jG u) → cD χ u = 1) ∧ (∀ v, Continuous (cL χ v)) ∧
    (∀ᶠ v in cofinite, ∀ x : (Fv K v)ˣ, ‖(x : Fv K v)‖ = 1 → cL χ v x = 1) ∧
    (∀ g : G K b, cD χ g = cD χ ((g.1, 1) : G K b) * ∏ᶠ v, cL χ v (GeneralLinearGroup.det (cp v g.2))) ∧
    (IsUnitaryHeckeCharacter₃ χ → ∃ z : ℂ, z.re = 0 ∧ ∀ τ : ℝ, (χ.χ (aI τ) : ℂ) = Complex.exp (z * τ))
def CmS : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ) (σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)) (σ' : Fin b ⊕ Fin a ≃ Fin k),
  IsInterleaving σ → IsInterleaving σ' → (∀ (h : G K a) (h' : G K b), AdelicBlockEmbedding σ (em a.le_succ h) h' = em k.le_succ (AdelicBlockEmbedding σ' h' h)) ∧
    ∀ x : AdelicRowVector K (Fin a), AdelicBlockEmbedding σ (uu x) (1 : G K b) = uu fun r => Sum.elim 0 x (σ'.symm r)
def Dec : Prop := AllJ fun K _ _ a b k σ => 0 < b → ∃ C c : ℝ, 0 < c ∧ ∀ (g : G K a) (τ : ℝ) (h : GG K b),
  m1 (AdelicBlockEmbedding σ g (scA (aI (τ + lg g)) * h.1)) ^ 2 ≤ C * m1 g ∧ m1 (AdelicBlockEmbedding σ g (scA (aI (τ + lg g)) * h.1)) ≤ C * Real.exp (-c * |τ|)
def AveragedFourierExpansion₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b k m : ℕ) (σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)) (σ' : Fin b ⊕ Fin a ≃ Fin k)
  (l : k < m) (φ : G K m → ℂ) (γ : {ξ : Fin b → K // ξ ≠ 0} → GL (Fin b) K), IsInterleaving σ → IsInterleaving σ' → 0 < b → RankinSelbergTheory.IsSmoothBoundedCuspidal φ →
  (∀ ξ, SymplecticTransfer.eA b K ᵥ* (γ ξ).val = ξ.1) → ∀ (h : G K a) (h' : G K b),
  ∫ u in AdelicVectorFundamentalDomain K (Fin a), PartialWhittakerCoefficient (χK K) (k + 1) φ (em l (AdelicBlockEmbedding σ (uu u * em a.le_succ h) h')) ∂μV K (Fin a) =
    ∑' ξ, PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ' (rationalToAdelicGL₄ K _ (γ ξ) * h') h))
def IntZ : Prop := AllJ fun K _ _ a b k σ => ∀ (μ : Measure (GG K a)) (μ' : Measure (GG K b)) D D' m (l : k < m) (φ : G K m → ℂ),
  μ.IsHaarMeasure → μ'.IsHaarMeasure → 0 < a → RankinSelbergTheory.IsSmoothBoundedCuspidal φ → IsNormOneFundamentalDomain (a - 1) μ D → IsNormOneFundamentalDomain b μ' D' →
  Integrable (fun p : GG K a × GG K b => PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ p.1.1 p.2.1))) ((μ.restrict D).prod (μ'.restrict D'))
def BumpFriedbergUnfolding₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ) (σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)) (χ : Hecke K)
  (μ : Measure (G K (a + 1))) (μ' : Measure (GG K b)) DP DN D' DN' (F B : G K (a + 1) × GG K b → ℂ), IsInterleaving σ → IsUnitaryHeckeCharacter₃ χ → μ.IsHaarMeasure →
  μ'.IsHaarMeasure → IsRationalFundamentalDomain a μ DP → IsRationalFundamentalDomain 0 μ DN → IsNormOneFundamentalDomain b μ' D' → IsNormOneFundamentalDomain 0 μ' DN' → Measurable F → Measurable B →
  (∀ h, IsMirabolicRationalInvariant fun g => F (g, h)) → (∀ h, IsAdelicUnipotentInvariant fun g => B (g, h)) → Integrable F ((μ.restrict DP).prod (μ'.restrict D')) →
  Integrable B ((μ.restrict DN).prod (μ'.restrict DN')) →
  (∀ x, ∃ φ : G K (k + 1) → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ ∧ ∀ (g : G K (a + 1)) (h : GG K b), lr g = lr 1 → ad g = 1 →
    F (g * x, h) = φ (AdelicBlockEmbedding σ g h.1) * cD χ h.1 ∧ B (g * x, h) = PartialWhittakerCoefficient (χK K) 1 φ (AdelicBlockEmbedding σ g h.1) * cD χ h.1) →
  ∫ p, F p ∂(μ.restrict DP).prod (μ'.restrict D') = ∫ p, B p ∂(μ.restrict DN).prod (μ'.restrict DN')
def NormOneSplittingModUnipotent : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) (μ₁ : Measure (GG K n)), 0 < n →
  μ.IsHaarMeasure → μ₁.IsHaarMeasure → ∃ c : NNReal, c ≠ 0 ∧ ∀ j D₁, IsNormOneFundamentalDomain j μ₁ D₁ → ∃ D, IsRationalFundamentalDomain j μ D ∧
    μ.restrict D = c • ((μ₁.restrict D₁).prod volume).map fun p : GG K n × ℝ => scA (aI p.2) * p.1.1
def LittlewoodOddColumnsIdentity : Prop := ∀ (n : ℕ) (α : Fin n → ℂ) (x z : ℂ) (R ρ : ℝ), (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ R) → x ≠ 0 → z ≠ 0 → 0 < ρ → ρ < 1 →
  R * ‖x‖ ≤ ρ → R ^ 2 * ‖z‖ ≤ ρ ^ 2 →
  HasSum (fun μ : {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ SymplecticTransfer.lastZ μ} => SymplecticTransfer.schur μ.1 α * (x ^ (∑ i, μ.1 i - 2 * ev2 μ.1) * z ^ ev2 μ.1))
    ((∏ i, (1 - α i * x)) * lam α z)⁻¹ ∧ ∃ S ≤ (1 - ρ)⁻¹ ^ (n * n + n),
    HasSum (fun μ : {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ SymplecticTransfer.lastZ μ} =>
      ‖SymplecticTransfer.schur μ.1 α‖ * (‖x‖ ^ (∑ i, μ.1 i - 2 * ev2 μ.1) * ‖z‖ ^ ev2 μ.1)) S
def UnramifiedLocalIntegral : Prop := AllJ fun K _ _ a b k σ => ∀ (v : Pl K) (W : GLv (Fin k) v → ℂ) (α : Fin k → ℂ) (c : (Fv K v)ˣ → ℂ) (R ρ : ℝ) (s t x : ℂ),
  0 < a → SymplecticTransfer.Unram v (psi v) → SymplecticTransfer.IsCasselmanShalika (psi v) α W → (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ R) → (∀ y y', c (y * y') = c y * c y') → (∀ y, ‖c y‖ = 1) →
  (∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1) → Sp2 (Fl σ W (SymplecticTransfer.integralVectorIndicator a v) c s t) ∧
  (x = (if a = b then c (SymplecticTransfer.unif v) * (SymplecticTransfer.qv v : ℂ) ^ (-(t + 1 / 2)) else (SymplecticTransfer.qv v : ℂ) ^ (-s)) → 0 < ρ → ρ < 1 → R * ‖x‖ ≤ ρ →
    R ^ 2 * SymplecticTransfer.qv v ^ (-(s + t).re) ≤ ρ ^ 2 → Integrable (Fl σ W (SymplecticTransfer.integralVectorIndicator a v) c s t) (localPairMeasure a b v) ∧
    ∫ p, Fl σ W (SymplecticTransfer.integralVectorIndicator a v) c s t p ∂localPairMeasure a b v =
      ((∏ i, (1 - α i * x)) * lam α (c (SymplecticTransfer.unif v) * (SymplecticTransfer.qv v : ℂ) ^ (-(s + t))))⁻¹ ∧
    1 ≤ ∫ p, ‖Fl σ W (SymplecticTransfer.integralVectorIndicator a v) c s t p‖ ∂localPairMeasure a b v ∧ ∫ p, ‖Fl σ W (SymplecticTransfer.integralVectorIndicator a v) c s t p‖ ∂localPairMeasure a b v ≤ (1 - ρ)⁻¹ ^ (k * k + k))
def FinitePlaceLocalIntegral : Prop := AllJ fun K _ _ a b k σ => ∀ (v : Pl K) (ρ : AutomorphicComparison.Rp (GLv (Fin k) v)) (c : (Fv K v)ˣ → ℂ), 0 < a → IsIrreducibleGeneric₂ ρ (psi v) →
  Continuous c → (∀ y y', c (y * y') = c y * c y') → c 1 = 1 → ∃ (W : GLv (Fin k) v → ℂ) (Φ : (Fin a → Fv K v) → ℂ) (e : ℂ), e ≠ 0 ∧
    W ∈ Wh ρ (psi v) ∧ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace a v ∧ ∀ s t, Integrable (Fl σ W Φ c s t) (localPairMeasure a b v) ∧ ∫ p, Fl σ W Φ c s t p ∂localPairMeasure a b v = e
def Arch : Prop := AllJ fun K _ _ a b k σ => ∀ (ν : Measure (ArchimedeanGL₃ K a)) (ν' : Measure (ArchimedeanGL₃ K b)) (χ : Hecke K) (s₀ t : ℂ), IsSec ν → IsSec ν' →
  ∃ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K k), ∀ f, IsKirillovTestFunction Ω f → (∀ s : ℂ, Integrable (fI σ f χ s t) (ν.prod ν')) ∧
    Differentiable ℂ (fun s : ℂ => ∫ p, fI σ f χ s t p ∂ν.prod ν') ∧ ∫ p, fI σ f χ s₀ t p ∂ν.prod ν' ≠ 0
def EulerProductOnGroupPair : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b : ℕ) (μ : Measure (G K a)) (μ' : Measure (G K b)) DN DN'
  (ν : Measure (ArchimedeanGL₃ K a)) (ν' : Measure (ArchimedeanGL₃ K b)), μ.IsHaarMeasure → μ'.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → IsRationalFundamentalDomain 0 μ' DN' → IsSec ν → IsSec ν' →
  ∃ c : ℝ, 0 < c ∧ ∀ (f : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ℂ) (F : ∀ v : Pl K, GLv (Fin a) v × GLv (Fin b) v → ℂ), Continuous f →
    (∀ u u', IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular u' → ∀ p, f ((u, u') * p) = f p) → (∀ v, Continuous (F v)) →
    (∀ v u u', SymplecticTransfer.UniT u → SymplecticTransfer.UniT u' → ∀ p, F v ((u, u') * p) = F v p) → (∀ᶠ v in cofinite, Sp2 (F v)) →
    Integrable f (ν.prod ν') → (∀ v, Integrable (F v) (localPairMeasure a b v)) → (Summable fun v => (∫ p, ‖F v p‖ ∂localPairMeasure a b v) - 1) →
    Integrable (pairPureTensor f F) ((μ.restrict DN).prod (μ'.restrict DN')) ∧ ∃ e, HasProd (fun v => ∫ p, F v p ∂localPairMeasure a b v) e ∧
      ∫ p, pairPureTensor f F p ∂(μ.restrict DN).prod (μ'.restrict DN') = c * (∫ p, f p ∂ν.prod ν') * e
def Glob : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ) (σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)) (π : Cusp K (Fin (k + 1)))
  (χ : Hecke K), IsInterleaving σ → 0 < b → π.Unitary → IsUnitaryHeckeCharacter₃ χ → ∃ z : ℂ, z.re = 0 ∧ ∀ (μ : Measure (G K (a + 1))) (μ' : Measure (G K b)) DN DN',
  μ.IsHaarMeasure → μ'.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → IsRationalFundamentalDomain 0 μ' DN' → ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K (k + 1)), ∃ f, IsKirillovTestFunction Ω f ∧
  ∀ W (Φ : ∀ v : Pl K, (Fin (a + 1) → Fv K v) → ℂ) (β : ℝ), Adm true π W → AdmΦ Φ → ∃ I : ℂ → ℂ, Differentiable ℂ I ∧
    ∀ s : ℂ, 1 < s.re + b * β / (a + 1) →
      Integrable (pairPureTensor (fI σ f χ s β) fun v => Fl σ (W v) (Φ v) (cL χ v) s β) ((μ.restrict DN).prod (μ'.restrict DN')) →
      I s = (s + b * β / (a + 1) - 1 - z) *
        ∫ p, pairPureTensor (fI σ f χ s β) (fun v => Fl σ (W v) (Φ v) (cL χ v) s β) p ∂(μ.restrict DN).prod (μ'.restrict DN')
def B1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (χ : Hecke K), 2 ≤ n → π.Unitary → IsUnitaryHeckeCharacter₃ χ →
  ∃ (t : ℝ) (S₀ : Finset (Pl K)), ∀ S ⊇ S₀, ∀ α, Sat π S α → ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧ ∀ s : ℂ, x₀ < s.re → ∃ e,
    HasProd (fun v : {v // v ∉ S} => (lam (α v) (cL χ v (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) e ∧
    f s = (if Even n then s - 1 - t * Complex.I else 1) * e
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
open AutomorphicRepresentationsGL RankinSelbergTheory
theorem normOneSplittingModUnipotent_holds : NormOneSplittingModUnipotent := by
  intro K _ _ n μ μ₁ hn hμ hμ₁
  have : NeZero n := ⟨hn.ne'⟩
  have := RankinSelbergTheory.D.haar_split μ₁ (RankinSelbergTheory.D.spl (K := K) (n := n)) fun p q => by
    show scA (aI (p.2 + q.2)) * (p.1.1 * q.1.1) = scA _ * _ * (scA _ * _)
    rw [archimedeanScalarIdele_add, adelicScalar_mul, mul_assoc, mul_assoc, ← mul_assoc p.1.1, ← adelicScalar_comm, mul_assoc]
  obtain ⟨c, c0, rfl⟩ := SymplecticTransfer.haar_eq_smul μ ((μ₁.prod volume).map RankinSelbergTheory.D.spl)
  have e : ∀ p, pj (RankinSelbergTheory.D.spl p : G K n) = p.1 := fun p => congrArg Prod.fst (RankinSelbergTheory.D.spl.left_inv p)
  refine ⟨c, c0, fun j D₁ hD => ⟨pj ⁻¹' D₁, IsFundamentalDomain.preimage_of_equiv hD ⟨continuous_normOneProj.measurable, ?_⟩
    (e := fun γ => ⟨γ.1.1, γ.2⟩) ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : ΓR K n j => x.1) h)), fun γ => ?_⟩
    fun γ x => ?_, ?_⟩⟩
  · rw [Measure.map_smul, Measure.map_map continuous_normOneProj.measurable RankinSelbergTheory.D.spl.measurable, show pj ∘ RankinSelbergTheory.D.spl = Prod.fst from funext e]
    exact Measure.smul_absolutelyContinuous.trans Measure.quasiMeasurePreserving_fst.2
    exact continuous_normOneProj.measurable.aemeasurable
  · obtain ⟨δ, -, h⟩ := γ.2
    exact ⟨⟨⟨γ.1, h ▸ rat_mem δ⟩, γ.2⟩, rfl⟩
  · exact (normOneProj_mul _ _).trans (by rw [normOneProj_coe]; rfl)
  · rw [Measure.restrict_smul, RankinSelbergTheory.D.spl.measurableEmbedding.restrict_map, Measure.restrict_prod_eq_prod_univ]
    congr 3; ext p; simp [e]
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics RankinSelbergTheory.IntegralFactorisation
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {a b : ℕ} {E : Type} [RCLike E]
abbrev Mx (a b : ℕ) := (Fin a → ℤ) × (Fin b → ℤ)
abbrev FiniteAdelicGLPair (K : Type) [Field K] [NumberField K] (a b : ℕ) := GL (Fin a) (FiniteAdeles₄ K) × GL (Fin b) (FiniteAdeles₄ K)
abbrev LocalPairFunctionFamily (K : Type) [Field K] [NumberField K] (a b : ℕ) (E : Type) := ∀ v : Pl K, GLv (Fin a) v × GLv (Fin b) v → E
def pairProductFunction (F : LocalPairFunctionFamily K a b E) (y : FiniteAdelicGLPair K a b) : E := ∏ᶠ v, F v (cp v y.1, cp v y.2)
def IsSphericalPairOutside (S : Finset (Pl K)) (F : LocalPairFunctionFamily K a b E) : Prop :=
  ∀ v ∉ S, F v 1 = 1 ∧ ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b), ∀ p, F v (p * (x, y)) = F v p
variable {S : Finset (Pl K)} {F : LocalPairFunctionFamily K a b E}
theorem IsSphericalPairOutside.one (h : IsSphericalPairOutside S F) {v} (hv : v ∉ S) {x y} (hx : x ∈ IntegralGLSubgroup v (Fin a)) (hy : y ∈ IntegralGLSubgroup v (Fin b)) :
    F v (x, y) = 1 := by
  have := (h v hv).2 x hx y hy 1
  rw [one_mul] at this
  exact this.trans (h v hv).1
theorem IsSphericalPairOutside.norm (h : IsSphericalPairOutside S F) : IsSphericalPairOutside S fun v g => ‖F v g‖ := fun v hv =>
  ⟨by simp [(h v hv).1], fun x hx y hy p => by simp only [(h v hv).2 x hx y hy p]⟩
theorem pairProductFunction_eq_prod_of_integral {T : Finset (Pl K)} (h : IsSphericalPairOutside S F) (hST : S ⊆ T) {y : FiniteAdelicGLPair K a b}
    (hy : ∀ v ∉ T, cp v y.1 ∈ IntegralGLSubgroup v (Fin a) ∧ cp v y.2 ∈ IntegralGLSubgroup v (Fin b)) :
    pairProductFunction F y = ∏ v ∈ T, F v (cp v y.1, cp v y.2) :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    by_contra hc
    exact hv (h.one (fun h' => hc (hST h')) (hy v hc).1 (hy v hc).2)
def nonIntegralPlacesPair (y : FiniteAdelicGLPair K a b) : Finset (Pl K) := bad y.1 ∪ bad y.2
theorem mem_integral_of_not_mem_nonIntegralPlacesPair {y : FiniteAdelicGLPair K a b} {v : Pl K} (h : v ∉ nonIntegralPlacesPair y) : cp v y.1 ∈ IntegralGLSubgroup v (Fin a) ∧ cp v y.2 ∈ IntegralGLSubgroup v (Fin b) :=
  ⟨not_bad fun h' => h (Finset.mem_union_left _ h'), not_bad fun h' => h (Finset.mem_union_right _ h')⟩
theorem pairProductFunction_eq_prod_union (h : IsSphericalPairOutside S F) (y : FiniteAdelicGLPair K a b) : pairProductFunction F y = ∏ v ∈ S ∪ nonIntegralPlacesPair y, F v (cp v y.1, cp v y.2) :=
  pairProductFunction_eq_prod_of_integral h Finset.subset_union_left fun v hv => mem_integral_of_not_mem_nonIntegralPlacesPair fun h' => hv (Finset.mem_union_right _ h')
theorem norm_pairProductFunction (h : IsSphericalPairOutside S F) (y : FiniteAdelicGLPair K a b) : ‖pairProductFunction F y‖ = pairProductFunction (fun v g => ‖F v g‖) y := by
  rw [pairProductFunction_eq_prod_union h, pairProductFunction_eq_prod_union h.norm, norm_prod]
theorem continuous_pairProductFunction (h : IsSphericalPairOutside S F) (hc : ∀ v, Continuous (F v)) : Continuous (pairProductFunction F) := continuous_iff_continuousAt.2 fun y0 => by
  set T := S ∪ nonIntegralPlacesPair y0
  have hU : IsOpen {y : FiniteAdelicGLPair K a b | y0.1⁻¹ * y.1 ∈ Kf K (Fin a) ∧ y0.2⁻¹ * y.2 ∈ Kf K (Fin b)} :=
    (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage (continuous_const.mul continuous_fst)).inter
      (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage (continuous_const.mul continuous_snd))
  have e : ∀ y ∈ {y : FiniteAdelicGLPair K a b | y0.1⁻¹ * y.1 ∈ Kf K (Fin a) ∧ y0.2⁻¹ * y.2 ∈ Kf K (Fin b)},
      pairProductFunction F y = ∏ v ∈ T, F v (cp v y.1, cp v y.2) := fun y hy =>
    pairProductFunction_eq_prod_of_integral h Finset.subset_union_left fun v hv => by
      have h2 := mem_integral_of_not_mem_nonIntegralPlacesPair (y := y0) fun h' => hv (Finset.mem_union_right _ h')
      have h1 := AutomorphicRepresentationsGL.Loc.mem_Kf.1 hy.1 v
      have h3 := AutomorphicRepresentationsGL.Loc.mem_Kf.1 hy.2 v
      rw [map_mul, map_inv] at h1 h3
      exact ⟨by simpa using mul_mem h2.1 h1, by simpa using mul_mem h2.2 h3⟩
  have hp : Continuous fun y : FiniteAdelicGLPair K a b => ∏ v ∈ T, F v (cp v y.1, cp v y.2) :=
    continuous_finsetProd _ fun v _ => (hc v).comp (((continuous_localComponent₂ v).comp continuous_fst).prodMk ((continuous_localComponent₂ v).comp continuous_snd))
  refine hp.continuousAt.congr ?_
  filter_upwards [hU.mem_nhds (by simp [one_mem])] with y hy
  exact (e y hy).symm
theorem pairProductFunction_unipotent_mul (hF : ∀ v u u', UniT u → UniT u' → ∀ p, F v ((u, u') * p) = F v p) (u : GL (Fin a) (FiniteAdeles₄ K))
    (u' : GL (Fin b) (FiniteAdeles₄ K)) (hu : UniT u) (hu' : UniT u') (y : FiniteAdelicGLPair K a b) : pairProductFunction F ((u, u') * y) = pairProductFunction F y :=
  finprod_congr fun v => by
    have := hF v _ _ (RankinSelbergTheory.Eu.unitriangular_iff_forall_component.1 hu v) (RankinSelbergTheory.Eu.unitriangular_iff_forall_component.1 hu' v) (cp v y.1, cp v y.2)
    simpa [pairProductFunction] using this
abbrev mK (v : Pl K) (a b : ℕ) : Measure (IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b)) :=
  (normalizedHaar (IntegralGLSubgroup v (Fin a)) univ).prod (normalizedHaar (IntegralGLSubgroup v (Fin b)) univ)
abbrev compactPairHaarMeasure (K : Type) [Field K] [NumberField K] (a b : ℕ) : Measure (Kf K (Fin a) × Kf K (Fin b)) :=
  (normalizedHaar (Kf K (Fin a)) univ).prod (normalizedHaar (Kf K (Fin b)) univ)
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) pK (v : Pl K) (n : ℕ) : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) := haarN_univ_prob
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) pKf (K : Type) [Field K] [NumberField K] (n : ℕ) : IsProbabilityMeasure (normalizedHaar (Kf K (Fin n)) univ) := haarN_univ_prob
instance (priority := high) fK (v : Pl K) (n : ℕ) : IsFiniteMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) :=
  ⟨(pK v n).measure_univ ▸ ENNReal.one_lt_top⟩
instance (priority := high) fKf (K : Type) [Field K] [NumberField K] (n : ℕ) : IsFiniteMeasure (normalizedHaar (Kf K (Fin n)) univ) :=
  ⟨(pKf K n).measure_univ ▸ ENNReal.one_lt_top⟩
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) sK (v : Pl K) (n : ℕ) : SFinite (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) sKf (K : Type) [Field K] [NumberField K] (n : ℕ) : SFinite (normalizedHaar (Kf K (Fin n)) univ) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) lK (v : Pl K) (n : ℕ) : IsLocallyFiniteMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) := inferInstance
instance pmK (v : Pl K) (a b : ℕ) : IsProbabilityMeasure (mK v a b) := Measure.prod.instIsProbabilityMeasure _ _
instance isProbabilityMeasure_maximal_compact (K : Type) [Field K] [NumberField K] (a b : ℕ) : IsProbabilityMeasure (compactPairHaarMeasure K a b) :=
  Measure.prod.instIsProbabilityMeasure _ _
instance cmK (v : Pl K) (a b : ℕ) : IsFiniteMeasureOnCompacts (mK v a b) := ⟨fun _ _ => measure_lt_top _ _⟩
instance cmKf (K : Type) [Field K] [NumberField K] (a b : ℕ) : IsFiniteMeasureOnCompacts (compactPairHaarMeasure K a b) :=
  ⟨fun _ _ => measure_lt_top _ _⟩
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) oK (v : Pl K) (a b : ℕ) : OpensMeasurableSpace (IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b)) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) oKf (K : Type) [Field K] [NumberField K] (a b : ℕ) : OpensMeasurableSpace (Kf K (Fin a) × Kf K (Fin b)) :=
  inferInstance
def TorusPairTerm (F : LocalPairFunctionFamily K a b E) (v : Pl K) (m : Mx a b) : E :=
  (((δnh v m.1 ^ 2)⁻¹ * (δnh v m.2 ^ 2)⁻¹ : ℝ)) • ∫ k, F v (tμ a v m.1 * k.1.1, tμ b v m.2 * k.2.1) ∂mK v a b
theorem torusPairTerm_zero (h : IsSphericalPairOutside S F) {v} (hv : v ∉ S) : TorusPairTerm F v 0 = 1 := by
  simp only [TorusPairTerm, Prod.fst_zero, Prod.snd_zero, δnh_zero, tμ_zero, one_mul, one_pow, inv_one, one_smul]
  rw [integral_congr_ae (.of_forall fun k => h.one hv k.1.2 k.2.2)]
  simp
theorem kf2 (T : Finset (Pl K)) (H : ∀ v : Pl K, GL (Fin a) (Fv K v) × GL (Fin b) (Fv K v) → E) (hH : ∀ v, Continuous (H v)) :
    ∫ k, ∏ v ∈ T, H v (cp v k.1.1, cp v k.2.1) ∂compactPairHaarMeasure K a b = ∏ v ∈ T, ∫ k, H v (k.1.1, k.2.1) ∂mK v a b := by
  have c1 : Continuous fun k : Kf K (Fin a) × Kf K (Fin b) => ∏ v ∈ T, H v (cp v k.1.1, cp v k.2.1) :=
    continuous_finsetProd _ fun v _ => (hH v).comp
      (((continuous_localComponent₂ v).comp (continuous_subtype_val.comp continuous_fst)).prodMk ((continuous_localComponent₂ v).comp (continuous_subtype_val.comp continuous_snd)))
  rw [integral_prod _ (int_cpt c1)]
  have inner : ∀ k : Kf K (Fin a), ∫ k', ∏ v ∈ T, H v (cp v k.1, cp v k'.1) ∂normalizedHaar (Kf K (Fin b)) univ =
      ∏ v ∈ T, ∫ y, H v (cp v k.1, y.1) ∂normalizedHaar (IntegralGLSubgroup v (Fin b)) univ := fun k =>
    RankinSelbergTheory.Eu.kf_int T (fun v y => H v (cp v k.1, y)) fun v => (hH v).comp (continuous_const.prodMk continuous_id)
  simp only [inner]
  have gc : ∀ v, Continuous fun x : GL (Fin a) (Fv K v) => ∫ y, H v (x, y.1) ∂normalizedHaar (IntegralGLSubgroup v (Fin b)) univ := fun v => by
    have i1 : SecondCountableTopology (GL (Fin a) (Fv K v)) := SymplecticTransfer.glSecondCountable
    have i2 : LocallyCompactSpace (GL (Fin a) (Fv K v)) := inferInstance
    have := continuous_parametric_integral_of_continuous (μ := normalizedHaar (IntegralGLSubgroup v (Fin b)) univ)
      (f := fun (x : GL (Fin a) (Fv K v)) (y : IntegralGLSubgroup v (Fin b)) => H v (x, y.1))
      ((hH v).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) (s := univ) isCompact_univ
    simpa using this
  rw [RankinSelbergTheory.Eu.kf_int T (fun v x => ∫ y, H v (x, y.1) ∂normalizedHaar (IntegralGLSubgroup v (Fin b)) univ) gc]
  refine Finset.prod_congr rfl fun v _ => (integral_prod (fun k : IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b) => H v (k.1.1, k.2.1)) (int_cpt ((hH v).comp ?_))).symm
  exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
def pr1 (z : Pl K →₀ Mx a b) : RankinSelbergTheory.Eu.IwasawaCellIndex K a := z.mapRange Prod.fst rfl
def pr2 (z : Pl K →₀ Mx a b) : RankinSelbergTheory.Eu.IwasawaCellIndex K b := z.mapRange Prod.snd rfl
theorem finsuppFst_apply (z : Pl K →₀ Mx a b) (v) : pr1 z v = (z v).1 := rfl
theorem finsuppSnd_apply (z : Pl K →₀ Mx a b) (v) : pr2 z v = (z v).2 := rfl
theorem toReal_dA_eq_prod {n : ℕ} {x : RankinSelbergTheory.Eu.IwasawaCellIndex K n} {T : Finset (Pl K)} (hT : x.support ⊆ T) :
    (RankinSelbergTheory.Eu.dA x).toReal = ∏ v ∈ T, (δnh v (x v) ^ 2)⁻¹ := by
  rw [RankinSelbergTheory.Eu.dA, ENNReal.toReal_ofReal (inv_nonneg.2 (RankinSelbergTheory.Eu.wt_pos x).le), RankinSelbergTheory.Eu.wt, ← Finset.prod_inv_distrib]
  exact Finset.prod_subset hT fun v _ hv => by
    rw [Finsupp.notMem_support_iff.1 hv, δnh_zero]; simp
theorem integral_torusCell_eq_finprod_torusPairTerm (h : IsSphericalPairOutside S F) (hc : ∀ v, Continuous (F v)) (z : Pl K →₀ Mx a b) :
    (RankinSelbergTheory.Eu.dA (pr1 z) * RankinSelbergTheory.Eu.dA (pr2 z)).toReal • ∫ k, pairProductFunction F (RankinSelbergTheory.Eu.tA (pr1 z) * k.1.1, RankinSelbergTheory.Eu.tA (pr2 z) * k.2.1) ∂compactPairHaarMeasure K a b =
      ∏ᶠ v, TorusPairTerm F v (z v) := by
  set T := S ∪ z.support
  have hz : ∀ v ∉ T, z v = 0 := fun v hv => Finsupp.notMem_support_iff.1 fun h' => hv (Finset.mem_union_right _ h')
  have e1 : ∀ k : Kf K (Fin a) × Kf K (Fin b), pairProductFunction F (RankinSelbergTheory.Eu.tA (pr1 z) * k.1.1, RankinSelbergTheory.Eu.tA (pr2 z) * k.2.1) =
      ∏ v ∈ T, F v (tμ a v (z v).1 * cp v k.1.1, tμ b v (z v).2 * cp v k.2.1) := fun k => by
    rw [pairProductFunction_eq_prod_of_integral h Finset.subset_union_left (fun v hv => ?_)]
    · exact Finset.prod_congr rfl fun v _ => by simp only [map_mul, RankinSelbergTheory.Eu.cp_tA_eq_torus_element, finsuppFst_apply, finsuppSnd_apply]
    · simp only [map_mul, RankinSelbergTheory.Eu.cp_tA_eq_torus_element, finsuppFst_apply, finsuppSnd_apply, hz v hv, Prod.fst_zero, Prod.snd_zero, tμ_zero, one_mul]
      exact ⟨AutomorphicRepresentationsGL.Loc.mem_Kf.1 k.1.2 v, AutomorphicRepresentationsGL.Loc.mem_Kf.1 k.2.2 v⟩
  simp_rw [e1]
  rw [kf2 T (fun v p => F v (tμ a v (z v).1 * p.1, tμ b v (z v).2 * p.2)) (fun v => (hc v).comp
      ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))),
    SymplecticTransfer.AbstractUnfolding.fp_eq (T := S) (fun v hv => torusPairTerm_zero h hv) Finset.subset_union_left Finset.subset_union_right]
  simp only [TorusPairTerm, Algebra.smul_def, Finset.prod_mul_distrib]
  rw [← map_prod]
  congr 2
  have s1 : (pr1 z).support ⊆ T := fun v hv => Finset.mem_union_right _ (Finsupp.mem_support_iff.2 fun e => by
    exact (Finsupp.mem_support_iff.1 hv) (by rw [finsuppFst_apply, e]; rfl))
  have s2 : (pr2 z).support ⊆ T := fun v hv => Finset.mem_union_right _ (Finsupp.mem_support_iff.2 fun e => by
    exact (Finsupp.mem_support_iff.1 hv) (by rw [finsuppSnd_apply, e]; rfl))
  rw [ENNReal.toReal_mul, toReal_dA_eq_prod s1, toReal_dA_eq_prod s2, Finset.prod_mul_distrib]
  rfl
abbrev TorusPairNormTerm (F : LocalPairFunctionFamily K a b ℂ) (v : Pl K) (m : Mx a b) : ℝ := TorusPairTerm (fun v g => ‖F v g‖) v m
theorem torusPairNormTerm_nonneg (F : LocalPairFunctionFamily K a b ℂ) (v : Pl K) (m : Mx a b) : 0 ≤ TorusPairNormTerm F v m :=
  smul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (inv_nonneg.2 (sq_nonneg _))) (integral_nonneg fun k => norm_nonneg _)
theorem cellE2 {F : LocalPairFunctionFamily K a b ℂ} (h : IsSphericalPairOutside S F) (hc : ∀ v, Continuous (F v)) (z : Pl K →₀ Mx a b) :
    RankinSelbergTheory.Eu.dA (pr1 z) * RankinSelbergTheory.Eu.dA (pr2 z) * ∫⁻ k, ‖pairProductFunction F (RankinSelbergTheory.Eu.tA (pr1 z) * k.1.1, RankinSelbergTheory.Eu.tA (pr2 z) * k.2.1)‖ₑ ∂compactPairHaarMeasure K a b =
      ENNReal.ofReal (∏ᶠ v, TorusPairNormTerm F v (z v)) := by
  have hcn : ∀ v, Continuous fun g => ‖F v g‖ := fun v => (hc v).norm
  have hk : Continuous fun k : Kf K (Fin a) × Kf K (Fin b) =>
      pairProductFunction (fun v g => ‖F v g‖) (RankinSelbergTheory.Eu.tA (pr1 z) * k.1.1, RankinSelbergTheory.Eu.tA (pr2 z) * k.2.1) :=
    (continuous_pairProductFunction h.norm hcn).comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  rw [← integral_torusCell_eq_finprod_torusPairTerm h.norm hcn z, smul_eq_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp [RankinSelbergTheory.Eu.dA]) (by simp [RankinSelbergTheory.Eu.dA])),
    ofReal_integral_eq_lintegral_ofReal (int_cpt hk) (.of_forall fun k => by
      show 0 ≤ pairProductFunction (fun v g => ‖F v g‖) (RankinSelbergTheory.Eu.tA (pr1 z) * k.1.1, RankinSelbergTheory.Eu.tA (pr2 z) * k.2.1)
      rw [← norm_pairProductFunction h]; exact norm_nonneg _)]
  congr 1
  exact lintegral_congr fun k => by rw [← norm_pairProductFunction h, ofReal_norm_eq_enorm]
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics RankinSelbergTheory.IntegralFactorisation
open AutomorphicComparison (GLv)
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) bG {K : Type} [Field K] [NumberField K] (v : Pl K) (a b : ℕ) : BorelSpace (GLv (Fin a) v × GLv (Fin b) v) := by
  have i1 : SecondCountableTopology (GLv (Fin a) v) := SymplecticTransfer.glSecondCountable
  have i2 : SecondCountableTopology (GLv (Fin b) v) := SymplecticTransfer.glSecondCountable
  infer_instance
instance (priority := high) oG {K : Type} [Field K] [NumberField K] (v : Pl K) (a b : ℕ) : OpensMeasurableSpace (GLv (Fin a) v × GLv (Fin b) v) :=
  BorelSpace.opensMeasurable
section gen
variable {X Y A B ι κ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] [Countable κ]
theorem sum_form (P : Measure A) (P' : Measure B) [IsFiniteMeasure P] [IsFiniteMeasure P'] (φ : ι → A → X) (φ' : κ → B → Y)
    (hφ : ∀ i, Measurable (φ i)) (hφ' : ∀ j, Measurable (φ' j)) (w : ι → ℝ≥0∞) (w' : κ → ℝ≥0∞) (hw' : ∀ j, w' j ≠ ⊤) :
    (Measure.sum fun i => w i • P.map (φ i)).prod (Measure.sum fun j => w' j • P'.map (φ' j)) =
      Measure.sum fun p : ι × κ => (w p.1 * w' p.2) • (P.prod P').map fun z => (φ p.1 z.1, φ' p.2 z.2) := by
  have : ∀ j, SFinite (w' j • P'.map (φ' j)) := fun j => by
    have : IsFiniteMeasure (w' j • P'.map (φ' j)) := Measure.smul_finite _ (hw' j)
    infer_instance
  rw [Measure.prod_sum]
  refine congrArg Measure.sum (funext fun p => ?_)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_prod_map _ _ (hφ _) (hφ' _), smul_smul]
  rfl
end gen
variable {K : Type} [Field K] [NumberField K] {a b : ℕ}
def eZ : (Pl K →₀ Mx a b) ≃ RankinSelbergTheory.Eu.IwasawaCellIndex K a × RankinSelbergTheory.Eu.IwasawaCellIndex K b where
  toFun z := (pr1 z, pr2 z)
  invFun p := Finsupp.zipWith Prod.mk rfl p.1 p.2
  left_inv z := Finsupp.ext fun v => by simp [finsuppFst_apply, finsuppSnd_apply]
  right_inv p := Prod.ext (Finsupp.ext fun v => by simp [finsuppFst_apply]) (Finsupp.ext fun v => by simp [finsuppSnd_apply])
variable (K a b) in
abbrev rho : Measure (FiniteAdelicGLPair K a b) := (mf K a).prod (mf K b)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem mt2 (z : Pl K →₀ Mx a b) : Measurable fun k : Kf K (Fin a) × Kf K (Fin b) =>
    ((RankinSelbergTheory.Eu.tA (pr1 z) * k.1.1, RankinSelbergTheory.Eu.tA (pr2 z) * k.2.1) : FiniteAdelicGLPair K a b) :=
  ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).measurable
theorem rho_eq : rho K a b = Measure.sum fun z : Pl K →₀ Mx a b => (RankinSelbergTheory.Eu.dA (pr1 z) * RankinSelbergTheory.Eu.dA (pr2 z)) •
    (compactPairHaarMeasure K a b).map fun k => ((RankinSelbergTheory.Eu.tA (pr1 z) * k.1.1, RankinSelbergTheory.Eu.tA (pr2 z) * k.2.1) : FiniteAdelicGLPair K a b) := by
  rw [rho, mf, mf, sum_form _ _ _ _ RankinSelbergTheory.IntegralFactorisation.mt RankinSelbergTheory.IntegralFactorisation.mt _ _ fun j => by simp [RankinSelbergTheory.Eu.dA], ← Measure.sum_comp_equiv (eZ (K := K) (a := a) (b := b))]
  rfl
theorem mN_eq_sum_map_haarN (n : ℕ) (v : Pl K) : LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v = Measure.sum fun m : Fin n → ℤ =>
    ENNReal.ofReal (δnh v m ^ 2)⁻¹ • (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ).map fun k => tμ n v m * k.1 := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.mN]
  refine congrArg Measure.sum (funext fun m => ?_)
  ext s hs
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def]
  rfl
theorem mNp (v : Pl K) : localPairMeasure a b v = Measure.sum fun m : Mx a b =>
    (ENNReal.ofReal (δnh v m.1 ^ 2)⁻¹ * ENNReal.ofReal (δnh v m.2 ^ 2)⁻¹) • (mK v a b).map
      fun k => (tμ a v m.1 * k.1.1, tμ b v m.2 * k.2.1) := by
  rw [localPairMeasure, mN_eq_sum_map_haarN, mN_eq_sum_map_haarN, sum_form _ _ _ _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.mt) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mt) _ _ fun j => ENNReal.ofReal_ne_top]
theorem mk2 (v : Pl K) (m : Mx a b) : Measurable fun k : IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b) =>
    ((tμ a v m.1 * k.1.1, tμ b v m.2 * k.2.1) : GLv (Fin a) v × GLv (Fin b) v) :=
  ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).measurable
variable {F : LocalPairFunctionFamily K a b ℂ}
theorem w_nn (v : Pl K) (m : Mx a b) : 0 ≤ (δnh v m.1 ^ 2)⁻¹ * (δnh v m.2 ^ 2)⁻¹ :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (inv_nonneg.2 (sq_nonneg _))
theorem ofReal_torusPairNormTerm_eq_lintegral (hc : ∀ v, Continuous (F v)) (v : Pl K) (m : Mx a b) : ENNReal.ofReal (TorusPairNormTerm F v m) =
    ENNReal.ofReal (δnh v m.1 ^ 2)⁻¹ * ENNReal.ofReal (δnh v m.2 ^ 2)⁻¹ *
      ∫⁻ k, ‖F v (tμ a v m.1 * k.1.1, tμ b v m.2 * k.2.1)‖ₑ ∂mK v a b := by
  rw [TorusPairNormTerm, TorusPairTerm, smul_eq_mul, ENNReal.ofReal_mul (w_nn v m), ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal (f := fun k : IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b) => ‖F v (tμ a v m.1 * k.1.1, tμ b v m.2 * k.2.1)‖)
      (int_cpt ((hc v).comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).norm)
      (.of_forall fun k => norm_nonneg _)]
  congr 1
  exact lintegral_congr fun k => ofReal_norm_eq_enorm _
theorem lintegral_enorm_eq_tsum_torusPairNormTerm (hc : ∀ v, Continuous (F v)) (v : Pl K) :
    ∫⁻ g, ‖F v g‖ₑ ∂localPairMeasure a b v = ∑' m, ENNReal.ofReal (TorusPairNormTerm F v m) := by
  rw [mNp, lintegral_sum_measure]
  refine tsum_congr fun m => ?_
  rw [ofReal_torusPairNormTerm_eq_lintegral hc, lintegral_smul_measure, lintegral_map (hc v).measurable.enorm (mk2 v m)]
  rfl
theorem integrable_iff_summable_torusPairNormTerm (hc : ∀ v, Continuous (F v)) (v : Pl K) :
    Integrable (F v) (localPairMeasure a b v) ↔ Summable (TorusPairNormTerm F v) := by
  rw [summable_iff_tsum_ofReal_ne_top fun m => torusPairNormTerm_nonneg F v m, ← lintegral_enorm_eq_tsum_torusPairNormTerm hc v]
  exact ⟨fun h => h.2.ne, fun h => ⟨(hc v).aestronglyMeasurable, h.lt_top⟩⟩
theorem norm_int2 (hc : ∀ v, Continuous (F v)) (v : Pl K) (hi : Integrable (F v) (localPairMeasure a b v)) :
    ∫ g, ‖F v g‖ ∂localPairMeasure a b v = ∑' m, TorusPairNormTerm F v m := by
  rw [integral_norm_eq_lintegral_enorm (hc v).aestronglyMeasurable, lintegral_enorm_eq_tsum_torusPairNormTerm hc v,
    ← ENNReal.ofReal_tsum_of_nonneg (fun m => torusPairNormTerm_nonneg F v m) ((integrable_iff_summable_torusPairNormTerm hc v).1 hi),
    ENNReal.toReal_ofReal (tsum_nonneg fun m => torusPairNormTerm_nonneg F v m)]
theorem int2 (hc : ∀ v, Continuous (F v)) (v : Pl K) (hi : Integrable (F v) (localPairMeasure a b v)) :
    ∫ g, F v g ∂localPairMeasure a b v = ∑' m, TorusPairTerm F v m := by
  rw [mNp] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun m => ?_
  rw [integral_smul_measure, integral_map (mk2 v m).aemeasurable (hc v).aestronglyMeasurable, TorusPairTerm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg _)), ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg _))]
theorem summable_torusPairTerm (v : Pl K) (hs : Summable (TorusPairNormTerm F v)) : Summable (TorusPairTerm F v) :=
  Summable.of_norm_bounded hs fun m => by
    rw [TorusPairNormTerm, TorusPairTerm, TorusPairTerm, norm_smul, smul_eq_mul, Real.norm_of_nonneg (w_nn v m)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (w_nn v m)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem lintΦ {S : Finset (Pl K)} (h : IsSphericalPairOutside S F) (hc : ∀ v, Continuous (F v)) :
    ∫⁻ y, ‖pairProductFunction F y‖ₑ ∂rho K a b = ∑' z : Pl K →₀ Mx a b, ENNReal.ofReal (∏ᶠ v, TorusPairNormTerm F v (z v)) := by
  rw [rho_eq, lintegral_sum_measure]
  refine tsum_congr fun z => ?_
  rw [lintegral_smul_measure, lintegral_map (continuous_pairProductFunction h hc).measurable.enorm (mt2 z)]
  exact cellE2 h hc z
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem hasSumΦ {S : Finset (Pl K)} (h : IsSphericalPairOutside S F) (hc : ∀ v, Continuous (F v)) (hi : Integrable (pairProductFunction F) (rho K a b)) :
    HasSum (fun z : Pl K →₀ Mx a b => ∏ᶠ v, TorusPairTerm F v (z v)) (∫ y, pairProductFunction F y ∂rho K a b) := by
  rw [rho_eq] at hi ⊢
  refine (hasSum_integral_measure hi).congr_fun fun z => ?_
  rw [integral_smul_measure, integral_map (mt2 z).aemeasurable (continuous_pairProductFunction h hc).aestronglyMeasurable]
  exact (integral_torusCell_eq_finprod_torusPairTerm h hc z).symm
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics RankinSelbergTheory.IntegralFactorisation
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {a b n : ℕ}
theorem sFinite_mf (K : Type) [Field K] [NumberField K] (n : ℕ) : SFinite (mf K n) := by
  have : ∀ x : RankinSelbergTheory.Eu.IwasawaCellIndex K n, SFinite (RankinSelbergTheory.Eu.dA x • (normalizedHaar (Kf K (Fin n)) univ).map fun k => RankinSelbergTheory.Eu.tA x * k.1) := fun x => by
    have : IsFiniteMeasure (RankinSelbergTheory.Eu.dA x • (normalizedHaar (Kf K (Fin n)) univ).map fun k => RankinSelbergTheory.Eu.tA x * k.1) :=
      Measure.smul_finite _ (by simp [RankinSelbergTheory.Eu.dA])
    infer_instance
  rw [mf]
  infer_instance
theorem lintegral_infinite_mul_finite_eq_mul (μ : Measure (RankinSelbergTheory.G K n)) (DN : Set (RankinSelbergTheory.G K n)) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) (hμ : μ.IsHaarMeasure)
    (hD : RankinSelbergTheory.IsRationalFundamentalDomain 0 μ DN) (hν : RankinSelbergTheory.IsSec ν) : ∃ c0 : ℝ≥0∞, c0 ≠ 0 ∧ c0 ≠ ⊤ ∧ ∀ (P : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ≥0∞) (Q : GL (Fin n) (FiniteAdeles₄ K) → ℝ≥0∞),
      Measurable P → Measurable Q → (∀ u, IsArchimedeanUnitriangular u → ∀ x, P (u * x) = P x) → (∀ u, UniT u → ∀ y, Q (u * y) = Q y) →
        ∫⁻ g in DN, P g.1 * Q g.2 ∂μ = c0 * (∫⁻ x, P x ∂ν) * ∫⁻ y, Q y ∂mf K n := by
  obtain ⟨c0, h0, h1, H⟩ := RankinSelbergTheory.Eu.mid K n μ DN ν hμ hD hν
  refine ⟨c0, h0, h1, fun P Q hP hQ hPN hQN => ?_⟩
  have m1 : Measurable fun g : RankinSelbergTheory.G K n => P g.1 * Q g.2 :=
    (hP.comp continuous_fst.measurable).mul (hQ.comp continuous_snd.measurable)
  rw [H _ m1 fun u hu g => by
    simp only [Prod.fst_mul, Prod.snd_mul, hPN _ (inN_fst_of_uniT_jG hu), hQN _ (uniT_snd_of_uniT_jG hu)]]
  have mq : ∀ x : RankinSelbergTheory.Eu.IwasawaCellIndex K n, Measurable fun k : Kf K (Fin n) => Q (RankinSelbergTheory.Eu.tA x * k.1) := fun x => hQ.comp (mt x)
  simp_rw [lintegral_const_mul _ (mq _), mul_left_comm (RankinSelbergTheory.Eu.dA _), ENNReal.tsum_mul_left]
  rw [lintegral_mul_const _ hP, lintegral_mf_eq_tsum hQ, mul_assoc]
theorem one_mem_infiniteUnipotent : IsArchimedeanUnitriangular (1 : RankinSelbergTheory.ArchimedeanGL₃ K n) := ⟨fun w => UniT.one, fun w => UniT.one⟩
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem lintegral_pair_infinite_mul_finite {μ : Measure (RankinSelbergTheory.G K a)} {μ' : Measure (RankinSelbergTheory.G K b)} {DN DN'} {ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K a)} {ν' : Measure (RankinSelbergTheory.ArchimedeanGL₃ K b)}
    {c c' : ℝ≥0∞} [SFinite ν] [SFinite ν'] [SFinite (μ'.restrict DN')]
    (H : ∀ (P : RankinSelbergTheory.ArchimedeanGL₃ K a → ℝ≥0∞) (Q : GL (Fin a) (FiniteAdeles₄ K) → ℝ≥0∞),
      Measurable P → Measurable Q → (∀ u, IsArchimedeanUnitriangular u → ∀ x, P (u * x) = P x) → (∀ u, UniT u → ∀ y, Q (u * y) = Q y) →
        ∫⁻ g in DN, P g.1 * Q g.2 ∂μ = c * (∫⁻ x, P x ∂ν) * ∫⁻ y, Q y ∂mf K a)
    (H' : ∀ (P : RankinSelbergTheory.ArchimedeanGL₃ K b → ℝ≥0∞) (Q : GL (Fin b) (FiniteAdeles₄ K) → ℝ≥0∞),
      Measurable P → Measurable Q → (∀ u, IsArchimedeanUnitriangular u → ∀ x, P (u * x) = P x) → (∀ u, UniT u → ∀ y, Q (u * y) = Q y) →
        ∫⁻ g in DN', P g.1 * Q g.2 ∂μ' = c' * (∫⁻ x, P x ∂ν') * ∫⁻ y, Q y ∂mf K b)
    (P : RankinSelbergTheory.ArchimedeanGL₃ K a × RankinSelbergTheory.ArchimedeanGL₃ K b → ℝ≥0∞) (Q : FiniteAdelicGLPair K a b → ℝ≥0∞) (hP : Measurable P) (hQ : Measurable Q)
    (hPN : ∀ u u', IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular u' → ∀ x, P ((u, u') * x) = P x)
    (hQN : ∀ u u', UniT u → UniT u' → ∀ y, Q ((u, u') * y) = Q y) :
    ∫⁻ z, P (z.1.1, z.2.1) * Q (z.1.2, z.2.2) ∂(μ.restrict DN).prod (μ'.restrict DN') =
      c * c' * (∫⁻ x, P x ∂ν.prod ν') * ∫⁻ y, Q y ∂rho K a b := by
  have := sFinite_mf K b
  have mz : Measurable fun z : RankinSelbergTheory.G K a × RankinSelbergTheory.G K b => P (z.1.1, z.2.1) * Q (z.1.2, z.2.2) :=
    (hP.comp (((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).measurable)).mul
      (hQ.comp (((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).measurable))
  rw [lintegral_prod _ mz.aemeasurable]
  have inner : ∀ g : RankinSelbergTheory.G K a, ∫⁻ g', P (g.1, g'.1) * Q (g.2, g'.2) ∂μ'.restrict DN' =
      c' * (∫⁻ x', P (g.1, x') ∂ν') * ∫⁻ y', Q (g.2, y') ∂mf K b := fun g =>
    H' (fun x' => P (g.1, x')) (fun y' => Q (g.2, y')) (hP.comp measurable_prodMk_left) (hQ.comp measurable_prodMk_left)
      (fun u hu x => by simpa using hPN 1 u one_mem_infiniteUnipotent hu (g.1, x)) (fun u hu y => by simpa using hQN 1 u UniT.one hu (g.2, y))
  simp only [inner, mul_assoc c']
  have mA : Measurable fun x => ∫⁻ x', P (x, x') ∂ν' := hP.lintegral_prod_right'
  have mB : Measurable fun y => ∫⁻ y', Q (y, y') ∂mf K b := hQ.lintegral_prod_right'
  have mAB : Measurable fun g : RankinSelbergTheory.G K a => (∫⁻ x', P (g.1, x') ∂ν') * ∫⁻ y', Q (g.2, y') ∂mf K b :=
    (mA.comp continuous_fst.measurable).mul (mB.comp continuous_snd.measurable)
  rw [lintegral_const_mul _ mAB,
    H (fun x => ∫⁻ x', P (x, x') ∂ν') (fun y => ∫⁻ y', Q (y, y') ∂mf K b) mA mB (fun u hu x => lintegral_congr fun x' => by simpa using hPN u 1 hu one_mem_infiniteUnipotent (x, x'))
      (fun u hu y => lintegral_congr fun y' => by simpa using hQN u 1 hu UniT.one (y, y')),
    lintegral_prod P hP.aemeasurable, rho, lintegral_prod Q hQ.aemeasurable]
  ring
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
namespace CyclicBaseChange.BumpFriedbergIntegral
open BumpFriedbergEulerProduct
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics RankinSelbergTheory.IntegralFactorisation
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
theorem splN : NormOneSplittingModUnipotent := BumpFriedbergEulerProduct.normOneSplittingModUnipotent_holds
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem eulerProductOnGroupPair_holds : EulerProductOnGroupPair := by
  intro K _ _ a b μ μ' DN DN' ν ν' hμ hμ' hD hD' hν hν'
  obtain ⟨c1, a1, b1, H1⟩ := lintegral_infinite_mul_finite_eq_mul μ DN ν hμ hD hν
  obtain ⟨c2, a2, b2, H2⟩ := lintegral_infinite_mul_finite_eq_mul μ' DN' ν' hμ' hD' hν'
  have := hν.1
  have := hν'.1
  refine ⟨(c1 * c2).toReal, ENNReal.toReal_pos (mul_ne_zero a1 a2) (ENNReal.mul_ne_top b1 b2),
    fun f F hf hfN hFc hFN hAe hfi hFi hsum => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl K), IsSphericalPairOutside S F := ⟨(Filter.eventually_cofinite.1 hAe).toFinset, fun v hv =>
    (by simpa using hv : Sp2 (F v))⟩
  have hΦ := continuous_pairProductFunction hS hFc
  have hB : ∀ v, Summable (TorusPairNormTerm F v) := fun v => (integrable_iff_summable_torusPairNormTerm hFc v).1 (hFi v)
  obtain ⟨C, hC⟩ := SymplecticTransfer.AbstractUnfolding.prod_bdd (B := fun v => ∑' m, TorusPairNormTerm F v m) (u := fun v => (∑' m, TorusPairNormTerm F v m) - 1)
    (fun v => tsum_nonneg fun m => torusPairNormTerm_nonneg F v m) (hsum.congr fun v => by rw [norm_int2 hFc v (hFi v)])
    (.of_forall fun v => by linarith)
  obtain ⟨hsP, -⟩ := SymplecticTransfer.AbstractUnfolding.finsupp_bd (A := TorusPairNormTerm F) (T := S) (fun v x => torusPairNormTerm_nonneg F v x) hB
    (fun v hv => torusPairTerm_zero hS.norm hv) (fun v => le_rfl) hC
  have fΦ : ∫⁻ y, ‖pairProductFunction F y‖ₑ ∂rho K a b ≠ ⊤ := by
    rw [lintΦ hS hFc]
    exact (summable_iff_tsum_ofReal_ne_top fun z => finprod_nonneg fun v => torusPairNormTerm_nonneg F v _).1 hsP
  have hΦi : Integrable (pairProductFunction F) (rho K a b) := ⟨hΦ.aestronglyMeasurable, fΦ.lt_top⟩
  have Bil := bil (π1 := fun z : RankinSelbergTheory.G K a × RankinSelbergTheory.G K b => (z.1.1, z.2.1)) (π2 := fun z : RankinSelbergTheory.G K a × RankinSelbergTheory.G K b => (z.1.2, z.2.2))
    (m := (μ.restrict DN).prod (μ'.restrict DN')) (ν := ν.prod ν') (ρ := rho K a b) (f := f) (Φ := pairProductFunction F)
    (ENNReal.mul_ne_top b1 b2)
    (fun p q hp hq => lintegral_pair_infinite_mul_finite H1 H2 (fun x => p (f x)) (fun y => q (pairProductFunction F y)) (hp.comp hf.measurable) (hq.comp hΦ.measurable)
      (fun u u' hu hu' x => by simp only [hfN u u' hu hu' x])
      (fun u u' hu hu' y => by simp only [pairProductFunction_unipotent_mul hFN u u' hu hu' y]))
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).aestronglyMeasurable
    (hΦ.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))).aestronglyMeasurable hfi hΦi
  have hsm := hasSumΦ hS hFc hΦi
  have hprod := SymplecticTransfer.AbstractUnfolding.hasProd_finsupp (A := TorusPairTerm F) (T := S) (fun v => summable_torusPairTerm v (hB v))
    (fun v hv => torusPairTerm_zero hS hv) hsm.summable
  refine ⟨Bil.1, ∫ y, pairProductFunction F y ∂rho K a b, ?_, Bil.2⟩
  rw [← hsm.tsum_eq]
  simpa only [int2 hFc _ (hFi _)] using hprod
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk xk_val_eq_xM xM_apply_eq_dite)
variable {a b k : ℕ} {A B : Type} [CommRing A] [CommRing B] (σ : Fin a ⊕ Fin b ≃ Fin k)

theorem blockEmbedding_val (g : GL (Fin a) A) (g' : GL (Fin b) A) :
    (BlockEmbedding σ g g').val = reindex σ σ (fromBlocks g.val 0 0 g'.val) := rfl
theorem blockDiagonal_apply₂ (g : GL (Fin a) A) (g' : GL (Fin b) A) (x y : Fin a ⊕ Fin b) :
    (BlockEmbedding σ g g').val (σ x) (σ y) = fromBlocks g.val 0 0 g'.val x y := by
  simp [blockEmbedding_val]
theorem ext_σ {M N : Matrix (Fin k) (Fin k) A} (h : ∀ x y, M (σ x) (σ y) = N (σ x) (σ y)) : M = N :=
  Matrix.ext fun i j => by simpa using h (σ.symm i) (σ.symm j)
theorem blockDiagonal_mul₂ (g h : GL (Fin a) A) (g' h' : GL (Fin b) A) : BlockEmbedding σ (g * h) (g' * h') = BlockEmbedding σ g g' * BlockEmbedding σ h h' :=
  Units.ext (by
    rw [Units.val_mul, blockEmbedding_val, blockEmbedding_val, blockEmbedding_val, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    simp)
theorem blockDiagonal_one₂ : BlockEmbedding σ (1 : GL (Fin a) A) (1 : GL (Fin b) A) = 1 :=
  Units.ext (ext_σ σ fun x y => by
    rw [blockDiagonal_apply₂]; simp [fromBlocks_one, one_apply])
theorem blockDiagonal_inv (g : GL (Fin a) A) (g' : GL (Fin b) A) : (BlockEmbedding σ g g')⁻¹ = BlockEmbedding σ g⁻¹ g'⁻¹ := Units.ext rfl
theorem det_blockEmbedding (g : GL (Fin a) A) (g' : GL (Fin b) A) : (BlockEmbedding σ g g').val.det = g.val.det * g'.val.det := by
  rw [blockEmbedding_val, det_reindex_self, det_fromBlocks_zero₁₂]
theorem map_blockDiagonal₂ (f : A →+* B) (g : GL (Fin a) A) (g' : GL (Fin b) A) :
    GeneralLinearGroup.map f (BlockEmbedding σ g g') = BlockEmbedding σ (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f g') :=
  Units.ext (ext_σ σ fun x y => by
    rw [blockDiagonal_apply₂]
    show f ((BlockEmbedding σ g g').val (σ x) (σ y)) = _
    rw [blockDiagonal_apply₂]
    rcases x with x | x <;> rcases y with y | y <;> simp)
def ex {α : Type} (x : Fin a → α) (y : Fin b → α) : Fin k → α := fun r => Sum.elim x y (σ.symm r)
theorem ex_l {α : Type} (x : Fin a → α) (y : Fin b → α) (i) : ex σ x y (σ (.inl i)) = x i := by simp [ex]
theorem ex_r {α : Type} (x : Fin a → α) (y : Fin b → α) (j) : ex σ x y (σ (.inr j)) = y j := by simp [ex]
theorem vecMul_blockEmbedding (x : Fin a → A) (y : Fin b → A) (g : GL (Fin a) A) (g' : GL (Fin b) A) :
    ex σ x y ᵥ* (BlockEmbedding σ g g').val = ex σ (x ᵥ* g.val) (y ᵥ* g'.val) := funext fun r => by
  obtain ⟨z, rfl⟩ := σ.surjective r
  rw [vecMul, dotProduct, ← Equiv.sum_comp σ, Fintype.sum_sum_type]
  simp only [ex_l, ex_r, blockDiagonal_apply₂]
  rcases z with z | z <;> simp [ex_l, ex_r, vecMul, dotProduct]
variable {σ}
theorem eA_eq_ex_of_interleaving (h : IsInterleaving σ) : SymplecticTransfer.eA k A = ex σ (SymplecticTransfer.eA a A) 0 := funext fun r => by
  obtain ⟨z, rfl⟩ := σ.surjective r
  rcases z with i | j
  · rw [ex_l]
    have := h.1 i
    have e : (σ (.inl i)).val + 1 = k ↔ i.val + 1 = a := by omega
    simp only [SymplecticTransfer.eA, e]
  · rw [ex_r]
    have := h.2 j
    exact if_neg (by omega)
theorem eA_vecMul_blockDiagonal (h : IsInterleaving σ) (g : GL (Fin a) A) (g' : GL (Fin b) A) :
    SymplecticTransfer.eA k A ᵥ* (BlockEmbedding σ g g').val = fun r => Sum.elim (SymplecticTransfer.eA a A ᵥ* g.val) 0 (σ.symm r) := by
  rw [eA_eq_ex_of_interleaving h, vecMul_blockEmbedding, zero_vecMul]
  rfl
theorem uniT_blockDiagonal (h : IsInterleaving σ) {u : GL (Fin a) A} {u' : GL (Fin b) A} (hu : SymplecticTransfer.UniT u) (hu' : SymplecticTransfer.UniT u') : SymplecticTransfer.UniT (BlockEmbedding σ u u') := fun i j l => by
  obtain ⟨x, rfl⟩ := σ.surjective i
  obtain ⟨y, rfl⟩ := σ.surjective j
  rw [blockDiagonal_apply₂]
  have e : (1 : Matrix (Fin k) (Fin k) A) (σ x) (σ y) = (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) A) x y := by
    simp [one_apply]
  rw [e, ← fromBlocks_one]
  have l' : (σ y).val ≤ (σ x).val := l
  rcases x with x | x <;> rcases y with y | y
  · have := h.1 x; have := h.1 y
    simpa using hu x y (by show y.val ≤ x.val; omega)
  · simp
  · simp
  · have := h.2 x; have := h.2 y
    simpa using hu' x y (by show y.val ≤ x.val; omega)
theorem supA_blockDiagonal_eq_zero (h : IsInterleaving σ) (u : GL (Fin a) A) (u' : GL (Fin b) A) : SymplecticTransfer.supA (BlockEmbedding σ u u').val = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with c
  · have hj := Fin.covBy_iff.1 c
    rw [Nat.covBy_iff_add_one_eq] at hj
    obtain ⟨x, rfl⟩ := σ.surjective i
    obtain ⟨y, rfl⟩ := σ.surjective j
    rw [blockDiagonal_apply₂]
    rcases x with x | x <;> rcases y with y | y
    · have := h.1 x; have := h.1 y; omega
    · simp
    · simp
    · have := h.2 x; have := h.2 y; omega
  · rfl
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk xk_val_eq_xM xM_apply_eq_dite)
theorem size_of_interleaving {a b k : ℕ} {σ : Fin a ⊕ Fin b ≃ Fin k} (h : IsInterleaving σ) : k = a + b ∧ (a = b ∨ a = b + 1) := by
  have hk : k = a + b := by simpa using (Fintype.card_congr σ).symm
  refine ⟨hk, ?_⟩
  have h1 : 0 < a → a ≤ b + 1 := fun ha => by have := h.1 ⟨0, ha⟩; simp at this; omega
  have h2 : 0 < b → b ≤ a := fun hb => by have := h.2 ⟨0, hb⟩; simp at this; omega
  omega
theorem exists_interleaving {a b : ℕ} (h : a = b ∨ a = b + 1) : ∃ σ : Fin a ⊕ Fin b ≃ Fin (a + b), IsInterleaving σ := by
  let f : Fin a ⊕ Fin b → Fin (a + b) := Sum.elim (fun i => ⟨b + 1 + 2 * i.val - a, by have := i.2; omega⟩)
    (fun j => ⟨a + 2 * j.val - b, by have := j.2; omega⟩)
  have hi : Function.Injective f := by
    rintro (x | x) (y | y) e <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at e
    · have := x.2; have := y.2; congr 1; ext; omega
    · have := x.2; have := y.2; omega
    · have := x.2; have := y.2; omega
    · have := x.2; have := y.2; congr 1; ext; omega
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hi, by simp⟩
  refine ⟨Equiv.ofBijective f hb, fun i => ?_, fun j => ?_⟩
  · have := i.2
    show (f (.inl i)).val + _ = _
    simp only [f, Sum.elim_inl]; omega
  · have := j.2
    show (f (.inr j)).val + _ = _
    simp only [f, Sum.elim_inr]; omega
section step
variable {a b k : ℕ} {A : Type} [CommRing A] {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} {σ' : Fin b ⊕ Fin a ≃ Fin k}
def io : Fin b ⊕ Fin a → Fin (a + 1) ⊕ Fin b := Sum.elim .inr fun i => .inl i.castSucc
theorem sumSwapCast_injective : Function.Injective (io : Fin b ⊕ Fin a → Fin (a + 1) ⊕ Fin b) := by
  rintro (x | x) (y | y) e <;> simp [io] at e <;> simp [e]
theorem val_interleaving_sumSwapCast (h : IsInterleaving σ) (h' : IsInterleaving σ') (p) : (σ (io p)).val = (σ' p).val := by
  rcases p with j | i
  · have := h.2 j; have := h'.1 j; simp only [io, Sum.elim_inl]; omega
  · have := h.1 i.castSucc; have := h'.2 i; simp only [io, Sum.elim_inr, Fin.val_castSucc] at *; omega
theorem last_val (h : IsInterleaving σ) : (σ (.inl (Fin.last a))).val = k := by
  have := h.1 (Fin.last a); simp only [Fin.val_last] at this; omega
theorem eq_inl_last_or_exists_io (x : Fin (a + 1) ⊕ Fin b) : x = .inl (Fin.last a) ∨ ∃ p : Fin b ⊕ Fin a, x = io p := by
  rcases x with i | j
  · induction i using Fin.lastCases with
    | last => exact .inl rfl
    | cast i => exact .inr ⟨.inr i, rfl⟩
  · exact .inr ⟨.inl j, rfl⟩
theorem cornerEmbed_interleaving_sumSwapCast (h : IsInterleaving σ) (h' : IsInterleaving σ') (X : Matrix (Fin k) (Fin k) A) (p q) :
    upperLeftEmbedMatrix (k + 1) X (σ (io p)) (σ (io q)) = X (σ' p) (σ' q) := by
  have l : ∀ p, (σ (io p)).val < k := fun p => by rw [val_interleaving_sumSwapCast h h']; exact (σ' p).2
  rw [upperLeftEmbedMatrix_apply, dif_pos ⟨l p, l q⟩]
  congr 1 <;> exact Fin.ext (val_interleaving_sumSwapCast h h' _)
theorem blockDiagonal_emb (h : IsInterleaving σ) (h' : IsInterleaving σ') (g : GL (Fin a) A) (g' : GL (Fin b) A) :
    BlockEmbedding σ (emb a.le_succ g) g' = emb k.le_succ (BlockEmbedding σ' g' g) := Units.ext (ext_σ σ fun x y => by
  rw [blockDiagonal_apply₂]
  show _ = upperLeftEmbedMatrix (k + 1) (BlockEmbedding σ' g' g).val (σ x) (σ y)
  have ne : ∀ p, (σ (.inl (Fin.last a))) ≠ σ (io p) := fun p e => by
    have := congrArg Fin.val e
    rw [last_val h, val_interleaving_sumSwapCast h h'] at this
    exact (σ' p).2.ne this.symm
  have lv : ¬ (σ (.inl (Fin.last a))).val < k := by rw [last_val h]; exact lt_irrefl _
  rcases eq_inl_last_or_exists_io x with rfl | ⟨p, rfl⟩ <;> rcases eq_inl_last_or_exists_io y with rfl | ⟨q, rfl⟩
  · rw [upperLeftEmbedMatrix_apply, dif_neg (fun c => lv c.1)]
    simp [emb_val, upperLeftEmbedMatrix_apply]
  · rw [upperLeftEmbedMatrix_apply, dif_neg (fun c => lv c.1), one_apply_ne (ne q)]
    rcases q with j | i
    · simp [io]
    · simp [io, emb_val, upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]
      exact fun c => absurd c (by have := i.2; omega)
  · rw [upperLeftEmbedMatrix_apply, dif_neg (fun c => lv c.2), one_apply_ne (ne p).symm]
    rcases p with j | i
    · simp [io]
    · simp [io, emb_val, upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]
      exact fun c => absurd c (by have := i.2; omega)
  · rw [cornerEmbed_interleaving_sumSwapCast h h', blockDiagonal_apply₂]
    rcases p with j | i <;> rcases q with j' | i' <;> simp [io, emb_val, upperLeftEmbedMatrix_apply])
theorem blockDiagonal_xk (h : IsInterleaving σ) (h' : IsInterleaving σ') (u : Fin a → A) :
    BlockEmbedding σ (xk a.lt_succ_self u) (1 : GL (Fin b) A) = xk k.lt_succ_self (fun r => Sum.elim 0 u (σ'.symm r)) :=
  Units.ext (ext_σ σ fun x y => by
  rw [blockDiagonal_apply₂]
  show _ = LocalHarmonicAnalysis.MirabolicRankinSelberg.xM k.lt_succ_self _ (σ x) (σ y)
  rw [xM_apply_eq_dite]
  have ne : ∀ p, (σ (.inl (Fin.last a))) ≠ σ (io p) := fun p e => by
    have := congrArg Fin.val e
    rw [last_val h, val_interleaving_sumSwapCast h h'] at this
    exact (σ' p).2.ne this.symm
  have lv : (σ (.inl (Fin.last a))).val = k := last_val h
  have l : ∀ p, (σ (io p)).val < k := fun p => by rw [val_interleaving_sumSwapCast h h']; exact (σ' p).2
  rcases eq_inl_last_or_exists_io x with rfl | ⟨p, rfl⟩ <;> rcases eq_inl_last_or_exists_io y with rfl | ⟨q, rfl⟩
  · rw [dif_neg (fun c => by omega)]
    simp [xk_val_eq_xM, xM_apply_eq_dite]
  · rw [dif_neg (fun c => by have := l q; omega), one_apply_ne (ne q)]
    rcases q with j | i
    · simp [io]
    · simp [io, xk_val_eq_xM, xM_apply_eq_dite, one_apply, Fin.ext_iff]
      exact fun c => absurd c (by have := i.2; omega)
  · rw [dif_pos ⟨l p, lv⟩]
    have e : (⟨(σ (io p)).val, l p⟩ : Fin k) = σ' p := Fin.ext (val_interleaving_sumSwapCast h h' _)
    rw [e]
    rcases p with j | i
    · simp [io]
    · simp [io, xk_val_eq_xM, xM_apply_eq_dite]
  · rw [dif_neg (fun c => by have := l q; omega)]
    have e : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) A) (σ (io p)) (σ (io q)) =
        (1 : Matrix (Fin b ⊕ Fin a) (Fin b ⊕ Fin a) A) p q := by
      simp [one_apply, sumSwapCast_injective.eq_iff]
    rw [e]
    rcases p with j | i <;> rcases q with j' | i' <;> simp [io, xk_val_eq_xM, xM_apply_eq_dite, one_apply, Fin.ext_iff]
    exact fun c => absurd c (by have := i'.2; omega))
end step
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC tG jG_tG_eq_self isClosedEmbedding_jG adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
section cont
variable {a b k : ℕ} {A P : Type} [CommRing A] [TopologicalSpace A] [TopologicalSpace P] (σ : Fin a ⊕ Fin b ≃ Fin k)
theorem continuous_blockEmbedding_val {X : P → GL (Fin a) A} {Y : P → GL (Fin b) A} (hX : Continuous fun p => (X p).val)
    (hY : Continuous fun p => (Y p).val) : Continuous fun p => (BlockEmbedding σ (X p) (Y p)).val := by
  refine continuous_matrix fun i j => ?_
  obtain ⟨x, rfl⟩ := σ.surjective i
  obtain ⟨y, rfl⟩ := σ.surjective j
  simp only [blockDiagonal_apply₂]
  rcases x with x | x <;> rcases y with y | y <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  · exact hX.matrix_elem x y
  · exact continuous_const
  · exact continuous_const
  · exact hY.matrix_elem x y
theorem continuous_blockEmbedding {X : P → GL (Fin a) A} {Y : P → GL (Fin b) A} (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun p => BlockEmbedding σ (X p) (Y p) := by
  obtain ⟨x1, x2⟩ := Units.continuous_iff.1 hX
  obtain ⟨y1, y2⟩ := Units.continuous_iff.1 hY
  refine Units.continuous_iff.2 ⟨continuous_blockEmbedding_val σ x1 y1, ?_⟩
  simp only [blockDiagonal_inv]
  exact continuous_blockEmbedding_val σ x2 y2
end cont
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
theorem jG_adelicBlockDiagonal (g : G K a) (g' : G K b) : jG (AdelicBlockEmbedding σ g g') = BlockEmbedding σ (jG g) (jG g') := jG_tG_eq_self _
theorem vG_adelicBlockDiagonal (g : G K a) (g' : G K b) : adelicMatrixHom₂ (AdelicBlockEmbedding σ g g') = (BlockEmbedding σ (jG g) (jG g')).val := congrArg Units.val (jG_adelicBlockDiagonal σ g g')
theorem continuous_adelicBlockDiagonal : Continuous fun p : G K a × G K b => AdelicBlockEmbedding σ p.1 p.2 := by
  rw [isClosedEmbedding_jG.isEmbedding.continuous_iff]
  show Continuous fun p : G K a × G K b => jG (AdelicBlockEmbedding σ p.1 p.2)
  simp only [jG_adelicBlockDiagonal]
  exact continuous_blockEmbedding σ (isClosedEmbedding_jG.continuous.comp continuous_fst) (isClosedEmbedding_jG.continuous.comp continuous_snd)
theorem adelicBlockEmbedding_mul (g h : G K a) (g' h' : G K b) : AdelicBlockEmbedding σ (g * h) (g' * h') = AdelicBlockEmbedding σ g g' * AdelicBlockEmbedding σ h h' := isClosedEmbedding_jG.injective (by
  rw [map_mul, jG_adelicBlockDiagonal, jG_adelicBlockDiagonal, jG_adelicBlockDiagonal, map_mul, map_mul, blockDiagonal_mul₂])
theorem adelicBlockDiagonal_one : AdelicBlockEmbedding σ (1 : G K a) (1 : G K b) = 1 := isClosedEmbedding_jG.injective (by
  rw [jG_adelicBlockDiagonal, map_one, map_one, map_one, blockDiagonal_one₂])
theorem adelicBlockDiagonal_inv (g : G K a) (g' : G K b) : AdelicBlockEmbedding σ g⁻¹ g'⁻¹ = (AdelicBlockEmbedding σ g g')⁻¹ := isClosedEmbedding_jG.injective (by
  rw [map_inv, jG_adelicBlockDiagonal, jG_adelicBlockDiagonal, map_inv, map_inv, blockDiagonal_inv])
theorem adelicBlockDiagonal_ratG (γ : GL (Fin a) K) (γ' : GL (Fin b) K) : AdelicBlockEmbedding σ (rationalToAdelicGL₄ K (Fin a) γ) (rationalToAdelicGL₄ K (Fin b) γ') = rationalToAdelicGL₄ K _ (BlockEmbedding σ γ γ') :=
  isClosedEmbedding_jG.injective (by rw [jG_adelicBlockDiagonal, adelicEmbedding_rational_eq_map, adelicEmbedding_rational_eq_map, adelicEmbedding_rational_eq_map, map_blockDiagonal₂])
theorem adelicBlockDiagonal_scA (z : IdeleGroup₃ K) : AdelicBlockEmbedding σ (scA z : G K a) (scA z : G K b) = scA z := vG_injective (by
  rw [vG_adelicBlockDiagonal, vG_scA_eq_diagonal]
  refine ext_σ σ fun x y => ?_
  rw [blockDiagonal_apply₂]
  have e1 : (jG (scA z : G K a)).val = Matrix.diagonal fun _ => ideleToAdele z := vG_scA_eq_diagonal z
  have e2 : (jG (scA z : G K b)).val = Matrix.diagonal fun _ => ideleToAdele z := vG_scA_eq_diagonal z
  rw [e1, e2]
  rcases x with x | x <;> rcases y with y | y <;> simp [diagonal_apply])
theorem det_adelicBlockEmbedding (g : G K a) (g' : G K b) : adelicDet (AdelicBlockEmbedding σ g g') = adelicDet g * adelicDet g' := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [map_mul, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, jG_adelicBlockDiagonal, det_blockEmbedding])
theorem absDet_adelicBlockEmbedding (g : G K a) (g' : G K b) : ad (AdelicBlockEmbedding σ g g') = ad g * ad g' := by
  show abI _ = abI _ * abI _
  rw [det_adelicBlockEmbedding, ideleNorm_mul₃]
theorem iT_adelicBlockDiagonal (g : G K a) (g' : G K b) : iT (AdelicBlockEmbedding σ g g') = AdelicBlockEmbedding σ (iT g) (iT g') := vG_injective (by
  rw [vG_iT_eq_transpose, ← adelicBlockDiagonal_inv, vG_adelicBlockDiagonal, vG_adelicBlockDiagonal]
  refine ext_σ σ fun x y => ?_
  rw [transpose_apply, blockDiagonal_apply₂, blockDiagonal_apply₂]
  have e1 : (jG (iT g)).val = (adelicMatrixHom₂ g⁻¹)ᵀ := vG_iT_eq_transpose g
  have e2 : (jG (iT g')).val = (adelicMatrixHom₂ g'⁻¹)ᵀ := vG_iT_eq_transpose g'
  have e3 : (jG g⁻¹).val = adelicMatrixHom₂ g⁻¹ := rfl
  have e4 : (jG g'⁻¹).val = adelicMatrixHom₂ g'⁻¹ := rfl
  rw [e1, e2, e3, e4]
  rcases x with x | x <;> rcases y with y | y <;> simp)
theorem mR (g : G K a) (w) : GeneralLinearGroup.map (eR w) (jG g) = g.1.1 w := Units.ext (Matrix.ext fun _ _ => rfl)
theorem mC (g : G K a) (w) : GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (jG g) = g.1.2 w := Units.ext (Matrix.ext fun _ _ => rfl)
theorem mF (g : G K a) : GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG g) = g.2 := Units.ext (Matrix.ext fun _ _ => rfl)
theorem adelicBlockDiagonal_real_component (g : G K a) (g' : G K b) (w) : (AdelicBlockEmbedding σ g g').1.1 w = BlockEmbedding σ (g.1.1 w) (g'.1.1 w) := by
  show GeneralLinearGroup.map (eR w) (BlockEmbedding σ (jG g) (jG g')) = _
  rw [map_blockDiagonal₂, mR, mR]
theorem adelicBlockDiagonal_complex_component (g : G K a) (g' : G K b) (w) : (AdelicBlockEmbedding σ g g').1.2 w = BlockEmbedding σ (g.1.2 w) (g'.1.2 w) := by
  show GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (BlockEmbedding σ (jG g) (jG g')) = _
  rw [map_blockDiagonal₂, mC, mC]
theorem adelicBlockDiagonal_finite_component (g : G K a) (g' : G K b) : (AdelicBlockEmbedding σ g g').2 = BlockEmbedding σ g.2 g'.2 := by
  show GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (BlockEmbedding σ (jG g) (jG g')) = _
  rw [map_blockDiagonal₂, mF, mF]
theorem adelicBlockDiagonal_fst (g : G K a) (g' : G K b) : (AdelicBlockEmbedding σ g g').1 = InfiniteBlockEmbedding σ g.1 g'.1 :=
  Prod.ext (funext fun w => by rw [InfiniteBlockEmbedding, adelicBlockDiagonal_real_component, adelicBlockDiagonal_real_component]) (funext fun w => by rw [InfiniteBlockEmbedding, adelicBlockDiagonal_complex_component, adelicBlockDiagonal_complex_component])
theorem cp_adelicBlockDiagonal (g : G K a) (g' : G K b) (v) : cp v (AdelicBlockEmbedding σ g g').2 = BlockEmbedding σ (cp v g.2) (cp v g'.2) := by
  rw [adelicBlockDiagonal_finite_component]; exact map_blockDiagonal₂ σ _ _ _
theorem rationalVec_interleave (x : Fin a → K) (y : Fin b → K) : rv (ex σ x y) = ex σ (rv x) (rv y) := funext fun r => by
  obtain ⟨z, rfl⟩ := σ.surjective r
  rcases z with i | j
  · simp only [ex_l]; rw [rv, ex_l]; rfl
  · simp only [ex_r]; rw [rv, ex_r]; rfl
theorem rationalVec_lastBasis (n : ℕ) : rv (SymplecticTransfer.eA n K) = SymplecticTransfer.eA n (AdeleRingProduct K) := funext fun i => by
  simp only [rv, SymplecticTransfer.eA]; split_ifs <;> simp
theorem rationalVec_zero : rv (0 : Fin b → K) = 0 := funext fun i => by simp [rv]
theorem act_adelicBlockEmbedding (x : AdelicRowVector K (Fin a)) (y : AdelicRowVector K (Fin b)) (g : G K a) (g' : G K b) :
    act (ex σ x y) (AdelicBlockEmbedding σ g g') = ex σ (act x g) (act y g') := by
  show ex σ x y ᵥ* adelicMatrixHom₂ (AdelicBlockEmbedding σ g g') = _
  rw [vG_adelicBlockDiagonal, vecMul_blockEmbedding]; rfl
variable {σ}
theorem lastRow_adelicBlockEmbedding (h : IsInterleaving σ) (g : G K a) (g' : G K b) : lr (AdelicBlockEmbedding σ g g') = fun r => Sum.elim (lr g) 0 (σ.symm r) := by
  show act (rv (SymplecticTransfer.eA k K)) _ = _
  rw [eA_eq_ex_of_interleaving h, rationalVec_interleave, act_adelicBlockEmbedding, rationalVec_zero]
  show ex σ _ _ = ex σ _ _
  congr 1
  exact funext fun j => by simp [act]
theorem lev_ex (N : ℕ) (x : AdelicRowVector K (Fin a)) (y : AdelicRowVector K (Fin b)) : Lev N (ex σ x y) ↔ Lev N x ∧ Lev N y := by
  constructor
  · exact fun h => ⟨fun i => by simpa [ex_l] using h (σ (.inl i)), fun j => by simpa [ex_r] using h (σ (.inr j))⟩
  · intro h r
    obtain ⟨z, rfl⟩ := σ.surjective r
    rcases z with i | j
    · rw [ex_l]; exact h.1 i
    · rw [ex_r]; exact h.2 j
theorem level_zero_vector {ι : Type} (N : ℕ) : Lev N (0 : AdelicRowVector K ι) := fun i => by
  show (N : FiniteAdeles₄ K) * 0 ∈ IntegralFiniteAdeles₃ K
  rw [mul_zero]; exact (IntegralFiniteAdeles₃ K).zero_mem
theorem inf_ex (x : AdelicRowVector K (Fin a)) (y : AdelicRowVector K (Fin b)) : ‖inf (ex σ x y)‖ = max ‖inf x‖ ‖inf y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r => ?_
    obtain ⟨z, rfl⟩ := σ.surjective r
    rcases z with i | j
    · show ‖(ex σ x y (σ (.inl i))).1‖ ≤ _
      rw [ex_l]; exact (norm_le_pi_norm (inf x) i).trans (le_max_left _ _)
    · show ‖(ex σ x y (σ (.inr j))).1‖ ≤ _
      rw [ex_r]; exact (norm_le_pi_norm (inf y) j).trans (le_max_right _ _)
  · refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    · have := norm_le_pi_norm (inf (ex σ x y)) (σ (.inl i))
      rwa [show inf (ex σ x y) (σ (.inl i)) = inf x i by show (ex σ x y (σ (.inl i))).1 = _; rw [ex_l]; rfl] at this
    · have := norm_le_pi_norm (inf (ex σ x y)) (σ (.inr j))
      rwa [show inf (ex σ x y) (σ (.inr j)) = inf y j by show (ex σ x y (σ (.inr j))).1 = _; rw [ex_r]; rfl] at this
theorem norm_infinitePart_zero {ι : Type} [Fintype ι] : ‖inf (0 : AdelicRowVector K ι)‖ = 0 := by
  have : inf (0 : AdelicRowVector K ι) = 0 := rfl
  rw [this, norm_zero]
theorem wt_ex (N : ℕ) (e : ℝ) (x : AdelicRowVector K (Fin a)) : wt N e (ex σ x (0 : AdelicRowVector K (Fin b))) = wt N e x := by
  simp only [wt, lev_ex, inf_ex, norm_infinitePart_zero, level_zero_vector, and_true, max_eq_left (norm_nonneg _)]
theorem zero_act₃ (g : G K b) : act (0 : AdelicRowVector K (Fin b)) g = 0 := by simp [act]
theorem ex_smul (c : AdeleRingProduct K) (x : AdelicRowVector K (Fin a)) (y : AdelicRowVector K (Fin b)) : c • ex σ x y = ex σ (c • x) (c • y) := funext fun r => by
  obtain ⟨z, rfl⟩ := σ.surjective r
  rcases z with i | j
  · simp [ex_l]
  · simp [ex_r]
theorem ne_l {ξ : Fin a → K} (h : ξ ≠ 0) : ex σ ξ (0 : Fin b → K) ≠ 0 := fun e => h (funext fun i => by
  simpa [ex_l] using congrFun e (σ (.inl i)))
theorem ne_r {ξ : Fin b → K} (h : ξ ≠ 0) : ex σ (0 : Fin a → K) ξ ≠ 0 := fun e => h (funext fun i => by
  simpa [ex_r] using congrFun e (σ (.inr i)))
theorem mv_l (ha : 0 < a) (g : G K a) (g' : G K b) : mv (AdelicBlockEmbedding σ g g') ≤ mv g := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  refine le_mv fun ξ c t ht hl => ?_
  have e : act (rv (ex σ ξ (0 : Fin b → K))) (scA t * AdelicBlockEmbedding σ g g') = ex σ (act (rv ξ) (scA t * g)) 0 := by
    rw [act_sc_mul, act_sc_mul, rationalVec_interleave, rationalVec_zero, act_adelicBlockEmbedding, zero_act₃, ex_smul, smul_zero]
  have := mv_le (g := AdelicBlockEmbedding σ g g') (ne_l (σ := σ) c) ht (by rw [e]; exact (lev_ex 1 _ _).2 ⟨hl, level_zero_vector 1⟩)
  rwa [e, inf_ex, norm_infinitePart_zero, max_eq_left (norm_nonneg _)] at this
theorem mv_r (hb : 0 < b) (g : G K a) (g' : G K b) : mv (AdelicBlockEmbedding σ g g') ≤ mv g' := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  refine le_mv fun ξ c t ht hl => ?_
  have e : act (rv (ex σ (0 : Fin a → K) ξ)) (scA t * AdelicBlockEmbedding σ g g') = ex σ 0 (act (rv ξ) (scA t * g')) := by
    rw [act_sc_mul, act_sc_mul, rationalVec_interleave, rationalVec_zero, act_adelicBlockEmbedding, zero_act₃, ex_smul, smul_zero]
  have := mv_le (g := AdelicBlockEmbedding σ g g') (ne_r (σ := σ) c) ht (by rw [e]; exact (lev_ex 1 _ _).2 ⟨level_zero_vector 1, hl⟩)
  rwa [e, inf_ex, norm_infinitePart_zero, max_eq_right (norm_nonneg _)] at this
theorem infiniteBlockEmbedding_unipotent_and_char_eq_one (h : IsInterleaving σ) {u : ArchimedeanGL₃ K a} {u' : ArchimedeanGL₃ K b} (hu : IsArchimedeanUnitriangular u) (hu' : IsArchimedeanUnitriangular u') : IsArchimedeanUnitriangular (InfiniteBlockEmbedding σ u u') ∧ cb true (InfiniteBlockEmbedding σ u u') = 1 := by
  have e1 : ∀ w, (InfiniteBlockEmbedding σ u u').1 w = BlockEmbedding σ (u.1 w) (u'.1 w) := fun w => adelicBlockDiagonal_real_component σ _ _ w
  have e2 : ∀ w, (InfiniteBlockEmbedding σ u u').2 w = BlockEmbedding σ (u.2 w) (u'.2 w) := fun w => adelicBlockDiagonal_complex_component σ _ _ w
  refine ⟨⟨fun w => ?_, fun w => ?_⟩, ?_⟩
  · rw [e1]; exact uniT_blockDiagonal h (hu.1 w) (hu'.1 w)
  · rw [e2]; exact uniT_blockDiagonal h (hu.2 w) (hu'.2 w)
  · rw [cb, if_pos rfl, LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter]
    simp [e1, e2, supA_blockDiagonal_eq_zero h]
section step
variable {a b k : ℕ} {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} {σ' : Fin b ⊕ Fin a ≃ Fin k}
theorem toAdelicGL_cornerEmbed {n m : ℕ} (h : n ≤ m) (g : G K n) : jG (em h g) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (jG g) := jG_tG_eq_self _
theorem toAdelicGL_unipotentColumn {n : ℕ} (x : AdelicRowVector K (Fin n)) : jG (uu x) = LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self n) x := RankinSelbergTheory.C2.jH_yk_eq_xk _ x
theorem adelicBlockDiagonal_em (h : IsInterleaving σ) (h' : IsInterleaving σ') (g : G K a) (g' : G K b) :
    AdelicBlockEmbedding σ (em a.le_succ g) g' = em k.le_succ (AdelicBlockEmbedding σ' g' g) := isClosedEmbedding_jG.injective (by
  rw [jG_adelicBlockDiagonal, toAdelicGL_cornerEmbed, toAdelicGL_cornerEmbed, jG_adelicBlockDiagonal, blockDiagonal_emb h h'])
theorem adelicBlockDiagonal_uu (h : IsInterleaving σ) (h' : IsInterleaving σ') (x : AdelicRowVector K (Fin a)) :
    AdelicBlockEmbedding σ (uu x) (1 : G K b) = uu fun r => Sum.elim 0 x (σ'.symm r) := isClosedEmbedding_jG.injective (by
  rw [jG_adelicBlockDiagonal, toAdelicGL_unipotentColumn, toAdelicGL_unipotentColumn, map_one, blockDiagonal_xk h h'])
end step
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (χ : Hecke K)
theorem continuous_cD : Continuous (cD χ : G K n → ℂ) := Units.continuous_val.comp (χ.cont.comp continuous_adelicDet)
theorem cD_map_mul (g h : G K n) : cD χ (g * h) = cD χ g * cD χ h := by simp [cD, adelicDet_mul]
theorem cD_ratG (γ : GL (Fin n) K) : cD χ (rationalToAdelicGL₄ K (Fin n) γ) = 1 := by
  rw [cD, adelicDet_rational, χ.triv]; rfl
theorem cD_eq_one_of_uniT (u : G K n) (h : SymplecticTransfer.UniT (jG u)) : cD χ u = 1 := by
  have d : (jG u).val.det = 1 := by
    rw [det_of_upperTriangular (M := (jG u).val) fun i j l => by
      have l' : j < i := l
      rw [h i j l'.le, one_apply_ne l'.ne']]
    exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, one_apply_eq]
  have e : adelicDet u = 1 := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, d, map_one])
  rw [cD, e, map_one]; rfl
theorem cL_cont (v : Pl K) : Continuous (cL χ v) := Units.continuous_val.comp (χ.cont.comp (continuous_localIdeleInclusion v))
theorem cL_mul (v : Pl K) (x y) : cL χ v (x * y) = cL χ v x * cL χ v y := by simp [cL, localIdeleInclusion_mul]
theorem cL_unr {v : Pl K} (u : ∀ x : (Fv K v)ˣ, ‖(x : Fv K v)‖ = 1 → χ.loc v x = 1) (x : (Fv K v)ˣ) (hx : ‖(x : Fv K v)‖ = 1) :
    cL χ v x = 1 := by
  show ((χ.χ (localIdeleEmbedding₂ v x) : ℂˣ) : ℂ) = 1
  rw [← Hecke.loc_apply, u x hx]; rfl
theorem cL_ae : ∀ᶠ v in cofinite, ∀ x : (Fv K v)ˣ, ‖(x : Fv K v)‖ = 1 → cL χ v x = 1 :=
  (LocalCoefficients.BaseChangeRankOne.unr_ae χ).mono fun v u x hx => cL_unr χ u x hx
theorem aeStatement_aestronglyMeasurable : AeS (n := n) (fun v (h : GLv (Fin n) v) => cL χ v (GeneralLinearGroup.det h)) :=
  (LocalCoefficients.BaseChangeRankOne.unr_ae χ).mono fun v u => ⟨by simpa using cL_unr χ u 1 (by simp), fun k hk g => by
    show cL χ v (GeneralLinearGroup.det (g * k)) = cL χ v (GeneralLinearGroup.det g)
    have hd : ‖((GeneralLinearGroup.det k : (Fv K v)ˣ) : Fv K v)‖ = 1 := SymplecticTransfer.norm_det_K hk
    rw [map_mul, cL_mul, cL_unr χ u (GeneralLinearGroup.det k) hd, mul_one]⟩
theorem cD_eq_mul_finprod (g : G K n) : cD χ g = cD χ ((g.1, 1) : G K n) * ∏ᶠ v, cL χ v (GeneralLinearGroup.det (cp v g.2)) := by
  have f := RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS (aeStatement_aestronglyMeasurable (n := n) χ) g.2
  have e : ∀ v, cL χ v (GeneralLinearGroup.det (cp v g.2)) = χ.loc v (WeilDeligneTheory.evI v (adelicDet g)) := fun v => by
    rw [Hecke.loc_apply]
    exact congrArg (fun u => ((χ.χ (localIdeleEmbedding₂ v u) : ℂˣ) : ℂ)) (Units.ext (RingHom.map_det (ev v) g.2.val).symm)
  have d1 : adelicDet ((g.1, 1) : G K n) = ((adelicDet g).1, 1) := Prod.ext rfl (by simp [adelicDet])
  rw [cD, cD, d1, LocalCoefficients.BaseChangeRankOne.split, LocalCoefficients.BaseChangeRankOne.fin_prod χ f.toFinset _ fun v hv => Units.ext (by rw [← e]; simpa using hv),
    finprod_eq_prod _ f]
  simp only [e, Units.val_mul, Units.coe_prod]
theorem uh (h : IsUnitaryHeckeCharacter₃ χ) : ∃ z : ℂ, z.re = 0 ∧ ∀ τ : ℝ, (χ.χ (aI τ) : ℂ) = Complex.exp (z * τ) := by
  obtain ⟨s, hs⟩ := χ.exp
  refine ⟨s, ?_, hs⟩
  have := h (aI 1)
  rw [hs 1, Complex.norm_exp] at this
  simpa [Real.exp_eq_one_iff] using this
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
end
end
section
set_option linter.unusedVariables false
namespace CyclicBaseChange.BumpFriedbergIntegral
open BumpFriedbergEmbedding
theorem interleavingExists_holds : InterleavingExists := ⟨fun a b h => exists_interleaving h, fun a b k σ h => size_of_interleaving h⟩
theorem cmM : CmM := fun A _ a b k σ h => ⟨blockDiagonal_mul₂ σ, blockDiagonal_one₂ σ, fun g g' => ⟨det_blockEmbedding σ g g', fun _ => eA_vecMul_blockDiagonal h g g'⟩,
  fun u u' hu hu' => ⟨uniT_blockDiagonal h hu hu', supA_blockDiagonal_eq_zero h u u'⟩⟩
theorem cmG : CmG := fun K _ _ a b k σ h => ⟨continuous_adelicBlockDiagonal σ, adelicBlockEmbedding_mul σ, adelicBlockDiagonal_one σ, adelicBlockDiagonal_ratG σ, adelicBlockDiagonal_scA σ,
  fun g g' => ⟨absDet_adelicBlockEmbedding σ g g', iT_adelicBlockDiagonal σ g g', adelicBlockDiagonal_fst σ g g', fun v => cp_adelicBlockDiagonal σ g g' v, fun _ => lastRow_adelicBlockEmbedding h g g',
    fun ha => mv_l ha g g', fun hb => mv_r hb g g'⟩,
  fun N e x => wt_ex N e x, fun u u' hu hu' => infiniteBlockEmbedding_unipotent_and_char_eq_one h hu hu',
  fun χ => ⟨continuous_cD χ, cD_map_mul χ, cD_ratG χ, cD_eq_one_of_uniT χ, cL_cont χ, cL_ae χ, cD_eq_mul_finprod χ, uh χ⟩⟩
theorem cmS : CmS := fun K _ _ a b k σ σ' h h' => ⟨fun g g' => adelicBlockDiagonal_em h h' g g', fun x => adelicBlockDiagonal_uu h h' x⟩
end CyclicBaseChange.BumpFriedbergIntegral
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif dg diagonalGL_val mem_integralGLSubgroup δnh lastZ eA IsIntegralMatrix₃)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} {v : Pl K}
def il (σ : Fin a ⊕ Fin b ≃ Fin k) : (Fin a → ℤ) × (Fin b → ℤ) ≃ (Fin k → ℤ) :=
  (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) ℤ).symm.trans (σ.arrowCongr (Equiv.refl ℤ))
theorem interleaveWeights_apply (σ : Fin a ⊕ Fin b ≃ Fin k) (m : (Fin a → ℤ) × (Fin b → ℤ)) (r : Fin k) :
    il σ m r = Sum.elim m.1 m.2 (σ.symm r) := rfl
theorem interleaveWeights_inl (σ : Fin a ⊕ Fin b ≃ Fin k) (m) (i : Fin a) : il σ m (σ (.inl i)) = m.1 i := by simp [interleaveWeights_apply]
theorem il_apply_inr (σ : Fin a ⊕ Fin b ≃ Fin k) (m) (j : Fin b) : il σ m (σ (.inr j)) = m.2 j := by simp [interleaveWeights_apply]
theorem sum_eq_sum_inl_add_sum_inr {M : Type} [AddCommMonoid M] (σ : Fin a ⊕ Fin b ≃ Fin k) (g : Fin k → M) :
    ∑ r, g r = ∑ i, g (σ (.inl i)) + ∑ j, g (σ (.inr j)) := by
  rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
theorem sum_interleaveWeights (σ : Fin a ⊕ Fin b ≃ Fin k) (m) : ∑ r, il σ m r = ∑ i, m.1 i + ∑ j, m.2 j := by
  rw [sum_eq_sum_inl_add_sum_inr σ]; simp only [interleaveWeights_inl, il_apply_inr]
theorem last_interleaveWeights {σ : Fin a ⊕ Fin b ≃ Fin k} (h : IsInterleaving σ) (m) : lastZ (il σ m) = lastZ m.1 := by
  simp only [lastZ, dotProduct]
  rw [sum_eq_sum_inl_add_sum_inr σ]
  simp only [interleaveWeights_inl, il_apply_inr, eA]
  have z : ∀ j : Fin b, (if ((σ (.inr j) : Fin k) : ℕ) + 1 = k then (1 : ℤ) else 0) * m.2 j = 0 := fun j => by
    have := h.2 j
    rw [if_neg (by omega), zero_mul]
  simp only [z, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.1 i
  congr 1
  by_cases e : i.val + 1 = a
  · rw [if_pos e, if_pos (by omega)]
  · rw [if_neg e, if_neg (by omega)]
theorem evenSum_interleaveWeights {σ : Fin a ⊕ Fin b ≃ Fin k} (h : IsInterleaving σ) (hk : k = a + b) (hab : a = b) (m) : ev2 (il σ m) = ∑ i, m.1 i := by
  rw [ev2, Finset.sum_filter, sum_eq_sum_inl_add_sum_inr σ]
  simp only [interleaveWeights_inl, il_apply_inr]
  have z : ∀ j : Fin b, (if Odd ((σ (.inr j) : Fin k) : ℕ) then m.2 j else 0) = 0 := fun j => by
    have := h.2 j
    rw [if_neg]
    rw [Nat.not_odd_iff_even, Nat.even_iff]; omega
  simp only [z, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.1 i
  rw [if_pos]
  rw [Nat.odd_iff]; omega
theorem ev2_interleave_eq_sum_snd {σ : Fin a ⊕ Fin b ≃ Fin k} (h : IsInterleaving σ) (hk : k = a + b) (hab : a = b + 1) (m) : ev2 (il σ m) = ∑ j, m.2 j := by
  rw [ev2, Finset.sum_filter, sum_eq_sum_inl_add_sum_inr σ]
  simp only [interleaveWeights_inl, il_apply_inr]
  have z : ∀ i : Fin a, (if Odd ((σ (.inl i) : Fin k) : ℕ) then m.1 i else 0) = 0 := fun i => by
    have := h.1 i
    rw [if_neg]
    rw [Nat.not_odd_iff_even, Nat.even_iff]; omega
  simp only [z, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := h.2 j
  rw [if_pos]
  rw [Nat.odd_iff]; omega
def LogModulusExponent (n : ℕ) (μ : Fin n → ℤ) : ℝ := ∑ i : Fin n, -(((n : ℝ) - 1) / 2 - i) * μ i
theorem delta_eq_rpow_Lg {n : ℕ} (μ : Fin n → ℤ) : δnh v μ = qv v ^ LogModulusExponent n μ := by
  rw [LogModulusExponent, Real.rpow_sum_of_pos (SymplecticTransfer.residueCard_pos₃ v), SymplecticTransfer.δnh]
theorem Lg_il_eq {σ : Fin a ⊕ Fin b ≃ Fin k} (h : IsInterleaving σ) (hk : k = a + b) (m) :
    LogModulusExponent k (il σ m) = 2 * LogModulusExponent a m.1 + 2 * LogModulusExponent b m.2 + ((b : ℝ) - a + 1) / 2 * (((∑ i, m.1 i : ℤ) : ℝ) - ((∑ j, m.2 j : ℤ) : ℝ)) := by
  rw [LogModulusExponent, sum_eq_sum_inl_add_sum_inr σ, LogModulusExponent, LogModulusExponent]
  simp only [interleaveWeights_inl, il_apply_inr]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  trans (∑ i : Fin a, (2 * (-(((a : ℝ) - 1) / 2 - i) * m.1 i) + ((b : ℝ) - a + 1) / 2 * m.1 i)) +
    ∑ j : Fin b, (2 * (-(((b : ℝ) - 1) / 2 - j) * m.2 j) - ((b : ℝ) - a + 1) / 2 * m.2 j)
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have e : (((σ (.inl i) : Fin k) : ℕ) : ℝ) + 2 * a = k + 2 * i + 1 := by exact_mod_cast h.1 i
      have e2 : (k : ℝ) = a + b := by exact_mod_cast hk
      have e3 : (((σ (.inl i) : Fin k) : ℕ) : ℝ) = k + 2 * i + 1 - 2 * a := by linarith
      rw [e3, e2]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have e : (((σ (.inr j) : Fin k) : ℕ) : ℝ) + 2 * b = k + 2 * j := by exact_mod_cast h.2 j
      have e2 : (k : ℝ) = a + b := by exact_mod_cast hk
      have e3 : (((σ (.inr j) : Fin k) : ℕ) : ℝ) = k + 2 * j - 2 * b := by linarith
      rw [e3, e2]; ring
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
theorem delta_il_eq {σ : Fin a ⊕ Fin b ≃ Fin k} (h : IsInterleaving σ) (hk : k = a + b) (m) :
    δnh v (il σ m) = δnh v m.1 ^ 2 * δnh v m.2 ^ 2 *
      qv v ^ (((b : ℝ) - a + 1) / 2 * (((∑ i, m.1 i : ℤ) : ℝ) - ((∑ j, m.2 j : ℤ) : ℝ))) := by
  have q := SymplecticTransfer.residueCard_pos₃ v
  have sq2 : ∀ L : ℝ, qv v ^ (2 * L) = (qv v ^ L) ^ 2 := fun L => by rw [two_mul, Real.rpow_add q, sq]
  rw [delta_eq_rpow_Lg, delta_eq_rpow_Lg, delta_eq_rpow_Lg, Lg_il_eq h hk, Real.rpow_add q, Real.rpow_add q, sq2, sq2]
theorem blockDiagonal_torus (σ : Fin a ⊕ Fin b ≃ Fin k) (m : (Fin a → ℤ) × (Fin b → ℤ)) :
    BlockEmbedding σ (tμ a v m.1) (tμ b v m.2) = tμ k v (il σ m) := Units.ext <| by
  show reindex σ σ (fromBlocks (tμ a v m.1).val 0 0 (tμ b v m.2).val) = (tμ k v (il σ m)).val
  simp only [tμ, diagonalGL_val, fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
  congr 1
  funext r
  rw [interleaveWeights_apply]
  simp only [Function.comp]
  cases σ.symm r <;> simp
theorem integral_reindex_fromBlocks (σ : Fin a ⊕ Fin b ≃ Fin k) {M : Matrix (Fin a) (Fin a) (Fv K v)} {M' : Matrix (Fin b) (Fin b) (Fv K v)}
    (h : IsIntegralMatrix₃ v M) (h' : IsIntegralMatrix₃ v M') : IsIntegralMatrix₃ v (reindex σ σ (fromBlocks M 0 0 M')) := fun i j => by
  show ‖fromBlocks M 0 0 M' (σ.symm i) (σ.symm j)‖ ≤ 1
  rcases σ.symm i with x | x <;> rcases σ.symm j with y | y
  · exact h x y
  · simp
  · simp
  · exact h' x y
theorem blockEmbedding_mem_integralGL (σ : Fin a ⊕ Fin b ≃ Fin k) {x : GLv (Fin a) v} {y : GLv (Fin b) v} (hx : x ∈ IntegralGLSubgroup v (Fin a)) (hy : y ∈ IntegralGLSubgroup v (Fin b)) :
    BlockEmbedding σ x y ∈ IntegralGLSubgroup v (Fin k) := by
  obtain ⟨x1, x2⟩ := mem_integralGLSubgroup.1 hx
  obtain ⟨y1, y2⟩ := mem_integralGLSubgroup.1 hy
  exact mem_integralGLSubgroup.2 ⟨integral_reindex_fromBlocks σ x1 y1, integral_reindex_fromBlocks σ x2 y2⟩
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif dg mem_integralGLSubgroup δnh lastZ eA integralVectorIndicator schur)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs residueCardNegPow_ne_zero)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct (Mx mNp mk2)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} {v : Pl K}
set_option synthInstance.maxHeartbeats 400000 in
theorem integrable_and_integral_localPairMeasure {f : GLv (Fin a) v × GLv (Fin b) v → ℂ} {c : (Fin k → ℤ) → ℂ} {A : ℂ} {S : ℝ}
    (τ : Mx a b ≃ (Fin k → ℤ)) (hc : Continuous f)
    (hf : ∀ m : Mx a b, ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b),
      f (tμ a v m.1 * x, tμ b v m.2 * y) = (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * c (τ m))
    (h0 : ∀ μ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → c μ = 0)
    (hA : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => c μ.1) A)
    (hS : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => ‖c μ.1‖) S) (hS0 : 0 ≤ S) :
    Integrable f (localPairMeasure a b v) ∧ ∫ p, f p ∂localPairMeasure a b v = A ∧ ∫ p, ‖f p‖ ∂localPairMeasure a b v = S := by
  have a1 := (Subtype.val_injective.hasSum_iff (f := c) fun μ e => h0 μ fun z => e ⟨⟨μ, z⟩, rfl⟩).1 hA
  have s1 := (Subtype.val_injective.hasSum_iff (f := fun μ => ‖c μ‖) fun μ e => by
    simp only [h0 μ fun z => e ⟨⟨μ, z⟩, rfl⟩, norm_zero]).1 hS
  have a2 := (τ.hasSum_iff).2 a1
  have s2 : HasSum (fun m => ‖c (τ m)‖) S := (τ.hasSum_iff).2 s1
  have cell : ∀ (m : Mx a b) (z : IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b)), f (tμ a v m.1 * z.1.1, tμ b v m.2 * z.2.1) =
      (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * c (τ m) := fun m z => hf m _ z.1.2 _ z.2.2
  have pos : ∀ m : Mx a b, 0 < δnh v m.1 ∧ 0 < δnh v m.2 := fun m => ⟨LocalHarmonicAnalysis.Sph.δnh_pos _, LocalHarmonicAnalysis.Sph.δnh_pos _⟩
  have l : ∫⁻ p, ‖f p‖ₑ ∂localPairMeasure a b v = ENNReal.ofReal S := by
    rw [mNp, lintegral_sum_measure, ← s2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s2.summable]
    refine tsum_congr fun m => ?_
    obtain ⟨p1, p2⟩ := pos m
    rw [lintegral_smul_measure, lintegral_map hc.measurable.enorm (mk2 v m)]
    simp only [cell m]
    rw [lintegral_const, measure_univ, mul_one, smul_eq_mul, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg p1.le, Real.norm_of_nonneg p2.le]
    field_simp
  have hi : Integrable f (localPairMeasure a b v) := ⟨hc.aestronglyMeasurable, by rw [HasFiniteIntegral, l]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_, ?_⟩
  · have i2 := hi
    rw [mNp] at i2 ⊢
    refine (hasSum_integral_measure i2).unique (Eq.subst (motive := fun g => HasSum g A) (funext fun m => ?_) a2)
    symm
    obtain ⟨p1, p2⟩ := pos m
    rw [integral_smul_measure, integral_map (mk2 v m).aemeasurable hc.aestronglyMeasurable]
    simp only [cell m]
    rw [integral_const, probReal_univ, one_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have e1 : (δnh v m.1 : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
    have e2 : (δnh v m.2 : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
    simp only [Function.comp]
    push_cast
    field_simp
  · rw [integral_norm_eq_lintegral_enorm hc.aestronglyMeasurable, l, ENNReal.toReal_ofReal hS0]
theorem cont_K {f : GLv (Fin a) v × GLv (Fin b) v → ℂ}
    (h : ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b), ∀ p, f (p * (x, y)) = f p) : Continuous f :=
  (SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨(IntegralGLSubgroup v (Fin a)).prod (IntegralGLSubgroup v (Fin b)), by rw [Subgroup.coe_prod]; exact SymplecticTransfer.integralGLSubgroup_open.prod SymplecticTransfer.integralGLSubgroup_open,
    fun j hj => funext fun g => h _ hj.1 _ hj.2 g⟩ : SymplecticTransfer.FSmooth f).isLocallyConstant.continuous
section fl
variable {σ : Fin a ⊕ Fin b ≃ Fin k} {W : GLv (Fin k) v → ℂ} {α : Fin k → ℂ} {c : (Fv K v)ˣ → ℂ} {s t : ℂ}
theorem bumpFriedbergLocalIntegrand_mul_integralGL (hJ : ∀ (g h : GLv (Fin a) v) (g' h' : GLv (Fin b) v), BlockEmbedding σ (g * h) (g' * h') = BlockEmbedding σ g g' * BlockEmbedding σ h h')
    (hW : SymplecticTransfer.IsCasselmanShalika (psi v) α W) (hc1 : ∀ y y', c (y * y') = c y * c y') (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1)
    {x : GLv (Fin a) v} (hx : x ∈ IntegralGLSubgroup v (Fin a)) {y : GLv (Fin b) v} (hy : y ∈ IntegralGLSubgroup v (Fin b)) (p) :
    Fl σ W (integralVectorIndicator a v) c s t (p * (x, y)) = Fl σ W (integralVectorIndicator a v) c s t p := by
  have e1 : integralVectorIndicator a v (eA a _ ᵥ* (p.1 * x).val) = integralVectorIndicator a v (eA a _ ᵥ* p.1.val) := by
    rw [Units.val_mul, ← vecMul_vecMul, integralVectorIndicator, integralVectorIndicator, LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hx]
  have e2 : ‖(p.1 * x).val.det‖ = ‖p.1.val.det‖ := by
    rw [Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup hx, mul_one]
  have e3 : ‖(p.2 * y).val.det‖ = ‖p.2.val.det‖ := by
    rw [Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup hy, mul_one]
  have e4 : c (GeneralLinearGroup.det (p.2 * y)) = c (GeneralLinearGroup.det p.2) := by
    rw [map_mul, hc1, hc3 (GeneralLinearGroup.det y) (SymplecticTransfer.norm_det_integralGLSubgroup hy), mul_one]
  show W (BlockEmbedding σ (p.1 * x) (p.2 * y)) * integralVectorIndicator a v (eA a _ ᵥ* (p.1 * x).val) * ((‖(p.1 * x).val.det‖ : ℝ) : ℂ) ^ s *
    (c (GeneralLinearGroup.det (p.2 * y)) * ((‖(p.2 * y).val.det‖ : ℝ) : ℂ) ^ t) = _
  rw [hJ, cs_K hW (BumpFriedbergInterleaving.blockEmbedding_mem_integralGL σ hx hy), e1, e2, e3, e4]
  rfl
theorem bumpFriedbergLocalIntegrand_one (h1 : BlockEmbedding σ (1 : GLv (Fin a) v) (1 : GLv (Fin b) v) = 1) (hW : SymplecticTransfer.IsCasselmanShalika (psi v) α W)
    (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1) :
    Fl σ W (integralVectorIndicator a v) c s t 1 = 1 := by
  have o : integralVectorIndicator a v (eA a _ ᵥ* (1 : GLv (Fin a) v).val) = 1 := by
    have := one_t (v := v) (0 : Fin a → ℤ) (one_mem _)
    rw [if_pos (lastZ_nonneg (μ := (0 : Fin a → ℤ)) fun _ => le_rfl), mul_one, show tμ a v (0 : Fin a → ℤ) = 1 from
      Units.ext (Matrix.ext fun i j => by by_cases e : i = j <;> simp [tμ, SymplecticTransfer.diagonalGL_val, e])] at this
    exact this
  show W (BlockEmbedding σ 1 1) * integralVectorIndicator a v (eA a _ ᵥ* (1 : GLv (Fin a) v).val) * ((‖(1 : GLv (Fin a) v).val.det‖ : ℝ) : ℂ) ^ s *
    (c (GeneralLinearGroup.det (1 : GLv (Fin b) v)) * ((‖(1 : GLv (Fin b) v).val.det‖ : ℝ) : ℂ) ^ t) = 1
  rw [h1, cs_one hW, o, map_one, hc3 1 (by simp)]
  simp
theorem det_t (hc1 : ∀ y y', c (y * y') = c y * c y') (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1) (μ : Fin b → ℤ) :
    c (GeneralLinearGroup.det (tμ b v μ)) = c (unif v) ^ ∑ i, μ i := by
  have e : GeneralLinearGroup.det (tμ b v μ) = unif v ^ ∑ i, μ i :=
    Units.ext (by rw [GeneralLinearGroup.val_det_apply, SymplecticTransfer.tμ_det])
  have c1 : c 1 = 1 := hc3 1 (by simp)
  let h : (Fv K v)ˣ →* ℂ := ⟨⟨c, c1⟩, hc1⟩
  have hi : ∀ y, h y⁻¹ = (h y)⁻¹ := fun y => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [e]
  exact map_zpow' h hi _ _
theorem Fl_torus_eq_sch_mul (hW : SymplecticTransfer.IsCasselmanShalika (psi v) α W) (hc1 : ∀ y y', c (y * y') = c y * c y')
    (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1) (m : Mx a b) :
    Fl σ W (integralVectorIndicator a v) c s t (tμ a v m.1, tμ b v m.2) = (δnh v (il σ m) : ℂ) * LocalHarmonicAnalysis.Sph.dominantSchur (il σ m) α * (if 0 ≤ lastZ m.1 then 1 else 0) *
      Xs v s ^ (∑ i, m.1 i) * (c (unif v) ^ (∑ j, m.2 j) * Xs v t ^ (∑ j, m.2 j)) := by
  have o := one_t (v := v) m.1 (one_mem _)
  rw [mul_one] at o
  have w := cs_t hW (il σ m) (one_mem _)
  rw [mul_one] at w
  have n1 : ((‖(tμ a v m.1).val.det‖ : ℝ) : ℂ) ^ s = Xs v s ^ (∑ i, m.1 i) := normDetPow_torus s m.1
  have n2 : ((‖(tμ b v m.2).val.det‖ : ℝ) : ℂ) ^ t = Xs v t ^ (∑ i, m.2 i) := normDetPow_torus t m.2
  show W (BlockEmbedding σ (tμ a v m.1) (tμ b v m.2)) * integralVectorIndicator a v (eA a _ ᵥ* (tμ a v m.1).val) * ((‖(tμ a v m.1).val.det‖ : ℝ) : ℂ) ^ s *
    (c (GeneralLinearGroup.det (tμ b v m.2)) * ((‖(tμ b v m.2).val.det‖ : ℝ) : ℂ) ^ t) = _
  rw [blockDiagonal_torus, w, o, n1, n2, det_t hc1 hc3]
end fl
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif δnh lastZ integralVectorIndicator schur)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs residueCardNegPow_ne_zero)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct (Mx)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} {v : Pl K}
theorem id1 {A B C D : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (m1 m2 : ℤ) :
    A ^ (m1 - m2) * (B ^ m1 * (C ^ m2 * D ^ m2)) = (C * (D * A⁻¹)) ^ (m1 + m2 - 2 * m1) * (C * (B * D)) ^ m1 := by
  rw [show m1 + m2 - 2 * m1 = m2 - m1 by ring]
  simp only [mul_zpow, _root_.inv_zpow, zpow_sub₀ hA, zpow_sub₀ hC, zpow_sub₀ hD]
  have a1 := zpow_ne_zero m1 hA
  have a2 := zpow_ne_zero m2 hA
  have c1 := zpow_ne_zero m1 hC
  have d1 := zpow_ne_zero m1 hD
  field_simp
theorem id2 {B C D : ℂ} (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (m1 m2 : ℤ) :
    B ^ m1 * (C ^ m2 * D ^ m2) = B ^ (m1 + m2 - 2 * m2) * (C * (B * D)) ^ m2 := by
  rw [show m1 + m2 - 2 * m2 = m1 - m2 by ring]
  simp only [mul_zpow, zpow_sub₀ hB]
  have b2 := zpow_ne_zero m2 hB
  field_simp
theorem q_half (m1 m2 : ℤ) : ((qv v ^ (1 / 2 * ((m1 : ℝ) - (m2 : ℝ))) : ℝ) : ℂ) = ((qv v : ℂ) ^ (((1 / 2 : ℝ)) : ℂ)) ^ (m1 - m2) := by
  rw [show (1 / 2 * ((m1 : ℝ) - (m2 : ℝ))) = (1 / 2 : ℝ) * ((m1 - m2 : ℤ) : ℝ) by push_cast; ring,
    Real.rpow_mul_intCast (SymplecticTransfer.residueCard_pos₃ v).le, Complex.ofReal_zpow, Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le]
section
variable {σ : Fin a ⊕ Fin b ≃ Fin k} {W : GLv (Fin k) v → ℂ} {α : Fin k → ℂ} {c : (Fv K v)ˣ → ℂ} {s t x z : ℂ} {R ρ : ℝ}
theorem out (hL : LittlewoodOddColumnsIdentity) (hM : CmM) (hσ : IsInterleaving σ) (hW : SymplecticTransfer.IsCasselmanShalika (psi v) α W) (hα : ∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ R)
    (hc1 : ∀ y y', c (y * y') = c y * c y') (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1)
    (hx0 : x ≠ 0) (hz0 : z ≠ 0) (r0 : 0 < ρ) (r1 : ρ < 1) (hRx : R * ‖x‖ ≤ ρ) (hRz : R ^ 2 * ‖z‖ ≤ ρ ^ 2) (ha : 0 < a)
    (key : ∀ m : Mx a b, (δnh v (il σ m) : ℂ) * (Xs v s ^ (∑ i, m.1 i) * (c (unif v) ^ (∑ j, m.2 j) * Xs v t ^ (∑ j, m.2 j))) =
      (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * (x ^ (∑ r, il σ m r - 2 * ev2 (il σ m)) * z ^ ev2 (il σ m))) :
    Integrable (Fl σ W (integralVectorIndicator a v) c s t) (localPairMeasure a b v) ∧
    ∫ p, Fl σ W (integralVectorIndicator a v) c s t p ∂localPairMeasure a b v = ((∏ i, (1 - α i * x)) * lam α z)⁻¹ ∧
    1 ≤ ∫ p, ‖Fl σ W (integralVectorIndicator a v) c s t p‖ ∂localPairMeasure a b v ∧ ∫ p, ‖Fl σ W (integralVectorIndicator a v) c s t p‖ ∂localPairMeasure a b v ≤ (1 - ρ)⁻¹ ^ (k * k + k) := by
  obtain ⟨hA, S, Sb, hS⟩ := hL k α x z R ρ hα hx0 hz0 r0 r1 hRx hRz
  have hJ := hM (Fv K v) a b k σ hσ
  let cc : (Fin k → ℤ) → ℂ := fun μ => if Antitone μ ∧ 0 ≤ lastZ μ then schur μ α * (x ^ (∑ i, μ i - 2 * ev2 μ) * z ^ ev2 μ) else 0
  have fK := fun (x : GLv (Fin a) v) hx (y : GLv (Fin b) v) hy p => bumpFriedbergLocalIntegrand_mul_integralGL (s := s) (t := t) hJ.1 hW hc1 hc3 (x := x) hx (y := y) hy p
  have cn : Continuous (Fl σ W (integralVectorIndicator a v) c s t) := cont_K fK
  have hf : ∀ m : Mx a b, ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b),
      Fl σ W (integralVectorIndicator a v) c s t (tμ a v m.1 * x, tμ b v m.2 * y) = (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * cc (il σ m) := fun m x hx y hy => by
    rw [show ((tμ a v m.1 * x, tμ b v m.2 * y) : GLv (Fin a) v × GLv (Fin b) v) = (tμ a v m.1, tμ b v m.2) * (x, y) from rfl, fK x hx y hy,
      Fl_torus_eq_sch_mul hW hc1 hc3]
    have e := key m
    simp only [cc, LocalHarmonicAnalysis.Sph.dominantSchur, last_interleaveWeights hσ m]
    by_cases p : Antitone (il σ m) <;> by_cases q : 0 ≤ lastZ m.1 <;> simp only [p, q, false_and, and_self, if_true, if_false, mul_zero, zero_mul, mul_one, and_false]
    linear_combination schur (il σ m) α * e
  have h0 : ∀ μ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → cc μ = 0 := fun μ e => if_neg e
  have hA' : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => cc μ.1) _ :=
    (funext fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => (by simp only [cc, if_pos μ.2] :
      schur μ.1 α * (x ^ (∑ i, μ.1 i - 2 * ev2 μ.1) * z ^ ev2 μ.1) = cc μ.1)) ▸ hA
  have hS' : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => ‖cc μ.1‖) S := hs_congr' hS fun μ => by
    simp only [cc, if_pos μ.2, norm_mul, norm_zpow]
  have d0 : Antitone (0 : Fin k → ℤ) ∧ 0 ≤ lastZ (0 : Fin k → ℤ) := ⟨antitone_const, lastZ_nonneg fun _ => le_rfl⟩
  have p1 : 1 ≤ S := by
    have := le_hasSum hS' ⟨0, d0⟩ fun _ _ => norm_nonneg _
    refine le_trans ?_ this
    simp [cc, d0, ev2, show schur (0 : Fin k → ℤ) α = 1 from WhittakerFunctionals.schur_zero _]
  obtain ⟨i1, i2, i3⟩ := integrable_and_integral_localPairMeasure (il σ) cn hf h0 hA' hS' (zero_le_one.trans p1)
  exact ⟨i1, i2, by rw [i3]; exact p1, by rw [i3]; exact Sb⟩
theorem key1 (hσ : IsInterleaving σ) (hk : k = a + b) (e : a = b) {A : ℂ} (hA0 : A = (qv v : ℂ) ^ (((1 / 2 : ℝ)) : ℂ)) (C0 : c (unif v) ≠ 0) (m : Mx a b) :
    (δnh v (il σ m) : ℂ) * (Xs v s ^ (∑ i, m.1 i) * (c (unif v) ^ (∑ j, m.2 j) * Xs v t ^ (∑ j, m.2 j))) =
      (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * ((c (unif v) * (Xs v t * A⁻¹)) ^ (∑ r, il σ m r - 2 * ev2 (il σ m)) *
        (c (unif v) * (Xs v s * Xs v t)) ^ ev2 (il σ m)) := by
  have d : ((b : ℝ) - a + 1) / 2 = 1 / 2 := by rw [e]; ring
  have A0 : A ≠ 0 := by
    rw [hA0]; exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0
  rw [sum_interleaveWeights, evenSum_interleaveWeights hσ hk e m, delta_il_eq hσ hk m, d, Complex.ofReal_mul, Complex.ofReal_mul, q_half, Complex.ofReal_pow, Complex.ofReal_pow,
    ← hA0, mul_assoc (_ ^ 2 * _ ^ 2 : ℂ), id1 A0 (residueCardNegPow_ne_zero s) C0 (residueCardNegPow_ne_zero t)]
theorem key2 (hσ : IsInterleaving σ) (hk : k = a + b) (e : a = b + 1) (C0 : c (unif v) ≠ 0) (m : Mx a b) :
    (δnh v (il σ m) : ℂ) * (Xs v s ^ (∑ i, m.1 i) * (c (unif v) ^ (∑ j, m.2 j) * Xs v t ^ (∑ j, m.2 j))) =
      (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * (Xs v s ^ (∑ r, il σ m r - 2 * ev2 (il σ m)) *
        (c (unif v) * (Xs v s * Xs v t)) ^ ev2 (il σ m)) := by
  have d : ((b : ℝ) - a + 1) / 2 = 0 := by rw [e]; push_cast; ring
  rw [sum_interleaveWeights, ev2_interleave_eq_sum_snd hσ hk e m, delta_il_eq hσ hk m, d, zero_mul, Real.rpow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    id2 (residueCardNegPow_ne_zero s) C0 (residueCardNegPow_ne_zero t)]
end
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory
open SymplecticTransfer (qv unif)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs residueCardNegPow_ne_zero)
open BumpFriedbergInterleaving
theorem locU (hE : InterleavingExists) (hM : CmM) (hL : LittlewoodOddColumnsIdentity) : UnramifiedLocalIntegral := by
  intro K _ _ a b k σ hσ v W α c R ρ s t x ha hU hW hα hc1 hc2 hc3
  obtain ⟨hk, hab⟩ := hE.2 a b k σ hσ
  have hJ := hM (AdelicSymplecticBasics.Fv K v) a b k σ hσ
  refine ⟨⟨bumpFriedbergLocalIntegrand_one hJ.2.1 hW hc3, fun x hx y hy p => bumpFriedbergLocalIntegrand_mul_integralGL hJ.1 hW hc1 hc3 hx hy p⟩, fun hx r0 r1 hRx hRz => ?_⟩
  have C0 : c (unif v) ≠ 0 := fun e => by
    have := hc2 (unif v)
    simp [e] at this
  have qc := LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0 (v := v)
  have ez : (qv v : ℂ) ^ (-(s + t)) = Xs v s * Xs v t := by
    rw [neg_add, Complex.cpow_add _ _ qc]; rfl
  have nz : ‖c (unif v) * (Xs v s * Xs v t)‖ = qv v ^ (-(s + t).re) := by
    rw [norm_mul, hc2, one_mul, ← ez, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), Complex.neg_re]
  have z0 : c (unif v) * (Xs v s * Xs v t) ≠ 0 := mul_ne_zero C0 (mul_ne_zero (residueCardNegPow_ne_zero s) (residueCardNegPow_ne_zero t))
  rw [ez]
  rcases hab with e | e
  · rw [if_pos e] at hx
    have A0 : (qv v : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 qc
    have ex : x = c (unif v) * (Xs v t * ((qv v : ℂ) ^ (((1 / 2 : ℝ)) : ℂ))⁻¹) := by
      rw [hx, neg_add, Complex.cpow_add _ _ qc, Complex.cpow_neg _ (1 / 2 : ℂ)]
      push_cast
      rfl
    have x0 : x ≠ 0 := by
      rw [ex]; exact mul_ne_zero C0 (mul_ne_zero (residueCardNegPow_ne_zero t) (inv_ne_zero A0))
    rw [ex] at x0 hRx ⊢
    exact out hL hM hσ hW hα hc1 hc3 x0 z0 r0 r1 hRx (by rw [nz]; exact hRz) ha (key1 hσ hk e rfl C0)
  · rw [if_neg (by omega)] at hx
    have ex : x = Xs v s := hx
    rw [ex] at hRx ⊢
    exact out hL hM hσ hW hα hc1 hc3 (residueCardNegPow_ne_zero s) z0 r0 r1 hRx (by rw [nz]; exact hRz) ha (key2 hσ hk e C0)
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG)
namespace BumpFriedbergFourierExpansion
variable {K : Type} [Field K] [NumberField K] {a b k n : ℕ}
theorem dd'_bd (hn : 0 < n) : ∃ C > (0 : ℝ), ∀ h : G K n, dd' h ≤ C := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, E, c, r, h1, h2, h3, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  have hS : IsCompact (LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n) : Set _)) := (h2.image LocalHarmonicAnalysis.Red.continuous_dU).mul (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)
  obtain ⟨A, A0, hA⟩ := RankinSelbergTheory.C2.up_dd' h1 h3 hS c
  refine ⟨A * Real.exp |r|, by positivity, fun h => ?_⟩
  set g := (pj h).1
  have g1 : ad g = 1 := absDet_normOneProjection h
  have ld : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, show abI (adelicDet g) = 1 from g1, Real.log_one]
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ho, hr, e⟩ := h4 _ ld
  have e' : jG (rationalToAdelicGL₄ K _ γ * g) = u * LocalHarmonicAnalysis.FlathNumberField.aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by
    rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, ← e]; rfl
  have y1 : LocalHarmonicAnalysis.Red.dU d * k ∈ LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n) : Set _) := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  obtain ⟨j1, -, hj1⟩ := Finset.exists_max_image Finset.univ t ⟨0, Finset.mem_univ _⟩
  have up := hA _ u hu t _ y1 ho e' j1
  rw [adelicInvTranspose_mul, iT_ratG, mv_rat] at up
  have dd2 : dd' h = mv (iT g) := by rw [dd', dd, pj_iT_fst]
  rw [dd2]
  refine up.trans ?_
  have s : ∑ i, t i ≤ n * t j1 := by
    have := Finset.sum_le_card_nsmul Finset.univ t (t j1) fun i hi => hj1 i hi
    simpa using this
  have lo := (abs_le.1 hr).1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : -t j1 ≤ |r| := by
    by_cases q : 0 ≤ t j1
    · linarith [abs_nonneg r]
    · have : (n : ℝ) * t j1 ≤ t j1 := by nlinarith
      linarith [neg_abs_le r, le_abs_self r]
  gcongr
theorem exists_dd_le (hn : 0 < n) : ∃ C > (0 : ℝ), ∀ h : G K n, dd h ≤ C := by
  obtain ⟨C, C0, H⟩ := dd'_bd (K := K) hn
  refine ⟨C, C0, fun h => ?_⟩
  have := H (iT h)
  rwa [dd', adelicInvTranspose_adelicInvTranspose] at this
theorem lg_eq (g : G K n) : lg g = tG g := by
  simp only [lg, tG, nd, ad]
theorem dd_adelicBlockDiagonal_le (hE : InterleavingExists) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (ha : 0 < a) (hb : 0 < b) (g : G K a) (g2 : G K b) :
    dd (AdelicBlockEmbedding σ g g2) ≤ Real.exp (-((b : ℝ) / k * (tG g2 - tG g))) * dd g ∧
    dd (AdelicBlockEmbedding σ g g2) ≤ Real.exp ((a : ℝ) / k * (tG g2 - tG g)) * dd g2 := by
  obtain ⟨-, -, -, -, -, H, -⟩ := hG K a b k σ hσ
  obtain ⟨h1, -, -, -, -, h2, h3⟩ := H g g2
  have hk : k = a + b := (hE.2 a b k σ hσ).1
  have k0 : (0 : ℝ) < k := by rw [hk]; positivity
  have kab : (k : ℝ) = a + b := by rw [hk]; push_cast; rfl
  have dk : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  have t : (k : ℝ) * tG (AdelicBlockEmbedding σ g g2) = a * tG g + b * tG g2 := by
    rw [ad_eq, ad_eq, ad_eq, ← Real.exp_add] at h1
    have := Real.exp_injective h1
    simp only [nd, Fintype.card_fin] at this
    apply mul_left_cancel₀ dk
    linarith
  have e1 : tG (AdelicBlockEmbedding σ g g2) = tG g + (b : ℝ) / k * (tG g2 - tG g) := by
    field_simp
    rw [mul_comm, t, kab]; ring
  have e2 : tG (AdelicBlockEmbedding σ g g2) = tG g2 - (a : ℝ) / k * (tG g2 - tG g) := by
    field_simp
    rw [mul_comm, t, kab]; ring
  rw [normalizedMinimalVector_eq, normalizedMinimalVector_eq g, normalizedMinimalVector_eq g2, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [show -((b : ℝ) / k * (tG g2 - tG g)) + -tG g = -tG (AdelicBlockEmbedding σ g g2) by rw [e1]; ring]
    exact mul_le_mul_of_nonneg_left (h2 ha) (Real.exp_pos _).le
  · rw [show (a : ℝ) / k * (tG g2 - tG g) + -tG g2 = -tG (AdelicBlockEmbedding σ g g2) by rw [e2]; ring]
    exact mul_le_mul_of_nonneg_left (h3 hb) (Real.exp_pos _).le
theorem dd'_J (hE : InterleavingExists) (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (ha : 0 < a) (hb : 0 < b) (g : G K a) (g2 : G K b) :
    dd' (AdelicBlockEmbedding σ g g2) ≤ Real.exp ((b : ℝ) / k * (tG g2 - tG g)) * dd' g ∧
    dd' (AdelicBlockEmbedding σ g g2) ≤ Real.exp (-((a : ℝ) / k * (tG g2 - tG g))) * dd' g2 := by
  obtain ⟨-, -, -, -, -, H, -⟩ := hG K a b k σ hσ
  have := dd_adelicBlockDiagonal_le hE hG hσ ha hb (iT g) (iT g2)
  rw [tG_iT_eq_neg, tG_iT_eq_neg, ← (H g g2).2.1] at this
  simp only [dd'] 
  constructor
  · convert this.1 using 3; ring
  · convert this.2 using 3; ring
theorem sq_le_mul_of_exp_bounds {x X B C c d τ : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (xX : x ≤ X) (B0 : 0 < B) (C1 : 1 ≤ C) (cd : c ≤ d) (c0 : 0 ≤ c)
    (h1 : X ≤ Real.exp (-(c * τ)) * B) (h2 : X ≤ Real.exp (d * τ) * C) : x ^ 2 ≤ C * B := by
  rcases le_or_gt 0 τ with q | q
  · have : Real.exp (-(c * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have : X ≤ B := h1.trans (by nlinarith)
    nlinarith
  · have X0 : 0 ≤ X := x0.trans xX
    have : X * X ≤ Real.exp (-(c * τ)) * B * (Real.exp (d * τ) * C) := mul_le_mul h1 h2 X0 (by positivity)
    have e : Real.exp (-(c * τ)) * Real.exp (d * τ) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by nlinarith)
    have : 0 ≤ B * C := by positivity
    nlinarith
theorem le_mul_exp_neg_abs_of_exp_bounds {X B C c d τ : ℝ} (BC : B ≤ C) (C0 : 0 ≤ C) (cd : c ≤ d) (c0 : 0 ≤ c)
    (h1 : X ≤ Real.exp (-(c * τ)) * B) (h2 : X ≤ Real.exp (d * τ) * C) : X ≤ C * Real.exp (-c * |τ|) := by
  rcases le_or_gt 0 τ with q | q
  · rw [abs_of_nonneg q, neg_mul, mul_comm]
    exact h1.trans (by gcongr)
  · rw [abs_of_neg q, mul_comm, show -c * -τ = c * τ by ring]
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) C0)
end BumpFriedbergFourierExpansion
open BumpFriedbergFourierExpansion in
theorem dec (hE : InterleavingExists) (hG : CmG) : Dec := by
  intro K _ _ a b k σ hσ hb
  obtain ⟨hk, hab⟩ := hE.2 a b k σ hσ
  have ha : 0 < a := by omega
  have hba : (b : ℝ) ≤ a := by
    have : b ≤ a := by omega
    exact_mod_cast this
  have k0 : (0 : ℝ) < k := by rw [hk]; positivity
  have : 0 < (b : ℝ) := by exact_mod_cast hb
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨A1, -, H1⟩ := exists_dd_le (K := K) ha
  obtain ⟨A2, -, H2⟩ := exists_dd_le (K := K) hb
  obtain ⟨A3, -, H3⟩ := dd'_bd (K := K) ha
  obtain ⟨A4, -, H4⟩ := dd'_bd (K := K) hb
  set C : ℝ := max 1 (max (max A1 A2) (max A3 A4)) with hC
  have C1 : 1 ≤ C := le_max_left _ _
  have c1 : A1 ≤ C := by simp [hC]
  have c2 : A2 ≤ C := by simp [hC]
  have c3 : A3 ≤ C := by simp [hC]
  have c4 : A4 ≤ C := by simp [hC]
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero k := ⟨by rw [hk]; omega⟩
  refine ⟨C, (b : ℝ) / k, by positivity, fun g τ h => ?_⟩
  set g2 : G K b := scA (aI (τ + lg g)) * h.1 with hg2
  have tt : tG g2 - tG g = τ := by
    rw [hg2, logNormDet_mul, tG_scA_aI, tG_eq_zero_of_mem_G1 h, lg_eq]; ring
  obtain ⟨p1, p2⟩ := dd_adelicBlockDiagonal_le hE hG hσ ha hb g g2
  obtain ⟨q1, q2⟩ := dd'_J hE hG hσ ha hb g g2
  rw [tt] at p1 p2 q1 q2
  set j := AdelicBlockEmbedding σ g g2
  have cd : (b : ℝ) / k ≤ (a : ℝ) / k := by gcongr
  have c0 : 0 ≤ (b : ℝ) / k := by positivity
  have x0 : 0 ≤ m1 j := le_min zero_le_one (le_min (normalizedMinimalVector_pos _).le (dd'_pos _).le)
  have x1 : m1 j ≤ 1 := min_le_left _ _
  have xd : m1 j ≤ dd j := (min_le_right _ _).trans (min_le_left _ _)
  have xd' : m1 j ≤ dd' j := (min_le_right _ _).trans (min_le_right _ _)
  have p2' : dd j ≤ Real.exp ((a : ℝ) / k * τ) * C := p2.trans (by gcongr; exact (H2 g2).trans c2)
  have q2' : dd' j ≤ Real.exp ((a : ℝ) / k * -τ) * C := by
    rw [mul_neg]; exact q2.trans (by gcongr; exact (H4 g2).trans c4)
  have q1' : dd' j ≤ Real.exp (-((b : ℝ) / k * -τ)) * dd' g := by simpa using q1
  constructor
  · have A : m1 j ^ 2 ≤ C * dd g := sq_le_mul_of_exp_bounds x0 x1 xd (normalizedMinimalVector_pos _) C1 cd c0 p1 p2'
    have B : m1 j ^ 2 ≤ C * dd' g := sq_le_mul_of_exp_bounds x0 x1 xd' (dd'_pos _) C1 cd c0 q1' q2'
    have D : m1 j ^ 2 ≤ C * 1 := by nlinarith
    simp only [m1] at A B D ⊢
    rcases min_choice 1 (min (dd g) (dd' g)) with e | e <;> rw [e]
    · exact D
    · rcases min_choice (dd g) (dd' g) with e' | e' <;> rw [e']
      · exact A
      · exact B
  · exact xd.trans (le_mul_exp_neg_abs_of_exp_bounds ((H1 g).trans c1) (by linarith) cd c0 p1 p2')
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.FlickerIntegralFamily
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open RankinSelbergTheory.D (IsSmallAgainstPowers sml gb)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
def PP (F : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z s : ℂ) (g : G1 K (Fin n)) : ℂ :=
  F g.1 * (Ep Φ (nd K (Fin n) * s + z) g.1 + Ep (FT Φ) (nd K (Fin n) - (nd K (Fin n) * s + z)) (iT g.1))
def CompletedFlickerIntegral (D₁ : Set (G1 K (Fin n))) (μ₁ : Measure (G1 K (Fin n))) (c : NNReal) (F : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z s : ℂ) : ℂ :=
  (nd K (Fin n) * (s - 1) + z) * (c * ∫ g in D₁, PP F Φ z s g ∂μ₁) + (c * ∫ g in D₁, F g.1 ∂μ₁) * FT Φ 0
theorem growthBound_of_norm_le_pow {F : G K n → ℂ} {B r : ℝ} {N : ℕ} (h : ∀ g, ‖F g‖ ≤ B * m1 g ^ N) (r0 : 0 ≤ r) (rN : r ≤ N) : IsSmallAgainstPowers F r B := by
  have := sml (φ := F) (φ' := fun _ => (1 : ℂ)) (M := B) (B' := 1) (N := N) h (by simp) r0 rN
  simpa only [mul_one] using this
variable {F : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} {z : ℂ} {D₁ : Set (G1 K (Fin n))} {μ₁ : Measure (G1 K (Fin n))} {c : NNReal}
theorem loc (Fc : Continuous F) (hz : z.re = 0) (Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M) (hΦ : RapidDecayWithFourier Φ) (s : ℂ) :
    Continuous (PP F Φ z s) ∧ ∃ b, ∀ s' ∈ Metric.ball s 1, ∀ g, ‖PP F Φ z s' g‖ ≤ b := by
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  obtain ⟨N, hN, hb⟩ := hΦ.bd
  set r := nd K (Fin n) * (|s.re| + 2) + 1 with hr
  obtain ⟨C, e1, e2⟩ := hb r
  have a := abs_nonneg s.re; have a1 := le_abs_self s.re; have a2 := neg_abs_le s.re
  have r1 : nd K (Fin n) < r := by nlinarith
  obtain ⟨M, hM⟩ := Fb r (by nlinarith)
  refine ⟨(Fc.comp continuous_subtype_val).mul (((RankinSelbergTheory.D.continuous_Ep_of_rapidDecay hΦ.1 _).comp continuous_subtype_val).add
    ((RankinSelbergTheory.D.continuous_Ep_of_rapidDecay hΦ.2 _).comp (continuous_adelicInvTranspose.comp continuous_subtype_val))),
    _, fun s' hs g => gb hN r1 e1 e2 hM ?_ ?_ g⟩
  all_goals
    have := abs_lt.1 ((Complex.abs_re_le_norm (s' - s)).trans_lt (mem_ball_iff_norm.1 hs))
    simp [hz] at this ⊢; nlinarith
theorem differentiable_HH (fin : μ₁ D₁ < ∞) (Fc : Continuous F) (hz : z.re = 0) (Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M) (hΦ : RapidDecayWithFourier Φ) :
    Differentiable ℂ (CompletedFlickerIntegral D₁ μ₁ c F Φ z) := by
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  have d : Differentiable ℂ fun s => ∫ g in D₁, PP F Φ z s g ∂μ₁ := differentiableOn_univ.1 (holo_int isOpen_univ
    (fun g => Differentiable.differentiableOn ?_) (fun s _ => (loc Fc hz Fb hΦ s).1.aestronglyMeasurable) fun s _ => ?_)
  · refine Differentiable.add (((by fun_prop : Differentiable ℂ fun s : ℂ => (nd K (Fin n) : ℂ) * (s - 1) + z)).mul (d.const_mul _)) (differentiable_const _)
  · exact (((hΦ.1.differentiable_thetaMellinPositivePart _).comp (by fun_prop)).add ((hΦ.2.differentiable_thetaMellinPositivePart _).comp (by fun_prop))).const_mul _
  · obtain ⟨-, b, e⟩ := loc Fc hz Fb hΦ s
    exact ⟨_, integrable_const b, _, Metric.ball_mem_nhds s one_pos, .of_forall fun g s' hs => e s' hs g⟩
theorem HH_eq_mul_integral {μ : Measure (G K n)} [μ.IsHaarMeasure] [μ₁.IsHaarMeasure] {DP}
    (hD : IsRationalFundamentalDomain n μ (pj ⁻¹' D₁)) (hc : μ.restrict (pj ⁻¹' D₁) = c • ((μ₁.restrict D₁).prod volume).map D.spl) (fin : μ₁ D₁ < ∞)
    (hP : IsRationalFundamentalDomain (n - 1) μ DP) (Fc : Continuous F) (Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) (hz : z.re = 0)
    (Fa : ∀ (τ : ℝ) g, F (scA (aI τ) * g) = Complex.exp (z * τ) * F g) (Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M)
    {B : ℝ} (Fn : ∀ g, ‖F g‖ ≤ B) (hΦ : RapidDecayWithFourier Φ) (h0 : Φ 0 = 0) {s : ℂ} (hs : 1 < s.re) :
    CompletedFlickerIntegral D₁ μ₁ c F Φ z s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F g * (Φ (lr g) * (ad g : ℂ) ^ s) ∂μ := by
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have Pi : IntegrableOn (PP F Φ z s) D₁ μ₁ := let ⟨a, b, e⟩ := loc Fc hz Fb hΦ s
    Integrable.of_bound a.aestronglyMeasurable b (.of_forall (e s (Metric.mem_ball_self one_pos)))
  have FI : IntegrableOn (fun g : G1 K (Fin n) => F g.1) D₁ μ₁ :=
    Integrable.of_bound (Fc.comp continuous_subtype_val).aestronglyMeasurable _ (.of_forall fun g => Fn g.1)
  have key : (c : ℂ) * ∫ g in D₁, F g.1 * E0c Φ (nd K (Fin n) * s + z) g.1 ∂μ₁ = c * ∫ g in D₁, PP F Φ z s g ∂μ₁ +
      (c * ∫ g in D₁, F g.1 ∂μ₁) * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)) := by
    rw [mul_assoc, ← mul_add, ← integral_mul_const, ← integral_add Pi (FI.mul_const _)]
    congr 1; refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [E0c, PP, tG_eq_zero_of_mem_G1, normOneProj_coe, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show (nd K (Fin n) : ℂ) * s + z - nd K (Fin n) = nd K (Fin n) * (s - 1) + z by ring]; ring
  have ne : (nd K (Fin n) : ℂ) * (s - 1) + z ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp [hz] at this
    rcases this with h | h
    · exact n0.ne' h
    · linarith
  rw [(RankinSelbergTheory.D.main hD hc fin hP Fc Fi hz Fa Fb hΦ hs).2, key, h0, CompletedFlickerIntegral]
  field_simp
  ring
theorem norm_HH_le {L : ℕ} {r M A : ℝ} (fin : μ₁ D₁ < ∞) (hL : 0 < L) (hr : nd K (Fin n) < r) (h : Bd L r A Φ) (h' : Bd L r A (FT Φ))
    (b : IsSmallAgainstPowers F r M) (Fn : ∀ g, ‖F g‖ ≤ M) (hz : z.re = 0) {s : ℂ} (h1 : nd K (Fin n) * s.re ≤ r - 1)
    (h2 : nd K (Fin n) - nd K (Fin n) * s.re ≤ r - 1) :
    ‖CompletedFlickerIntegral D₁ μ₁ c F Φ z s‖ ≤ M * A * ((c * μ₁.real D₁) * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * (2 * cT K (Fin n) r * L ^ r) + 1)) := by
  have nb : ∀ (f : G1 K (Fin n) → ℂ) (b : ℝ), (∀ g, ‖f g‖ ≤ b) → ‖(c : ℂ) * ∫ g in D₁, f g ∂μ₁‖ ≤ c * μ₁.real D₁ * b := fun f b h => by
    rw [norm_mul, mul_assoc, mul_comm _ b, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const fin fun g _ => h g) c.coe_nonneg
  have m0 : 0 ≤ (c : ℝ) * μ₁.real D₁ := by positivity
  have A0 := h.nonneg
  have p1 : ‖(c : ℂ) * ∫ g in D₁, PP F Φ z s g ∂μ₁‖ ≤ c * μ₁.real D₁ * (2 * cT K (Fin n) r * L ^ r * M * A) :=
    nb _ _ (gb hL hr h h' b (by simpa [hz] using h1) (by simpa [hz] using h2))
  have p2 : ‖(c : ℂ) * ∫ g in D₁, F g.1 ∂μ₁‖ ≤ c * μ₁.real D₁ * M := nb _ _ fun g => Fn g.1
  have p3 := EqualRankIntegral.bd0 h'
  have M0 : 0 ≤ M := (norm_nonneg _).trans (Fn 1)
  rw [CompletedFlickerIntegral]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (_ + z), norm_mul _ (FT Φ 0)]
  calc _ ≤ ‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * (c * μ₁.real D₁ * (2 * cT K (Fin n) r * L ^ r * M * A)) + c * μ₁.real D₁ * M * A := by
        gcongr
    _ = _ := by ring
end CyclicBaseChange.A.FlickerIntegralFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace AsaiGlobalIdentity
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ} (E : Emb K L)
def ll (d : G L n) : ArchimedeanRowVector K (Fin n) →ₗ[ℝ] ArchimedeanRowVector L (Fin n) where
  toFun u := fun j => ∑ i, E.R (u i) * (adelicMatrixHom₂ d i j).1
  map_add' a b := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by funext j; simp [E.R_smul, Finset.smul_sum]
theorem infinite_part_action_eq (d : G L n) (x : AdelicRowVector K (Fin n)) : ll E d (inf x) = inf (act (fun i => E.A (x i)) d) := by
  funext j
  show ∑ i, E.R (x i).1 * (adelicMatrixHom₂ d i j).1 = (∑ i, E.A (x i) * adelicMatrixHom₂ d i j).1
  rw [Prod.fst_sum]; rfl
theorem norm_le_mul_one_add_norm_ll_pow (d : G L n) : ∃ (k : ℕ) (C : ℝ), ∀ u, ‖u‖ ≤ C * (1 + ‖(ll E d).toContinuousLinearMap u‖) ^ k := by
  obtain ⟨c, M, c1, -, hc⟩ := act_bd (S := {d⁻¹}) isCompact_singleton
  refine ⟨1, c, fun u => ?_⟩
  let x : AdelicRowVector K (Fin n) := fun i => (u i, 0)
  have h := (hc _ rfl (act (fun i => E.A (x i)) d)).1
  rw [act_inv, ← infinite_part_action_eq] at h
  have e : ‖u‖ ≤ ‖inf fun i => E.A (x i)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (E.R_norm (u i)).symm.le.trans (norm_le_pi_norm (inf fun i => E.A (x i)) i)
  have h' : ‖inf fun i => E.A (x i)‖ ≤ c * ‖(ll E d).toContinuousLinearMap u‖ := h
  rw [pow_one]; linarith
def pb (d : G L n) : SchwartzMap (ArchimedeanRowVector L (Fin n)) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ :=
  SchwartzMap.compCLM ℂ (ll E d).toContinuousLinearMap.hasTemperateGrowth (norm_le_mul_one_add_norm_ll_pow E d)
theorem schwartz_pullback_apply (d : G L n) (a u) : pb E d a u = a (ll E d u) := rfl
theorem schwartz_seminorm_bound_clm (T : SchwartzMap (ArchimedeanRowVector L (Fin n)) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a B, SchwartzSeminormsBounded m B a → SchwartzSeminormsBounded k (C * B) (T a) := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (ArchimedeanRowVector L (Fin n)) ℂ)
    (((Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ (ArchimedeanRowVector K (Fin n)) ℂ)).comp (T.restrictScalars ℝ).toLinearMap)
    ((Seminorm.continuous_finsetSup fun p _ => (schwartz_withSeminorms ℝ (ArchimedeanRowVector K (Fin n)) ℂ).continuous_seminorm p).comp T.continuous)
  refine ⟨s.sup fun p => max p.1 p.2, C, C.2, fun a B hB i hi j hj => ((Seminorm.le_finset_sup_apply
    (p := schwartzSeminormFamily ℝ (ArchimedeanRowVector K (Fin n)) ℂ) (i := (i, j)) (s := Finset.Iic (k, k)) (Finset.mem_Iic.2 ⟨hi, hj⟩)).trans (h a)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hB.nonneg fun p hp => ?_) C.2
  have := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  exact hB _ ((le_max_left _ _).trans this) _ ((le_max_right _ _).trans this)
theorem lr_ιd (d : G L n) (g : G K n) : inf (lr (E.ι g * d)) = ll E d (inf (lr g)) := by
  rw [KirillovKernel.lr_mul, AsC.lr_ι, infinite_part_action_eq]
set_option maxHeartbeats 800000 in
theorem asai_unfolding_identity (hC : Cmp) (hJ : Conj) (hU : CMBaseChange.AsaiUnfolding) {π : Cusp L (Fin (n + 1))} (u : π.Unitary)
    (μ : Measure (G K (n + 1))) (hμ : μ.IsHaarMeasure) {DN DP} (dN : IsRationalFundamentalDomain 0 μ DN) (dP : IsRationalFundamentalDomain n μ DP) {f : ArchimedeanGL₃ L (n + 1) → ℂ}
    {W} {Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ} (hW : Adm true π W) (hΦ : AdmΦ Φ) {w : ArchimedeanGL₃ L (n + 1) → ℂ} (w1 : w 1 = 1)
    {φ A : G L (n + 1) → ℂ} (eφ : PartialWhittakerCoefficient (χb L true) 1 φ = pW w W) (cA : Continuous A) (pA : IsMirabolicRationalInvariant A)
    (tA : ∀ x, ∃ φ' : G L (n + 1) → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ' ∧ ∀ p, lr p = lr 1 → A (p * x) = φ' p)
    (wA : ∀ h r, PartialWhittakerCoefficient (χK L) 1 A (h, r) = f h * PartialWhittakerCoefficient (χK L) 1 φ (1, r)) (s : ℂ)
    (i : IntegrableOn (fun g => A (E.ι g * (E.D _)⁻¹) * pf Φ (fin (lr g)) * (ad g : ℂ) ^ s) DP μ)
    (hi : IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ) :
    ∫ g in DP, A (E.ι g * (E.D _)⁻¹) * pf Φ (fin (lr g)) * (ad g : ℂ) ^ s ∂μ =
      ∫ g in DN, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g ∂μ := by
  have hn := n.succ_pos
  obtain ⟨c1, c2, -, -, c5, c6, c7, c8, c9, -⟩ := hC K L E (n + 1)
  have sb := (isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  let b : G K (n + 1) → ℂ := fun g => pf Φ (fin (lr g))
  have cb' : Continuous b := sb.1.continuous.comp (continuous_pi fun i => ((continuous_apply i).comp lr_cont).snd)
  let F : G K (n + 1) → ℂ := fun g => A (E.ι g * (E.D _)⁻¹) * b g
  have cF : Continuous F := (cA.comp (c1.mul continuous_const)).mul cb'
  change IntegrableOn (fun g => F g * (ad g : ℂ) ^ s) DP μ at i
  change ∫ g in DP, F g * (ad g : ℂ) ^ s ∂μ = _
  have LE := le_of E hC hn u hW hΦ
  have eB : ∀ g, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g =
      PartialWhittakerCoefficient (χK L) 1 A (E.κ g) * b g * (ad g : ℂ) ^ s := fun g => by
    have := LE.global_integrand_eq_pureTensor_equalRank (fun h => f (E.κI h)) (fun _ => 1) (fun _ => 1) s g
    simp only [mul_one, one_mul, finprod_one, localRankinSelbergIntegrand_eq_asaiLocalIntegrand] at this
    rw [← this, show E.κ g = ((E.κ g).1, (E.κ g).2) from rfl, wA, show χK L = χb L true from rfl, eφ, pW, w1, one_mul,
      fib (K := K) (LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS hW.2 _), (c7 g).1]
    simp only [(c7 g).2, mul_assoc]
    rfl
  have κm : ∀ a b : G K (n + 1), E.κ (a * b) = E.κ a * E.κ b := fun a b => by simp only [Emb.κ, map_mul]; group
  have cκ : Continuous (E.κ : G K (n + 1) → _) := (continuous_const.mul c1).mul continuous_const
  simp only [eB] at hi ⊢
  rw [funext eB] at hi
  refine hU K L E n μ DP DN _ _ hμ dP dN (cF.mul (ad_cpow_cont s)).measurable
    ((((W_cont LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK cA 1).comp cκ).mul cb').mul (ad_cpow_cont s)).measurable ?_ ?_ i hi fun x => ?_
  · intro γ a g
    simp only [F, b, lr_P hn γ a, ad_P γ a]
    obtain ⟨γ, a, rfl⟩ := a
    rw [map_mul, c2, mul_assoc (rationalToAdelicGL₄ L _ _), pA _ (mem_ΓR.2 fun i k hi hk => ?_)]
    show algebraMap K L (γ.val i k) = _
    rw [a i k hi hk]; split_ifs <;> simp
  · intro a ha g
    simp only [b, lr_N hn a ha, ad_N a ha, κm]
    rw [WK_mul_of_uniT (mirabolicAutomorphic_of_continuous_of_invariant cA pA) (c8 a ha).1, (c8 a ha).2, one_mul]
  · obtain ⟨φ', s', e'⟩ := tA (E.ι x * (E.D _)⁻¹)
    refine ⟨(b x * (ad x : ℂ) ^ s) • φ', sc_smul s' _, fun g h1 h2 => ?_⟩
    have l' : lr (E.ι g) = lr 1 := by rw [(c5 g).2.1, h1, ← (c5 1).2.1, map_one]
    have e1 : b (g * x) = b x := by simp only [b, lr_mul h1]
    rw [e1, ad_mul, h2, one_mul]
    constructor
    · simp only [F, e1, map_mul, mul_assoc, e' _ l', Pi.smul_apply, smul_eq_mul]; ring
    · have : _ = PartialWhittakerCoefficient (χK L) 1 A (E.D _ * _) := (hJ L E.δ).2.1 _ A cA pA (E.ι g * (E.ι x * (E.D _)⁻¹))
      rw [Emb.κ, mul_assoc (E.D _), map_mul, mul_assoc (E.ι g), ← this,
        show PartialWhittakerCoefficient (χa E.δ) 1 A (E.ι g * (E.ι x * (E.D _)⁻¹)) = PartialWhittakerCoefficient (χa E.δ) 1 (SymplecticTransfer.rt (E.ι x * (E.D _)⁻¹) A) (E.ι g) by
          simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc], WK_congr_of_lr_eq hn _ (a := SymplecticTransfer.rt _ A) (b := φ') (fun p hp => e' p hp) l']
      simp only [PartialWhittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
end AsaiGlobalIdentity
end CyclicBaseChange.A
end
end
