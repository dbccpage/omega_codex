import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.HeckeRecursionConstantTerm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt Blocks IntegralGLSubgroup unipotentRadicalGL zBlk IsHecke normalizedHaar)
open RankinSelbergTheory (G)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem split_at (v : Pl K) (y : G K n) : ∃ (y' : G K n) (h : GL (Fin n) (Fv K v)),
    y = y' * finitePlaceEmbeddingGL v h ∧ ∀ g, finitePlaceEmbeddingGL v g * y' = y' * finitePlaceEmbeddingGL v g := by
  refine ⟨y * (finitePlaceEmbeddingGL v (cp v y.2))⁻¹, cp v y.2, by simp, fun g => Prod.ext (by simp [finiteEmbedding_fst]) (gl_ext fun w => ?_)⟩
  by_cases e : w = v
  · subst e; simp [cp_jF_snd]
  · simp [localComponent_finiteEmbedding_of_ne₂ e]
theorem zBlk_comm (β : Blocks n) (v : Pl K) (i) (l : ∀ i, GL (β.B i) (Fv K v)) :
    Commute (zBlk β v i) (β.levi l) := by
  rw [← UnitaryConverseTheorem.B.levi_centralBlock]
  refine Commute.map (funext fun j => Units.ext ?_) β.levi
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
theorem rad_conj {β : Blocks n} {A : Type} [CommRing A] (l : ∀ i, GL (β.B i) A) {u : GL (Fin n) A}
    (hu : u ∈ unipotentRadicalGL β.wt A) : β.levi l * u * (β.levi l)⁻¹ ∈ unipotentRadicalGL β.wt A := by
  have := ((Blocks.hasLeviComponent_levi l).mul (l' := 1) (SymplecticTransfer.mem_unipotentRadicalGL_wt.1 hu)).mul (Blocks.hasLeviComponent_levi l).inv
  rw [mul_one, mul_inv_cancel] at this
  exact SymplecticTransfer.mem_unipotentRadicalGL_wt.2 this
theorem glob (β : Blocks n) (v : Pl K) (i : Fin β.r) :
    ∃ (N : ℕ) (f : Fin N → GL (Fin n) (Fv K v) → ℂ) (κ : Fin N → ℂ), (∀ k, IsHecke v (f k)) ∧
    ∀ ψ : G K n → ℂ, (∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), ψ (g * finitePlaceEmbeddingGL v k) = ψ g) →
      (∀ g, ∀ u ∈ unipotentRadicalGL β.wt (Fv K v), ψ (finitePlaceEmbeddingGL v u * g) = ψ g) → ∀ y,
      ψ (finitePlaceEmbeddingGL v (zBlk β v i) ^ N * y) = ∑ k, κ k * ∫ h, f k h * ψ (finitePlaceEmbeddingGL v (zBlk β v i) ^ (k : ℕ) * y * finitePlaceEmbeddingGL v h)
        ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v))) := by
  obtain ⟨N, f, κ, c, hc, hf, H⟩ := UnitaryConverseTheorem.B.sat_loc (LocalHarmonicAnalysis.Sph.e6Satake K n) β v i
  refine ⟨N, f, fun k => -κ k / c, hf, fun ψ hK hU y => ?_⟩
  obtain ⟨y', h, rfl, hy⟩ := split_at v y
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := SymplecticTransfer.iwasawa_GL h
  obtain ⟨l, hl⟩ := SymplecticTransfer.HeckeIntegralRelation.borel_exists_leviComponent_unitriangular_mul_diag (β := β) hu fun i => SymplecticTransfer.unif v ^ μ i
  have hu' : u * SymplecticTransfer.tμ n v μ * (β.levi l)⁻¹ ∈ unipotentRadicalGL β.wt (Fv K v) := Blocks.hasLeviComponent_iff_mul_inv_mem.1 hl
  obtain ⟨w, hw⟩ : ∃ w, w = u * SymplecticTransfer.tμ n v μ * (β.levi l)⁻¹ := ⟨_, rfl⟩
  have e0 : u * SymplecticTransfer.tμ n v μ = w * β.levi l := by simp [hw]
  rw [← hw] at hu'
  rw [e0]
  have inv : ∀ a ∈ unipotentRadicalGL β.wt (Fv K v), ∀ g, ψ (y' * finitePlaceEmbeddingGL v (a * g)) = ψ (y' * finitePlaceEmbeddingGL v g) := fun a ha g => by
    rw [map_mul, ← mul_assoc, ← hy, mul_assoc, hU _ a ha]
  have key : ∀ (e : ℕ) g, ψ (finitePlaceEmbeddingGL v (zBlk β v i) ^ e * (y' * finitePlaceEmbeddingGL v (w * β.levi l * k)) * finitePlaceEmbeddingGL v g) =
      ψ (y' * finitePlaceEmbeddingGL v (β.levi l * (zBlk β v i ^ e * (k * g)))) := fun e g => by
    have h1 := rad_conj (SymplecticTransfer.HeckeIntegralRelation.zB β v i ^ e) hu'
    rw [map_pow, UnitaryConverseTheorem.B.levi_centralBlock] at h1
    rw [← inv _ h1, ← map_pow, ← mul_assoc, hy, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
    congr 3
    rw [← mul_assoc (β.levi l), ← ((zBlk_comm β v i l).pow_left e).eq]
    group
  have := H ℂ (fun g => ψ (y' * finitePlaceEmbeddingGL v (β.levi l * g)))
    (fun g k hk => by rw [← mul_assoc, map_mul, ← mul_assoc, hK _ k hk])
    (fun g a ha => by
      show ψ _ = ψ _
      rw [← inv _ (rad_conj l ha) (β.levi l * g)]
      congr 3; group)
  have k1 := key N 1
  rw [map_one, mul_one, mul_one, ← mul_assoc (β.levi l), map_mul _ (β.levi l * _), ← mul_assoc y', hK _ k hk] at k1
  rw [k1]
  simp only [key]
  have k2 : ∀ e : Fin N, ∫ g, f e g * ψ (y' * finitePlaceEmbeddingGL v (β.levi l * (zBlk β v i ^ (e : ℕ) * (k * g))))
      ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v))) =
      ∫ g, f e g * ψ (y' * finitePlaceEmbeddingGL v (β.levi l * (zBlk β v i ^ (e : ℕ) * g)))
      ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v))) := fun e => by
    refine Eq.trans ?_ (integral_mul_left_eq_self _ k)
    simp only [((hf e).2 k hk _).1]
  simp only [k2, smul_eq_mul] at this ⊢
  refine mul_left_cancel₀ hc ?_
  rw [eq_neg_of_add_eq_zero_left this, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  field_simp
def twoB (n j : ℕ) (h0 : 0 < j) (h1 : j < n) : Blocks n where
  r := 2
  blk a := if a.val < j then 0 else 1
  mono a b h := by
    have : a.val ≤ b.val := h
    show (if a.val < j then 0 else 1 : Fin 2) ≤ if b.val < j then 0 else 1
    split_ifs <;> omega
  surj i := by
    fin_cases i
    · exact ⟨⟨0, by omega⟩, by simp [h0]⟩
    · exact ⟨⟨j, h1⟩, by simp⟩
theorem zBlk_two {j : ℕ} (h0 : 0 < j) (h1 : j < n) (v : Pl K) :
    zBlk (twoB n j h0 h1) v (1 : Fin 2) = diagOnesScalar j (SymplecticTransfer.unif v) := by
  rw [diagOnesScalar, eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  rw [Units.val_mul]
  unfold zBlk
  rw [SymplecticTransfer.diagonalGL_val]
  show _ * diagonal _ = diagonal _
  rw [diagonal_mul_diagonal]
  congr 1; funext a
  by_cases h : a.val < j <;> simp [twoB, h]
theorem rad_two {j : ℕ} (h0 : 0 < j) (h1 : j < n) {A : Type} [CommRing A] {u : GL (Fin n) A}
    (hu : u ∈ unipotentRadicalGL (twoB n j h0 h1).wt A) : ∃ x : RamanujanSelberg.Blk n j → A, u = RamanujanSelberg.uni x := by
  refine ⟨fun p => u.val p.1.1 p.1.2, Units.ext (Matrix.ext fun a b => ?_)⟩
  show _ = (1 : Matrix _ _ A) a b + RamanujanSelberg.blk _ a b
  by_cases h : a.val < j ∧ j ≤ b.val
  · rw [one_apply_ne (by rintro rfl; omega)]; simp [RamanujanSelberg.blk, h]
  · rw [SymplecticTransfer.mem_unipotentRadicalGL.1 hu a b]
    · simp [RamanujanSelberg.blk, h]
    · simp only [Blocks.wt, twoB]
      split_ifs <;> omega
theorem finitePlaceInclusion_unipotent {j : ℕ} (v : Pl K) (x : RamanujanSelberg.Blk n j → Fv K v) :
    (finitePlaceEmbeddingGL v (RamanujanSelberg.uni x) : G K n) = adelicUnipotent fun p => ((0, upd v 0 (x p)) : AdeleRingProduct K) := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => ?_))
    (funext fun w => Units.ext (Matrix.ext fun a b => ?_))) (Units.ext (Matrix.ext fun a b => ext_ev fun w => ?_))
  · show (1 : Matrix _ _ ℝ) a b = LocalHarmonicAnalysis.FlathNumberField.eR w ((1 : Matrix _ _ (AdeleRingProduct K)) a b + RamanujanSelberg.blk _ a b)
    rw [map_add]
    by_cases h : a.val < j ∧ j ≤ b.val <;> simp [RamanujanSelberg.blk, h, one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w)]
    rfl
  · show (1 : Matrix _ _ ℂ) a b = LocalHarmonicAnalysis.FlathNumberField.eC w ((1 : Matrix _ _ (AdeleRingProduct K)) a b + RamanujanSelberg.blk _ a b)
    rw [map_add]
    by_cases h : a.val < j ∧ j ≤ b.val <;> simp [RamanujanSelberg.blk, h, one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w)]
    rfl
  · show ev w (upd v ((1 : Matrix _ _ (FiniteAdeles₄ K)) a b) ((1 : Matrix _ _ (Fv K v)) a b + RamanujanSelberg.blk x a b)) =
      ev w (((1 : Matrix _ _ (AdeleRingProduct K)) a b).2 + (RamanujanSelberg.blk (fun p => ((0, upd v 0 (x p)) : AdeleRingProduct K)) a b).2)
    by_cases e : w = v
    · subst e
      by_cases h : a.val < j ∧ j ≤ b.val <;>
        simp [RamanujanSelberg.blk, h, one_apply, apply_ite (ev w), ev_update_self, apply_ite Prod.snd]
    · by_cases h : a.val < j ∧ j ≤ b.val <;>
        simp [RamanujanSelberg.blk, h, one_apply, apply_ite (ev w), ev_update_ne e, apply_ite Prod.snd]
theorem integrable_constantTerm_integrand₂ {j : ℕ} (M : ConstantTermMeasure K n j) {φ : Fa K n} (hφ : IsBorelLocallyBounded φ) (y : G K n) :
    letI := M.ms; Integrable (fun z => φ (adelicUnipotent (M.x z) * y)) M.ν := by
  letI := M.ms
  haveI := M.prob
  obtain ⟨b, hb⟩ := hφ.2 _ (M.cpt.image (continuous_id.mul continuous_const : Continuous fun g : G K n => g * y))
  exact Integrable.of_bound (hφ.1.comp ((continuous_id.mul continuous_const :
    Continuous fun g : G K n => g * y).measurable.comp M.mx)).aestronglyMeasurable b
    (.of_forall fun z => hb _ ⟨_, M.mem z, rfl⟩)
theorem constantTerm_hecke_eq_integral {j : ℕ} (M : ConstantTermMeasure K n j) {v : Pl K} {f : GL (Fin n) (Fv K v) → ℂ} (hf : IsHecke v f) {φ : Fa K n}
    (hφ : IsBorelLocallyBounded φ) (hK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), φ (g * finitePlaceEmbeddingGL v k) = φ g) (y : G K n) :
    M.ct (fun g => ∫ h, f h * φ (g * finitePlaceEmbeddingGL v h) ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v)))) y =
      ∫ h, f h * M.ct φ (y * finitePlaceEmbeddingGL v h) ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v))) := by
  letI := M.ms
  haveI : SecondCountableTopology (GL (Fin n) (Fv K v)) := SymplecticTransfer.glSecondCountable
  obtain ⟨T, hT⟩ := SymplecticTransfer.HeckeIntegralRelation.int_fin SymplecticTransfer.integralGLSubgroup_open (normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v)))) SymplecticTransfer.haarGL_K
    (fun g k hk => (hf.2 k hk g).2) hf.1
  have a : ∀ ψ : Fa K n, (∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), ψ (g * finitePlaceEmbeddingGL v k) = ψ g) → ∀ g,
      ∫ h, f h * ψ (g * finitePlaceEmbeddingGL v h) ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v))) =
      ∑ t ∈ T, f t * ψ (g * finitePlaceEmbeddingGL v t) := fun ψ hψ g =>
    hT ℂ (fun h => ψ (g * finitePlaceEmbeddingGL v h)) fun h k hk => by
      show ψ _ = ψ _
      rw [map_mul, ← mul_assoc, hψ _ k hk]
  rw [a (M.ct φ) fun g k hk => by simp only [ConstantTermMeasure.ct, ← mul_assoc, hK _ k hk]]
  rw [funext (a φ hK)]
  simp only [ConstantTermMeasure.ct, mul_assoc]
  rw [integral_finsetSum _ fun t _ => (integrable_constantTerm_integrand₂ M hφ _).const_mul _]
  simp only [integral_const_mul]
end IsobaricSumTheory.HeckeRecursionConstantTerm
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
theorem heckeRecursionConstantTerm_holds : HeckeRecursionConstantTerm := by
  intro _ _ K _ _ n v j h0 h1 M
  obtain ⟨N, f, κ, hf, H⟩ := HeckeRecursionConstantTerm.glob (HeckeRecursionConstantTerm.twoB n j h0 h1) v (1 : Fin 2)
  refine ⟨N, f, κ, hf, fun φ hφ hL hK y => ?_⟩
  have hK' : ∀ g, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), φ (g * finitePlaceEmbeddingGL v k) = φ g := fun g k hk => congrFun (hK k hk) g
  have := H (M.ct φ) (fun g k hk => by simp only [ConstantTermMeasure.ct, ← mul_assoc, hK' _ k hk]) (fun g u hu => by
    obtain ⟨x, rfl⟩ := HeckeRecursionConstantTerm.rad_two h0 h1 hu
    rw [HeckeRecursionConstantTerm.finitePlaceInclusion_unipotent]
    exact M.invN φ hφ hL _ g) y
  rw [HeckeRecursionConstantTerm.zBlk_two] at this
  refine this.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [HeckeRecursionConstantTerm.constantTerm_hecke_eq_integral M (hf k) hφ hK']
  rfl
end IsobaricSumTheory
end
