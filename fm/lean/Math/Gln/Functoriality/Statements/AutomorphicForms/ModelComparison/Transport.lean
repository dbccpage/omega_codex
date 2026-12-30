import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
namespace ModelTransport₂
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n)

def pre : Fa K n ≃ₗ[ℂ] AdelicFunction K n := LinearEquiv.funCongrLeft ℂ ℂ e.toMulEquiv.toEquiv

theorem pre_apply (f : Fa K n) (g : RamanujanSelberg.G K n) : pre e f g = f (e g) := rfl

theorem pl_eq_map_pre (U : Submodule ℂ (Fa K n)) : pl e U = U.map (pre e).toLinearMap := rfl

theorem pre_mem_pl_iff {U : Submodule ℂ (Fa K n)} {f : Fa K n} : pre e f ∈ pl e U ↔ f ∈ U := by
  rw [pl_eq_map_pre]
  constructor
  · rintro ⟨g, hg, h⟩
    have := (pre e).injective h
    subst this; exact hg
  · exact fun h => ⟨f, h, rfl⟩

theorem pl_surjective₂ (U : Submodule ℂ (AdelicFunction K n)) : ∃ U', U = pl e U' :=
  ⟨U.map (pre e).symm.toLinearMap, by
    rw [pl_eq_map_pre, ← Submodule.map_comp]; simp⟩

theorem pl_le_pl_iff {A B : Submodule ℂ (Fa K n)} : pl e A ≤ pl e B ↔ A ≤ B := by
  constructor
  · intro h f hf; exact (pre_mem_pl_iff e).1 (h ((pre_mem_pl_iff e).2 hf))
  · intro h x hx
    obtain ⟨f, hf, rfl⟩ := hx
    exact (pre_mem_pl_iff e).2 (h hf)

theorem transportSubmodule_inj {A B : Submodule ℂ (Fa K n)} : pl e A = pl e B ↔ A = B := by
  constructor
  · intro h; exact le_antisymm ((pl_le_pl_iff e).1 h.le) ((pl_le_pl_iff e).1 h.ge)
  · rintro rfl; rfl

theorem pl_lt_pl_iff {A B : Submodule ℂ (Fa K n)} : pl e A < pl e B ↔ A < B := by
  simp only [lt_iff_le_not_ge, pl_le_pl_iff]

theorem rt_pre_eq_pre_rt (g : RamanujanSelberg.G K n) (f : Fa K n) : AutomorphicRepresentation.rt g (pre e f) = pre e (rt (e g) f) := by
  funext x; simp [AutomorphicRepresentation.rt, SymplecticTransfer.rt, pre_apply]

theorem lie_pre {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n) (X : Matrix (Fin n) (Fin n) 𝕜) (f : Fa K n) :
    RamanujanSelberg.lie j X (pre e f) = pre e (lieDerivativeAlong (e.toMulEquiv.toMonoidHom.comp j) X f) := by
  funext x
  simp only [pre_apply, RamanujanSelberg.lie, lieDerivativeAlong, matrixExpGL, map_mul]
  rfl

theorem lie_id {𝕜 : Type} [RCLike 𝕜] (X : Matrix (Fin n) (Fin n) 𝕜) (f : GLFin n 𝕜 → ℂ) :
    RamanujanSelberg.lie (.id _) X f = lieDerivativeAlong (.id _) X f := rfl

theorem hecke_pre (hf : ∀ v k, e (RamanujanSelberg.finitePlaceEmbedding v k) = finitePlaceEmbeddingGL v k) (v : Pl K) (t : GLv (Fin n) v) (f : Fa K n) :
    RamanujanSelberg.hecke v t (pre e f) = pre e (hk v t f) := by
  funext x
  simp only [RamanujanSelberg.hecke, hk, pre_apply, map_mul, hf]

theorem atInf_iff (h : ∀ P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop,
      (AtInf fun 𝕜 _ j => P 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) ↔ AtI P)
    (Q' : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* RamanujanSelberg.G K n) → Prop)
    (Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop)
    (hq : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n), Q' 𝕜 j ↔ Q 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) :
    AtInf Q' ↔ AtI Q := by
  rw [← h Q]; unfold AtInf
  exact forall_congr' fun w => and_congr (forall_congr' fun a => hq _ _)
    (forall_congr' fun a => imp_congr_right fun _ => hq _ _)

theorem stable_iff (c : GL (Fin n) (InfiniteAdeleSpace K) ≃* ArchimedeanGL₃ K n)
    (h1 : ∀ h, e (jArch h) = (c h, 1)) (h2 : ∀ h, e (finiteAdelicInclusion h) = (1, h))
    (h3 : ∀ h, h ∈ UnitaryMatrices n (InfiniteAdeleSpace K) ↔ c h ∈ ArchimedeanMaximalCompactGL K n)
    (h4 : ∀ P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop,
      (AtInf fun 𝕜 _ j => P 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) ↔ AtI P) (V : Submodule ℂ (Fa K n)) :
    Stable (pl e V) ↔ IsAdelicLieCompactSubmodule V := by
  have key : ∀ f : Fa K n, ((AtInf fun _ _ j => ∀ X, RamanujanSelberg.lie j X (pre e f) ∈ pl e V) ∧
      (∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace K), AutomorphicRepresentation.rt (jArch k) (pre e f) ∈ pl e V) ∧ ∀ h, AutomorphicRepresentation.rt (finiteAdelicInclusion h) (pre e f) ∈ pl e V) ↔
      ((AtI fun _ _ j => ∀ X, lieDerivativeAlong j X f ∈ V) ∧
      (∀ k ∈ ArchimedeanMaximalCompactGL K n, rt ((k, 1) : GK K n) f ∈ V) ∧ ∀ h, rt ((1, h) : GK K n) f ∈ V) := by
    intro f
    refine and_congr (atInf_iff e h4 _ _ fun 𝕜 _ j => ?_) (and_congr ?_ ?_)
    · simp only [lie_pre, pre_mem_pl_iff]
    · simp only [rt_pre_eq_pre_rt, pre_mem_pl_iff, h1]
      constructor
      · intro h k hk
        obtain ⟨k', rfl⟩ := c.surjective k
        exact h k' ((h3 k').2 hk)
      · intro h k hk
        exact h _ ((h3 k).1 hk)
    · simp only [rt_pre_eq_pre_rt, pre_mem_pl_iff, h2]
  constructor
  · intro h f hf
    exact (key f).1 (h _ ((pre_mem_pl_iff e).2 hf))
  · intro h x hx
    obtain ⟨f, hf, rfl⟩ := hx
    exact (key f).2 (h f hf)

theorem irr_iff (hs : ∀ V, Stable (pl e V) ↔ IsAdelicLieCompactSubmodule V) (W V : Submodule ℂ (Fa K n)) :
    IrrSub (pl e W) (pl e V) ↔ IsIrreducibleAdelicSubquotient W V := by
  unfold IrrSub IsIrreducibleAdelicSubquotient
  refine and_congr (hs W) (and_congr (hs V) (and_congr (pl_lt_pl_iff e) ?_))
  constructor
  · intro h U h1 h2 h3
    have := h (pl e U) ((hs U).2 h1) ((pl_le_pl_iff e).2 h2) ((pl_le_pl_iff e).2 h3)
    simpa only [transportSubmodule_inj] using this
  · intro h U h1 h2 h3
    obtain ⟨U, rfl⟩ := pl_surjective₂ e U
    have := h U ((hs U).1 h1) ((pl_le_pl_iff e).1 h2) ((pl_le_pl_iff e).1 h3)
    simpa only [transportSubmodule_inj] using this

theorem ex_iff {Y : Type} [AddCommGroup Y] [Module ℂ Y] (S' : (Y →ₗ[ℂ] AdelicFunction K n) → Prop) (S : (Y →ₗ[ℂ] Fa K n) → Prop)
    (h : ∀ T, S' ((pre e).toLinearMap ∘ₗ T) ↔ S T) : (∃ T, S' T) ↔ ∃ T, S T := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨(pre e).symm.toLinearMap ∘ₗ T, (h _).1 ?_⟩
    have : (pre e).toLinearMap ∘ₗ ((pre e).symm.toLinearMap ∘ₗ T) = T := by
      ext y; simp
    rwa [this]
  · rintro ⟨T, hT⟩
    exact ⟨_, (h T).2 hT⟩

theorem pre_sub_mem {U : Submodule ℂ (Fa K n)} {a b : Fa K n} : pre e a - pre e b ∈ pl e U ↔ a - b ∈ U := by
  rw [← map_sub, pre_mem_pl_iff]

theorem loc_iff (hf : ∀ v k, e (RamanujanSelberg.finitePlaceEmbedding v k) = finitePlaceEmbeddingGL v k) {W V : Submodule ℂ (Fa K n)} (ρ : Rep K n)
    (hW : ρ.W = pl e W) (hV : ρ.V = pl e V) (v : Pl K) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ (GLv (Fin n) v) Y) : ρ.Loc v σ ↔ IsSubquotientLocalComponent W V v σ := by
  unfold Rep.Loc IsSubquotientLocalComponent
  rw [hW, hV]
  refine ex_iff e _ _ fun T => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rt_pre_eq_pre_rt, pre_mem_pl_iff, pre_sub_mem, hf]

theorem recv_iff (hk : ∀ (𝕜 : Type) [RCLike 𝕜] k, k ∈ UnitaryMatrices n 𝕜 ↔ k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {W V : Submodule ℂ (Fa K n)} (ρ : Rep K n)
    (hW : ρ.W = pl e W) (hV : ρ.V = pl e V) (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n)
    (M : Set (GLFin n 𝕜 → ℂ)) : ρ.Receives j M ↔ SubquotientReceivesModule W V (e.toMulEquiv.toMonoidHom.comp j) M := by
  unfold Rep.Receives SubquotientReceivesModule
  rw [hW, hV]
  refine ex_iff e _ _ fun T => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rt_pre_eq_pre_rt, lie_pre, pre_mem_pl_iff, pre_sub_mem, hk, lie_id]
  rfl

theorem sat_iff (hf : ∀ v k, e (RamanujanSelberg.finitePlaceEmbedding v k) = finitePlaceEmbeddingGL v k) {W V : Submodule ℂ (Fa K n)} (ρ : Rep K n)
    (hW : ρ.W = pl e W) (hV : ρ.V = pl e V) (v : Pl K) (a : Multiset ℂ) : ρ.HasSatakeParameters v a ↔ HasSubquotientSatakeParameter W V v a := by
  unfold Rep.HasSatakeParameters HasSubquotientSatakeParameter
  rw [hW, hV]
  refine and_congr_right fun _ => ?_
  have key : ∀ f : Fa K n, (f ∉ W ∧ (∀ k ∈ RamanujanSelberg.KO v n, AutomorphicRepresentation.rt (RamanujanSelberg.finitePlaceEmbedding v k) (pre e f) = pre e f) ∧ ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ n,
      RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) (pre e f) - ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) • pre e f ∈ pl e W) ↔
      (f ∉ W ∧ (∀ k ∈ RamanujanSelberg.KO v n, rt (finitePlaceEmbeddingGL v k) f = f) ∧ ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ n,
      hk v (RamanujanSelberg.blockScalarDiagonal i ϖ) f - ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) • f ∈ W) := by
    intro f
    simp only [rt_pre_eq_pre_rt, hecke_pre e hf, hf, EmbeddingLike.apply_eq_iff_eq, ← map_smul, pre_sub_mem]
  constructor
  · rintro ⟨x, ⟨f, hf', rfl⟩, h⟩
    refine ⟨f, hf', (key f).1 ⟨fun h' => h.1 ((pre_mem_pl_iff e).2 h'), h.2⟩⟩
  · rintro ⟨f, hf', h⟩
    have := (key f).2 h
    exact ⟨pre e f, (pre_mem_pl_iff e).2 hf', fun h' => this.1 ((pre_mem_pl_iff e).1 h'), this.2⟩

end ModelTransport₂
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
namespace ModelTransport₂
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n)

def conjugation₂ (T : Fa K n →ₗ[ℂ] Fa K n) : AdelicFunction K n →ₗ[ℂ] AdelicFunction K n :=
  (pre e).toLinearMap ∘ₗ T ∘ₗ (pre e).symm.toLinearMap

theorem cnj_apply_pre (T : Fa K n →ₗ[ℂ] Fa K n) (f : Fa K n) : conjugation₂ e T (pre e f) = pre e (T f) := by
  simp [conjugation₂]

theorem cnj_surjective (T' : AdelicFunction K n →ₗ[ℂ] AdelicFunction K n) : ∃ T, T' = conjugation₂ e T :=
  ⟨(pre e).symm.toLinearMap ∘ₗ T' ∘ₗ (pre e).toLinearMap, by ext f x; simp [conjugation₂]⟩

theorem pl_map_sup (A B : Submodule ℂ (Fa K n)) : pl e (A ⊔ B) = pl e A ⊔ pl e B := by
  simp only [pl_eq_map_pre, Submodule.map_sup]

theorem map_pl_cnj (T : Fa K n →ₗ[ℂ] Fa K n) (A : Submodule ℂ (Fa K n)) : (pl e A).map (conjugation₂ e T) = pl e (A.map T) := by
  ext x
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨T f, ⟨f, hf, rfl⟩, (cnj_apply_pre e T f).symm⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨pre e f, (pre_mem_pl_iff e).2 hf, cnj_apply_pre e T f⟩

theorem iso_iff (c : GL (Fin n) (InfiniteAdeleSpace K) ≃* ArchimedeanGL₃ K n)
    (h1 : ∀ h, e (jArch h) = (c h, 1)) (h2 : ∀ h, e (finiteAdelicInclusion h) = (1, h))
    (h3 : ∀ h, h ∈ UnitaryMatrices n (InfiniteAdeleSpace K) ↔ c h ∈ ArchimedeanMaximalCompactGL K n)
    (h4 : ∀ P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop,
      (AtInf fun 𝕜 _ j => P 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) ↔ AtI P)
    {W V : Submodule ℂ (Fa K n)} (ρ : Rep K n) (hW : ρ.W = pl e W) (hV : ρ.V = pl e V) (V₀ V₁ : Submodule ℂ (Fa K n)) :
    ρ.IsoTo (pl e V₀) (pl e V₁) ↔ IsAdelicSubquotientIso V₀ V₁ W V := by
  unfold Rep.IsoTo IsAdelicSubquotientIso
  rw [hW, hV]
  have key : ∀ T : Fa K n →ₗ[ℂ] Fa K n, ∀ f : Fa K n,
      ((conjugation₂ e T (pre e f) ∈ pl e W ↔ pre e f ∈ pl e V₀) ∧
        (AtInf fun _ _ j => ∀ X, conjugation₂ e T (RamanujanSelberg.lie j X (pre e f)) - RamanujanSelberg.lie j X (conjugation₂ e T (pre e f)) ∈ pl e W) ∧
        (∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace K), conjugation₂ e T (AutomorphicRepresentation.rt (jArch k) (pre e f)) - AutomorphicRepresentation.rt (jArch k) (conjugation₂ e T (pre e f)) ∈ pl e W) ∧
        ∀ h, conjugation₂ e T (AutomorphicRepresentation.rt (finiteAdelicInclusion h) (pre e f)) - AutomorphicRepresentation.rt (finiteAdelicInclusion h) (conjugation₂ e T (pre e f)) ∈ pl e W) ↔
      ((T f ∈ W ↔ f ∈ V₀) ∧ (AtI fun _ _ j => ∀ X, T (lieDerivativeAlong j X f) - lieDerivativeAlong j X (T f) ∈ W) ∧
        (∀ k ∈ ArchimedeanMaximalCompactGL K n, T (rt ((k, 1) : GK K n) f) - rt ((k, 1) : GK K n) (T f) ∈ W) ∧
        ∀ h, T (rt ((1, h) : GK K n) f) - rt ((1, h) : GK K n) (T f) ∈ W) := by
    intro T f
    refine and_congr ?_ (and_congr (atInf_iff e h4 _ _ fun 𝕜 _ j => ?_) (and_congr ?_ ?_))
    · simp only [cnj_apply_pre, pre_mem_pl_iff]
    · simp only [lie_pre, cnj_apply_pre, pre_sub_mem]
    · simp only [rt_pre_eq_pre_rt, cnj_apply_pre, pre_sub_mem, h1]
      constructor
      · intro h k hk
        obtain ⟨k', rfl⟩ := c.surjective k
        exact h k' ((h3 k').2 hk)
      · intro h k hk
        exact h _ ((h3 k).1 hk)
    · simp only [rt_pre_eq_pre_rt, cnj_apply_pre, pre_sub_mem, h2]
  have main : ∀ T : Fa K n →ₗ[ℂ] Fa K n,
      ((pl e V₁).map (conjugation₂ e T) ⊔ pl e W = pl e V ∧ ∀ f ∈ pl e V₁,
        (conjugation₂ e T f ∈ pl e W ↔ f ∈ pl e V₀) ∧
        (AtInf fun _ _ j => ∀ X, conjugation₂ e T (RamanujanSelberg.lie j X f) - RamanujanSelberg.lie j X (conjugation₂ e T f) ∈ pl e W) ∧
        (∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace K), conjugation₂ e T (AutomorphicRepresentation.rt (jArch k) f) - AutomorphicRepresentation.rt (jArch k) (conjugation₂ e T f) ∈ pl e W) ∧
        ∀ h, conjugation₂ e T (AutomorphicRepresentation.rt (finiteAdelicInclusion h) f) - AutomorphicRepresentation.rt (finiteAdelicInclusion h) (conjugation₂ e T f) ∈ pl e W) ↔
      (V₁.map T ⊔ W = V ∧ ∀ f ∈ V₁, (T f ∈ W ↔ f ∈ V₀) ∧ (AtI fun _ _ j => ∀ X, T (lieDerivativeAlong j X f) - lieDerivativeAlong j X (T f) ∈ W) ∧
        (∀ k ∈ ArchimedeanMaximalCompactGL K n, T (rt ((k, 1) : GK K n) f) - rt ((k, 1) : GK K n) (T f) ∈ W) ∧
        ∀ h, T (rt ((1, h) : GK K n) f) - rt ((1, h) : GK K n) (T f) ∈ W) := by
    intro T
    refine and_congr (by rw [map_pl_cnj, ← pl_map_sup, transportSubmodule_inj]) ?_
    constructor
    · intro h f hf
      exact (key T f).1 (h _ ((pre_mem_pl_iff e).2 hf))
    · intro h x hx
      obtain ⟨f, hf, rfl⟩ := hx
      exact (key T f).2 (h f hf)
  constructor
  · rintro ⟨T', hT'⟩
    obtain ⟨T, rfl⟩ := cnj_surjective e T'
    exact ⟨T, (main T).1 hT'⟩
  · rintro ⟨T, hT⟩
    exact ⟨conjugation₂ e T, (main T).2 hT⟩

theorem cc_iff (hc : ∀ z : IdeleGroup₃ K, ∃ z', e (RamanujanSelberg.blockScalarDiagonal n z') = scA z) (hc' : ∀ z', ∃ z : IdeleGroup₃ K, e (RamanujanSelberg.blockScalarDiagonal n z') = scA z)
    {V : Submodule ℂ (Fa K n)} (ρ : Rep K n) (hW : ρ.W = pl e ⊥) (hV : ρ.V = pl e V) (om : Hecke K) (hcc : HasHeckeCentralCharacter V om)
    (B : (RamanujanSelberg.Ad K)ˣ → ℝ) (B' : IdeleGroup₃ K → ℝ) (hB : ∀ z' z, e (RamanujanSelberg.blockScalarDiagonal n z') = scA z → B z' = B' z) :
    (∀ z : (RamanujanSelberg.Ad K)ˣ, ∃ c : ℂ, ‖c‖ = B z ∧ ∀ φ ∈ ρ.V, AutomorphicRepresentation.rt (RamanujanSelberg.blockScalarDiagonal n z) φ - c • φ ∈ ρ.W) ↔
      ∀ z, ‖(om.χ z : ℂ)‖ = B' z := by
  have hrt : ∀ f ∈ V, ∀ z : IdeleGroup₃ K, rt (scA z : GK K n) f = (om.χ z : ℂ) • f := by
    intro f hf z
    funext g
    simp only [SymplecticTransfer.rt, Pi.smul_apply, smul_eq_mul]
    rw [← adelicScalar_comm, hcc f hf]
  have hlt : (⊥ : Submodule ℂ (Fa K n)) < V := by
    have := ρ.irr.2.2.1
    rw [hW, hV] at this
    exact (pl_lt_pl_iff e).1 this
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt.ne'
  constructor
  · intro h z
    obtain ⟨z', hz⟩ := hc z
    obtain ⟨c, hc1, hc2⟩ := h z'
    have h3 := hc2 (pre e f) (hV ▸ (pre_mem_pl_iff e).2 hf)
    rw [hW, rt_pre_eq_pre_rt, hz, hrt f hf z, ← map_smul, pre_sub_mem, Submodule.mem_bot, ← sub_smul] at h3
    have h4 : (om.χ z : ℂ) - c = 0 := (smul_eq_zero.1 h3).resolve_right hf0
    rw [sub_eq_zero.1 h4, hc1, hB z' z hz]
  · intro h z'
    obtain ⟨z, hz⟩ := hc' z'
    refine ⟨om.χ z, (h z).trans (hB z' z hz).symm, ?_⟩
    intro φ hφ
    rw [hV] at hφ
    obtain ⟨g, hg, rfl⟩ := hφ
    rw [hW]
    change AutomorphicRepresentation.rt (RamanujanSelberg.blockScalarDiagonal n z') (pre e g) - _ • pre e g ∈ _
    rw [rt_pre_eq_pre_rt, hz, hrt g hg z, ← map_smul, pre_sub_mem, sub_self]
    exact Submodule.zero_mem _

theorem det_dia_eq_pow (z : (RamanujanSelberg.Ad K)ˣ) (m : ℕ) : (RamanujanSelberg.blockScalarDiagonal m z : RamanujanSelberg.G K m).val.det = z.val ^ m := by
  simp [RamanujanSelberg.blockScalarDiagonal, det_diagonal]

theorem abs_mul (h0 : E0) (u w : (RamanujanSelberg.Ad K)ˣ) : adelicAbs (u * w).val = adelicAbs u.val * adelicAbs w.val := by
  obtain ⟨e₁, he₁⟩ := RamanujanSelberg.exists_adelicModelComparison K 1
  obtain ⟨c, l, -, -, -, -, -, -, -, h, -⟩ := h0 K 1 e₁ he₁
  have := h (RamanujanSelberg.blockScalarDiagonal 1 u * RamanujanSelberg.blockScalarDiagonal 1 w)
  rw [Units.val_mul, Matrix.det_mul, det_dia_eq_pow, det_dia_eq_pow, map_mul, adelicDet_mul, ideleNorm_mul₃, ← h, ← h, det_dia_eq_pow, det_dia_eq_pow] at this
  simpa using this

theorem abs_pos (h0 : E0) (u : (RamanujanSelberg.Ad K)ˣ) : 0 < adelicAbs u.val := by
  obtain ⟨e₁, he₁⟩ := RamanujanSelberg.exists_adelicModelComparison K 1
  obtain ⟨c, l, -, -, -, -, -, -, -, h, -⟩ := h0 K 1 e₁ he₁
  have := h (RamanujanSelberg.blockScalarDiagonal 1 u)
  rw [det_dia_eq_pow, pow_one] at this
  rw [this]; exact ideleNorm_pos₂ _

theorem abs_pow (h0 : E0) (u : (RamanujanSelberg.Ad K)ˣ) (m : ℕ) (h1 : adelicAbs (1 : (RamanujanSelberg.Ad K)ˣ).val = 1) :
    adelicAbs (u ^ m).val = adelicAbs u.val ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ, abs_mul h0, ih, pow_succ]

theorem abs_one (h0 : E0) : adelicAbs (1 : (RamanujanSelberg.Ad K)ˣ).val = 1 := by
  have h := abs_mul h0 (1 : (RamanujanSelberg.Ad K)ˣ) 1
  have p := abs_pos h0 (1 : (RamanujanSelberg.Ad K)ˣ)
  rw [mul_one] at h
  exact (mul_eq_left₀ p.ne').1 h.symm

theorem abs_eq (h0 : E0) (he : RamanujanSelberg.IsAdelicModelComparison e) (hn : 0 < n) (z' : (RamanujanSelberg.Ad K)ˣ) (z : IdeleGroup₃ K) (hz : e (RamanujanSelberg.blockScalarDiagonal n z') = scA z) :
    adelicAbs z'.val = abI z := by
  obtain ⟨c, l, -, -, -, -, -, -, -, h, -⟩ := h0 K n e he
  have h2 := h (RamanujanSelberg.blockScalarDiagonal n z')
  rw [hz, det_dia_eq_pow, adelicDet_adelicScalar, idelicNorm_pow, Fintype.card_fin, ← Units.val_pow_eq_pow_val, abs_pow h0 _ _ (abs_one h0)] at h2
  exact (pow_left_inj₀ (abs_pos h0 z').le (ideleNorm_pos₂ z).le hn.ne').1 h2

end ModelTransport₂

theorem e2 : E2 := by
  unfold E2 ForAllGroupModelEquivalences
  intro h0 K _ _ n e he
  obtain ⟨c, l, h1, h2, -, -, h5, -, -, h8, h9, h10⟩ := h0 K n e he
  obtain ⟨-, hf, -, -, hc, hc'⟩ := RamanujanSelberg.isoB K n e he
  have hs := ModelTransport₂.stable_iff e c h1 h2 h5 h10
  refine ⟨ModelTransport₂.pl_surjective₂ e, fun W V => ⟨hs V, ModelTransport₂.irr_iff e hs W V, fun ρ hW hV =>
    ⟨fun v Y _ _ σ => ModelTransport₂.loc_iff e hf ρ hW hV v Y σ, fun 𝕜 _ j M => ModelTransport₂.recv_iff e h9 ρ hW hV 𝕜 j M,
      ModelTransport₂.sat_iff e hf ρ hW hV, ModelTransport₂.iso_iff e c h1 h2 h5 h10 ρ hW hV, ?_⟩⟩⟩
  rintro rfl om hcc x
  refine ⟨ModelTransport₂.cc_iff e hc hc' ρ hW hV om hcc _ _ ?_, ModelTransport₂.cc_iff e hc hc' ρ hW hV om hcc (fun _ => 1) (fun _ => 1) fun _ _ _ => rfl⟩
  intro z' z hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ModelTransport₂.abs_eq e h0 he hn z' z hz]

end AutomorphicRepComparison
end
end
