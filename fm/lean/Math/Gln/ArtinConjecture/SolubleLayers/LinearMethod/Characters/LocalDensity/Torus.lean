import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
open Filter Topology Multiplicative
noncomputable section
namespace ArtinSoluble.L.CharacterCase.DL
open Blk
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 G F : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (A : C.Rec.Ab K 𝒢)

theorem gal_artinMap (u : Kˣ) : A.gal (art K u) = A.art u :=
  let Y := ClassFieldTheory₃.model K
  let ⟨w, a, b⟩ := Y.artin_eq_iff.1 (mk_art_eq_artin K u).symm
  (A.art_eq_gal_of_recL Y.emb Y.eq w a b).symm

theorem wt_eq [NormedField F] [NormedAlgebra (PadicAlgCl p) F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F]
    {χ : C.Rec.Char p 𝒢} {k} (h : C.Rec.HasIntegerWeights (χ.on A.art) k) {δ : Kˣ →ₜ* Fˣ} (e : ∀ u, (δ u : F) = algebraMap (PadicAlgCl p) F (χ (A.gal (art K u))))
    (s : PadicAbsoluteGaloisGroup₂ p) : wt δ (s.toAlgHom.comp K.val) = k (C.Rec.emb K s) :=
  (wt_eq_int_iff δ (k ∘ C.Rec.ClassFieldTheory₂.toEmb)).2 ((C.Rec.ClassFieldTheory₂.hasWts_iff.1 h).mono fun u q => by rw [e, gal_artinMap, q, C.Rec.ClassFieldTheory₂.algebraicCharacterUnits_val]; rfl) _

theorem bounded (l : Kˣ →ₜ* Multiplicative ℚ_[p]) : ∃ B, ∀ u, ‖(l u).toAdd‖ ≤ B := by
  obtain ⟨v⟩ : Nonempty (BlockBundleRank.Val K) := inferInstance
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨B, h⟩ := (Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere (0 : K) 1)
    fun x m => ⟨.mk0 x (by rintro rfl; simp at m), rfl⟩).exists_bound_of_continuousOn (continuous_toAdd.comp (map_continuous l)).continuousOn
  refine ⟨B + ‖(l v.ϖ).toAdd‖, fun u => ?_⟩
  rw [← div_mul_cancel u (v.ϖ ^ v.v u), map_mul, map_zpow, toAdd_mul, toAdd_zpow]
  exact norm_add_le_of_le (h _ (mem_sphere_zero_iff_norm.2 (v.unit u))) (IsUltrametricDist.norm_zsmul_le _ _)

theorem full {n : ℕ} (j : 𝒢 →ₜ* Multiplicative (Fin n → ℤ_[p])) (inj : ∀ g, j g = 1 → IsOfFinOrder g) (l : Kˣ →ₜ* Multiplicative ℚ_[p]) :
    ∃ L : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℚ_[p], ∀ u, L (j (A.gal (art K u))) = l u := by
  obtain ⟨B, hB⟩ := bounded l
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (Pow.inv_p_pos p) B
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (PadicAlgCl p) ε0
  have small (u) : ‖(l u).toAdd • c‖ < (p : ℝ)⁻¹ := by
    rw [norm_smul]; exact (mul_le_mul (hB u) c1.le c0.le ((norm_nonneg _).trans (hB u))).trans_lt hε
  obtain ⟨η, hη⟩ := Chars.exists_char_padicLog_eq_of_norm_lt p (l := fun u => (l u).toAdd • c) ((continuous_toAdd.comp (map_continuous l)).smul continuous_const) (by simp [add_smul]) small
  obtain ⟨χ, rfl⟩ := A.artin_universal η fun u => (hη u).1.trans_lt ((small u).trans (Pow.inv_p_lt p))
  obtain ⟨ξ, hξ⟩ := Chars.exists_char_padicLog_eq (p := p) (Chars.continuous_padicLog_char p χ) (Chars.padicLog_char_apply_mul p χ)
  obtain ⟨ψ, rfl, -⟩ := Chars.exists_extend (p := p) j ξ fun g o => (hξ g).2 (padicLog_eq_zero_of_isOfFinOrder (((Units.coeHom _).comp χ.toMonoidHom).isOfFinOrder (inj g o)))
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (norm_pos_iff.1 c0)
  have cont : Continuous fun a : Fin n → ℤ_[p] => r (padicLogarithm (ψ (ofAdd a) : PadicAlgCl p)) := by
    refine Continuous.congr ?_ fun a => congrArg r (Chars.padicLog_char_pi ψ a).symm
    simp only [map_sum, ← Algebra.smul_def, map_smul]
    exact continuous_finset_sum _ fun i _ => (continuous_subtype_val.comp (continuous_apply i)).mul continuous_const
  refine ⟨⟨.mk' (fun g => ofAdd (r (padicLogarithm (ψ g : PadicAlgCl p)))) fun g h => by rw [Chars.padicLog_char_apply_mul p, map_add]; rfl, cont⟩, fun u => ?_⟩
  rw [gal_artinMap]
  exact toAdd.injective ((congrArg r ((hξ (A.art u)).1.trans (hη u).2)).trans (by rw [map_smul, hr, smul_eq_mul, mul_one]))

variable (K) in
theorem exists_log : ∃ l : Kˣ →ₜ* Multiplicative ℚ_[p], ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → (l u).toAdd = padicLogarithm (Algebra.norm ℚ_[p] (u : K)) := by
  let ε : PadicAbsoluteGaloisGroup₂ p →* ℚ_[p] := (PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom _)).comp
    ((cyclotomicCharacter (PadicAlgCl p) p).comp (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p)))
  have c : Continuous ε := continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)))
  have h (g) : HasLog p (ε g) := .of_norm p (PadicInt.norm_units (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv))
  have cf : Continuous fun g => padicLogarithm (ε g) := continuous_iff_continuousAt.2 fun g => (h g).continuousAt_padicLog.comp c.continuousAt
  refine ⟨onUnits ⟨.mk' (fun g => ofAdd (padicLogarithm (ε g.1))) fun a b => by rw [Subgroup.coe_mul, map_mul, (h _).padicLog_mul (h _)]; rfl,
    cf.comp continuous_subtype_val⟩, fun u l => congrArg padicLogarithm ((cyclotomicCharacter_artinMap u).trans ?_)⟩
  rw [← BlockBundleRank.ord, BlockBundleRank.ord_eq_zero.2 (HasLog.of_lt p l).norm_eq]; simp

theorem exists_edge (φ : Kˣ →ₜ* G) (ℓ : G →ₜ* Multiplicative ℚ_[p])
    (h : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → (ℓ (φ u)).toAdd = padicLogarithm (Algebra.norm ℚ_[p] (u : K))) : ∃ E : Edge p G, IsLocal E φ ∧ E.ℓ = ℓ ∧ E.D = ⊤ := by
  refine ⟨.of ℓ ⊤ (.subgroup ⊤ isClosed_univ) ⟨φ (StrictBoundaryNorm.gen K), trivial, fun e => ?_⟩, ⟨1, fun u l => ⟨trivial, (h u l).trans (one_smul _ _).symm⟩⟩, rfl, rfl⟩
  have := (h _ StrictBoundaryNorm.gen_lt).symm
  rw [e, toAdd_one, StrictBoundaryNorm.norm_gen, (HasLog.of_lt p (StrictBoundaryNorm.pow_lt p _)).padicLog_eq_zero_iff] at this
  obtain ⟨n, hn, e⟩ := (this.of_pow Module.finrank_pos.ne').exists_pow_eq_one
  norm_cast at e
  simp [hn.ne', hp.out.ne_zero] at e

end ArtinSoluble.L.CharacterCase.DL
