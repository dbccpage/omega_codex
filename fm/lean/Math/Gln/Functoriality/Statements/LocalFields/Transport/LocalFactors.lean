import Gln.Functoriality.Statements.LocalFields.Transport.Defs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
open Matrix MeasureTheory
noncomputable section
namespace LocalFieldTransport
namespace LocalFactorsTransport
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF} {m n j : ℕ} (T : Tr k x)

theorem det_map (M : Matrix (Fin n) (Fin n) k.K) : (M.map T.c).det = T.c M.det :=
  (RingHom.map_det T.c.toRingHom M).symm

theorem ab_det (g : k.G n) : k.ab g.val.det = ‖(T.gm n g).val.det‖ := by
  have h : (T.gm n g).val = g.val.map T.c := rfl
  rw [h, det_map, T.ab]

theorem ev_gm (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) k.K) :
    LocalLanglandsLocalField.ev (W ∘ T.gm n) M = LocalCorrespondence.ev W (M.map T.c) := by
  unfold LocalLanglandsLocalField.ev LocalCorrespondence.ev
  by_cases h : M.det = 0
  · have h' : (M.map T.c).det = 0 := by rw [det_map, h, map_zero]
    simp [h, h']
  · have h' : (M.map T.c).det ≠ 0 := by
      rw [det_map]; exact fun e => h (by simpa using e)
    rw [dif_pos h, dif_pos h']
    exact congrArg W (Units.ext rfl)

theorem tilde_gm (W : x.G n → ℂ) : LocalLanglandsLocalField.tilde (W ∘ T.gm n) = LocalCorrespondence.tilde W ∘ T.gm n := by
  funext g
  have h : (T.gm n g)⁻¹ = T.gm n g⁻¹ := (map_inv _ _).symm
  simp only [LocalLanglandsLocalField.tilde, LocalCorrespondence.tilde, Function.comp_apply]
  rw [ev_gm T W, h]
  rfl

theorem weylTranslate_comp_glMap (W : x.G n → ℂ) : LocalLanglandsLocalField.partialLongWeylTranslate₂ m (W ∘ T.gm n) = LocalCorrespondence.partialLongWeylTranslate m W ∘ T.gm n := by
  funext g
  simp only [LocalLanglandsLocalField.partialLongWeylTranslate₂, LocalCorrespondence.partialLongWeylTranslate, Function.comp_apply]
  rw [ev_gm T W, Matrix.map_mul]
  congr 2
  ext a b
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem blk_map (h : k.G m) (u : Fin j × Fin m → k.K) :
    (LocalLanglandsLocalField.blk n h u).map T.c = LocalCorrespondence.blk n (T.gm m h) (fun p => T.c (u p)) := by
  ext a b
  simp only [LocalLanglandsLocalField.blk, LocalCorrespondence.blk, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> first | rfl | simp

def coords (n : ℕ) : (Fin n → k.K) ≃ₜ (Fin n → x.K) where
  toFun a i := T.c (a i)
  invFun b i := T.c.symm (b i)
  left_inv _ := funext fun _ => T.c.symm_apply_apply _
  right_inv _ := funext fun _ => T.c.apply_symm_apply _
  continuous_toFun := continuous_pi fun i => T.c1.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => T.c2.comp (continuous_apply i)

theorem ps_inv (ψ : AddChar x.K Circle) : (T.ps ψ)⁻¹ = T.ps ψ⁻¹ := by
  ext a
  simp [Tr.ps, AddChar.inv_apply]

theorem unitsMap_neg_one : T.un (-1) = -1 := Units.ext (by simp [Tr.un])

include T in
theorem functionalEquation_transport_iff (A : Set ((ℂ → ℂ) × (ℂ → ℂ))) (P Pd e : ℂ → ℂ) : LocalLanglandsLocalField.HasLocalFunctionalEquation₂ k A P Pd e ↔ LocalCorrespondence.HasLocalFactors x A P Pd e := by
  simp only [LocalLanglandsLocalField.HasLocalFunctionalEquation₂, LocalCorrespondence.HasLocalFactors, LocalLanglandsLocalField.IsLaurentContinuationOfRatio, LocalCorrespondence.Quot, T.q]

include T in
theorem functionalEquation_transport_congr {A B : Set ((ℂ → ℂ) × (ℂ → ℂ))} (h : A = B) (P Pd e : ℂ → ℂ) :
    LocalLanglandsLocalField.HasLocalFunctionalEquation₂ k A P Pd e ↔ LocalCorrespondence.HasLocalFactors x B P Pd e := h ▸ functionalEquation_transport_iff T A P Pd e

section measures
variable {T} {D' : LocalLanglandsLocalField.MeasureData k} {D : LocalCorrespondence.Ms x} (hψ : D'.ψ = T.ps D.ψ)
  (hi : ∀ m (f : x.G m → ℂ), LocalLanglandsLocalField.unipotentQuotientIntegral D' (f ∘ T.gm m) = LocalCorrespondence.iwasawaIntegral₂ D f)
  (hd : ∀ (ι : Type) [Fintype ι] (f : (ι → x.K) → ℂ),
      (∫ u : ι → k.K, f (fun i => T.c (u i)) ∂Measure.pi fun _ => D'.dx) = ∫ u, f u ∂Measure.pi fun _ => D.dx)
include hi hd

theorem zetaIntegralLowerRank_transport (W : x.G n → ℂ) (W' : x.G m → ℂ) :
    LocalLanglandsLocalField.LocalRankinSelbergIntegralLowerRank D' j (W ∘ T.gm n) (W' ∘ T.gm m) = LocalCorrespondence.RankinSelbergIntegralLowerRank D j W W' := by
  funext s
  have e : ∀ h : k.G m, (∫ u : Fin j × Fin m → k.K, LocalLanglandsLocalField.ev (W ∘ T.gm n) (LocalLanglandsLocalField.blk n h u) ∂Measure.pi fun _ => D'.dx) =
      ∫ u : Fin j × Fin m → x.K, LocalCorrespondence.ev W (LocalCorrespondence.blk n (T.gm m h) u) ∂Measure.pi fun _ => D.dx := fun h => by
    rw [← hd]
    simp only [ev_gm, blk_map]
  simp only [LocalLanglandsLocalField.LocalRankinSelbergIntegralLowerRank, LocalCorrespondence.RankinSelbergIntegralLowerRank]
  rw [← hi]
  congr 1
  funext h
  simp only [Function.comp_apply, e, ab_det T]

omit hd in
theorem zetaIntegralEqualRank_transport (W W' : x.G (n + 1) → ℂ) (φ : (Fin (n + 1) → x.K) → ℂ) :
    LocalLanglandsLocalField.LocalRankinSelbergIntegralEqualRank D' (W ∘ T.gm (n + 1)) (W' ∘ T.gm (n + 1)) (φ ∘ coords T (n + 1)) = LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ := by
  funext s
  simp only [LocalLanglandsLocalField.LocalRankinSelbergIntegralEqualRank, LocalCorrespondence.RankinSelbergIntegralEqualRank]
  rw [← hi]
  congr 1
  funext g
  simp only [Function.comp_apply, ab_det T]
  rfl

omit hi in
include hψ in
theorem hat_eq (φ : (Fin n → x.K) → ℂ) : LocalLanglandsLocalField.hat D' (φ ∘ coords T n) = LocalCorrespondence.hat D φ ∘ coords T n := by
  funext b
  simp only [LocalLanglandsLocalField.hat, LocalCorrespondence.hat, Function.comp_apply]
  rw [← hd (Fin n) (fun a => φ a * (D.ψ (a ⬝ᵥ coords T n b) : ℂ))]
  congr 1
  funext a
  have e : T.c (a ⬝ᵥ b) = (fun i => T.c (a i)) ⬝ᵥ coords T n b :=
    RingHom.map_dotProduct T.c.toRingHom a b
  have e' : (T.ps D.ψ) (a ⬝ᵥ b) = D.ψ ((fun i => T.c (a i)) ⬝ᵥ coords T n b) := by
    rw [← e]
    rfl
  rw [hψ, e']
  rfl

variable (I : IrreducibleTransport₂)
include hψ I

theorem zetaIntegralPairsLowerRank_transport (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) :
    {Ψ | ∃ W ∈ (T.irr σ).LocalWhittakerModel D'.ψ, ∃ W' ∈ (T.irr τ).LocalWhittakerModel D'.ψ⁻¹, Ψ = (LocalLanglandsLocalField.LocalRankinSelbergIntegralLowerRank D' 0 W W',
      LocalLanglandsLocalField.LocalRankinSelbergIntegralLowerRank D' (n - m - 1) (LocalLanglandsLocalField.partialLongWeylTranslate₂ m (LocalLanglandsLocalField.tilde W)) (LocalLanglandsLocalField.tilde W'))} =
    {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹, Ψ = (LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 W W',
      LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde W)) (LocalCorrespondence.tilde W'))} := by
  rw [hψ, ps_inv, I.wh, I.wh]
  ext Ψ
  constructor
  · rintro ⟨_, ⟨W, hW, rfl⟩, _, ⟨W', hW', rfl⟩, rfl⟩
    refine ⟨W, hW, W', hW', ?_⟩
    rw [tilde_gm, tilde_gm, weylTranslate_comp_glMap, zetaIntegralLowerRank_transport hi hd, zetaIntegralLowerRank_transport hi hd]
  · rintro ⟨W, hW, W', hW', rfl⟩
    refine ⟨_, ⟨W, hW, rfl⟩, _, ⟨W', hW', rfl⟩, ?_⟩
    rw [tilde_gm, tilde_gm, weylTranslate_comp_glMap, zetaIntegralLowerRank_transport hi hd, zetaIntegralLowerRank_transport hi hd]

theorem zetaIntegralPairsEqualRank_transport (σ τ : LocalCorrespondence.Irr x (n + 1)) :
    {Ψ | ∃ W ∈ (T.irr σ).LocalWhittakerModel D'.ψ, ∃ W' ∈ (T.irr τ).LocalWhittakerModel D'.ψ⁻¹, ∃ φ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
      Ψ = (LocalLanglandsLocalField.LocalRankinSelbergIntegralEqualRank D' W W' φ, LocalLanglandsLocalField.LocalRankinSelbergIntegralEqualRank D' (LocalLanglandsLocalField.tilde W) (LocalLanglandsLocalField.tilde W') (LocalLanglandsLocalField.hat D' φ))} =
    {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹, ∃ φ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
      Ψ = (LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ, LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D φ))} := by
  have key : ∀ (W W' : x.G (n + 1) → ℂ) (φ : (Fin (n + 1) → x.K) → ℂ),
      (LocalLanglandsLocalField.LocalRankinSelbergIntegralEqualRank D' (W ∘ T.gm (n + 1)) (W' ∘ T.gm (n + 1)) (φ ∘ coords T (n + 1)),
        LocalLanglandsLocalField.LocalRankinSelbergIntegralEqualRank D' (LocalLanglandsLocalField.tilde (W ∘ T.gm (n + 1))) (LocalLanglandsLocalField.tilde (W' ∘ T.gm (n + 1)))
          (LocalLanglandsLocalField.hat D' (φ ∘ coords T (n + 1)))) =
      (LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ, LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D φ)) := fun W W' φ => by
    rw [tilde_gm, tilde_gm, hat_eq hψ hd, zetaIntegralEqualRank_transport hi, zetaIntegralEqualRank_transport hi]
  rw [hψ, ps_inv, I.wh, I.wh]
  ext Ψ
  constructor
  · rintro ⟨_, ⟨W, hW, rfl⟩, _, ⟨W', hW', rfl⟩, φ, h1, h2, rfl⟩
    have e : φ = (φ ∘ (coords T (n + 1)).symm) ∘ coords T (n + 1) := by
      funext a
      simp
    refine ⟨W, hW, W', hW', φ ∘ (coords T (n + 1)).symm,
      h1.comp_continuous (coords T (n + 1)).symm.continuous,
      h2.comp_homeomorph (coords T (n + 1)).symm, ?_⟩
    rw [← key, ← e]
  · rintro ⟨W, hW, W', hW', φ, h1, h2, rfl⟩
    exact ⟨_, ⟨W, hW, rfl⟩, _, ⟨W', hW', rfl⟩, φ ∘ coords T (n + 1),
      h1.comp_continuous (coords T (n + 1)).continuous, h2.comp_homeomorph (coords T (n + 1)),
      (key W W' φ).symm⟩

theorem le_iff (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (P Pd ε : ℂ → ℂ) :
    LocalLanglandsLocalField.HasLAndEpsilonFactors D' (T.irr σ) (T.irr τ) P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε := by
  unfold LocalLanglandsLocalField.HasLAndEpsilonFactors LocalCorrespondence.HasLocalLAndEpsilonFactors
  refine ((I.un k x T).2.1.2.forall).trans (forall_congr' fun χ => ?_)
  have hs : (χ.comp T.un) (-1) = χ (-1) := by
    rw [MonoidHom.comp_apply, unitsMap_neg_one]
  rw [hs, I.cc]
  refine imp_congr_right fun _ => and_congr (imp_congr_right fun _ => ?_) (forall_congr' fun l => ?_)
  · exact functionalEquation_transport_congr T (zetaIntegralPairsLowerRank_transport hψ hi hd I σ τ) _ _ _
  · refine forall_congr' fun h => forall_congr' fun h' => ?_
    subst h
    subst h'
    exact functionalEquation_transport_congr T (zetaIntegralPairsEqualRank_transport hψ hi hd I σ τ) _ _ _

end measures

end LocalFactorsTransport

theorem tl (h1 : TM) (I : IrreducibleTransport₂) (h3 : LocalCorrespondence.JPt) : LocalFactorTransport₂ := by
  intro k x T D' D hψ n m σ τ P Pd ε
  obtain ⟨D₀, h0, hi, hd⟩ := (h1 k x T).2 D'
  have e : D₀.ψ = D.ψ := (I.ps k x T).1.1 (h0.symm.trans hψ)
  have h : LocalCorrespondence.HasLocalLAndEpsilonFactors D₀ σ τ P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε := by
    rw [h3 x D₀, h3 x D, e]
  exact (LocalFactorsTransport.le_iff h0 hi hd I σ τ P Pd ε).trans h

end LocalFieldTransport
end
