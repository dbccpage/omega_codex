import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.Transfer
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzCocycleTransfer.LinearFormMonomials
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz
open ArtinSoluble.Z.K (padicEmb Induces)
open scoped Classical
namespace ArtinAllFieldsLemmas.CoboundaryLinearity
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

section cob
variable {I J : Type} {F : Type} [CommRing F]

theorem cob_map {A : Type} [AddCommGroup A] (f : I → J) (c : List J → A) (t : List I) :
    ArtinSoluble.Z.K.cob (fun s => c (s.map f)) t = ArtinSoluble.Z.K.cob c (t.map f) := by
  induction t generalizing c with
  | nil => simp [ArtinSoluble.Z.K.cob]
  | cons x t ih =>
    simp only [ArtinSoluble.Z.K.cob, List.map_cons]
    rw [ih fun s => c (f x :: s)]

theorem cob_smul (a : F) (c : List I → F) (t : List I) :
    ArtinSoluble.Z.K.cob (fun s => a * c s) t = a * ArtinSoluble.Z.K.cob c t := by
  induction t generalizing c with
  | nil => simp [ArtinSoluble.Z.K.cob]
  | cons x t ih =>
    simp only [ArtinSoluble.Z.K.cob]
    rw [ih fun s => c (x :: s), mul_sub]

theorem cob_sum {Q : Type} (S : Finset Q) (c : Q → List I → F) (t : List I) :
    ArtinSoluble.Z.K.cob (fun s => ∑ q ∈ S, c q s) t = ∑ q ∈ S, ArtinSoluble.Z.K.cob (c q) t := by
  induction t generalizing c with
  | nil => simp [ArtinSoluble.Z.K.cob]
  | cons x t ih =>
    simp only [ArtinSoluble.Z.K.cob]
    rw [ih fun q s => c q (x :: s), Finset.sum_sub_distrib]

end cob

section frac
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] (X : ArtinSoluble.Z.K.CMTypeData E p) {n : Type} [Fintype n]

theorem frac_sum {Q : Type} [Fintype Q] (a : Q → ℂ) (φ : Q → (n → ArtinSoluble.Z.K.Af E) → ℂ) (e : n → (E →+* ℂ) → ℕ) :
    X.frac (fun y => ∑ q, a q * φ q y) e = ∑ q, a q • X.frac (φ q) e := by
  funext l u
  simp only [ArtinSoluble.Z.K.CMTypeData.frac, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.extend_def, Function.comp_apply]
  split_ifs with h
  · simp only [Finset.sum_mul, mul_assoc]
  · simp

theorem test_eq (hm : X.mixed = ∅) (x : n → ArtinSoluble.Z.K.Af E) (m : ℕ) (e : n → (E →+* ℂ) → ℕ) :
    X.test x m e = (ArtinSoluble.Z.K.box .univ x (m : E)).indicator fun y => ∏ i, ∏ σ, padicEmb X.ι σ (y i) ^ e i σ := by
  simp [ArtinSoluble.Z.K.CMTypeData.test, hm, ArtinSoluble.Z.K.box]

end frac

section conv
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
  {K : Type} [Field K] [NumberField K] [Algebra E K] {n : Type} [Fintype n] [DecidableEq n]

theorem Φ_nonempty (B : ArtinSoluble.X.Katz.MatrixCoordinates₂.Bases E K n 1) : (Φ E ιE K).Nonempty := by
  haveI : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  rw [← Finset.card_pos, ArtinAllFieldsLemmas.MonomialExpansion₂.card_Φ ιE B, ← Module.finrank_eq_card_basis B.b]
  exact Module.finrank_pos

theorem finrank_eq (B : ArtinSoluble.X.Katz.MatrixCoordinates₂.Bases E K n 1) (hq : Module.finrank ℚ E = 2) :
    ArtinSoluble.L.Op.top K 1 = ArtinSoluble.Z.K.dim E n := by
  haveI : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  have hn : Fintype.card n = Module.finrank E K := by
    rw [← Module.finrank_eq_card_basis B.b]
    simp [Module.finrank_matrix]
  simp [ArtinSoluble.L.Op.top, ArtinSoluble.Z.K.dim, hn, ← Module.finrank_mul_finrank ℚ E K, hq]

theorem liftK_eval (hne : (Φ E ιE K).Nonempty) (z : TypeEmbeddingIndex E ιE K → ℂ) (u : TypeEmbeddingIndex E ιE K → ℂ) :
    (∀ α : Fra (Φ E ιE K) 1, liftK ιE α z u = 0) ∨
      ∃ l : GL (Fin 1) K, ∀ α : Fra (Φ E ιE K) 1, liftK ιE α z u = α l fun σ => .of fun i j => u (σ, j, i) := by
  by_cases h : ∃ l : GL (Fin 1) K, ∀ i : TypeEmbeddingIndex E ιE K, z i = i.1.1 (l.val i.2.1 i.2.2)
  · obtain ⟨l, hl⟩ := h
    refine .inr ⟨l, fun α => ?_⟩
    rw [liftK, finsum_eq_single _ l, finsum_eq_if, if_pos hl]
    intro l' hl'
    rw [finsum_eq_if, if_neg]
    intro h'
    obtain ⟨σ, hσ⟩ := hne
    apply hl'
    ext i j
    exact σ.injective ((h' (⟨σ, hσ⟩, i, j)).symm.trans (hl _))
  · push_neg at h
    refine .inl fun α => finsum_eq_zero_of_forall_eq_zero fun l => ?_
    rw [finsum_eq_if, if_neg]
    intro h'
    obtain ⟨i, hi⟩ := h l
    exact hi (h' i)

variable (ιE) in
def coordinateChangeLinearMap (B : ArtinSoluble.X.Katz.MatrixCoordinates₂.Bases E K n 1) (X : ArtinSoluble.Z.K.CMTypeData E p) (c : ℂ) :
    Fra (Φ E ιE K) 1 →ₗ[ℂ] ArtinSoluble.Z.K.Frac (n × X.Φ) where
  toFun := conv ιE B X c
  map_add' α β := by
    funext x u
    simp only [conv, Pi.add_apply]
    rcases liftK_eval (Φ_nonempty (ιE := ιE) B) (embeddingMatrix ιE B X *ᵥ x) (dualBasisMatrix₂ ιE B X *ᵥ u) with h | ⟨l, h⟩ <;>
      simp [h, mul_add]
  map_smul' a α := by
    funext x u
    simp only [conv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases liftK_eval (Φ_nonempty (ιE := ιE) B) (embeddingMatrix ιE B X *ᵥ x) (dualBasisMatrix₂ ιE B X *ᵥ u) with h | ⟨l, h⟩ <;>
      simp [h, mul_left_comm]

theorem coordinateChangeLinearMap_apply (B : ArtinSoluble.X.Katz.MatrixCoordinates₂.Bases E K n 1) (X : ArtinSoluble.Z.K.CMTypeData E p) (c : ℂ) (α : Fra (Φ E ιE K) 1) :
    coordinateChangeLinearMap ιE B X c α = conv ιE B X c α := rfl

end conv

end ArtinAllFieldsLemmas.CoboundaryLinearity
