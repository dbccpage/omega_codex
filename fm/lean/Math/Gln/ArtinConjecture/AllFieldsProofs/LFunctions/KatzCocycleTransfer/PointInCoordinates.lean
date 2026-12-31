import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzCocycleTransfer.LinearFormMonomials
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.LinearHomeomorphism
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.InducedPlaces
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.PadicEmbedding
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.FourierVariablePoint
set_option autoImplicit false
noncomputable section
open NumberField Matrix ArtinSoluble.X.Katz ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X
open NumberField.ComplexEmbedding (conjugate)
open ArtinSoluble.Z.K (padicEmb Induces)
open scoped Classical
namespace ArtinAllFieldsLemmas.MonomialExpansion₂
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
  {K : Type} [Field K] [NumberField K] [Algebra E K] {n : Type} [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1)

theorem conj_ne (hS : Std ι E ιE) : conjugate ιE ≠ ιE := fun h => by
  obtain ⟨x, h1, h2⟩ := hS.split
  rw [h] at h2
  exact not_le.2 h1 h2

theorem emb_cases (hS : Std ι E ιE) (τ : E →+* ℂ) : τ = ιE ∨ τ = conjugate ιE := by
  have hc : ({ιE, conjugate ιE} : Finset (E →+* ℂ)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair (conj_ne hS).symm, Embeddings.card, hS.quad]
  have h := Finset.mem_univ τ
  rw [← hc] at h
  simpa using h

variable (ιE) in
def cc (σ : K →+* ℂ) (i : n) : ℂ := if σ ∈ Φ E ιE K then σ (B.d i 0 0) else σ (B.b i 0 0)

theorem pt_val (hS : Std ι E ιE) (σ : K →+* ℂ) (y : n → ArtinSoluble.Z.K.Af E) :
    padicEmb ι σ (B.pt (EmbeddingInducedPlaces ι E ιE) y 0 0) =
      ∑ i, ι (cc ιE B σ i) * padicEmb ι (σ.comp (algebraMap E K)) (y i) := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  have hu := ArtinAllFieldsProofs.Z.X.headInduces_holds E K p ι σ w hw
  have hiff : w ∈ MatrixCoordinates₂.above K (EmbeddingInducedPlaces ι E ιE) ↔ σ ∈ Φ E ιE K := by
    rw [mem_Φ]
    constructor
    · rintro ⟨τ, hτ, hi⟩
      obtain rfl := Finset.mem_singleton.1 hτ
      refine (emb_cases hS _).resolve_right fun hc => ?_
      obtain ⟨x, h1, h2⟩ := hS.split
      rw [hc] at hu
      exact not_le.2 ((hu x).1 ((hi x).2 h1)) h2
    · intro h
      exact ⟨ιE, Finset.mem_singleton_self _, h ▸ hu⟩
  rw [(ArtinAllFieldsProofs.Z.X.headPt_holds E K n 1 B (EmbeddingInducedPlaces ι E ιE)).2 p ι σ w hw y 0 0]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cc, hiff]
  split_ifs <;> rfl

variable {X : ArtinSoluble.Z.K.CMTypeData E p}

theorem one_type (hΦ : X.Φ = {ιE}) (a : X.Φ) : a.1 = ιE := Finset.mem_singleton.1 (hΦ ▸ a.2)

def a0 (hΦ : X.Φ = {ιE}) : X.Φ := ⟨ιE, hΦ ▸ Finset.mem_singleton_self _⟩

theorem sum_type {M : Type} [AddCommMonoid M] (hΦ : X.Φ = {ιE}) (f : n × X.Φ → M) :
    ∑ a, f a = ∑ i, f (i, a0 hΦ) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_eq_single _ fun a h => absurd (Subtype.ext (one_type hΦ a)) h

theorem prod_type {M : Type} [CommMonoid M] (hΦ : X.Φ = {ιE}) (f : n × X.Φ → M) :
    ∏ a, f a = ∏ i, f (i, a0 hΦ) := by
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Fintype.prod_eq_single _ fun a h => absurd (Subtype.ext (one_type hΦ a)) h

theorem embeddingMatrix_mul (hΦ : X.Φ = {ιE}) (x : n × X.Φ → ℂ) (i : TypeEmbeddingIndex E ιE K) :
    (embeddingMatrix ιE B X *ᵥ x) i = ∑ j, i.1.1 (B.b j 0 0) * x (j, a0 hΦ) := by
  simp only [mulVec, dotProduct, embeddingMatrix, of_apply]
  rw [sum_type hΦ]
  exact Finset.sum_congr rfl fun j _ => by rw [if_pos]; exact (mem_Φ ιE).1 i.1.2

theorem dmat_mulVec_apply (hΦ : X.Φ = {ιE}) (x : n × X.Φ → ℂ) (i : TypeEmbeddingIndex E ιE K) :
    (dualBasisMatrix₂ ιE B X *ᵥ x) i = ∑ j, i.1.1 (B.d j 0 0) * x (j, a0 hΦ) := by
  simp only [mulVec, dotProduct, dualBasisMatrix₂, of_apply]
  rw [sum_type hΦ]
  exact Finset.sum_congr rfl fun j _ => by rw [if_pos]; exact (mem_Φ ιE).1 i.1.2

include B in
theorem Φ_nonempty : (Φ E ιE K).Nonempty := by
  haveI : Nonempty n := B.b.index_nonempty
  rw [← Finset.card_pos, card_Φ ιE B]
  exact Fintype.card_pos

theorem conv_emb (hS : Std ι E ιE) (hΦ : X.Φ = {ιE}) (hb : X.b = 1) (c : ℂ) (F : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ) (hF : F 0 = 0)
    (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ) (v : n → E) (u : n × X.Φ → ℂ) :
    conv ιE B X c (polynomialWeightFraction (Φ E ιE K) F Q) (ArtinSoluble.Z.K.emb X.Φ v) u =
      c * ((F ∘ MatrixCoordinates₂.lin B.b ∘ X.co) v * ∏ σ, ev (.id ℂ) (Matrix.of fun _ _ => ∑ i, cc ιE B σ i *
        (if σ ∈ Φ E ιE K then u (i, a0 hΦ) else star (ArtinSoluble.Z.K.emb X.Φ v (i, a0 hΦ)))) (Q σ)) := by
  let l0 : SquareMatrix₂ 1 K := B.b.equivFun.symm v
  have hl : MatrixCoordinates₂.lin B.b (X.co v) = l0.map (algebraMap K _) := by
    rw [← (ArtinAllFieldsProofs.Z.X.headLin_holds E K n 1 B.b).2.1 l0]
    congr 1
    funext i
    have : B.b.repr l0 i = v i := congrFun (B.b.equivFun.apply_symm_apply v) i
    rw [this]
    simp [ArtinSoluble.Z.K.CMTypeData.co, hb]
  have hz : ∀ i : TypeEmbeddingIndex E ιE K, (embeddingMatrix ιE B X *ᵥ ArtinSoluble.Z.K.emb X.Φ v) i = i.1.1 (l0 0 0) := fun i => by
    rw [embeddingMatrix_mul B hΦ, coords B v, (mem_Φ ιE).1 i.1.2]
    rfl
  obtain ⟨σ0, hσ0⟩ := Φ_nonempty (ιE := ιE) B
  show c * liftK ιE _ (embeddingMatrix ιE B X *ᵥ ArtinSoluble.Z.K.emb X.Φ v) (dualBasisMatrix₂ ιE B X *ᵥ u) = _
  congr 1
  simp only [Function.comp_apply, hl, liftK, hz]
  by_cases h0 : l0 0 0 = 0
  · have hl0 : l0 = 0 := by
      ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; exact h0
    rw [hl0, Matrix.map_zero _ (map_zero _), hF, zero_mul]
    apply finsum_eq_zero_of_forall_eq_zero
    intro l
    rw [finsum_eq_if, if_neg]
    intro hc
    have h := hc (⟨σ0, hσ0⟩, 0, 0)
    simp only [hl0, Matrix.zero_apply, map_zero] at h
    exact absurd ((map_eq_zero σ0).1 h.symm) (by simpa [det_fin_one] using (l.isUnit.map Matrix.detMonoidHom).ne_zero)
  · have hdet : l0.det ≠ 0 := by rwa [det_fin_one]
    let L : GL (Fin 1) K := GeneralLinearGroup.mkOfDetNeZero l0 hdet
    refine (finsum_eq_single _ L ?_).trans ?_
    · intro l hne
      rw [finsum_eq_if, if_neg]
      intro hc
      exact absurd (Units.ext (Matrix.ext fun i j => by
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
        exact σ0.injective (hc (⟨σ0, hσ0⟩, 0, 0)).symm)) hne
    rw [finsum_eq_if, if_pos (fun i => by
      rw [Subsingleton.elim i.2.1 0, Subsingleton.elim i.2.2 0]; rfl)]
    show F _ * _ = _
    congr 1
    refine Finset.prod_congr rfl fun σ _ => ?_
    congr 2
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    split_ifs with h
    · show (dualBasisMatrix₂ ιE B X *ᵥ u) _ = _
      rw [dmat_mulVec_apply B hΦ]
      simp [cc, h]
    · show σ (l0 0 0) = _
      rw [coords B v, (emb_cases hS _).resolve_left (fun e => h ((mem_Φ ιE).2 e))]
      simp only [cc, if_neg h]
      rfl

theorem conv_off (hΦ : X.Φ = {ιE}) (c : ℂ) (α : Fra (Φ E ιE K) 1) (x : n × X.Φ → ℂ) (u : n × X.Φ → ℂ)
    (hx : ¬ ∃ v, ArtinSoluble.Z.K.emb X.Φ v = x) : conv ιE B X c α x u = 0 := by
  show c * liftK ιE α _ _ = 0
  rw [mul_eq_zero]
  refine Or.inr ?_
  apply finsum_eq_zero_of_forall_eq_zero
  intro l
  rw [finsum_eq_if, if_neg]
  intro hc
  refine absurd ⟨B.b.equivFun l.val, ?_⟩ hx
  have h : (fun i => ArtinSoluble.Z.K.emb X.Φ (B.b.equivFun l.val) (i, a0 hΦ)) = fun i => x (i, a0 hΦ) :=
    coord_unique ιE B _ _ fun σ hσ => by
      have h1 := hc (⟨σ, hσ⟩, 0, 0)
      rw [embeddingMatrix_mul B hΦ] at h1
      rw [h1, show σ (l.val 0 0) = σ ((B.b.equivFun.symm (B.b.equivFun l.val)) 0 0) by
        rw [LinearEquiv.symm_apply_apply], coords B, (mem_Φ ιE).1 hσ]
      rfl
  funext a
  obtain ⟨i, a⟩ := a
  obtain rfl : a = a0 hΦ := Subtype.ext (one_type hΦ a)
  exact congrFun h i

end ArtinAllFieldsLemmas.MonomialExpansion₂
