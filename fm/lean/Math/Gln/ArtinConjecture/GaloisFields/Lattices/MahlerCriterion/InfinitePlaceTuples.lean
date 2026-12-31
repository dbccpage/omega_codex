import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding
import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.HadamardMahler
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
set_option autoImplicit false
open NumberField Matrix ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4trunc
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

include X in
theorem isTotallyComplex_base : IsTotallyComplex K := ⟨fun w => by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
  intro h
  have e : (starRingEnd ℂ).comp w.embedding = w.embedding := h
  have h' := X.typ w.embedding
  rw [e] at h'
  exact iff_not_self h'⟩

def pl (σ : X.Φ) : InfinitePlace K := InfinitePlace.mk σ.1

theorem placeOfEmbedding_bijective : Function.Bijective (pl X) := by
  refine ⟨fun σ τ h => ?_, fun w => ?_⟩
  · rcases InfinitePlace.mk_eq_iff.1 h with e | e
    · exact Subtype.ext e
    · exfalso
      have := (X.typ σ.1).1 σ.2
      exact this (by rw [show (starRingEnd ℂ).comp σ.1 = τ.1 from e]; exact τ.2)
  · by_cases h : w.embedding ∈ X.Φ
    · exact ⟨⟨_, h⟩, InfinitePlace.mk_embedding w⟩
    · have h' : (starRingEnd ℂ).comp w.embedding ∈ X.Φ := by
        by_contra h'; exact h ((X.typ _).2 h')
      exact ⟨⟨_, h'⟩, (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding w)⟩

def pe : X.Φ ≃ InfinitePlace K := Equiv.ofBijective _ (placeOfEmbedding_bijective X)

include X in
theorem card_pos : 0 < Fintype.card X.Φ := by
  obtain ⟨σ, -⟩ := (placeOfEmbedding_bijective X).2 (Classical.arbitrary (InfinitePlace K))
  exact Fintype.card_pos_iff.2 ⟨σ⟩

def cs (σ : X.Φ) : ℂ →+* ℂ := if (pl X σ).embedding = σ.1 then RingHom.id ℂ else starRingEnd ℂ

theorem cs_cases (σ : X.Φ) : cs X σ = RingHom.id ℂ ∨ cs X σ = starRingEnd ℂ := by
  unfold cs; split_ifs <;> simp

theorem cs_cs (σ : X.Φ) (z : ℂ) : cs X σ (cs X σ z) = z := by
  rcases cs_cases X σ with e | e <;> simp [e]

theorem cs_real (σ : X.Φ) (r : ℝ) : cs X σ (r : ℂ) = r := by
  rcases cs_cases X σ with e | e <;> simp [e]

theorem cs_re (σ : X.Φ) (z : ℂ) : (cs X σ z).re = z.re := by
  rcases cs_cases X σ with e | e <;> simp [e]

theorem cs_star (σ : X.Φ) (z : ℂ) : cs X σ (star z) = star (cs X σ z) := by
  rcases cs_cases X σ with e | e <;> simp [e]

theorem cs_cont (σ : X.Φ) : Continuous (cs X σ) := by
  rcases cs_cases X σ with e | e <;> rw [e]
  · exact continuous_id
  · exact Complex.continuous_conj

theorem cs_emb (σ : X.Φ) (x : K) : cs X σ (σ.1 x) = (pl X σ).embedding x := by
  unfold cs
  split_ifs with h
  · rw [h]; rfl
  · rcases InfinitePlace.embedding_mk_eq σ.1 with e | e
    · exact absurd e h
    · show _ = (InfinitePlace.mk σ.1).embedding x
      rw [e]; rfl

theorem cs_emb' (σ : X.Φ) (x : K) : cs X σ ((pl X σ).embedding x) = σ.1 x := by rw [← cs_emb, cs_cs]

def cm (σ : X.Φ) : Matrix (Fin N) (Fin N) ℂ →+* Matrix (Fin N) (Fin N) ℂ := (cs X σ).mapMatrix

theorem cm_cm (σ : X.Φ) (M : Matrix (Fin N) (Fin N) ℂ) : cm X σ (cm X σ M) = M :=
  Matrix.ext fun _ _ => cs_cs X σ _

theorem cm_smul (σ : X.Φ) (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : cm X σ ((r : ℂ) • M) = (r : ℂ) • cm X σ M :=
  Matrix.ext fun i j => by
    show cs X σ ((r : ℂ) * M i j) = (r : ℂ) * cs X σ (M i j)
    rw [map_mul, cs_real]

theorem conjAtPlace_conjTranspose (σ : X.Φ) (M : Matrix (Fin N) (Fin N) ℂ) : cm X σ Mᴴ = (cm X σ M)ᴴ :=
  Matrix.ext fun i j => cs_star X σ (M j i)

theorem cm_pos (σ : X.Φ) {M : Matrix (Fin N) (Fin N) ℂ} (h : M.PosDef) : (cm X σ M).PosDef := by
  rcases cs_cases X σ with e | e
  · have : cm X σ M = M := Matrix.ext fun i j => by show cs X σ (M i j) = _; rw [e]; rfl
    rw [this]; exact h
  · have : cm X σ M = Mᵀ := Matrix.ext fun i j => by
      show cs X σ (M i j) = M j i
      rw [e]; exact h.1.apply j i
    rw [this]; exact h.transpose

def toP (x : X.H) (t : ℝ) : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ := fun w =>
  cm X ((pe X).symm w) (((t⁻¹ : ℝ) : ℂ) • hm (x ((pe X).symm w)))

def frH (p : (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) × ℝ) : X.H :=
  fun σ => un ((p.2 : ℂ) • cm X σ (p.1 (pl X σ)))

theorem toPlaceTuple_apply_place (x : X.H) (t : ℝ) (σ : X.Φ) : toP X x t (pl X σ) = cm X σ (((t⁻¹ : ℝ) : ℂ) • hm (x σ)) := by
  have e : (pe X).symm (pl X σ) = σ := (pe X).symm_apply_apply σ
  unfold toP
  rw [e]

theorem continuous_fromPlaceTuple : Continuous (frH X) := by
  refine continuous_pi fun σ => ?_
  have h : Continuous fun p : (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) × ℝ => (p.2 : ℂ) • cm X σ (p.1 (pl X σ)) := by
    refine (Complex.continuous_ofReal.comp continuous_snd).smul ?_
    exact Continuous.matrix_map ((continuous_apply _).comp continuous_fst) (cs_cont X σ)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact (Complex.continuous_re.comp (h.matrix_elem a b)).add (Complex.continuous_im.comp (h.matrix_elem a b))

theorem fromPlaceTuple_mem_cone {H : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ} (hH : H ∈ ArtinGalois.HadamardMahlerCover.PosDefHermitianPoints K N) {t : ℝ} (ht : 0 < t) :
    frH X (H, t) ∈ X.cone := by
  intro σ
  have h : ((t : ℂ) • cm X σ (H (pl X σ))).PosDef := (cm_pos X σ (hH _)).smul (by exact_mod_cast ht)
  show (hm (un _)).PosDef
  rw [ArtinGaloisProofs.z6quo.hermitianMatrix_realCoords₂ h.1]; exact h

theorem act_eq (g : GL (Fin N) K) (x : X.H) {t : ℝ} (ht : 0 < t) :
    X.act g x = frH X (ArtinGalois.HadamardMahlerCover.act g.val (toP X x t), t) := by
  funext σ
  show un _ = un ((t : ℂ) • cm X σ (ArtinGalois.HadamardMahlerCover.at' (pl X σ) g.val * toP X x t (pl X σ) * (ArtinGalois.HadamardMahlerCover.at' (pl X σ) g.val)ᴴ))
  have e : cm X σ (ArtinGalois.HadamardMahlerCover.at' (pl X σ) g.val) = g.val.map σ.1 := Matrix.ext fun a b => cs_emb' X σ _
  rw [map_mul, map_mul, conjAtPlace_conjTranspose, e, toPlaceTuple_apply_place, cm_cm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul]

theorem toPlaceTuple_mem_detOne {x : X.H} (hx : x ∈ X.cone) {t : ℝ} (ht : 0 < t) (h : t ^ (N * Fintype.card X.Φ) = X.detProduct₂ x) :
    toP X x t ∈ ArtinGalois.HadamardMahlerCover.X1 K N := by
  refine ⟨fun w => cm_pos X _ ((hx _).smul (by exact_mod_cast inv_pos.2 ht)), ?_⟩
  rw [← (pe X).prod_comp]
  have e : ∀ σ : X.Φ, (toP X x t (pe X σ)).det = (((t⁻¹) ^ N * (hm (x σ)).det.re : ℝ) : ℂ) := fun σ => by
    show (toP X x t (pl X σ)).det = _
    have hr : (hm (x σ)).det = ((hm (x σ)).det.re : ℂ) :=
      Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 (hx σ).det_pos.le).2.symm)
    rw [toPlaceTuple_apply_place]
    show ((cs X σ).mapMatrix _).det = _
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, map_mul, cs_real, Complex.ofReal_mul]
    congr 1
    rw [hr, cs_real, Complex.ofReal_re]
  rw [Finset.prod_congr rfl fun σ _ => e σ, ← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← pow_mul, inv_pow, h]
  show (((X.detProduct₂ x)⁻¹ * X.detProduct₂ x : ℝ) : ℂ) = 1
  rw [inv_mul_cancel₀ (by rw [← h]; positivity), Complex.ofReal_one]

theorem length_toPlaceTuple {x : X.H} (hx : x ∈ X.cone) {t : ℝ} (ht : 0 < t) (v : Fin N → K) :
    ArtinGalois.HadamardMahlerCover.len (toP X x t) v = t * X.columnLength x v := by
  rw [ArtinGalois.HadamardMahlerCover.len, Setup.columnLength, Finset.mul_sum, ← (pe X).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  show (star (fun i => (pl X σ).embedding (v i)) ⬝ᵥ ((toP X x t (pl X σ))⁻¹ *ᵥ fun i => (pl X σ).embedding (v i))).re = _
  have hu : IsUnit (hm (x σ)).det := isUnit_iff_ne_zero.2 (hx σ).det_pos.ne'
  have hi : (toP X x t (pl X σ))⁻¹ = cm X σ ((t : ℂ) • (hm (x σ))⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [toPlaceTuple_apply_place, ← map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.nonsing_inv_mul _ hu, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul, map_one]
  have ev : (fun i => (pl X σ).embedding (v i)) = cs X σ ∘ fun i => σ.1 (v i) := funext fun i => (cs_emb X σ _).symm
  have es : star (cs X σ ∘ fun i => σ.1 (v i)) = cs X σ ∘ star fun i => σ.1 (v i) :=
    funext fun i => (cs_star X σ _).symm
  rw [hi, ev, es]
  have em : cm X σ ((t : ℂ) • (hm (x σ))⁻¹) *ᵥ (cs X σ ∘ fun i => σ.1 (v i)) =
      cs X σ ∘ (((t : ℂ) • (hm (x σ))⁻¹) *ᵥ fun i => σ.1 (v i)) :=
    funext fun i => (RingHom.map_mulVec (cs X σ) _ _ i).symm
  rw [em, ← RingHom.map_dotProduct, cs_re, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

end ArtinGaloisProofs.z4trunc
