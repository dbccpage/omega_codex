import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.LatticePairConfiguration
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.InducedPlaces
import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticePairConfiguration.UnitAction
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (idem Induces)
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.ConfigurationLocalCoordinates

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
  {w₁ w₂ : RamanujanSelberg.Pl E}

theorem induces_unique {k : Type} [Field k] [NumberField k] {σ : k →+* ℂ} {w w' : RamanujanSelberg.Pl k} (h : Induces ι σ w)
    (h' : Induces ι σ w') : w = w' := (existsUnique_induces ι σ).unique h h'

theorem places_ne (hs : Std ι E ιE) (h₁ : Induces ι (ComplexEmbedding.conjugate ιE) w₁) (h₂ : Induces ι ιE w₂) :
    w₁ ≠ w₂ := fun e => by
  obtain ⟨x, hx, hx'⟩ := hs.split
  subst e
  exact absurd ((h₁ x).1 ((h₂ x).2 hx)) (not_lt.2 hx')

theorem emb_cases (hs : Std ι E ιE) (h₁ : Induces ι (ComplexEmbedding.conjugate ιE) w₁) (h₂ : Induces ι ιE w₂)
    (σ : E →+* ℂ) : σ = ιE ∨ σ = ComplexEmbedding.conjugate ιE := by
  have ne : ιE ≠ ComplexEmbedding.conjugate ιE := fun e => places_ne hs h₁ h₂ (induces_unique (e.symm ▸ h₁) h₂)
  have hc : ({ιE, ComplexEmbedding.conjugate ιE} : Finset (E →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair ne, Embeddings.card, hs.quad])
  simpa [← hc] using Finset.mem_univ σ

theorem PE_eq_singleton (h₂ : Induces ι ιE w₂) : ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE = {w₂} := by
  ext w
  constructor
  · rintro ⟨σ, hσ, h⟩
    rw [Finset.mem_singleton] at hσ
    exact induces_unique (hσ ▸ h) h₂
  · rintro rfl
    exact ⟨ιE, Finset.mem_singleton_self _, h₂⟩

section field
variable {K : Type} [Field K] [NumberField K] [Algebra E K]

theorem exists_over (σ₀ : E →+* ℂ) {v : RamanujanSelberg.Pl E} (hv : Induces ι σ₀ v) : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 E) = v := by
  let := σ₀.toAlgebra
  let f : K →ₐ[E] ℂ := IsAlgClosed.lift
  obtain ⟨w, hw, -⟩ := existsUnique_induces ι f.toRingHom
  have h := ArtinAllFieldsProofs.Z.X.headInduces_holds E K p ι f.toRingHom w hw
  rw [show f.toRingHom.comp (algebraMap E K) = σ₀ from RingHom.ext f.commutes] at h
  exact ⟨w, induces_unique h hv⟩

theorem mem_places (hs : Std ι E ιE) (h₁ : Induces ι (ComplexEmbedding.conjugate ιE) w₁) (h₂ : Induces ι ιE w₂)
    (w : RamanujanSelberg.Pl K) : w ∈ places ι (Finset.univ : Finset (K →+* ℂ)) ↔ w.under (𝓞 E) = w₁ ∨ w.under (𝓞 E) = w₂ := by
  constructor
  · rintro ⟨σ, -, h⟩
    have h' := ArtinAllFieldsProofs.Z.X.headInduces_holds E K p ι σ w h
    rcases emb_cases hs h₁ h₂ (σ.comp (algebraMap E K)) with e | e <;> rw [e] at h'
    · exact .inr (induces_unique h' h₂)
    · exact .inl (induces_unique h' h₁)
  · intro h
    have hp : (p : 𝓞 E) ∈ (w.under (𝓞 E)).asIdeal := by
      rcases h with h | h <;> rw [h]
      exacts [(exists_induces ι w₁).1 ⟨_, h₁⟩, (exists_induces ι w₂).1 ⟨_, h₂⟩]
    have : (p : 𝓞 K) ∈ w.asIdeal := by simpa using (ArtinAllFieldsLemmas.SubfieldInducedPlaces.mem_under_iff w _).1 hp
    obtain ⟨σ, hσ⟩ := (exists_induces ι w).2 this
    exact ⟨σ, Finset.mem_univ _, hσ⟩

theorem mem_P (hs : Std ι E ιE) (h₁ : Induces ι (ComplexEmbedding.conjugate ιE) w₁) (h₂ : Induces ι ιE w₂)
    (w : RamanujanSelberg.Pl K) : w ∈ P ι E ιE K ↔ w.under (𝓞 E) = w₂ := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have h' := ArtinAllFieldsProofs.Z.X.headInduces_holds E K p ι σ w h
    rw [(Finset.mem_filter.1 hσ).2] at h'
    exact induces_unique h' h₂
  · intro h
    obtain ⟨σ, -, hσ⟩ := (mem_places hs h₁ h₂ w).2 (.inr h)
    refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hσ⟩
    have h' := ArtinAllFieldsProofs.Z.X.headInduces_holds E K p ι σ w hσ
    rcases emb_cases hs h₁ h₂ (σ.comp (algebraMap E K)) with e | e
    · exact e
    · rw [e, h] at h'
      exact absurd (induces_unique h₁ h') (places_ne hs h₁ h₂)

theorem at_mul (u v : ArtinGalois.Z.FiniteAdeles₈ K) (w : RamanujanSelberg.Pl K) : (u * v) w = u w * v w := rfl

theorem at_idem_smul (S : Set (RamanujanSelberg.Pl K)) (M : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) (w : RamanujanSelberg.Pl K) :
    (idem S • M) 0 0 w = if w ∈ S then M 0 0 w else 0 := by
  show ev w (idem S * M 0 0) = _
  rw [map_mul, ev_idem, ite_mul, one_mul, zero_mul]
  rfl

theorem at_mix (T : Set (RamanujanSelberg.Pl K)) (u l : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) (w : RamanujanSelberg.Pl K) :
    mix T u l 0 0 w = if w ∈ T then u 0 0 w else l 0 0 w := by
  show ev w (idem T * u 0 0 + idem Tᶜ * l 0 0) = _
  rw [map_add, map_mul, map_mul, ev_idem, ev_idem]
  by_cases h : w ∈ T <;> simp [h] <;> rfl

theorem exists_adelicUnit_of_valuation_one (f : ∀ w : RamanujanSelberg.Pl K, w.adicCompletion K) (hf : ∀ w, Valued.v (f w) = 1) :
    ∃ y : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, ∀ w, y.val 0 0 w = f w ∧ y⁻¹.val 0 0 w = (f w)⁻¹ := by
  have hne : ∀ w, f w ≠ 0 := fun w e => by simpa [e] using hf w
  let u : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ :=
    ⟨⟨f, .of_forall fun w => (hf w).le⟩,
      ⟨fun w => (f w)⁻¹, .of_forall fun w => show Valued.v (f w)⁻¹ ≤ 1 by simp [hf w]⟩,
      RestrictedProduct.ext _ _ fun w => mul_inv_cancel₀ (hne w),
      RestrictedProduct.ext _ _ fun w => inv_mul_cancel₀ (hne w)⟩
  exact ⟨⟨Matrix.of fun _ _ => u.val, Matrix.of fun _ _ => u⁻¹.val, ext_zero_zero ((mul_apply_zero_zero _ _).trans u.mul_inv),
    ext_zero_zero ((mul_apply_zero_zero _ _).trans u.inv_mul)⟩, fun w => ⟨rfl, rfl⟩⟩

theorem reads_iff (S T : Set (RamanujanSelberg.Pl K)) (M : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) :
    (∃ y : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w, ArtinGalois.Z.cpt w y ∈ RamanujanSelberg.KO w 1) ∧ Reads S T y M) ↔ ∀ w ∈ S, Valued.v (M 0 0 w) = 1 := by
  constructor
  · rintro ⟨y, hy, hR⟩ w hw
    have e := congrArg (fun N : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) => N 0 0 w) (hR : idem S • M = _)
    rw [at_idem_smul, at_idem_smul, if_pos hw, if_pos hw, at_mix] at e
    rw [e]
    split_ifs with hT
    · have := (cpt_mem_iff w y⁻¹).1 (by rw [map_inv]; exact inv_mem (hy w))
      exact this
    · exact (cpt_mem_iff w y).1 (hy w)
  · intro h
    obtain ⟨y, hy⟩ := exists_adelicUnit_of_valuation_one (fun w : RamanujanSelberg.Pl K => if w ∈ S then (if w ∈ T then (M 0 0 w)⁻¹ else M 0 0 w) else 1)
      fun w => by split_ifs with hS hT <;> simp [h w, *]
    refine ⟨y, fun w => (cpt_mem_iff w y).2 ?_, ?_⟩
    · rw [(hy w).1]; split_ifs with hS hT <;> simp [h w, *]
    · refine ext_zero_zero (RestrictedProduct.ext _ _ fun w => ?_)
      refine (at_idem_smul _ _ _).trans ((?_ : _ = _).trans (at_idem_smul _ _ _).symm)
      split_ifs with hS
      · rw [at_mix, (hy w).1, (hy w).2]
        by_cases hT : w ∈ T <;> simp [hS, hT]
      · rfl

theorem supp_iff (hs : Std ι E ιE) (h₁ : Induces ι (ComplexEmbedding.conjugate ιE) w₁) (h₂ : Induces ι ιE w₂)
    {n : Type} [Fintype n] [DecidableEq n] (B : Bases E K n 1) (a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (x : n → ArtinGalois.Z.FiniteAdeles₈ E) :
    ((fun i => x i w₁) ∈ sph B.b ((ent a)⁻¹ * ent a') w₁ ∧ (fun i => x i w₂) ∈ sph B.d ((ent a')⁻¹ * ent a) w₂) ↔
      ∃ y : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w, ArtinGalois.Z.cpt w y ∈ RamanujanSelberg.KO w 1) ∧
        Reads (places ι .univ) (P ι E ιE K) y (pull (P ι E ιE K) a a' (B.pt (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE) x)) := by
  rw [reads_iff, mem_sph_iff, mem_sph_iff]
  have key : ∀ w : RamanujanSelberg.Pl K, pull (P ι E ιE K) a a' (B.pt (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE) x) 0 0 w =
      if w.under (𝓞 E) = w₂ then ((ent a')⁻¹ * ent a).val w * lin B.d x 0 0 w
      else ((ent a)⁻¹ * ent a').val w * lin B.b x 0 0 w := fun w => by
    have hA : w ∈ above K (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE) ↔ w.under (𝓞 E) = w₂ := by rw [PE_eq_singleton h₂]; rfl
    unfold ArtinSoluble.X.Katz.pull
    rw [at_mix, mul_apply_zero_zero, mul_apply_zero_zero, mul_apply_zero_zero, mul_apply_zero_zero, at_mul, at_mul, at_mul, at_mul]
    unfold Bases.pt
    rw [at_mix, Units.val_mul, Units.val_mul, at_mul, at_mul]
    by_cases h : w.under (𝓞 E) = w₂
    · rw [if_pos ((mem_P hs h₁ h₂ w).2 h), if_pos (hA.2 h), if_pos h, mul_right_comm]; rfl
    · rw [if_neg (mt (mem_P hs h₁ h₂ w).1 h), if_neg (mt hA.1 h), if_neg h, mul_right_comm]; rfl
  simp only [mem_places hs h₁ h₂, key]
  constructor
  · rintro ⟨hb, hd⟩ w (h | h)
    · rw [if_neg (h ▸ places_ne hs h₁ h₂)]; exact hb w h
    · rw [if_pos h]; exact hd w h
  · intro H
    refine ⟨fun w h => ?_, fun w h => ?_⟩
    · simpa [if_neg (h ▸ places_ne hs h₁ h₂ : w.under (𝓞 E) ≠ w₂)] using H w (.inl h)
    · simpa [if_pos h] using H w (.inr h)

end field
end ArtinAllFieldsLemmas.ConfigurationLocalCoordinates
