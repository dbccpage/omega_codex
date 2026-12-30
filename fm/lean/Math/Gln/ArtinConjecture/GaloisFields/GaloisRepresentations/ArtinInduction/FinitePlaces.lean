import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.EmbeddingsOverPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open DworkFamily.St NumberField
open scoped Classical
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
theorem mem_gal {K : Fld} {t : AbsGaloisRat} : t ∈ Gal K ↔ ∀ y : K, t y = y := by
  show t ∈ K.fixingSubgroup ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h y => h y y.2, fun h x hx => h ⟨x, hx⟩⟩
theorem gal_le {F K : Fld} (h : F ≤ K) : Gal K ≤ Gal F := fun g hg => mem_gal.2 fun y => mem_gal.1 hg ⟨y.1, h y.2⟩
def sig {K : Fld} {L : Type} [Field L] (i : Qb →+* L) (t : AbsGaloisRat) : K →+* L :=
  i.comp ((t : Qb ≃ₐ[ℚ] Qb).toRingEquiv.toRingHom.comp (algebraMap K Qb))
theorem sig_apply {K : Fld} {L : Type} [Field L] (i : Qb →+* L) (t : AbsGaloisRat) (y : K) : sig i t y = i (t y) := rfl
theorem img_gal {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) {w : (lf v).W} {g : AbsGaloisRat}
    (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ Gal F := by
  refine mem_gal.2 fun a => i.injective ?_
  rw [hg, hi]
  exact (w.1.1).commutes _
open Matrix in
theorem wd_N_zero {x : LocalCorrespondence.LF} {n m : ℕ} {ι : Type} (U : LocalCorrespondence.WD x n) (j : ι → Matrix (Fin n) (Fin m) ℂ)
    (hspan : ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin = ⊤) (hj : ∀ i, U.N * j i = 0) : U.N = 0 := by
  have key : ∀ u (w : x.W), U.N * (U.ρ w * j u) = 0 := by
    intro u w
    have hc : LocalCorrespondence.LF.nrm 1 w ≠ 0 := by
      simp only [LocalCorrespondence.LF.nrm]
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; left
      simp only [LocalCorrespondence.LF.q, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
      exact x.v.ne_bot
    have r := U.rel w
    have : U.N * U.ρ w = (LocalCorrespondence.LF.nrm 1 w)⁻¹ • (U.ρ w * U.N) := by
      rw [r, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, hj u, Matrix.mul_zero, smul_zero]
  have hker : ∀ x, U.N *ᵥ x = 0 := by
    intro x
    have hx : x ∈ (⨆ u, ⨆ w, LinearMap.range (U.ρ w * j u).mulVecLin) := by rw [hspan]; trivial
    have hle : (⨆ u, ⨆ w, LinearMap.range (U.ρ w * j u).mulVecLin) ≤ LinearMap.ker U.N.mulVecLin := by
      refine iSup_le fun u => iSup_le fun w => ?_
      rintro _ ⟨z, rfl⟩
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, key u w]
    simpa using hle hx
  ext a b
  have := congrFun (hker (Pi.single b 1)) a
  simpa [Matrix.mulVec_single_one] using this
section
variable (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A' : ArtinGalois.Par.Fam K) (θ : ArtinGalois.Par.Fam F)
theorem fin_N (hLLC : LocalCorrespondence.LLC) (hA' : ArtinGalois.Par.OfArtin K ρ A') (hI : letI := ArtinGalois.Top.alg h; ArtinGalois.Par.Ind A' θ) (v : RamanujanSelberg.Pl F) :
    (θ.fin v).N = 0 := by
  letI := ArtinGalois.Top.alg h
  haveI : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).fintype
  have hS := hLLC.2.1
  have hE : ∀ u : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf u.1), e.Over := by
    rintro ⟨u, rfl⟩; exact hS.2.2 F K u
  choose e he using hE
  have hII := hI.1 v {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} (Equiv.refl _) e he
  obtain ⟨_, j, hspan, hj⟩ := hII
  have hN' : ∀ u : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, (A'.fin u.1).N = 0 := fun u => by
    obtain ⟨ι, hι⟩ := exists_over K u.1; exact (hA'.2.1 u.1 ι hι).1
  exact wd_N_zero _ j hspan fun u => by rw [(hj u).1]; exact (congrArg (j u * ·) (hN' u)).trans (Matrix.mul_zero _)
theorem fin_tr (hInd : ArtinGalois.InducedFamilyCharacter.IndTr) (hA' : ArtinGalois.Par.OfArtin K ρ A') (hI : letI := ArtinGalois.Top.alg h; ArtinGalois.Par.Ind A' θ)
    {T : Finset AbsGaloisRat} (hT : Tr (Gal K) (Gal F) T) (v : RamanujanSelberg.Pl F) (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i)
    (w : (lf v).W) (g : AbsGaloisRat) (hg : RegularReciprocity.St.IsWeilGroupImage i w g) :
    (θ.fin v).tr w = ∑ t ∈ T, if t⁻¹ * g * t ∈ Gal K then (ρ (t⁻¹ * g * t)).val.trace else 0 := by
  letI := ArtinGalois.Top.alg h
  have hgF : g ∈ Gal F := img_gal hi hg
  obtain ⟨h1, h2⟩ := hInd F K v
  obtain ⟨T', hT1, hT2⟩ := h2 A' θ w hI
  rw [hT1, ← Finset.sum_filter]
  have hfix : ∀ t ∈ T, t⁻¹ * g * t ∈ Gal K → ∀ y : K, w.1.1 (sig i t y) = sig i t y := by
    intro t _ ht y
    rw [sig_apply, ← hg]
    congr 1
    have := mem_gal.1 ht y
    calc g (t y) = t ((t⁻¹ * g * t) y) := by simp [AlgEquiv.mul_apply]
      _ = t y := by rw [this]
  have hov : ∀ t ∈ T, ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v (sig (K := K) i t) := by
    intro t ht a
    rw [sig_apply]
    have : (algebraMap F K a : Qb) = (a : Qb) := rfl
    rw [this, mem_gal.1 (hT.1 t ht) a, hi]
  have himg : (fun σ => σ) '' {σ : K →+* (lf v).Kb | ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ ∧ ∀ y, w.1.1 (σ y) = σ y} =
      (fun t => sig (K := K) i t) '' ↑(T.filter fun t => t⁻¹ * g * t ∈ Gal K) := by
    rw [Set.image_id']
    ext σ; constructor
    · rintro ⟨hσ, hσw⟩
      obtain ⟨t', ht'⟩ := exists_lift K i σ
      have ht'F : t' ∈ Gal F := mem_gal.2 fun a => i.injective (by
        have := ht' (algebraMap F K a)
        rw [hσ a] at this; rw [hi a]; exact this)
      obtain ⟨r0, r1⟩ := rep_spec hT ht'F
      set t₀ := rep T (Gal K) t'
      have hs : ∀ y : K, t₀ y = t' y := by
        intro y
        have := mem_gal.1 r1 y
        calc t₀ y = t₀ ((t₀⁻¹ * t') y) := by rw [this]
          _ = t' y := by simp [AlgEquiv.mul_apply]
      refine ⟨t₀, ?_, ?_⟩
      · rw [Finset.coe_filter]
        refine ⟨r0, mem_gal.2 fun y => ?_⟩
        apply (t₀ : Qb ≃ₐ[ℚ] Qb).injective
        apply i.injective
        simp only [AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply]
        rw [show t₀ (t₀⁻¹ (g (t₀ y))) = g (t₀ y) from by simp]
        rw [hg, hs, ht', hσw]
      · ext y; rw [sig_apply, hs, ht']
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.coe_filter] at ht
      exact ⟨hov t ht.1, hfix t ht.1 ht.2⟩
  rw [Set.image_id'] at himg
  have hinj : Set.InjOn (fun t => sig (K := K) i t) ↑(T.filter fun t => t⁻¹ * g * t ∈ Gal K) := by
    intro t ht t' ht' e
    rw [Finset.coe_filter] at ht ht'
    apply tr_uniq hT ht.1 ht'.1
    refine mem_gal.2 fun y => ?_
    have := congrArg (fun σ : K →+* (lf v).Kb => σ y) e
    simp only [sig_apply] at this
    have := i.injective this
    simp only [AlgEquiv.mul_apply, ← this]
    exact AlgEquiv.symm_apply_apply _ _
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_filter] at ht
  obtain ⟨u, e, _, _, hDef, hiff⟩ := h1 _ (hov t ht.1)
  obtain ⟨g', hg'⟩ := (hiff w).1 (hfix t ht.1 ht.2)
  rw [hT2 _ u e g' (hov t ht.1) hDef hg']
  let i' : Qb →+* (lf u).Kb := e.b.toRingHom.comp (i.comp (t : Qb ≃ₐ[ℚ] Qb).toRingEquiv.toRingHom)
  have hi' : RegularReciprocity.St.Over u i' := fun a => hDef a
  refine ((hA'.2.1 u i' hi').2 g' _ fun x => ?_)
  show e.b (i (t ((t⁻¹ * g * t) x))) = g'.1.1 (e.b (i (t x)))
  rw [show t ((t⁻¹ * g * t) x) = g (t x) by simp [AlgEquiv.mul_apply], hg, hg']
end
end ArtinGaloisProofs.ArtinInductionFamilies
