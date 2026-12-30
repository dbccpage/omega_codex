import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PullbackCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_form
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
variable {B : Base}

def BasicWeightParameter (B : Base) : Multiset (ℤ × ℂ) :=
  (Finset.univ : Finset (Fin B.p)).val.map fun i => (2 * ((B.κ : ℤ) * ((B.b : ℤ) - i.val)), 0)

theorem parOf_zero {D : Datum B} (χ : Arith D) (h : ∀ τ, χ.m τ = 0) (τ : D.F →+* Ql B.p) :
    parOf (lamOf χ) τ = BasicWeightParameter B := by
  unfold parOf BasicWeightParameter
  congr 1
  funext i
  simp only [RegularWeightTuple.a, lamOf, basic, h τ]
  simp

theorem map_neg_fst_Pb_eq (B : Base) : (BasicWeightParameter B).map (fun x => (-x.1, x.2)) = BasicWeightParameter B := by
  unfold BasicWeightParameter
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  rw [Multiset.map_map]
  congr 1
  funext i
  have hi := i.isLt
  have hp := B.hp
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev, Prod.mk.injEq, and_true]
  rw [Nat.cast_sub (by omega)]
  have hp' : (B.p : ℤ) = 2 * B.b + 1 := by exact_mod_cast hp
  push_cast
  rw [hp']
  ring

theorem two_emb {E L : Type} [Field E] [NumberField E] [Field L] [CharZero L] (hE : Module.finrank ℚ E = 2)
    (f g h : E →+* L) (hfg : f ≠ g) : h = f ∨ h = g := by
  by_contra hc
  push Not at hc
  have hinj : Function.Injective (fun k : E →+* L => k.toRatAlgHom) := by
    intro a b e
    ext x
    have := congrArg (fun k : E →ₐ[ℚ] L => k x) e
    simpa using this
  have hfin : Finite (E →ₐ[ℚ] L) := inferInstance
  let _ := Fintype.ofFinite (E →ₐ[ℚ] L)
  have h3 : ({f.toRatAlgHom, g.toRatAlgHom, h.toRatAlgHom} : Finset (E →ₐ[ℚ] L)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun e => hc.2 (hinj e).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hfg (hinj e), fun e => hc.1 (hinj e).symm⟩
  have h4 := Finset.card_le_univ ({f.toRatAlgHom, g.toRatAlgHom, h.toRatAlgHom} : Finset (E →ₐ[ℚ] L))
  have h5 := card_algHom_le_finrank ℚ E L
  rw [Nat.card_eq_fintype_card, hE] at h5
  omega

theorem above_or (D : Datum B) (e : D.K →+* ℂ) :
    rs D.hEK (pe (D := D) e) = B.jp.comp (algebraMap B.E Qb) ∨
      rs D.hEK (pe (D := D) (ComplexEmbedding.conjugate e)) = B.jp.comp (algebraMap B.E Qb) := by
  have hne : rs D.hEK (pe (D := D) e) ≠ rs D.hEK (pe (D := D) (ComplexEmbedding.conjugate e)) := by
    intro hq
    have hr : ComplexEmbedding.IsReal (e.comp (IntermediateField.inclusion D.hEK).toRingHom) := by
      ext x
      have := congrArg (fun k : B.E →+* Ql B.p => k x) hq
      simp only [rs, pe, RingHom.comp_apply] at this
      have := B.iC.symm.injective this
      simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply] at this ⊢
      exact this.symm
    exact IsTotallyComplex.complexEmbedding_not_isReal _ hr
  rcases two_emb B.dE _ _ (B.jp.comp (algebraMap B.E Qb)) hne with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem complexParameter_basicWeight {D : Datum B} {lam : RegularWeightTuple D} (hl : ∀ τ, parOf lam τ = BasicWeightParameter B) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (h : HasWt lam φ) (w : InfinitePlace D.K) (hw : w.IsComplex) : ArtinGalois.Aut.HasComplexLocalParameter w hw φ (BasicWeightParameter B) := by
  rcases above_or D w.embedding with h1 | h1
  · have := (h w hw (rs D.hFK (pe (D := D) w.embedding))).1 ⟨rfl, h1⟩
    rwa [hl] at this
  · have := (h w hw (rs D.hFK (pe (D := D) (ComplexEmbedding.conjugate w.embedding)))).2 ⟨rfl, h1⟩
    rwa [hl, map_neg_fst_Pb_eq] at this

theorem embeddingParameter_basicWeight {D : Datum B} {lam : RegularWeightTuple D} (hl : ∀ τ, parOf lam τ = BasicWeightParameter B) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (h : HasWt lam φ) (e : D.K →+* ℂ) : HasEmbeddingParameter e φ (BasicWeightParameter B) := by
  intro w hw
  exact ⟨fun _ => complexParameter_basicWeight hl h w hw, fun _ => by rw [map_neg_fst_Pb_eq]; exact complexParameter_basicWeight hl h w hw⟩

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => obtain ⟨e, he⟩ := h2; exact ih.trans he.1

theorem hasWeight_baseChange (hT : BaseChangeTowerProperties) {D D' : Datum B} (L : DatumLiesOver D D') {χ : Arith D} (hm : ∀ τ, χ.m τ = 0)
    {χ' : Arith D'} (hm' : ∀ τ, χ'.m τ = 0) {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (hw : HasWt (lamOf χ) φ) (hbc : IsCuspidalBaseChange₃ φ φ') : HasWt (lamOf χ') φ' := by
  have := tcK D
  have hK := reach_le L.reach
  have key := (hT B D.K D'.K D.N (by have := B.h7; unfold Datum.N; omega) L.reach φ φ' hbc).2.1 hK
  have hE : ∀ e' : D'.K →+* ℂ, HasEmbeddingParameter e' φ' (BasicWeightParameter B) := fun e' =>
    (key e' (BasicWeightParameter B)).1 (embeddingParameter_basicWeight (parOf_zero χ hm) hw _)
  intro w hw' τ
  rw [parOf_zero χ' hm']
  refine ⟨fun _ => (hE w.embedding w hw').1 rfl, fun _ => ?_⟩
  rw [map_neg_fst_Pb_eq]
  exact (hE w.embedding w hw').1 rfl
end ArtinGaloisProofs.F8T_form
