import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.SheafGluing
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.DirectedUnion
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.GluingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.SheafOfUnits
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.HilbertNinety
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ConnectingMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.KummerSequence
section
open IntermediateField Module Polynomial
noncomputable section
namespace EtaleCohomologyTheory
section cdR1
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (l : ℕ)

def hasDegreesCoprimeTo (E : IntermediateField K Ω) : Prop := ∀ α ∈ E, Nat.Coprime (minpoly K α).natDegree l

theorem hasDegreesCoprimeTo_bot : hasDegreesCoprimeTo l (⊥ : IntermediateField K Ω) := by
  intro α h
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 h
  rw [minpoly.eq_X_sub_C Ω a, natDegree_X_sub_C]; exact Nat.coprime_one_left _

theorem exists_maximal_hasDegreesCoprimeTo : ∃ E : IntermediateField K Ω, hasDegreesCoprimeTo l E ∧
    ∀ E', hasDegreesCoprimeTo l E' → E ≤ E' → E' ≤ E := by
  obtain ⟨m, hm⟩ := zorn_le₀ {E : IntermediateField K Ω | hasDegreesCoprimeTo l E} (fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, hasDegreesCoprimeTo_bot l, by simp⟩
    · refine ⟨sSup c, fun α hα => ?_, fun z hz => le_sSup hz⟩
      have : Nonempty c := hne.to_subtype
      rw [sSup_eq_iSup', ← SetLike.mem_coe, coe_iSup_of_directed hch.directedOn.directed_val,
        Set.mem_iUnion] at hα
      obtain ⟨⟨E, hE⟩, hα⟩ := hα
      exact hc hE α hα)
  exact ⟨m, hm.prop, fun E' h₁ h₂ => hm.2 h₁ h₂⟩

theorem coprime_finrank_of_hasDegreesCoprimeTo [Algebra.IsSeparable K Ω] {E : IntermediateField K Ω} (hE : hasDegreesCoprimeTo l E)
    {F : IntermediateField K Ω} (hF : F ≤ E) [FiniteDimensional K F] : Nat.Coprime (finrank K F) l := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  have h1 : finrank K F = (minpoly K α).natDegree := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K α), hα, IntermediateField.finrank_top']
  rw [h1, ← minpoly.algHom_eq F.val Subtype.val_injective]
  exact hE _ (hF α.2)

section lpow
variable [Fact l.Prime] [Algebra.IsAlgebraic K Ω] [Algebra.IsSeparable K Ω]

theorem exists_finiteDimensional_le_natDegree_minpoly_eq (K₁ : IntermediateField K Ω) (α : Ω) :
    ∃ E₀ : IntermediateField K Ω, E₀ ≤ K₁ ∧ FiniteDimensional K E₀ ∧
      (minpoly E₀ α).natDegree = (minpoly K₁ α).natDegree := by
  classical
  set p := minpoly K₁ α
  let S : Set Ω := Subtype.val '' (p.coeffs : Set K₁)
  let E₀ := adjoin K S
  have hle : E₀ ≤ K₁ := by
    rw [adjoin_le_iff]; rintro _ ⟨x, -, rfl⟩; exact x.2
  have hfin : FiniteDimensional K E₀ :=
    finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨E₀, hle, hfin, ?_⟩
  letI : Algebra E₀ K₁ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower E₀ K₁ Ω := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hα : IsIntegral K₁ α := (Algebra.IsIntegral.isIntegral (R := K) α).tower_top
  have hα0 : IsIntegral E₀ α := (Algebra.IsIntegral.isIntegral (R := K) α).tower_top
  apply le_antisymm
  · have hsub : (p.coeffs : Set K₁) ⊆ Set.range (algebraMap E₀ K₁) := by
      intro x hx; exact ⟨⟨x, subset_adjoin K S ⟨x, hx, rfl⟩⟩, rfl⟩
    obtain ⟨q, hq, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic
      ((lifts_iff_coeffs_subset_range p).2 hsub) (minpoly.monic hα)
    rw [← hdeg]
    refine natDegree_le_of_dvd (minpoly.dvd E₀ α ?_) hmon.ne_zero
    rw [← aeval_map_algebraMap K₁, hq, minpoly.aeval]
  · have := minpoly.dvd_map_of_isScalarTower E₀ K₁ α
    calc _ ≤ ((minpoly E₀ α).map (algebraMap E₀ K₁)).natDegree :=
          natDegree_le_of_dvd this ((minpoly.monic hα0).map _).ne_zero
      _ = _ := natDegree_map _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_finrank_eq_pow_of_maximal {K₁ : IntermediateField K Ω} (h₁ : hasDegreesCoprimeTo l K₁)
    (hmax : ∀ E', hasDegreesCoprimeTo l E' → K₁ ≤ E' → E' ≤ K₁) (M : IntermediateField K₁ Ω) [FiniteDimensional K₁ M]
    [IsGalois K₁ M] : ∃ n, finrank K₁ M = l ^ n := by
  obtain ⟨P⟩ : Nonempty (Sylow l Gal(M/K₁)) := inferInstance
  set H : Subgroup Gal(M/K₁) := P.toSubgroup
  set E' := fixedField H
  have hcard : finrank K₁ M = Nat.card H * H.index := by
    rw [← IsGalois.card_aut_eq_finrank, Subgroup.card_mul_index]
  have hE' : finrank K₁ E' = H.index := by
    have h1 := Module.finrank_mul_finrank K₁ E' M
    rw [finrank_fixedField_eq_card, hcard, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hcop : Nat.Coprime (finrank K₁ E') l := by
    rw [hE']; exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 P.not_dvd_index))
  set E'' : IntermediateField K Ω := (E'.map M.val).restrictScalars K
  have hle : K₁ ≤ E'' := fun x hx => by
    rw [mem_restrictScalars]; exact (E'.map M.val).algebraMap_mem ⟨x, hx⟩
  have hgood : hasDegreesCoprimeTo l E'' := by
    intro α hα
    rw [mem_restrictScalars, mem_map] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    have hd₁ : Nat.Coprime (minpoly K₁ (M.val β)).natDegree l := by
      have e : minpoly K₁ β = minpoly K₁ (⟨β, hβ⟩ : E') := minpoly.algHom_eq E'.val Subtype.val_injective ⟨β, hβ⟩
      rw [minpoly.algHom_eq M.val Subtype.val_injective, e]
      exact Nat.Coprime.coprime_dvd_left (minpoly.degree_dvd (IsIntegral.of_finite K₁ _)) hcop
    obtain ⟨E₀, hE₀, hfin, hdeg⟩ := exists_finiteDimensional_le_natDegree_minpoly_eq K₁ (M.val β)
    have hc₀ := coprime_finrank_of_hasDegreesCoprimeTo l h₁ hE₀
    have hint : IsIntegral E₀ (M.val β) := (Algebra.IsIntegral.isIntegral (R := K) (M.val β)).tower_top
    haveI : FiniteDimensional E₀ E₀⟮M.val β⟯ := adjoin.finiteDimensional hint
    haveI : FiniteDimensional K E₀⟮M.val β⟯ := Module.Finite.trans E₀ _
    have hdv : (minpoly K (M.val β)).natDegree ∣ finrank K E₀⟮M.val β⟯ := by
      have e : minpoly K (M.val β) = minpoly K (AdjoinSimple.gen E₀ (M.val β)) :=
        minpoly.algHom_eq ((E₀⟮M.val β⟯).val.restrictScalars K) Subtype.val_injective
          (AdjoinSimple.gen E₀ (M.val β))
      rw [e]
      exact minpoly.degree_dvd (IsIntegral.of_finite K _)
    rw [← Module.finrank_mul_finrank K E₀ E₀⟮M.val β⟯, adjoin.finrank hint, hdeg] at hdv
    exact Nat.Coprime.coprime_dvd_left hdv (Nat.Coprime.mul hc₀ hd₁)
  have hbot : E'.map M.val = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have := hmax E'' hgood hle (show x ∈ E'' from hx)
    rw [mem_bot]; exact ⟨⟨x, this⟩, rfl⟩
  have h1 : finrank K₁ E' = 1 := by
    rw [(IntermediateField.equivMap E' M.val).toLinearEquiv.finrank_eq, hbot, IntermediateField.finrank_bot]
  obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
  exact ⟨n, by rw [hcard, ← hE', h1, mul_one]; exact hn⟩
end lpow

end cdR1
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem subsingleton_HH_of_injective (I : Sh Λ X) [Injective I] (n : ℤ) (hn : 0 < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj I) n) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  haveI : Subsingleton (Ext (one Λ X) I (k + 1)) :=
    ⟨fun a b => by rw [Ext.eq_zero_of_injective a, Ext.eq_zero_of_injective b]⟩
  exact (extEquiv (one Λ X) I (k + 1)).symm.injective.subsingleton

theorem subsingleton_HH_add_two (h2 : ∀ F : Sh Λ X, Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) 2)) (k : ℕ) :
    ∀ F : Sh Λ X, Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) ((k : ℤ) + 2)) := by
  induction k with
  | zero => intro F; simpa using h2 F
  | succ k ih =>
    intro F
    let ι := Injective.ι F
    let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (S.exact_of_g_is_cokernel (cokernelIsCokernel ι)) inferInstance inferInstance
    let T := Tri.ofSES hS
    suffices ∀ x : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) (((k + 1 : ℕ) : ℤ) + 2), x = 0 from
      ⟨fun a b => by rw [this a, this b]⟩
    intro x
    haveI := subsingleton_HH_of_injective (Injective.under F) (((k + 1 : ℕ) : ℤ) + 2) (by omega)
    obtain ⟨y, rfl⟩ := T.ex₁ ((k : ℤ) + 2) (((k + 1 : ℕ) : ℤ) + 2) (by push_cast; ring) (done Λ X) x
      (Subsingleton.elim _ _)
    rw [@Subsingleton.elim _ (ih (cokernel ι)) y 0, DerivedArrowOver.comp_zero]

theorem subsingleton_HH_of_one_lt (h2 : ∀ F : Sh Λ X, Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) 2)) (F : Sh Λ X) (n : ℤ)
    (hn : 1 < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
  exact subsingleton_HH_add_two h2 k F

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ

variable (Λ) in
def coefToZMod : Λ →+* ZMod l :=
  (ZMod.castHom (dvd_pow_self l hΛ.pos.ne') (ZMod l)).comp (Classical.choice hΛ.iso).toRingHom

theorem coefToZMod_natCast (n : ℕ) : coefToZMod Λ (n : Λ) = (n : ZMod l) := map_natCast _ n

theorem coefToZMod_val (x : ZMod l) : coefToZMod Λ (x.val : Λ) = x := by
  haveI : NeZero l := ⟨hΛ.pr.ne_zero⟩
  rw [coefToZMod_natCast, ZMod.natCast_zmod_val]

theorem exists_eq_mul_of_coefToZMod_eq_zero {a : Λ} (h : coefToZMod Λ a = 0) : ∃ t, a = (l : Λ) * t := by
  set e := Classical.choice hΛ.iso
  haveI : NeZero (l ^ k) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
  have hx : ((e a).val : ZMod l) = 0 := by
    have h' : (ZMod.castHom (dvd_pow_self l hΛ.pos.ne') (ZMod l)) (((e a).val : ℕ) : ZMod (l ^ k)) = 0 := by
      rw [ZMod.natCast_zmod_val]; exact h
    rwa [map_natCast] at h'
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hx
  refine ⟨e.symm (w : ZMod (l ^ k)), e.injective ?_⟩
  rw [map_mul, RingEquiv.apply_symm_apply, map_natCast, ← Nat.cast_mul, ← hw, ZMod.natCast_zmod_val]

theorem isUnit_natCast_of_coprime (m : ℕ) (hm : Nat.Coprime m l) : IsUnit (m : Λ) := by
  set e := Classical.choice hΛ.iso
  have : IsUnit (e (m : Λ)) := by
    rw [map_natCast]; exact (ZMod.unitOfCoprime m (Nat.Coprime.pow_right k hm)).isUnit
  exact (isUnit_map_iff e _).1 this

variable (Λ) in
def zmodCoefModule : ModuleCat.{0} Λ := @ModuleCat.of Λ _ (ZMod l) _ (Module.compHom (ZMod l) (coefToZMod Λ))

theorem smul_eq_smul_of_coefToZMod_eq {M : Type} [AddCommGroup M] [Module Λ M] {s : M} (hs : (l : Λ) • s = 0) {a b : Λ}
    (h : coefToZMod Λ a = coefToZMod Λ b) : a • s = b • s := by
  obtain ⟨t, ht⟩ := exists_eq_mul_of_coefToZMod_eq_zero (Λ := Λ) (a := a - b) (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← sub_smul, ht, mul_comm, mul_smul, hs, smul_zero]

def zmodCoefSmulMap {M : Type} [AddCommGroup M] [Module Λ M] (s : M) (hs : (l : Λ) • s = 0) : zmodCoefModule Λ →ₗ[Λ] M where
  toFun x := (((x : ZMod l)).val : Λ) • s
  map_add' x y := by
    rw [← add_smul]; apply smul_eq_smul_of_coefToZMod_eq hs
    rw [map_add]
    exact (coefToZMod_val (Λ := Λ) _).trans (congrArg₂ (· + ·) (coefToZMod_val (Λ := Λ) x) (coefToZMod_val (Λ := Λ) y)).symm
  map_smul' r x := by
    rw [RingHom.id_apply, smul_smul]; apply smul_eq_smul_of_coefToZMod_eq hs
    rw [map_mul]
    exact (coefToZMod_val (Λ := Λ) _).trans (congrArg (coefToZMod Λ r * ·) (coefToZMod_val (Λ := Λ) x)).symm

theorem zmodCoefSmulMap_ne_zero {M : Type} [AddCommGroup M] [Module Λ M] {s : M} (hs : (l : Λ) • s = 0) (hs0 : s ≠ 0)
    {x : zmodCoefModule Λ} (hx : x ≠ 0) : zmodCoefSmulMap s hs x ≠ 0 := by
  have hl : l.Prime := hΛ.pr
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hx' : (x : ZMod l).val ≠ 0 := fun h => hx ((ZMod.val_eq_zero (n := l) x).1 h)
  have hcop : Nat.Coprime (x : ZMod l).val l := by
    rw [Nat.coprime_comm, hl.coprime_iff_not_dvd]
    exact fun hd => hx' (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _))
  show (((x : ZMod l)).val : Λ) • s ≠ 0
  rwa [ne_eq, (isUnit_natCast_of_coprime _ hcop).smul_eq_zero]

def zmodCoefModuleRestrictIntIso : (ModuleCat.restrictScalars (Int.castRingHom Λ)).obj (zmodCoefModule Λ) ≅ ModuleCat.of ℤ (ZMod l) :=
  (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).preimageIso (AddEquiv.refl (ZMod l)).toAddCommGrpIso

omit hΛ in
theorem subsingleton_ext_of_iso {X : SmallScheme₂} {Λ' : Type} [CommRing Λ'] {A G G' : Sh Λ' X} (e : G ≅ G') (n : ℕ)
    [Subsingleton (Ext A G' n)] : Subsingleton (Ext A G n) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : Ext A G n, z = (z.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) :=
    fun z => by rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  rw [key x, key y, Subsingleton.elim (x.comp _ _) (y.comp _ _)]

theorem subsingleton_HH_two_zmodCoefModule (X : SmallScheme₂) (h : Subsingleton (EtaleHypercohomology ((singleTerm₂ ℤ X).obj ((cst ℤ X).obj (ModuleCat.of ℤ (ZMod l)))) 2)) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj (zmodCoefModule Λ))) 2) := by
  set σ := Int.castRingHom Λ
  haveI : Subsingleton (Ext (one ℤ X) ((cst ℤ X).obj (ModuleCat.of ℤ (ZMod l))) 2) :=
    @Function.Injective.subsingleton _ _ _ (extEquiv _ _ 2).injective h
  haveI : Subsingleton (Ext (one ℤ X) ((restrictScalarsSheaf σ X).obj ((cst Λ X).obj (zmodCoefModule Λ))) 2) :=
    subsingleton_ext_of_iso ((constRestrictScalarsIso σ X).app (zmodCoefModule Λ) ≪≫ (cst ℤ X).mapIso zmodCoefModuleRestrictIntIso) 2
  haveI : Subsingleton (Ext (one Λ X) ((cst Λ X).obj (zmodCoefModule Λ)) 2) := (bijective_ext_restrictScalars σ _ 2).1.subsingleton
  exact @Function.Injective.subsingleton _ _ _ (extEquiv (one Λ X) ((cst Λ X).obj (zmodCoefModule Λ)) 2).symm.injective _

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleCohomologyTheory
universe v u
section zorn
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem exists_shortExact_pullback_cokernel {G F A : C} (i : G ⟶ F) [Mono i] (a : A ⟶ cokernel i) [Mono a] :
    ∃ (j : G ⟶ pullback a (cokernel.π i)) (w : j ≫ pullback.fst _ _ = 0),
      j ≫ pullback.snd _ _ = i ∧ (ShortComplex.mk j _ w).ShortExact := by
  let j : G ⟶ pullback a (cokernel.π i) := pullback.lift 0 i (by simp)
  have w : j ≫ pullback.fst _ _ = 0 := pullback.lift_fst _ _ _
  have w' : j ≫ pullback.snd _ _ = i := pullback.lift_snd _ _ _
  have hm : Mono j := by
    have : Mono (j ≫ pullback.snd _ _) := by rw [w']; infer_instance
    exact mono_of_mono j (pullback.snd _ _)
  refine ⟨j, w, w', ShortComplex.ShortExact.mk' ?_ hm (inferInstanceAs (Epi (pullback.fst a (cokernel.π i))))⟩
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' j w fun {T} t ht => ?_)
  have h0 : (t ≫ pullback.snd a (cokernel.π i)) ≫ cokernel.π i = 0 := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht, zero_comp]
  refine ⟨Abelian.monoLift i _ h0, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, w, comp_zero, ht]
  · rw [Category.assoc, w', Abelian.monoLift_comp]

theorem zorn_induction_of_colimit_of_exists_mono [IsGrothendieckAbelian.{0} C] (P : C → Prop) (iso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (zero : ∀ A, IsZero A → P A)
    (ext : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (col : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ C) (c : Cocone F), IsColimit c →
      (∀ j, P (F.obj j)) → P c.pt)
    (sub : ∀ Q : C, ¬ IsZero Q → ∃ (A : C) (a : A ⟶ Q), Mono a ∧ a ≠ 0 ∧ P A) (F : C) : P F := by
  obtain ⟨G, hG⟩ := zorn_le₀ {G : Subobject F | P (G : C)} (fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, zero _ ((isZero_zero C).of_iso Subobject.botCoeIsoZero), by simp⟩
    have : Nonempty c := hne.to_subtype
    have : Small.{0} (Subobject F) := WellPowered.subobject_small F
    have : Small.{0} c := inferInstance
    obtain ⟨J, _, ⟨e⟩⟩ : ∃ (J : Type) (_ : Preorder J), Nonempty (c ≃o J) := ⟨_, _, ⟨orderIsoShrink.{0} c⟩⟩
    have : Nonempty J := ⟨e (Classical.arbitrary _)⟩
    have : IsDirectedOrder J := ⟨fun x y => by
      obtain ⟨z, hz, h1, h2⟩ := hch.directedOn _ (e.symm x).2 _ (e.symm y).2
      exact ⟨e ⟨z, hz⟩, e.symm_apply_le.1 h1, e.symm_apply_le.1 h2⟩⟩
    have hm : Monotone fun x : J => (e.symm x).1 := fun x y h => e.symm.monotone h
    let Φ : J ⥤ MonoOver F := hm.functor ⋙ Subobject.representative
    let Ψ := Φ ⋙ MonoOver.forget _ ⋙ Over.forget _
    let f : colimit Ψ ⟶ F := colimit.desc Ψ (Cocone.mk F
      { app := fun j => (Φ.obj j).obj.hom, naturality := fun j j' g => by
          exact (Over.w ((MonoOver.forget _).map (Φ.map g))).trans (Category.comp_id _).symm })
    have hf : ∀ j, (colimit.cocone Ψ).ι.app j ≫ f = (Φ.obj j).obj.hom := fun j => colimit.ι_desc _ j
    have : Mono f := IsGrothendieckAbelian.mono_of_isColimit_monoOver Φ (colimit.isColimit Ψ) f hf
    refine ⟨Subobject.mk f, iso (Subobject.underlyingIso f).symm
      (col _ Ψ _ (colimit.isColimit Ψ) fun j => hc (e.symm j).2), fun z hz => ?_⟩
    have h1 : (e.symm (e ⟨z, hz⟩)).1 ≤ Subobject.mk f :=
      Subobject.le_mk_of_comm ((colimit.cocone Ψ).ι.app (e ⟨z, hz⟩)) (hf _)
    rwa [e.symm_apply_apply] at h1)
  have hQ : IsZero (cokernel G.arrow) := by
    by_contra hQ
    obtain ⟨A, a, _, ha, hA⟩ := sub _ hQ
    obtain ⟨j, w, w', hS⟩ := exists_shortExact_pullback_cokernel G.arrow a
    have h1 : P (pullback a (cokernel.π G.arrow)) := ext _ hS hG.prop hA
    have h2 : Subobject.mk (pullback.snd a (cokernel.π G.arrow)) ≤ G :=
      hG.2 (iso (Subobject.underlyingIso _).symm h1) (Subobject.le_mk_of_comm j w')
    apply ha
    rw [← cancel_epi (pullback.fst a (cokernel.π G.arrow)), pullback.condition, comp_zero,
      ← Subobject.ofMkLE_arrow h2, Category.assoc, cokernel.condition, comp_zero]
  have : Epi G.arrow := Preadditive.epi_of_isZero_cokernel _ hQ
  have : IsIso G.arrow := isIso_of_mono_of_epi _
  exact iso (asIso G.arrow) hG.prop
end zorn

theorem exists_ne_zero_fixed_of_isPGroup {Λ M G : Type} [CommRing Λ] [Finite Λ] [AddCommGroup M] [Module Λ M] [Group G] [Finite G]
    {l : ℕ} [hl : Fact l.Prime] (hG : IsPGroup l G) (ρ : G →* Module.End Λ M) {t : M} (ht : t ≠ 0)
    (hlt : l • t = 0) : ∃ s : M, s ≠ 0 ∧ l • s = 0 ∧ ∀ g, ρ g s = s := by
  let V : Submodule Λ M := Submodule.span Λ (Set.range fun g => ρ g t)
  have hV : ∀ g, ∀ v ∈ V, ρ g v ∈ V := fun g => by
    refine fun v hv => (Submodule.span_le (p := V.comap (ρ g))).2 ?_ hv
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by simp⟩
  have hl' : ∀ v ∈ V, l • v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; rw [← map_nsmul, hlt, map_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [nsmul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_comm, hx, smul_zero]
  have : Module.Finite Λ V := Module.Finite.span_of_finite Λ (Set.finite_range _)
  have : Finite V := Module.finite_of_finite Λ
  let _ : MulAction G V :=
    { smul := fun g v => ⟨ρ g v, hV g v v.2⟩
      one_smul := fun v => Subtype.ext (by show ρ 1 v = v; simp)
      mul_smul := fun g h v => Subtype.ext (by show ρ (g * h) v = ρ g (ρ h v); simp) }
  have htV : t ∈ V := Submodule.subset_span ⟨1, by simp⟩
  have ho : addOrderOf (⟨t, htV⟩ : V) = l :=
    addOrderOf_eq_prime (Subtype.ext hlt) (fun h => ht (congrArg Subtype.val h))
  obtain ⟨s, hs, hs0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point V
    (ho ▸ addOrderOf_dvd_natCard _) (a := 0) (fun g => Subtype.ext (map_zero (ρ g)))
  exact ⟨s, fun h => hs0 (Subtype.ext h.symm), hl' _ s.2, fun g => congrArg Subtype.val (hs g)⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Module
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ} {E : Type} [Field E] (Ω : Type) [Field Ω] [Algebra E Ω] [IsSepClosed Ω]

omit [IsSepClosed Ω] in
theorem faithful_pb_spm_algebraMap : (pb Λ (specMapOfRingHom₂ (algebraMap E Ω))).Faithful :=
  have : Surjective (specMapOfRingHom₂ (algebraMap E Ω)) := surjective_spm_algebraMap₂
  have := fun F => mono_unit (Λ := Λ) (specMapOfRingHom₂ (algebraMap E Ω)) F
  (etalePullbackPushAdj Λ (specMapOfRingHom₂ (algebraMap E Ω))).faithful_L_of_mono_unit_app

theorem isZero_of_faithful_of_isZero_obj {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] (F : C ⥤ D)
    [F.Faithful] {A : C} (h : IsZero (F.obj A)) : IsZero A :=
  (IsZero.iff_id_eq_zero A).2 (F.map_injective (h.eq_of_src _ _))

include Ω in
theorem mono_cst_of_simple_of_ne_zero {N : ModuleCat.{0} Λ} [Simple N] {Q : Sh Λ (Sp E)} (a : (cst Λ (Sp E)).obj N ⟶ Q) (ha : a ≠ 0) :
    Mono a := by
  have := faithful_pb_spm_algebraMap (Λ := Λ) (E := E) Ω
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  have h1 : Simple ((cst Λ (Sp Ω)).obj N) := simple_obj _ N
  have h2 : Simple ((pb Λ (specMapOfRingHom₂ (algebraMap E Ω))).obj ((cst Λ (Sp E)).obj N)) :=
    Simple.of_iso ((constantSheafPullbackIso Λ (specMapOfRingHom₂ (algebraMap E Ω))).app N)
  have h3 : (pb Λ (specMapOfRingHom₂ (algebraMap E Ω))).map a ≠ 0 := fun h =>
    ha ((pb Λ (specMapOfRingHom₂ (algebraMap E Ω))).map_injective (by rw [h, Functor.map_zero]))
  exact (pb Λ (specMapOfRingHom₂ (algebraMap E Ω))).mono_of_mono_map (mono_of_nonzero_from_simple h3)

theorem isZero_of_subsingleton_HP_zero (Q : Sh Λ (Sp E))
    (h : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ _).obj Q) (specMapOfRingHom₂ (algebraMap E Ω)) 0)) : IsZero Q := by
  have := faithful_pb_spm_algebraMap (Λ := Λ) (E := E) Ω
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  have := (cstAdj Λ (Sp Ω)).isEquivalence_right_of_isEquivalence_left
  obtain ⟨α, hα, -⟩ := exists_isCartesianOfDegree_comp_eq (DerivedArrowOver.cart_isCartesianOfDegree (specMapOfRingHom₂ (algebraMap E Ω)) ((singleTerm₂ Λ _).obj Q))
    (DerivedArrowOver.ofSh (𝟙 ((pb Λ (specMapOfRingHom₂ (algebraMap E Ω))).obj Q))) ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance)
  have h1 := (bijective_act_of_isCartesianOfDegree hα 0).2.subsingleton
  have h2 := (h0Equiv ((pb Λ (specMapOfRingHom₂ (algebraMap E Ω))).obj Q)).surjective.subsingleton
  exact isZero_of_faithful_of_isZero_obj (pb Λ (specMapOfRingHom₂ (algebraMap E Ω)))
    (isZero_of_faithful_of_isZero_obj (Γ' Λ (Sp Ω)) (ModuleCat.isZero_of_subsingleton _))

theorem HP_res_zero {X T T' : SmallScheme₂} {K : D Λ X} {a : T ⟶ X} (b : T' ⟶ T) (a' : T' ⟶ X) (h : b ≫ a = a') (n : ℤ) :
    PullbackHypercohomologyAlong.res (0 : PullbackHypercohomologyAlong K a n) b a' h = 0 := act_zero_HH _ _

theorem isZero_of_subsingleton_galois_sections [IsGalois E Ω] (Q : Sh Λ (Sp E))
    (h : ∀ L : FiniteGaloisIntermediateField E Ω, Subsingleton (Q.obj.obj (op (extensionEtaleSpec E L.toIntermediateField)))) :
    IsZero Q := by
  refine isZero_of_subsingleton_HP_zero Ω Q (subsingleton_of_forall_eq 0 fun x => ?_)
  obtain ⟨j, y, rfl⟩ := dir_surj (A := E) (B := Ω) (I := FiniteGaloisIntermediateField E Ω)
    (fun L => L.toIntermediateField.toSubalgebra) (fun L₁ L₂ h => h)
    (fun b => ⟨FiniteGaloisIntermediateField.adjoin E {b},
      FiniteGaloisIntermediateField.subset_adjoin E {b} rfl⟩) _ (bounded_single₂ Q) 0 x
  have := h j
  have h1 := (etSec Q (extensionEtaleSpec E j.toIntermediateField)).injective.subsingleton
  rw [@Subsingleton.elim _ h1 y 0]
  exact HP_res_zero _ _ _ _

variable {L : Type} [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
omit [IsSepClosed Ω]
def galoisActionOnSections (Q : Sh Λ (Sp E)) : (L ≃ₐ[E] L) →* Module.End Λ (Q.obj.obj (op (extensionEtaleSpec E L))) where
  toFun σ := (Q.obj.map (extensionEtaleSpecAut σ).op).hom
  map_one' := by
    have : extensionEtaleSpecAut (1 : L ≃ₐ[E] L) = 𝟙 _ := e_ext (Spec.map_id _)
    rw [this, op_id, Q.obj.map_id]; rfl
  map_mul' σ τ := by
    have : extensionEtaleSpecAut (σ * τ) = extensionEtaleSpecAut σ ≫ extensionEtaleSpecAut τ := e_ext (spm_comp_eq_comp_spm (τ : L →+* L) (σ : L →+* L))
    rw [this, op_comp, Q.obj.map_comp]; rfl

variable [hΛ : Coef Λ l k]
include hΛ
theorem exists_ne_zero_torsion {M : Type} [AddCommGroup M] [Module Λ M] {t : M} (ht : t ≠ 0) : ∃ s : M, s ≠ 0 ∧ l • s = 0 := by
  by_contra hc
  have h1 : ∀ n, l ^ n • t ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using ht
    | succ n ih => exact fun h => hc ⟨_, ih, by rw [← mul_smul, ← pow_succ', h]⟩
  exact h1 k (by rw [← Nat.cast_smul_eq_nsmul Λ, Tor.tor, zero_smul])

theorem exists_global_section_ne_zero_torsion (Q : Sh Λ (Sp E)) {n : ℕ} (hn : finrank E L = l ^ n) {t : Q.obj.obj (op (extensionEtaleSpec E L))} (ht : t ≠ 0) :
    ∃ s : Q.obj.obj (op (top (Sp E))), s ≠ 0 ∧ (l : Λ) • s = 0 := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
  have : Finite Λ := Finite.of_equiv _ (Classical.choice hΛ.iso).symm.toEquiv
  obtain ⟨t₁, h1, h2⟩ := exists_ne_zero_torsion (Λ := Λ) ht
  obtain ⟨t₂, h3, h4, h5⟩ := exists_ne_zero_fixed_of_isPGroup (IsPGroup.of_card (by rw [IsGalois.card_aut_eq_finrank, hn]))
    (galoisActionOnSections (L := L) Q) h1 h2
  obtain ⟨s, rfl⟩ := exists_section_of_galois_invariant Q t₂ h5
  refine ⟨s, fun h => h3 (by rw [h, map_zero]), section_eq_zero_of_map_extension_eq_zero (L := L) Q _ ?_⟩
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, h4]

theorem simple_zmodCoefModule : Simple (zmodCoefModule Λ) := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  have : IsSimpleAddGroup (zmodCoefModule Λ) := isSimpleAddGroup_of_prime_card (p := l) (Nat.card_zmod l)
  rw [simple_iff_isSimpleModule', isSimpleModule_iff]
  refine { eq_bot_or_eq_top := fun p => ?_ }
  rcases IsSimpleAddGroup.eq_bot_or_eq_top_of_normal p.toAddSubgroup inferInstance with h | h
  · exact Or.inl (Submodule.toAddSubgroup_injective h)
  · exact Or.inr (Submodule.toAddSubgroup_injective h)

theorem exists_mono_cst_zmodCoefModule [IsSepClosed Ω] [IsGalois E Ω]
    (hpow : ∀ (M : IntermediateField E Ω) [FiniteDimensional E M] [IsGalois E M], ∃ n, finrank E M = l ^ n)
    (Q : Sh Λ (Sp E)) (hQ : ¬ IsZero Q) : ∃ a : (cst Λ (Sp E)).obj (zmodCoefModule Λ) ⟶ Q, Mono a ∧ a ≠ 0 := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  obtain ⟨M, hM⟩ := not_forall.1 fun h => hQ (isZero_of_subsingleton_galois_sections Ω Q h)
  obtain ⟨t, ht⟩ := not_forall.1 fun h => hM (subsingleton_of_forall_eq 0 h)
  obtain ⟨n, hn⟩ := hpow M.toIntermediateField
  obtain ⟨s, hs, hls⟩ := exists_global_section_ne_zero_torsion Q hn ht
  let φ : zmodCoefModule Λ ⟶ (Γ' Λ (Sp E)).obj Q := ConcreteCategory.ofHom (C := ModuleCat.{0} Λ) (zmodCoefSmulMap s hls)
  have hφ : φ ≠ 0 := fun h => zmodCoefSmulMap_ne_zero hls hs (x := (1 : ZMod l)) (one_ne_zero (α := ZMod l))
    (congrArg (fun ψ : zmodCoefModule Λ ⟶ (Γ' Λ (Sp E)).obj Q => ψ.hom (1 : ZMod l)) h)
  have ha : ((cstAdj Λ (Sp E)).homEquiv _ _).symm φ ≠ 0 := fun h => hφ (by
    rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit] at h
    rw [h]; exact comp_zero)
  have := simple_zmodCoefModule (Λ := Λ)
  exact ⟨_, mono_cst_of_simple_of_ne_zero Ω _ ha, ha⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Module
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem card_geometricPoint_lifts_eq_finrank {K F : Type} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (y : GPt (Sp K)) : Nat.card {x : Sp y.Ω ⟶ Sp F // x ≫ specMapOfRingHom₂ (algebraMap K F) = y.x} = finrank K F := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective y.x
  let _ : Algebra K y.Ω := φ.hom.toAlgebra
  rw [← AlgHom.card K F y.Ω, Fintype.card_eq_nat_card]
  refine (Nat.card_eq_of_bijective (fun ψ : F →ₐ[K] y.Ω => (⟨specMapOfRingHom₂ ψ.toRingHom, ?_⟩ :
    {x : Sp y.Ω ⟶ Sp F // x ≫ specMapOfRingHom₂ (algebraMap K F) = y.x})) ⟨fun a b h => ?_, fun ⟨x, hx⟩ => ?_⟩).symm
  · rw [← spm_ringHom_comp₂, ← hφ]
    exact congrArg specMapOfRingHom₂ ψ.comp_algebraMap
  · have h1 := congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Subtype.val h))
    exact AlgHom.coe_ringHom_injective h1
  · obtain ⟨ψ, rfl⟩ := Spec.map_surjective x
    rw [← hφ, ← Spec.map_comp] at hx
    have h1 := congrArg CommRingCat.Hom.hom (Spec.map_injective hx)
    exact ⟨⟨ψ.hom, fun r => RingHom.congr_fun h1 r⟩, rfl⟩

theorem subsingleton_HH_of_exists_mono {X : SmallScheme₂} [IsQuasiCompactSeparated X] (n : ℤ) (sub : ∀ Q : Sh Λ X, ¬ IsZero Q → ∃ (A : Sh Λ X) (a : A ⟶ Q),
    Mono a ∧ a ≠ 0 ∧ Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj A) n)) (F : Sh Λ X) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) := by
  refine zorn_induction_of_colimit_of_exists_mono (fun F => Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n)) (fun {A B} e h => ?_)
    (fun A h => subsingleton_HH_of_isZero ((singleTerm₂ Λ X).map_isZero h) n) (fun S hS h₁ h₃ => subsingleton_HH_of_tri (Tri.ofSES hS) n h₁ h₃)
    (fun J _ _ G c hc h => subsingleton_of_forall_eq 0 fun x => ?_) sub F
  · exact (bijective_act_of_isCartesianOfDegree ((DerivedArrowOver.ofD₀_isCartesianOfDegree ((singleTerm₂ Λ X).map e.hom)).2 inferInstance) n).2.subsingleton
  · obtain ⟨j, y, rfl⟩ := colim_surj G c hc n x
    rw [@Subsingleton.elim _ (h j) y 0, act_zero_HH]

set_option backward.isDefEq.respectTransparency false in
theorem subsingleton_cohomology_field_of_degree_two {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] (K : Type) [Field K]
    (H : ∀ (K' L : Type) [Field K'] [Field L] [Algebra K K'] [Algebra K' L] [Algebra.IsAlgebraic K K'] [IsGalois K' L],
      Module.finrank K' L = l → Function.Injective fun c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp K')).obj ((cst ℤ (Sp K')).obj
        (ModuleCat.of ℤ (ZMod l)))) 2 => (DerivedArrowOver.cst (specMapOfRingHom₂ (algebraMap K' L)) (ModuleCat.of ℤ (ZMod l))).act c 2)
    (F : Sh Λ (Sp K)) (n : ℤ) (hn : 1 < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  obtain ⟨K₁, h₁, hmax⟩ := exists_maximal_hasDegreesCoprimeTo (K := K) (Ω := SeparableClosure K) l
  have hpow := exists_finrank_eq_pow_of_maximal l h₁ hmax
  have h2 := subsingleton_HH_two_zmodCoefModule (Λ := Λ) _ (subsingleton_HH_two_cst_zmod l K H K₁ hpow)
  have h3 := subsingleton_HH_of_one_lt (subsingleton_HH_of_exists_mono (Λ := Λ) (X := Sp K₁) 2 fun Q hQ => by
    obtain ⟨a, ha, ha'⟩ := exists_mono_cst_zmodCoefModule (SeparableClosure K) hpow Q hQ
    exact ⟨_, a, ha, ha', h2⟩)
  refine subsingleton_of_forall_eq 0 fun c => ?_
  let I := {M : IntermediateField K K₁ // FiniteDimensional K M}
  have : Nonempty I := ⟨⟨⊥, inferInstance⟩⟩
  have : IsDirected I (· ≤ ·) := ⟨fun a b => by
    have := a.2; have := b.2
    exact ⟨⟨a.1 ⊔ b.1, inferInstance⟩, (le_sup_left : a.1 ≤ a.1 ⊔ b.1), (le_sup_right : b.1 ≤ a.1 ⊔ b.1)⟩⟩
  obtain ⟨⟨M, hM⟩, hj⟩ := exists_cart_act_eq_zero_of_directed (A := K) (B := K₁) (I := I) (fun M => M.1.toSubalgebra) (fun _ _ h => h)
    (fun b => ⟨⟨IntermediateField.adjoin K {b},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)⟩,
      IntermediateField.mem_adjoin_simple_self K b⟩) _ (bounded_single₂ F) n c (subsingleton_HP_of_subsingleton_HH_pb _ F n (h3 _ n hn))
  have hg : hasDegreesCoprimeTo l (⊤ : IntermediateField K K₁) := fun α _ => by
    rw [← minpoly.algHom_eq K₁.val Subtype.val_injective]; exact h₁ _ α.2
  have : Etale (specMapOfRingHom₂ (algebraMap K M)) := etale_spm_algebraMap_of_isSeparable
  have : IsFinite (specMapOfRingHom₂ (algebraMap K M)) := isFinite_spm_algebraMap
  have h0 : (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap K M)) ((singleTerm₂ Λ _).obj F)).act c n = 0 := hj
  exact act_inj_of_degree (c := specMapOfRingHom₂ (algebraMap K M)) _ (isUnit_natCast_of_coprime _ (coprime_finrank_of_hasDegreesCoprimeTo l hg le_top)) card_geometricPoint_lifts_eq_finrank F n
    (h0.trans (act_zero_HH _ _).symm)
end EtaleCohomologyTheory
end
end
section
noncomputable section
namespace EtaleCohomologyTheory
open MvPolynomial

def killInitialVars (k : Type) [Field k] (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j => if (j : ℕ) < i then 0 else X j

theorem killInitialVars_comp (k : Type) [Field k] (N i : ℕ) :
    (killInitialVars k N (i+1)).comp (killInitialVars k N i) = killInitialVars k N (i+1) := by
  apply MvPolynomial.algHom_ext; intro j
  simp only [killInitialVars, AlgHom.comp_apply, aeval_X]
  by_cases h : (j:ℕ) < i
  · have h' : (j:ℕ) < i+1 := by omega
    simp [h, h']
  · simp [h]

def tsP (k : Type) [Field k] (N i : ℕ) : Ideal (MvPolynomial (Fin N) k) := RingHom.ker (killInitialVars k N i)

instance (k : Type) [Field k] (N i : ℕ) : (tsP k N i).IsPrime := RingHom.ker_isPrime _

theorem tsP_lt_succ (k : Type) [Field k] (N i : ℕ) (hi : i < N) : tsP k N i < tsP k N (i+1) := by
  refine lt_of_le_of_ne ?_ ?_
  · intro p hp
    simp only [tsP, RingHom.mem_ker] at hp ⊢
    rw [← killInitialVars_comp, AlgHom.comp_apply]
    erw [hp]; simp
  · intro h
    have : (X ⟨i, hi⟩ : MvPolynomial (Fin N) k) ∈ tsP k N (i+1) := by
      simp [tsP, killInitialVars]
    rw [← h] at this
    simp [tsP, killInitialVars] at this

theorem le_height_tsP (k : Type) [Field k] (N : ℕ) : ∀ i ≤ N, (i : ℕ∞) ≤ (tsP k N i).height
  | 0, _ => by simp
  | i+1, h => by
    have h1 := le_height_tsP k N i (by omega)
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (tsP_lt_succ k N i (by omega))
    push_cast
    exact le_trans (by gcongr) h2

theorem tsP_self_eq_vanishingIdeal_zero (k : Type) [Field k] (N : ℕ) :
    tsP k N N = vanishingIdeal k ({0} : Set (Fin N → k)) := by
  have e1 : (aeval (0 : Fin N → k)).comp (killInitialVars k N N) = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [killInitialVars]
  have e2 : killInitialVars k N N = (Algebra.ofId k _).comp (aeval (0 : Fin N → k)) := by
    apply MvPolynomial.algHom_ext; intro j; simp [killInitialVars]
  ext p
  rw [mem_vanishingIdeal_singleton_iff]
  simp only [tsP, RingHom.mem_ker]
  constructor
  · intro hp
    rw [← e1, AlgHom.comp_apply]
    erw [hp]; simp
  · intro hp
    rw [e2, AlgHom.comp_apply, hp]; simp

theorem common_zero (k : Type) [Field k] [IsAlgClosed k] {N M : ℕ} (hMN : M < N)
    (g : Fin M → MvPolynomial (Fin N) k) (hg : ∀ i, constantCoeff (g i) = 0) :
    ∃ y : Fin N → k, y ≠ 0 ∧ ∀ i, eval y (g i) = 0 := by
  classical
  by_contra hne
  push Not at hne
  set s : Finset (MvPolynomial (Fin N) k) := Finset.univ.image g
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  have hZ : zeroLocus k I = {0} := by
    ext y
    simp only [I, zeroLocus_span, Set.mem_singleton_iff, s, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h; by_contra hy; obtain ⟨i, hi⟩ := hne y hy; exact hi (by simpa using h i)
    · rintro rfl i; simpa using hg i
  have hrad : I.radical = vanishingIdeal k ({0} : Set (Fin N → k)) := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), hZ]
  have hmin : vanishingIdeal k ({0} : Set (Fin N → k)) ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, hrad ▸ Ideal.le_radical⟩, fun q hq _ => ?_⟩
    rw [← hrad]
    exact (Ideal.IsPrime.radical_le_iff hq.1).2 hq.2
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := le_height_tsP k N N le_rfl
  rw [tsP_self_eq_vanishingIdeal_zero] at h2
  have h3 : s.card ≤ M := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := g)
  have : (N : ℕ∞) ≤ M := le_trans h2 (le_trans h1 (by exact_mod_cast h3))
  exact absurd (by exact_mod_cast this) (not_le.2 hMN)

theorem common_zero' (k : Type) [Field k] [IsAlgClosed k] {σ : Type} [Fintype σ] {M : Type}
    [Fintype M] (hMN : Fintype.card M < Fintype.card σ)
    (g : M → MvPolynomial σ k) (hg : ∀ i, constantCoeff (g i) = 0) :
    ∃ y : σ → k, y ≠ 0 ∧ ∀ i, eval y (g i) = 0 := by
  classical
  let eσ := Fintype.equivFin σ
  let eM := Fintype.equivFin M
  obtain ⟨y, hy, hz⟩ := common_zero k hMN (fun i => rename eσ (g (eM.symm i)))
    (fun i => by rw [constantCoeff_rename]; exact hg _)
  refine ⟨y ∘ eσ, fun h => hy ?_, fun i => ?_⟩
  · funext j; have := congrFun h (eσ.symm j); simpa using this
  · have := hz (eM i); rw [eval_rename] at this; simpa using this

end EtaleCohomologyTheory
end
end
section
noncomputable section
namespace EtaleCohomologyTheory
open MvPolynomial

theorem prod_pow_mem_pow_sum₂ {R A ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (P : Submodule R A) (s : Finset ι) (x : ι → A) (a : ι → ℕ) (hx : ∀ i, x i ∈ P) :
    ∏ i ∈ s, x i ^ a i ∈ P ^ (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]; exact Submodule.one_le.mp le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hx j) _) ih

def tsT (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (c : ℕ) : Submodule k K :=
  Submodule.span k (Set.range fun l : Fin (c+1) => t ^ (l : ℕ))

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem tsT_mul_le (t : K) (a b : ℕ) : tsT k t a * tsT k t b ≤ tsT k t (a+b) := by
  rw [tsT, tsT, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨i+j, by omega⟩, by simp [pow_add]⟩

theorem tsT_pow_le (t : K) (a : ℕ) : ∀ d : ℕ, tsT k t a ^ d ≤ tsT k t (d*a)
  | 0 => by
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨0, by simp⟩
  | d+1 => by
    rw [pow_succ, (by ring : (d+1)*a = d*a + a)]
    exact le_trans (mul_le_mul' (tsT_pow_le t a d) le_rfl) (tsT_mul_le t _ _)

theorem tsT_mul_span_le_span_pow_mul (t : K) {m : ℕ} (e : Fin m → K) (c : ℕ) :
    tsT k t c * Submodule.span k (Set.range e) ≤
      Submodule.span k (Set.range fun q : Fin m × Fin (c+1) => t ^ (q.2 : ℕ) * e q.1) := by
  rw [tsT, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨(j, l), rfl⟩

theorem exists_polynomials_descend_of_coeffs_mem_span {σ M : Type} [Fintype M] (w : M → K) (g : MvPolynomial σ K)
    (hg : g ∈ coeffsIn σ (Submodule.span k (Set.range w))) (h0 : constantCoeff g = 0) :
    ∃ h : M → MvPolynomial σ k, (∀ s, constantCoeff (h s) = 0) ∧
      ∀ y : σ → k, (∀ s, eval y (h s) = 0) → eval (fun i => algebraMap k K (y i)) g = 0 := by
  classical
  have hc : ∀ α, ∃ a : M → k, g.coeff α = ∑ s, a s • w s ∧ (g.coeff α = 0 → a = 0) := by
    intro α
    by_cases hα : g.coeff α = 0
    · exact ⟨0, by simp [hα], fun _ => rfl⟩
    · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ((mem_coeffsIn).1 hg α)
      exact ⟨a, ha.symm, fun h => absurd h hα⟩
  choose a ha ha0 using hc
  refine ⟨fun s => ∑ α ∈ g.support, monomial α (a α s), fun s => ?_, fun y hy => ?_⟩
  · rw [map_sum]; apply Finset.sum_eq_zero; intro α hα
    rw [constantCoeff_monomial]
    split_ifs with h
    · subst h; rw [mem_support_iff] at hα; exact absurd (by rw [constantCoeff_eq] at h0; exact h0) hα
    · rfl
  · have key : ∀ s, ∑ α ∈ g.support, a α s * ∏ i ∈ α.support, y i ^ α i = 0 := by
      intro s; have := hy s; simpa [map_sum, eval_monomial, Finsupp.prod] using this
    rw [eval_eq]
    calc ∑ α ∈ g.support, g.coeff α * ∏ i ∈ α.support, algebraMap k K (y i) ^ α i
        = ∑ s, w s * algebraMap k K (∑ α ∈ g.support, a α s * ∏ i ∈ α.support, y i ^ α i) := by
          simp only [map_sum, map_mul, map_prod, map_pow, Finset.mul_sum]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _
          rw [ha α, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
          rw [Algebra.smul_def]; ring
      _ = 0 := by simp [key]

end EtaleCohomologyTheory
end
end
section
noncomputable section
namespace EtaleCohomologyTheory
open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem tsT_mono (t : K) {a b : ℕ} (h : a ≤ b) : tsT k t a ≤ tsT k t b :=
  Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨⟨l, by omega⟩, rfl⟩)

theorem aeval_mem_tsT (t : K) (q : Polynomial k) : Polynomial.aeval t q ∈ tsT k t q.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)

theorem mul_mem_tsT_mul (t : K) (E : Submodule k K) {a b : K} {i j c : ℕ} (ha : a ∈ tsT k t i)
    (hb : b ∈ tsT k t j * E) (hij : i + j ≤ c) : a * b ∈ tsT k t c * E := by
  have := Submodule.mul_mem_mul ha hb
  rw [← mul_assoc] at this
  exact mul_le_mul' ((tsT_mul_le t i j).trans (tsT_mono t hij)) le_rfl this

def polynomialMovesInto (t : K) (E Z : Submodule k K) : Prop :=
  ∃ q : Polynomial k, q ≠ 0 ∧ ∃ c : ℕ, ∀ z ∈ Z, Polynomial.aeval t q * z ∈ tsT k t c * E

theorem polynomialMovesInto_mono {t : K} {E Z Z' : Submodule k K} (h : Z ≤ Z') (h' : polynomialMovesInto t E Z') :
    polynomialMovesInto t E Z := by
  obtain ⟨q, hq, c, hc⟩ := h'; exact ⟨q, hq, c, fun z hz => hc z (h hz)⟩

theorem polynomialMovesInto_bot (t : K) (E : Submodule k K) : polynomialMovesInto t E ⊥ :=
  ⟨1, one_ne_zero, 0, fun z hz => by rw [Submodule.mem_bot] at hz; simp [hz]⟩

theorem polynomialMovesInto_sup {t : K} {E Z1 Z2 : Submodule k K} (h1 : polynomialMovesInto t E Z1) (h2 : polynomialMovesInto t E Z2) :
    polynomialMovesInto t E (Z1 ⊔ Z2) := by
  obtain ⟨q1, hq1, c1, h1⟩ := h1
  obtain ⟨q2, hq2, c2, h2⟩ := h2
  refine ⟨q1 * q2, mul_ne_zero hq1 hq2, c1 + c2 + q1.natDegree + q2.natDegree, fun z hz => ?_⟩
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_mul, mul_add]
  apply add_mem
  · rw [show Polynomial.aeval t q1 * Polynomial.aeval t q2 * y1 =
      Polynomial.aeval t q2 * (Polynomial.aeval t q1 * y1) by ring]
    exact mul_mem_tsT_mul t E (aeval_mem_tsT t q2) (h1 y1 hy1) (by omega)
  · rw [mul_assoc]
    exact mul_mem_tsT_mul t E (aeval_mem_tsT t q1) (h2 y2 hy2) (by omega)

theorem polynomialMovesInto_span {ι : Type} (t : K) (E : Submodule k K) (v : ι → K) (s : Finset ι)
    (h : ∀ i ∈ s, polynomialMovesInto t E (Submodule.span k {v i})) :
    polynomialMovesInto t E (Submodule.span k (v '' s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialMovesInto_bot t E
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
    exact polynomialMovesInto_sup (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem good_fg (t : K) (E : Submodule k K) (Z : Submodule k K) (hZ : Z.FG)
    (h : ∀ z ∈ Z, polynomialMovesInto t E (Submodule.span k {z})) : polynomialMovesInto t E Z := by
  obtain ⟨G, rfl⟩ := hZ
  have := polynomialMovesInto_span t E id G (fun g hg => h g (Submodule.subset_span hg))
  simpa using this

end EtaleCohomologyTheory
end
end
section
noncomputable section
namespace EtaleCohomologyTheory
open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def tsL (t : K) {n m : ℕ} (e : Fin m → K) (D : ℕ) (i : Fin n) :
    MvPolynomial (Fin n × (Fin m × Fin (D+1))) K :=
  ∑ q : Fin m × Fin (D+1), C (t ^ (q.2:ℕ) * e q.1) * X (i, q)

theorem tsL_mem_coeffsIn (t : K) {n m : ℕ} (e : Fin m → K) (D : ℕ) (i : Fin n) :
    tsL t e D i ∈ coeffsIn _ (tsT k t D * Submodule.span k (Set.range e)) := by
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [C_mul_X_eq_monomial, monomial_mem_coeffsIn]
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨q.2, rfl⟩) (Submodule.subset_span ⟨q.1, rfl⟩)

theorem bind_tsL_mem_coeffsIn (t : K) {n m : ℕ} (e : Fin m → K) (D d : ℕ) (hd : d ≠ 0)
    (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d) :
    bind₁ (tsL t e D) f ∈ coeffsIn _ (Submodule.span k (f.coeffs : Set K) *
      (tsT k t D * Submodule.span k (Set.range e)) ^ d) := by
  classical
  rw [show bind₁ (tsL t e D) f = ∑ α ∈ f.support, bind₁ (tsL t e D) (monomial α (coeff α f)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [bind₁_monomial, coeffsIn_mul]
  refine Submodule.mul_mem_mul ((C_mem_coeffsIn).2 (Submodule.subset_span
    (coeff_mem_coeffs α (mem_support_iff.1 hα)))) ?_
  rw [coeffsIn_pow hd, hf.degree_eq_sum_deg_support hα]
  exact prod_pow_mem_pow_sum₂ _ _ _ _ fun i => tsL_mem_coeffsIn t e D i

theorem eval_bind_eq_eval_eval {σ τ : Type} (x : τ → K) (h : σ → MvPolynomial τ K) (φ : MvPolynomial σ K) :
    eval x (bind₁ h φ) = eval (fun i => eval x (h i)) φ := eval₂Hom_bind₁ _ _ _ _

theorem tsen_exists_ne_zero_eval_eq_zero_of_span [IsAlgClosed k] (t : K) {m : ℕ} (hm : 0 < m) (e : Fin m → K)
    (hind : ∀ p : Fin m → Polynomial k, ∑ j, Polynomial.aeval t (p j) * e j = 0 → ∀ j, p j = 0)
    {n d : ℕ} (hd : 0 < d) (hdn : d < n) (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d)
    (δ : K) (hδ0 : δ ≠ 0) (c : ℕ)
    (hδ : ∀ z ∈ Submodule.span k (f.coeffs : Set K) * Submodule.span k (Set.range e) ^ d,
      δ * z ∈ tsT k t c * Submodule.span k (Set.range e)) :
    ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0 := by
  classical
  set E := Submodule.span k (Set.range e)
  set D := c + 1
  set w : Fin m × Fin (d*D+c+1) → K := fun q => t ^ (q.2 : ℕ) * e q.1
  set g := C δ * bind₁ (tsL t e D) f
  have hle : Submodule.span k (f.coeffs : Set K) * (tsT k t D * E) ^ d ≤
      (Submodule.span k (Set.range w)).comap (LinearMap.mulLeft k δ) := by
    rw [mul_pow]
    calc _ ≤ Submodule.span k (f.coeffs : Set K) * (tsT k t (d*D) * E ^ d) :=
          mul_le_mul' le_rfl (mul_le_mul' (tsT_pow_le t D d) le_rfl)
      _ = tsT k t (d*D) * (Submodule.span k (f.coeffs : Set K) * E ^ d) := mul_left_comm _ _ _
      _ ≤ _ := by
        rw [Submodule.mul_le]; intro a ha b hb
        simp only [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 : a * (δ * b) ∈ tsT k t (d*D) * (tsT k t c * E) := Submodule.mul_mem_mul ha (hδ b hb)
        rw [← mul_assoc] at h1
        rw [mul_left_comm]
        exact tsT_mul_span_le_span_pow_mul t e _ (mul_le_mul' (tsT_mul_le t _ _) le_rfl h1)
  have hg : g ∈ coeffsIn _ (Submodule.span k (Set.range w)) := by
    have hb := bind_tsL_mem_coeffsIn (k := k) t e D d hd.ne' f hf
    refine (mem_coeffsIn).2 fun α => ?_
    rw [coeff_C_mul]
    exact hle ((mem_coeffsIn).1 hb α)
  have hL0 : ∀ i : Fin n, eval 0 (tsL t e D i) = 0 := by
    intro i; simp [tsL]
  have h0 : constantCoeff g = 0 := by
    have : constantCoeff (bind₁ (tsL t e D) f) = 0 := by
      rw [← eval_zero, eval_bind_eq_eval_eval]
      simp only [hL0]
      rw [show (fun _ : Fin n => (0:K)) = 0 from rfl, eval_zero, constantCoeff_eq]
      exact hf.coeff_eq_zero (by simp; omega)
    simp [g, this]
  obtain ⟨h, hh0, hhz⟩ := exists_polynomials_descend_of_coeffs_mem_span w g hg h0
  have hcard : Fintype.card (Fin m × Fin (d*D+c+1)) < Fintype.card (Fin n × (Fin m × Fin (D+1))) := by
    simp only [Fintype.card_prod, Fintype.card_fin, D]
    have h1 : d*(c+1)+c+1 < (d+1)*(c+1+1) := by nlinarith
    calc m*(d*(c+1)+c+1) < m*((d+1)*(c+1+1)) := Nat.mul_lt_mul_of_pos_left h1 hm
      _ ≤ n*(m*(c+1+1)) := by
        have : d + 1 ≤ n := hdn
        calc m*((d+1)*(c+1+1)) = (d+1)*(m*(c+1+1)) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ this
  obtain ⟨y, hy, hyz⟩ := common_zero' k hcard h hh0
  set x : Fin n → K := fun i => eval (fun v => algebraMap k K (y v)) (tsL t e D i)
  refine ⟨x, fun hx => hy ?_, ?_⟩
  · funext ⟨i, j, l⟩
    have hxi : x i = 0 := congrFun hx i
    let p : Fin m → Polynomial k := fun j => ∑ l : Fin (D+1), Polynomial.C (y (i, (j, l))) * Polynomial.X ^ (l:ℕ)
    have hp := hind p (by
      rw [← hxi]
      simp only [x, tsL, eval_C, eval_X, p, map_sum, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X_pow, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro l _; ring) j
    have := congrArg (fun q => Polynomial.coeff q (l:ℕ)) hp
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single l (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm))) (by simp)] at this
    simpa using this
  · have hgz := hhz y hyz
    have : eval (fun v => algebraMap k K (y v)) g = δ * eval x f := by
      simp only [g, eval_mul, eval_C]
      rw [eval_bind_eq_eval_eval]
    rw [this] at hgz
    exact (mul_eq_zero.1 hgz).resolve_left hδ0

end EtaleCohomologyTheory
end
end
section
noncomputable section
namespace EtaleCohomologyTheory
open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem tsen_C1_of_algebraic [IsAlgClosed k] (hs : Function.Surjective (algebraMap k K)) {n d : ℕ} (hd : 0 < d)
    (hdn : d < n) (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d) :
    ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0 := by
  obtain ⟨f0, rfl⟩ := map_surjective (algebraMap k K) hs f
  have h0 : constantCoeff f0 = 0 := by
    apply (algebraMap k K).injective
    rw [← constantCoeff_map, constantCoeff_eq, hf.coeff_eq_zero (by simp; omega), map_zero]
  obtain ⟨y, hy, hz⟩ := common_zero' k (σ := Fin n) (M := Fin 1) (by simp; omega)
    (fun _ => f0) (fun _ => h0)
  refine ⟨fun i => algebraMap k K (y i), fun h => hy (funext fun i =>
    (algebraMap k K).injective (by simpa using congrFun h i)), ?_⟩
  have := eval₂_comp_left (algebraMap k K) (RingHom.id k) y f0
  rw [RingHom.comp_id] at this
  rw [eval_map]
  calc eval₂ (algebraMap k K) (fun i => algebraMap k K (y i)) f0
      = algebraMap k K (eval₂ (RingHom.id k) y f0) := this.symm
    _ = 0 := by rw [show eval₂ (RingHom.id k) y f0 = eval y f0 from rfl, hz 0, map_zero]

theorem C1_trans [IsAlgClosed k] (t : K) (ht : Transcendental k t)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k ({t} : Set K)) K) {n d : ℕ} (hd : 0 < d)
    (hdn : d < n) (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d) :
    ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0 := by
  classical
  set F := IntermediateField.adjoin k ({t} : Set K)
  set K0 := IntermediateField.adjoin F (f.coeffs : Set K)
  have : FiniteDimensional F K0 :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (halg.isAlgebraic x).isIntegral)
  set m := Module.finrank F K0
  let b := Module.finBasis F K0
  set e : Fin m → K := fun j => (b j : K)
  have hm : 0 < m := Module.finrank_pos
  have hFmem : ∀ q : Polynomial k, Polynomial.aeval t q ∈ F := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin k {t} (Polynomial.aeval_mem_adjoin_singleton k t)
  have hind : ∀ p : Fin m → Polynomial k, ∑ j, Polynomial.aeval t (p j) * e j = 0 → ∀ j, p j = 0 := by
    intro p hp j
    have h1 : ∑ j, (⟨Polynomial.aeval t (p j), hFmem (p j)⟩ : F) • b j = 0 := by
      apply Subtype.ext
      simpa [e, Algebra.smul_def] using hp
    have h2 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h1 j
    have h3 : Polynomial.aeval t (p j) = 0 := by simpa using congrArg Subtype.val h2
    by_contra hpj; exact ht ⟨p j, hpj, h3⟩
  have hFK0 : ∀ x ∈ F, x ∈ K0 := fun x hx => K0.algebraMap_mem (⟨x, hx⟩ : F)
  set V := Submodule.span k (K0 : Set K)
  have hV : ∀ z ∈ V, z ∈ K0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact K0.zero_mem
    | add x y _ _ hx hy => exact K0.add_mem hx hy
    | smul a x _ hx => rw [Algebra.smul_def]; exact K0.mul_mem (hFK0 _ (F.algebraMap_mem a)) hx
  set E := Submodule.span k (Set.range e)
  have hVmul : V * V ≤ V := Submodule.mul_le.2 fun a ha b hb =>
    Submodule.subset_span (K0.mul_mem (hV a ha) (hV b hb))
  have hEV : E ≤ V := Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact (b j).2)
  have hSV : Submodule.span k (f.coeffs : Set K) ≤ V :=
    Submodule.span_mono (IntermediateField.subset_adjoin F _)
  have hpow : ∀ r : ℕ, E ^ (r+1) ≤ V := by
    intro r; induction r with
    | zero => simpa using hEV
    | succ r ih => rw [pow_succ]; exact (mul_le_mul' ih hEV).trans hVmul
  set Z := Submodule.span k (f.coeffs : Set K) * E ^ d
  have hZV : Z ≤ V := by
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
    exact (mul_le_mul' hSV (hpow r)).trans hVmul
  have hZfg : Z.FG :=
    (Submodule.fg_span (f.coeffs.finite_toSet)).mul ((Submodule.fg_span (Set.finite_range e)).pow d)
  have hsingle : ∀ z ∈ K0, polynomialMovesInto t E (Submodule.span k {z}) := by
    intro z hz
    set z' : K0 := ⟨z, hz⟩
    have hsum : z = ∑ j, ((b.repr z' j : F) : K) * e j := by
      have := congrArg Subtype.val (b.sum_repr z')
      simpa [e, Algebra.smul_def] using this.symm
    refine polynomialMovesInto_mono (Z' := Submodule.span k ((fun j => ((b.repr z' j : F) : K) * e j) ''
      (Finset.univ : Finset (Fin m)))) ?_ (polynomialMovesInto_span t E _ _ fun j _ => ?_)
    · rw [Submodule.span_le, Set.singleton_subset_iff, hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, by simp, rfl⟩
    · obtain ⟨a, q, haq⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (b.repr z' j).2
      by_cases hq0 : Polynomial.aeval t q = 0
      · rw [haq, hq0, div_zero, zero_mul, Submodule.span_singleton_eq_bot.2 rfl]
        exact polynomialMovesInto_bot t E
      · refine ⟨q, fun h => hq0 (by simp [h]), a.natDegree, fun w hw => ?_⟩
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [haq, mul_smul_comm, show Polynomial.aeval t q * (Polynomial.aeval t a /
          Polynomial.aeval t q * e j) = Polynomial.aeval t a * e j by field_simp]
        exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (aeval_mem_tsT t a)
          (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨q, hq, c, hc⟩ := good_fg t E Z hZfg (fun z hz => hsingle z (hV z (hZV hz)))
  have hδ0 : Polynomial.aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩
  exact tsen_exists_ne_zero_eval_eq_zero_of_span t hm e hind hd hdn f hf _ hδ0 c hc

theorem tsen_C1 [IsAlgClosed k] (hK : Algebra.trdeg k K ≤ 1) {n d : ℕ} (hd : 0 < d) (hdn : d < n)
    (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d) :
    ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0 := by
  by_cases h : ∃ t : K, Transcendental k t
  · obtain ⟨t, ht⟩ := h
    have hB : IsTranscendenceBasis k (fun _ : Unit => t) :=
      ((algebraicIndependent_unique_type_iff).2 ht).isTranscendenceBasis_of_trdeg_le_of_finite
        (by simpa using hK)
    have := hB.isAlgebraic_field
    rw [Set.range_const] at this
    exact C1_trans t ht this hd hdn f hf
  · push Not at h
    have : Algebra.IsIntegral k K := ⟨fun x => (not_not.1 (h x)).isIntegral⟩
    exact tsen_C1_of_algebraic (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := K)).2 hd hdn f hf

end EtaleCohomologyTheory
end
end
section
noncomputable section
namespace EtaleCohomologyTheory
open MvPolynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def normFormOfBasis {n : ℕ} (b : Module.Basis (Fin n) K L) : MvPolynomial (Fin n) K :=
  Matrix.det (Matrix.of fun r s => ∑ i, C (Algebra.leftMulMatrix b (b i) r s) * X i)

theorem normForm_homog {n : ℕ} (b : Module.Basis (Fin n) K L) : (normFormOfBasis b).IsHomogeneous n := by
  classical
  unfold normFormOfBasis
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp : (∏ r, (Matrix.of fun r s => ∑ i, C (Algebra.leftMulMatrix b (b i) r s) * X i :
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)) (σ r) r).IsHomogeneous (∑ _r : Fin n, 1) :=
    IsHomogeneous.prod _ _ _ fun r _ => by
      rw [Matrix.of_apply]; exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
  rw [Units.smul_def]
  exact (mem_homogeneousSubmodule _ _).1 (zsmul_mem ((mem_homogeneousSubmodule _ _).2 hp) _)

theorem normForm_eval [FiniteDimensional K L] {n : ℕ} (b : Module.Basis (Fin n) K L) (x : Fin n → K) :
    eval x (normFormOfBasis b) = Algebra.norm K (∑ i, x i • b i) := by
  classical
  rw [Algebra.norm_eq_matrix_det b, normFormOfBasis, RingHom.map_det]
  congr 1
  ext r s
  simp [map_sum, Matrix.sum_apply, mul_comm]

theorem stTsen : TsenNormSurjective := by
  intro k K L _ _ _ _ _ _ _ hK a
  classical
  set n := Module.finrank K L
  have hn : 0 < n := Module.finrank_pos
  let b := Module.finBasis K L
  let F : MvPolynomial (Fin (n+1)) K := rename Fin.castSucc (normFormOfBasis b) - C a * X (Fin.last n) ^ n
  have hF : F.IsHomogeneous n :=
    ((normForm_homog b).rename_isHomogeneous).sub (isHomogeneous_C_mul_X_pow a _ n)
  obtain ⟨z, hz, hzF⟩ := tsen_C1 hK hn (Nat.lt_succ_self n) F hF
  set x : L := ∑ i, z (Fin.castSucc i) • b i
  have hev : eval z F = Algebra.norm K x - a * z (Fin.last n) ^ n := by
    simp only [F, map_sub, map_mul, map_pow, eval_rename, eval_C, eval_X, normForm_eval, x]
    rfl
  have hy : z (Fin.last n) ≠ 0 := by
    intro hy
    rw [hev, hy, zero_pow hn.ne', mul_zero, sub_zero, Algebra.norm_eq_zero_iff] at hzF
    apply hz; funext j; show z j = 0
    induction j using Fin.lastCases with
    | last => exact hy
    | cast i => exact Fintype.linearIndependent_iff.1 b.linearIndependent _ hzF i
  refine ⟨x * (algebraMap K L (z (Fin.last n)))⁻¹, ?_⟩
  have h1 : Algebra.norm K x = a * z (Fin.last n) ^ n := sub_eq_zero.1 (hev ▸ hzF)
  have h2 : Algebra.norm K x =
      Algebra.norm K (x * (algebraMap K L (z (Fin.last n)))⁻¹) * z (Fin.last n) ^ n := by
    rw [← Algebra.norm_algebraMap (S := L), ← map_mul, mul_assoc,
      inv_mul_cancel₀ ((map_ne_zero _).2 hy), mul_one]
  rw [h2] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ hy) h1

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z : SmallScheme₂}
abbrev gm_up (f : X ⟶ Y) [Etale f] (U : X.Etale) : Y.Etale := Scheme.Etale.mk (eh U ≫ f)
def gm_gr (f : X ⟶ Y) [Etale f] (U : X.Etale) : U ⟶ (bcE f).obj (gm_up f U) :=
  etaleHomMk (V := (bcE f).obj (gm_up f U)) ((etaleBaseChange_isPullback f (gm_up f U)).lift (𝟙 U.left) (eh U) (Category.id_comp _))
    ((etaleBaseChange_isPullback f (gm_up f U)).lift_snd _ _ _)
lemma gm_gr_fst (f : X ⟶ Y) [Etale f] (U : X.Etale) : (gm_gr f U).left ≫ etaleBaseChangeFst f (gm_up f U) = 𝟙 _ :=
  (etaleBaseChange_isPullback f (gm_up f U)).lift_fst _ _ _
theorem gm_unit_bij (f : X ⟶ Y) [Etale f] (G : Sh ℤ Y) (U : X.Etale) :
    Function.Bijective fun s : G.obj.obj (op (gm_up f U)) =>
      ((pb ℤ f).obj G).obj.map (gm_gr f U).op ((((etalePullbackPushAdj ℤ f).unit.app G).hom.app (op (gm_up f U))) s) := by
  let F := (pb ℤ f).obj G
  let b : U.left ⟶ (gm_up f U).left := 𝟙 U.left
  have hb : b ≫ eh (gm_up f U) = eh U ≫ f := Category.id_comp _
  obtain ⟨φ, hφ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh (gm_up f U)) ((singleTerm₂ ℤ Y).obj G)).bij b (eh U ≫ f) hb 0 0 rfl
    ((derivedEtalePullback ℤ (eh U)).obj ((singleTerm₂ ℤ X).obj F))).2 ((DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofSh (𝟙 F)) (eh U ≫ f) 0)
  have hc : φ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp hb (by omega) (hφ ▸ DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) rfl (by omega)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have : IsIso b := inferInstanceAs (IsIso (𝟙 U.left))
  have hac := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 hc).acyc 0 0 (by omega)
  have H := fun c => etSec_arrow (𝟙 F) U (gm_up f U) b hb φ hφ c
  rw [Adjunction.homEquiv_id] at H
  refine (Function.Bijective.of_comp_iff _ (etSec G (gm_up f U)).bijective).1 ?_
  have e : (fun s : G.obj.obj (op (gm_up f U)) =>
      ((pb ℤ f).obj G).obj.map (gm_gr f U).op ((((etalePullbackPushAdj ℤ f).unit.app G).hom.app (op (gm_up f U))) s)) ∘
      (etSec G (gm_up f U)) = (etSec F U) ∘ (fun c : PullbackHypercohomologyAlong ((singleTerm₂ ℤ Y).obj G) (eh (gm_up f U)) 0 => φ.act c 0) :=
    funext fun c => (H c).symm
  rw [e]
  exact (etSec F U).bijective.comp hac
set_option backward.isDefEq.respectTransparency false in
theorem unitsSheafPullbackMap_isIso (f : X ⟶ Y) [Etale f] : IsIso (unitsSheafPullbackMap f) := by
  have hu : gmPush f = (etalePullbackPushAdj ℤ f).unit.app (Gm Y) ≫ (push ℤ f).map (unitsSheafPullbackMap f) := by
    rw [← unitsSheafPullbackMap_adj, Adjunction.homEquiv_unit]
  have key : ∀ U : X.Etale, Function.Bijective ((unitsSheafPullbackMap f).hom.app (op U)) := by
    intro U
    refine (Function.Bijective.of_comp_iff _ (gm_unit_bij f (Gm Y) U)).1 ?_
    have e : ((unitsSheafPullbackMap f).hom.app (op U)) ∘ (fun s : (Gm Y).obj.obj (op (gm_up f U)) =>
        ((pb ℤ f).obj (Gm Y)).obj.map (gm_gr f U).op
          ((((etalePullbackPushAdj ℤ f).unit.app (Gm Y)).hom.app (op (gm_up f U))) s)) = id := by
      funext s
      have n : ∀ x, ((unitsSheafPullbackMap f).hom.app (op U)) (((pb ℤ f).obj (Gm Y)).obj.map (gm_gr f U).op x) =
          (Gm X).obj.map (gm_gr f U).op (((unitsSheafPullbackMap f).hom.app (op ((bcE f).obj (gm_up f U)))) x) := fun x =>
        congrArg (fun a => a.hom x) ((unitsSheafPullbackMap f).hom.naturality (gm_gr f U).op)
      have hus : ((gmPush f).hom.app (op (gm_up f U))) s = ((unitsSheafPullbackMap f).hom.app (op ((bcE f).obj (gm_up f U))))
          ((((etalePullbackPushAdj ℤ f).unit.app (Gm Y)).hom.app (op (gm_up f U))) s) :=
        congrArg (fun a => (a.hom.app (op (gm_up f U))).hom s) hu
      show ((unitsSheafPullbackMap f).hom.app (op U)) (((pb ℤ f).obj (Gm Y)).obj.map (gm_gr f U).op _) = s
      rw [n, ← hus]
      refine congrArg unitsPresheafMk (?_ : gmMap (gm_gr f U).left (gmMap (etaleBaseChangeFst f (gm_up f U)) (unitOfSection s)) = unitOfSection s)
      rw [← gmMap_comp, gm_gr_fst]; exact gmMap_id _
    rw [e]
    exact Function.bijective_id
  have : IsIso (unitsSheafPullbackMap f).hom := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun V => ?_
    exact (ConcreteCategory.isIso_iff_bijective _).2 (key V.unop)
  have h2 : IsIso ((sheafToPresheaf _ _).map (unitsSheafPullbackMap f)) := this
  exact isIso_of_reflects_iso (unitsSheafPullbackMap f) (sheafToPresheaf _ _)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
def specGlobalSectionsEquiv (R : Type) [CommRing R] : Γ(Sp R, ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
theorem specGlobalSectionsEquiv_fn {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (t : Γ(Sp R, ⊤)) :
    specGlobalSectionsEquiv S (fn (specMapOfRingHom₂ φ) t) = φ (specGlobalSectionsEquiv R t) :=
  congrArg (fun f => f.hom t) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
def unitsSectionValue {R : Type} [CommRing R] (c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp R)).obj (Gm (Sp R))) 0) : R :=
  specGlobalSectionsEquiv R (Additive.toMul (unitsH0Equiv c)).val
theorem unitsSectionValue_inj {R : Type} [CommRing R] : Function.Injective (unitsSectionValue (R := R)) := fun _ _ h =>
  unitsH0Equiv.injective (Additive.toMul.injective (Units.ext ((specGlobalSectionsEquiv R).injective h)))
theorem unitsSectionValue_act {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (c) :
    unitsSectionValue ((DerivedArrowOver.ofSh (unitsSheafPullbackMap (specMapOfRingHom₂ φ))).act c 0) = φ (unitsSectionValue c) := by
  rw [unitsSectionValue, unitsSheafPullbackMap_act]; exact specGlobalSectionsEquiv_fn φ _
theorem unitsSectionValue_sum {R G : Type} [CommRing R] (S : Finset G) (c : G → EtaleHypercohomology ((singleTerm₂ ℤ (Sp R)).obj (Gm (Sp R))) 0) :
    unitsSectionValue (∑ g ∈ S, c g) = ∏ g ∈ S, unitsSectionValue (c g) := by
  simp only [unitsSectionValue, map_sum, toMul_sum, Units.coe_prod, map_prod]
theorem unitsSectionValue_unit {R : Type} [CommRing R] (c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp R)).obj (Gm (Sp R))) 0) : IsUnit (unitsSectionValue c) :=
  (Units.isUnit _).map (specGlobalSectionsEquiv R)
theorem unitsSectionValue_surj {R : Type} [CommRing R] (x : R) (hx : IsUnit x) : ∃ c, unitsSectionValue c = x :=
  ⟨unitsH0Equiv.symm (Additive.ofMul (hx.map (specGlobalSectionsEquiv R).symm).unit), by simp [unitsSectionValue]⟩
theorem HH_two_Gm_eq_zero_of_act_eq_zero {K' L : Type} [Field K'] [Field L] [Algebra K' L] [FiniteDimensional K' L] [IsGalois K' L]
    [IsCyclic (L ≃ₐ[K'] L)] (hN : Function.Surjective (Algebra.norm K' : L → K'))
    (c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp K')).obj (Gm (Sp K'))) 2) (hc : (DerivedArrowOver.ofSh (unitsSheafPullbackMap (specMapOfRingHom₂ (algebraMap K' L)))).act c 2 = 0) :
    c = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_monoid_generator (α := L ≃ₐ[K'] L)
  have := unitsSheafPullbackMap_isIso (specMapOfRingHom₂ (algebraMap K' L))
  refine cohomology_two_eq_zero_of_res_eq_zero_of_norm_surjective (galois_spm_algEquiv_comp_spm_algebraMap σ) _ _ (geomFibresTorsor_of_generator σ hσ) _ _ ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 this)
    (fun g => DerivedArrowOver.ofSh (unitsSheafPullbackMap _)) (fun g => unitsSheafPullbackMap_comp _ _ _ _) (hilbert90_subsingleton_cohomology_Gm L) (fun a b h => unitsSectionValue_inj ?_) (fun z => ?_) c hc
  · have := congrArg unitsSectionValue h
    dsimp only at this
    rw [unitsSectionValue_act, unitsSectionValue_act] at this
    exact (algebraMap K' L).injective this
  · obtain ⟨y, hy⟩ := hN (unitsSectionValue z)
    have h0 : y ≠ 0 := fun e => (unitsSectionValue_unit z).ne_zero (by rw [← hy, e, Algebra.norm_zero])
    obtain ⟨y, rfl⟩ := unitsSectionValue_surj y h0.isUnit
    refine ⟨y, unitsSectionValue_inj ?_⟩
    rw [unitsSectionValue_sum, unitsSectionValue_act, ← hy, Algebra.norm_eq_prod_automorphisms]
    exact Finset.prod_congr rfl fun g _ => unitsSectionValue_act _ y
theorem injective_res_cohomology_two {κ : Type} [Field κ] [IsAlgClosed κ] {l : ℕ} (hp : l.Prime) (hl : (l : κ) ≠ 0) (K' L : Type) [Field K']
    [Field L] [Algebra κ K'] [Algebra K' L] [IsGalois K' L] (h : Algebra.trdeg κ K' ≤ 1)
    (hd : Module.finrank K' L = l) :
    Function.Injective fun c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp K')).obj ((cst ℤ (Sp K')).obj (ModuleCat.of ℤ (ZMod l)))) 2 =>
      (DerivedArrowOver.cst (specMapOfRingHom₂ (algebraMap K' L)) (ModuleCat.of ℤ (ZMod l))).act c 2 := by
  have : FiniteDimensional K' L := Module.finite_of_finrank_pos (hd ▸ hp.pos)
  have : Fact l.Prime := ⟨hp⟩
  have : IsCyclic (L ≃ₐ[K'] L) := isCyclic_of_prime_card (p := l) (by rw [IsGalois.card_aut_eq_finrank, hd])
  have : NeZero l := ⟨hp.ne_zero⟩
  have : NeZero (l : κ) := ⟨hl⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ l
  have p0 : Prim l ω := ⟨hω.pow_eq_one, fun i a b => (sub_ne_zero.2 (hω.pow_ne_one_of_pos_of_lt a.ne' b)).isUnit⟩
  have p1 := p0.map ((specGlobalSectionsEquiv K').symm.toRingHom.comp (algebraMap κ K'))
  have A := kummerTriangle_arrow_pullback hp.ne_zero p1 (specMapOfRingHom₂ (algebraMap K' L))
  refine (injective_iff_map_eq_zero ((DerivedArrowOver.cst (specMapOfRingHom₂ (algebraMap K' L)) (ModuleCat.of ℤ (ZMod l))).actLinearMap 2 2)).2
    fun c hc => ?_
  replace hc : (DerivedArrowOver.cst (specMapOfRingHom₂ (algebraMap K' L)) (ModuleCat.of ℤ (ZMod l))).act c 2 = 0 := hc
  have h1 : (kummerTriangle hp.ne_zero p1).a.act c 2 = 0 := HH_two_Gm_eq_zero_of_act_eq_zero (stTsen κ K' L h) _ (by
    rw [DerivedArrowOver.act_act _ _ c (Category.comp_id _) (zero_add 2) (zero_add 2) kap_T.z0, ← A.a,
      ← DerivedArrowOver.act_act _ _ c (Category.id_comp _) (zero_add 2) (zero_add 2) kap_T.z0, hc, hm_act_zero])
  rw [DerivedArrowOver.act_id_map] at h1
  obtain ⟨y, rfl⟩ := (kummerTriangle hp.ne_zero p1).ex₁ 1 2 rfl _ c h1
  have := hilbert90_subsingleton_cohomology_Gm K'
  rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k]
include hΛ
theorem subsingleton_cohomology_field_of_trdeg_le_one {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) (K : Type) [Field K] [Algebra κ K]
    (h : Algebra.trdeg κ K ≤ 1) (F : Sh Λ (Sp K)) (n : ℤ) (hn : 1 < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := by
  refine subsingleton_cohomology_field_of_degree_two K (fun K' L _ _ _ _ _ _ hd => ?_) F n hn
  let _ : Algebra κ K' := ((algebraMap K K').comp (algebraMap κ K)).toAlgebra
  have : IsScalarTower κ K K' := IsScalarTower.of_algebraMap_eq' rfl
  refine injective_res_cohomology_two (κ := κ) hΛ.pr hl K' L ?_ hd
  rw [← trdeg_add_eq κ K (A := K'), trdeg_eq_zero (R := K) (A := K'), add_zero]
  exact h
end EtaleCohomologyTheory
end
end
