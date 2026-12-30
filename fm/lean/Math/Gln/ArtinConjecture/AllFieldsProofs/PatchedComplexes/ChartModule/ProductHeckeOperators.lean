import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace ArtinAllFieldsProofs.DiamondOperatorTwists
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {N : ℕ} {K ι : Type} [Fintype ι] [Field K] [NumberField K] {R : Type} [CommRing R] (w : ι → Pl K)

abbrev Fld (j : ι) : Type := (w j).adicCompletion K
abbrev LG (N : ℕ) (j : ι) : Type := GL (Fin N) (Fld w j)

variable (hw : Function.Injective w)

theorem exists_lift (hw : Function.Injective w) (b : ∀ j, LG w N j) : ∃ x : GA K N, ∀ j, atPlace₂ (w j) x = b j := by
  suffices ∀ s : Finset ι, ∃ x : GA K N, ∀ j, atPlace₂ (w j) x = if j ∈ s then b j else 1 by
    obtain ⟨x, hx⟩ := this Finset.univ
    exact ⟨x, fun j => by simpa using hx j⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, fun j => by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨ArithmeticGroupCohomology.localToAdelicGL (w a) (b a) * x, fun j => ?_⟩
    rw [map_mul, hx]
    rcases eq_or_ne j a with rfl | h
    · rw [show atPlace₂ (w j) (ArithmeticGroupCohomology.localToAdelicGL (w j) (b j)) = b j from Top.PrincipalSeries₂.cmp_loc_self _]; simp [ha]
    · rw [show atPlace₂ (w j) (ArithmeticGroupCohomology.localToAdelicGL (w a) (b a)) = 1 from Top.PrincipalSeries₂.cmp_loc_ne (fun e => h (hw e)) _]; simp [h]

def lift (hw : Function.Injective w) (b : ∀ j, LG w N j) : GA K N := (exists_lift w hw b).choose

@[simp] theorem localComponent_lift (b : ∀ j, LG w N j) (j : ι) : atPlace₂ (w j) (lift w hw b) = b j := (exists_lift w hw b).choose_spec j

variable (A B C : ∀ j, Subgroup (LG w N j))

def ProductLocalLevel : Subgroup (GA K N) := ⨅ j, (A j).comap (atPlace₂ (w j))

theorem mem_productLocalLevel_iff {x : GA K N} : x ∈ ProductLocalLevel w A ↔ ∀ j, atPlace₂ (w j) x ∈ A j := by simp [ProductLocalLevel, Subgroup.mem_iInf]

def toLoc (z : GA K N ⧸ ProductLocalLevel w A) (j : ι) : LG w N j ⧸ A j := (atPlace₂ (w j) z.out : LG w N j)

theorem toLoc_mk (x : GA K N) (j : ι) : toLoc w A (x : GA K N ⧸ ProductLocalLevel w A) j = (atPlace₂ (w j) x : LG w N j) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ProductLocalLevel w A) x
  rw [toLoc, hk, map_mul]
  exact QuotientGroup.mk_mul_of_mem _ ((mem_productLocalLevel_iff w A).1 k.2 j)

theorem toLoc_injective : Function.Injective (toLoc w A) := by
  intro a b h
  induction a using QuotientGroup.induction_on with | H a =>
  induction b using QuotientGroup.induction_on with | H b =>
  refine QuotientGroup.eq.2 ((mem_productLocalLevel_iff w A).2 fun j => ?_)
  have := congrFun h j
  rw [toLoc_mk, toLoc_mk, QuotientGroup.eq] at this
  simpa using this

def fromLoc (hw : Function.Injective w) (y : ∀ j, LG w N j ⧸ A j) : GA K N ⧸ ProductLocalLevel w A :=
  (lift w hw fun j => (y j).out : GA K N)

theorem toLoc_fromLoc (y : ∀ j, LG w N j ⧸ A j) : toLoc w A (fromLoc w A hw y) = y := by
  funext j
  rw [fromLoc, toLoc_mk, localComponent_lift]
  exact Quotient.out_eq _

theorem eq_fromLoc_iff {z : GA K N ⧸ ProductLocalLevel w A} {y : ∀ j, LG w N j ⧸ A j} : z = fromLoc w A hw y ↔ toLoc w A z = y :=
  ⟨fun h => h ▸ toLoc_fromLoc w hw A y, fun h => toLoc_injective w A (h.trans (toLoc_fromLoc w hw A y).symm)⟩

def T (hw : Function.Injective w) (v : ∀ j, LG w N j ⧸ A j →₀ R) : GA K N ⧸ ProductLocalLevel w A →₀ R :=
  ∑ y ∈ Fintype.piFinset fun j => (v j).support, Finsupp.single (fromLoc w A hw y) (∏ j, v j (y j))

theorem T_apply (v : ∀ j, LG w N j ⧸ A j →₀ R) (z : GA K N ⧸ ProductLocalLevel w A) : T w A hw v z = ∏ j, v j (toLoc w A z j) := by
  simp only [T, Finsupp.finset_sum_apply, Finsupp.single_apply, eq_comm (a := fromLoc w A hw _), eq_fromLoc_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff, not_forall, not_not] at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) hj).symm

theorem T_single (x : GA K N) : T w A hw (fun j => Finsupp.single (atPlace₂ (w j) x : LG w N j ⧸ A j) (1 : R)) =
    Finsupp.single (x : GA K N ⧸ ProductLocalLevel w A) 1 := by
  ext z
  rw [T_apply, Finsupp.single_apply]
  simp only [Finsupp.single_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  refine if_congr ⟨fun h => toLoc_injective w A (funext fun j => ?_), fun h j => ?_⟩ rfl rfl
  · rw [toLoc_mk]; exact h j
  · rw [← h, toLoc_mk]

theorem T_sum {κ : ι → Type} [∀ j, Fintype (κ j)] (u : ∀ j, κ j → LG w N j ⧸ A j →₀ R) :
    T w A hw (fun j => ∑ k, u j k) = ∑ c : ∀ j, κ j, T w A hw fun j => u j (c j) := by
  ext z
  simp only [T_apply, Finsupp.finset_sum_apply]
  exact Finset.prod_univ_sum _ _ |>.trans (by rw [Fintype.piFinset_univ])

theorem T_update_add (v : ∀ j, LG w N j ⧸ A j →₀ R) (j : ι) (a b : LG w N j ⧸ A j →₀ R) :
    T w A hw (Function.update v j (a + b)) = T w A hw (Function.update v j a) + T w A hw (Function.update v j b) := by
  ext z
  simp only [T_apply, Finsupp.add_apply]
  have e (c : LG w N j ⧸ A j →₀ R) (i : ι) : Function.update v j c i (toLoc w A z i) =
      Function.update (fun i => v i (toLoc w A z i)) j (c (toLoc w A z j)) i := by
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  simp only [e, Finset.prod_update_of_mem (Finset.mem_univ j), Finsupp.add_apply, add_mul]

theorem T_update_smul (v : ∀ j, LG w N j ⧸ A j →₀ R) (j : ι) (r : R) (a : LG w N j ⧸ A j →₀ R) :
    T w A hw (Function.update v j (r • a)) = r • T w A hw (Function.update v j a) := by
  ext z
  simp only [T_apply, Finsupp.smul_apply]
  have e (c : LG w N j ⧸ A j →₀ R) (i : ι) : Function.update v j c i (toLoc w A z i) =
      Function.update (fun i => v i (toLoc w A z i)) j (c (toLoc w A z j)) i := by
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  simp only [e, Finset.prod_update_of_mem (Finset.mem_univ j), Finsupp.smul_apply, smul_eq_mul, mul_assoc]

def slot (hw : Function.Injective w) (v : ∀ j, LG w N j ⧸ A j →₀ R) (j : ι) : (LG w N j ⧸ A j →₀ R) →ₗ[R] GA K N ⧸ ProductLocalLevel w A →₀ R where
  toFun a := T w A hw (Function.update v j a)
  map_add' := T_update_add w hw A v j
  map_smul' := T_update_smul w hw A v j

def Fin' : Prop := ∀ j (y : LG w N j ⧸ B j), (MulAction.orbit (A j) y).Finite

variable {A B C}

theorem orbit_finite (fin : Fin' w A B) (y : GA K N ⧸ ProductLocalLevel w B) : (MulAction.orbit (ProductLocalLevel w A) y).Finite := by
  refine Set.Finite.subset ((Set.Finite.pi fun j => fin j (toLoc w B y j)).preimage (toLoc_injective w B).injOn) ?_
  rintro _ ⟨a, rfl⟩ j -
  induction y using QuotientGroup.induction_on with | H y =>
  refine ⟨⟨_, (mem_productLocalLevel_iff w A).1 a.2 j⟩, ?_⟩
  change (atPlace₂ (w j) a.1 • toLoc w B (y : GA K N ⧸ ProductLocalLevel w B) j) = toLoc w B ((a.1 * y : GA K N) : GA K N ⧸ ProductLocalLevel w B) j
  rw [toLoc_mk, toLoc_mk, map_mul]
  rfl

theorem hecke_single_eq_tensor_local (fin : Fin' w A B) (x g : GA K N) :
    Loc.hk R (ProductLocalLevel w A) (ProductLocalLevel w B) x (Finsupp.single (g : GA K N ⧸ ProductLocalLevel w A) 1) =
      T w B hw fun j => Loc.hk R (A j) (B j) (atPlace₂ (w j) x) (Finsupp.single (atPlace₂ (w j) g : LG w N j ⧸ A j) 1) := by
  ext z
  induction z using QuotientGroup.induction_on with | H z =>
  rw [Loc.hecke_single_one_apply (orbit_finite w fin _), T_apply]
  simp only [toLoc_mk, Loc.hecke_single_one_apply (fin _ _), Finset.prod_boole, Finset.mem_univ, true_implies]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨a, ha, b, hb, e⟩ j
    exact ⟨_, (mem_productLocalLevel_iff w A).1 ha j, _, (mem_productLocalLevel_iff w B).1 hb j, by rw [← map_inv, ← map_mul, e, map_mul, map_mul]⟩
  · intro h
    choose a ha b hb e using h
    refine ⟨lift w hw a, (mem_productLocalLevel_iff w A).2 fun j => by simpa using ha j, (lift w hw a * x)⁻¹ * (g⁻¹ * z),
      (mem_productLocalLevel_iff w B).2 fun j => ?_, by group⟩
    have : atPlace₂ (w j) ((lift w hw a * x)⁻¹ * (g⁻¹ * z)) = b j := by
      simp only [map_mul, map_inv, localComponent_lift, e j]; group
    rw [this]; exact hb j

theorem hecke_tensor_eq_tensor_local (fin : Fin' w A B) (x : GA K N) (v : ∀ j, LG w N j ⧸ A j →₀ R) :
    Loc.hk R (ProductLocalLevel w A) (ProductLocalLevel w B) x (T w A hw v) = T w B hw fun j => Loc.hk R (A j) (B j) (atPlace₂ (w j) x) (v j) := by
  ext z
  have hs (y : ∀ j, LG w N j ⧸ A j) : Loc.hk R (ProductLocalLevel w A) (ProductLocalLevel w B) x (Finsupp.single (fromLoc w A hw y) 1) =
      T w B hw fun j => Loc.hk R (A j) (B j) (atPlace₂ (w j) x) (Finsupp.single (y j) 1) := by
    rw [fromLoc, hecke_single_eq_tensor_local w hw fin]
    congr 1; funext j
    rw [localComponent_lift]; congr 2; exact Quotient.out_eq _
  have hl (j : ι) : Loc.hk R (A j) (B j) (atPlace₂ (w j) x) (v j) =
      ∑ y ∈ (v j).support, v j y • Loc.hk R (A j) (B j) (atPlace₂ (w j) x) (Finsupp.single y 1) := by
    conv_lhs => rw [← Finsupp.sum_single (v j)]
    simp only [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [← map_smul, Finsupp.smul_single_one]
  rw [T_apply]
  conv_lhs => rw [T]
  simp only [hl, map_sum, Finsupp.finset_sum_apply, Finsupp.smul_apply, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, hs, T_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => rfl

theorem hom_ext {f f' : (GA K N ⧸ ProductLocalLevel w A →₀ R) →ₗ[R] GA K N ⧸ ProductLocalLevel w B →₀ R}
    (h : ∀ g : GA K N, f (T w A hw fun j => Finsupp.single (atPlace₂ (w j) g : LG w N j ⧸ A j) 1) =
      f' (T w A hw fun j => Finsupp.single (atPlace₂ (w j) g : LG w N j ⧸ A j) 1)) : f = f' :=
  Finsupp.lhom_ext' fun z => LinearMap.ext_ring (by
    induction z using QuotientGroup.induction_on with | H z =>
    simpa [T_single] using h z)

end ArtinAllFieldsProofs.DiamondOperatorTwists
