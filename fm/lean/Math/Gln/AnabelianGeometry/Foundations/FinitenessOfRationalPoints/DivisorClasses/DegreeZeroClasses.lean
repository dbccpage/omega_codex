import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement


universe u

namespace PadicSections
namespace B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem Voc_unif_ne_zero (V : HPlace K F) {t : F} (ht : IsUnif V t) : V.1.valuation t ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra h
    push_neg at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have h1 : 1 < V.1.valuation a := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact ha
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have h2 : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 _ h2
  intro h0
  rw [h0] at h3
  have h4 : V.1.valuation a⁻¹ = 0 := le_antisymm h3 zero_le'
  rw [Valuation.zero_iff] at h4
  exact inv_ne_zero ha0 h4

variable (K F)

def IsDivOf (f : F) (D : HDiv K F) : Prop :=
  ∀ (V : HPlace K F) (t : F), IsUnif V t → V.1.valuation f = V.1.valuation t ^ D V

def Prin : AddSubgroup (HDiv K F) where
  carrier := {D | ∃ f : F, f ≠ 0 ∧ IsDivOf K F f D}
  zero_mem' := ⟨1, one_ne_zero, fun V t _ => by simp⟩
  add_mem' := by
    rintro D E ⟨f, hf, hD⟩ ⟨g, hg, hE⟩
    refine ⟨f * g, mul_ne_zero hf hg, fun V t ht => ?_⟩
    rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]
  neg_mem' := by
    rintro D ⟨f, hf, hD⟩
    refine ⟨f⁻¹, inv_ne_zero hf, fun V t ht => ?_⟩
    rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

noncomputable def degHom : HDiv K F →+ ℤ where
  toFun D := HDiv.deg D
  map_zero' := by simp [HDiv.deg]
  map_add' D E := by
    unfold HDiv.deg
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

noncomputable def DegreeZeroDivisors : AddSubgroup (HDiv K F) := (degHom K F).ker

abbrev Pic : Type u := HDiv K F ⧸ Prin K F

abbrev PicardZero : Type u := DegreeZeroDivisors K F ⧸ (Prin K F).addSubgroupOf (DegreeZeroDivisors K F)

def Pic0Tors (n : ℕ) : AddSubgroup (PicardZero K F) where
  carrier := {x | n • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at *
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    rw [smul_neg, hx, neg_zero]


variable {K F}

def KeepsK (σ : F ≃+* F) : Prop := ∀ c : K, ∃ c' : K, σ (algebraMap K F c) = algebraMap K F c'

variable (K F) in
structure ConstantPreservingAut₃ where
  σ : F ≃+* F
  keep : KeepsK (K := K) σ
  keep_symm : KeepsK (K := K) σ.symm

def ConstantPreservingAut₃.inv (s : ConstantPreservingAut₃ K F) : ConstantPreservingAut₃ K F :=
  ⟨s.σ.symm, s.keep_symm, by rw [RingEquiv.symm_symm]; exact s.keep⟩

def HPlace.push (s : ConstantPreservingAut₃ K F) (V : HPlace K F) : HPlace K F :=
  ⟨V.1.comap s.σ.symm.toRingHom, fun c => by
      obtain ⟨c', h⟩ := s.keep_symm c
      rw [ValuationSubring.mem_comap]
      change s.σ.symm (algebraMap K F c) ∈ V.1
      rw [h]; exact V.2.1 c',
    fun h => V.2.2 (eq_top_iff.2 fun y _ => by
      have h1 : s.σ y ∈ V.1.comap s.σ.symm.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1)⟩

theorem HPlace.push_inv (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    HPlace.push s (HPlace.push s.inv V) = V := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₃.inv, ValuationSubring.mem_comap]

theorem HPlace.inv_push (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    HPlace.push s.inv (HPlace.push s V) = V := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₃.inv, ValuationSubring.mem_comap]

theorem HPlace.push_injective (s : ConstantPreservingAut₃ K F) : Function.Injective (HPlace.push s) := by
  intro V W h
  rw [← HPlace.inv_push s V, h, HPlace.inv_push]

theorem HPlace.push_le_iff (s : ConstantPreservingAut₃ K F) (V : HPlace K F) (a b : F) :
    (HPlace.push s V).1.valuation a ≤ (HPlace.push s V).1.valuation b ↔
      V.1.valuation (s.σ.symm a) ≤ V.1.valuation (s.σ.symm b) := by
  have e : ((HPlace.push s V).1.valuation).IsEquiv (V.1.valuation.comap s.σ.symm.toRingHom) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply,
      ValuationSubring.valuation_le_one_iff]
    exact ValuationSubring.mem_comap
  have := e a b
  simpa using this

noncomputable def HDiv.push (s : ConstantPreservingAut₃ K F) : HDiv K F →+ HDiv K F :=
  Finsupp.mapDomain.addMonoidHom (HPlace.push s)

theorem HDiv.push_apply (s : ConstantPreservingAut₃ K F) (D : HDiv K F) (V : HPlace K F) :
    HDiv.push s D (HPlace.push s V) = D V := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective (HPlace.push_injective s) D V

theorem HPlace.push_eq_iff (s : ConstantPreservingAut₃ K F) (V : HPlace K F) (a b : F) :
    (HPlace.push s V).1.valuation a = (HPlace.push s V).1.valuation b ↔
      V.1.valuation (s.σ.symm a) = V.1.valuation (s.σ.symm b) :=
  ⟨fun h => le_antisymm ((HPlace.push_le_iff s V a b).1 h.le) ((HPlace.push_le_iff s V b a).1 h.ge),
    fun h => le_antisymm ((HPlace.push_le_iff s V a b).2 h.le) ((HPlace.push_le_iff s V b a).2 h.ge)⟩

theorem HPlace.push_lt_iff (s : ConstantPreservingAut₃ K F) (V : HPlace K F) (a b : F) :
    (HPlace.push s V).1.valuation a < (HPlace.push s V).1.valuation b ↔
      V.1.valuation (s.σ.symm a) < V.1.valuation (s.σ.symm b) := by
  rw [← not_le, ← not_le, HPlace.push_le_iff]

theorem IsUnif.of_push (s : ConstantPreservingAut₃ K F) (V : HPlace K F) {t : F}
    (ht : IsUnif (HPlace.push s V) t) : IsUnif V (s.σ.symm t) := by
  refine ⟨?_, fun b hb => ?_⟩
  · have h := (HPlace.push_lt_iff s V t 1).1 (by simpa using ht.1)
    simpa using h
  · have h1 : (HPlace.push s V).1.valuation (s.σ b) < (HPlace.push s V).1.valuation 1 := by
      rw [HPlace.push_lt_iff]; simpa using hb
    have h2 := ht.2 (s.σ b) (by simpa using h1)
    have h3 := (HPlace.push_le_iff s V (s.σ b) t).1 h2
    simpa using h3

theorem push_mem_Prin (s : ConstantPreservingAut₃ K F) {D : HDiv K F} (hD : D ∈ Prin K F) :
    HDiv.push s D ∈ Prin K F := by
  obtain ⟨f, hf, hfD⟩ := hD
  refine ⟨s.σ f, by simpa using hf, fun W t ht => ?_⟩
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hfD V _ (IsUnif.of_push s V ht)

noncomputable def Pic.push (s : ConstantPreservingAut₃ K F) : Pic K F →+ Pic K F :=
  QuotientAddGroup.map (Prin K F) (Prin K F) (HDiv.push s) fun _ hD => push_mem_Prin s hD


def PlaceDegreeAutInvariant : Prop := ∀ (K F : Type u) [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F)
  (V : HPlace K F), (HPlace.push s V).deg = V.deg

end B
end PadicSections
