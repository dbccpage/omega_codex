import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Simple
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.JacobiFormula
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Homomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃ Module

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem five_le_finrank {N : ℕ} {A : Set (Place p)} (hF : F.IsBase (N + 1) A) :
    5 ≤ finrank ℚ_[p] (ArtinSoluble.C.Lev.homs F.K ℚ_[p] S.set) := by
  obtain ⟨w, hw⟩ := ArtinSoluble.Selmer.pPlaces_nonempty (p := p)
  have hd := hF.deg_le w hw
  have hg := hF.deg_ge w hw
  have : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hi : F.G.index = 2 * F.d := ArtinAllFields.Gal.index_eq F
  have hc : TotallyComplex F.K.toSubgroup := E.complex.mono F.le
  obtain ⟨m, n, D, u, _, P, -, e⟩ := (ArtinSoluble.C.Lev.isRep_one (S := S.set)).exists_presents_Z1 hc S.isLevel
  have h1 : D.rank + finrank ℚ_[p] ((ArtinSoluble.C.Lev.one F.K).cocycles ℤ_[p] S.set) = n := Selmer.finrank_of_presents P
  have := D.rank_le_height
  rw [(ArtinSoluble.C.Lev.homsEquiv (K := F.K) (S := S.set)).finrank_eq]
  simp only [Fintype.card_unique] at e
  have hi' : F.K.toSubgroup.index = 2 * F.d := hi
  rw [hi'] at e
  omega

theorem exists_five {N : ℕ} {A : Set (Place p)} (hF : F.IsBase (N + 1) A) :
    ∃ η : Fin 5 → F.G → ℤ_[p], (∀ i, η i ∈ S.homs ℤ_[p]) ∧ LinearIndependent ℚ_[p] fun i g => (η i g : ℚ_[p]) := by
  have := ArtinSoluble.C.Lev.finite_homs F.le S.isLevel.1
  let b := Module.finBasis ℚ_[p] (ArtinSoluble.C.Lev.homs F.K ℚ_[p] S.set)
  let e : Fin 5 → Fin (finrank ℚ_[p] (ArtinSoluble.C.Lev.homs F.K ℚ_[p] S.set)) := Fin.castLE (five_le_finrank hF)
  choose d hd l hl using fun i => ArtinSoluble.C.Lev.IsHom.scale (b (e i)).2
  refine ⟨fun i g => (l i (S.toCl g)).toAdd, fun i => S.mem_homs_iff.2 ⟨(l i).toMonoidHom, fun g => rfl⟩, ?_⟩
  have h : LinearIndependent ℚ_[p] fun i => ((b (e i)) : F.G → ℚ_[p]) :=
    ((b.linearIndependent.map' _ (Submodule.ker_subtype _)).comp e (Fin.castLE_injective _))
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  have := h (fun i => a i / d i) (funext fun g => by
    have := congrFun ha g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hl j g]
    field_simp [hd j]) i
  exact (div_eq_zero_iff.1 this).resolve_right (hd i)

theorem smul_mem_range {ι : Type} (f : ι → S.LevelClassGroup →* Multiplicative ℤ_[p]) (v : ι → ℤ_[p]) (a : ℤ_[p]) {x : S.LevelClassGroup}
    (hx : ∀ i, (f i x).toAdd = v i) : ∃ y : S.LevelClassGroup, ∀ i, (f i y).toAdd = a * v i := by
  let Φ : S.LevelClassGroup → ι → ℤ_[p] := fun y i => (f i y).toAdd
  have hΦ : Continuous Φ := continuous_pi fun i => (IsFiniteZpModule.continuous (p := p) (f i))
  have hc : IsClosed (Set.range Φ) := (isCompact_range hΦ).isClosed
  have ha : a • v ∈ Set.range Φ := by
    refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => a • v ∈ Set.range Φ) a
      (hc.preimage (by fun_prop : Continuous fun a : ℤ_[p] => a • v)) fun n => ?_
    exact ⟨x ^ n, funext fun i => by simp [Φ, hx i]⟩
  obtain ⟨y, hy⟩ := ha
  exact ⟨y, fun i => congrFun hy i⟩

theorem isPlain_of_height_le {N : ℕ} {A : Set (Place p)} (hF : F.IsBase (N + 1) A) {q : Ideal S.Λ} [q.IsPrime]
    (hp : (p : S.Λ) ∈ q) (h : q.height ≤ 4) : IsPlain S q := by
  classical
  refine ⟨inferInstance, hp, ?_⟩
  by_contra k
  push Not at k
  obtain ⟨η, hη, li⟩ := exists_five (S := S) hF
  obtain ⟨c, hc, surj, -, c0, -⟩ := F.exists_cyc
  obtain ⟨g0, hg0⟩ := surj 1
  choose f hf using fun i => S.mem_homs_iff.1 (hη i)
  obtain ⟨fc, hfc⟩ := S.mem_homs_iff.1 (hc S)
  have kill : ∀ g, c g = 0 → of ℤ_[p] (S.toCl g) - 1 ∈ q := fun g hg => k g ((c0 g).1 hg)
  have shift : ∀ g, ∃ g', c g' = 0 ∧ ∀ i, η i g' = η i g - c g * η i g0 := fun g => by
    obtain ⟨y, hy⟩ := smul_mem_range (Sum.elim f fun _ : Unit => fc) (Sum.elim (fun i => η i g0) fun _ => c g0) (c g)
      (x := S.toCl g0) (by rintro (i | i) <;> simp [hf, hfc])
    obtain ⟨g1, hg1⟩ := toCl_surjective F.G S.set (S.toCl g * y⁻¹)
    have hg1' : S.toCl g1 = S.toCl g * y⁻¹ := hg1
    refine ⟨g1, ?_, fun i => ?_⟩
    · have := hy (.inr ())
      simp only [Sum.elim_inr, hg0, mul_one] at this
      rw [hfc, hg1', map_mul, map_inv, toAdd_mul, toAdd_inv, this, ← hfc, add_neg_cancel]
    · have := hy (.inl i)
      simp only [Sum.elim_inl] at this
      rw [hf i g1, hg1', map_mul, map_inv, toAdd_mul, toAdd_inv, this, ← hf, sub_eq_add_neg]
  have rel : ∀ a : Fin 5 → ℚ_[p], (∀ g, c g = 0 → ∑ i, a i * (η i g : ℚ_[p]) = 0) →
      ∀ g, ∑ i, a i * (η i g : ℚ_[p]) = (∑ i, a i * (η i g0 : ℚ_[p])) * c g := fun a ha g => by
    obtain ⟨g', h0, h1⟩ := shift g
    have := ha g' h0
    simp only [h1, PadicInt.coe_sub, PadicInt.coe_mul, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at this
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Fintype.linearIndependent_iff] at li
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, LinearIndependent ℚ_[p]
      fun (i : Fin 4) (g : {g : F.G // c g = 0}) => (η (j.succAbove i) g : ℚ_[p]) := by
    by_cases h0 : ∃ a : Fin 5 → ℚ_[p], a ≠ 0 ∧ ∀ g, c g = 0 → ∑ i, a i * (η i g : ℚ_[p]) = 0
    · obtain ⟨a, ane, ha⟩ := h0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 ane
      refine ⟨j, Fintype.linearIndependent_iff.2 fun b hb i => ?_⟩
      let b' : Fin 5 → ℚ_[p] := j.insertNth 0 b
      have hb' : ∀ g, c g = 0 → ∑ i, b' i * (η i g : ℚ_[p]) = 0 := fun g hg => by
        rw [Fin.sum_univ_succAbove _ j]
        simpa [b'] using congrFun hb ⟨g, hg⟩
      set α := ∑ i, a i * (η i g0 : ℚ_[p]) with hα
      set β := ∑ i, b' i * (η i g0 : ℚ_[p]) with hβ
      have := li (fun i => α * b' i - β * a i) (funext fun g => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib,
          ← Finset.mul_sum, rel a ha g, rel b' hb' g, ← hα, ← hβ]
        ring)
      have hα0 : α ≠ 0 := fun e => hj (li a (funext fun g => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, rel a ha g, ← hα, e, zero_mul]) j)
      have hβ0 : β = 0 := by
        have := this j
        simpa [b', show a j ≠ 0 from hj] using this
      have := this (j.succAbove i)
      simpa [b', hβ0, hα0] using this
    · refine ⟨0, Fintype.linearIndependent_iff.2 fun b hb i => by_contra fun hi => h0 ⟨Fin.cons 0 b, ?_, fun g hg => ?_⟩⟩
      · exact fun e => hi (by simpa using congrFun e i.succ)
      · simpa [Fin.sum_univ_succ] using congrFun hb ⟨g, hg⟩
  obtain ⟨e, he⟩ := (Near.linearIndependent_iff_minor _).1 hj
  have hdet : (Matrix.of fun i j' => η (j.succAbove i) (e j' : F.G)).det ≠ 0 := fun z => he (by
    have := congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) z
    rw [RingHom.map_det, map_zero] at this
    exact this)
  have := lt_height_of_kills (T := S) hp (g := fun i => (e i : F.G)) (fun i => hη (j.succAbove i)) hdet
    (fun i => kill _ (e i).2)
  exact not_lt.2 h (by exact_mod_cast this)

end ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
