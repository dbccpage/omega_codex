import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Degree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.ActionOnPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusPlaces.FixedPeriodicPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.EulerProduct

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision.KatzLang
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.ClassGroupPTorsion.C AbsoluteGrothendieck.CurvePicardCorrespondences
open Finsupp (single)

variable {p e : ℕ} [Fact p.Prime] {X Y : Cv (Fb p)} {φ : RingAut X.F}

theorem map_constants (a : X.F →+* Y.F) : MapsConstantsToConstants a := fun c => by
  obtain ⟨s, hs, h⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.const_per p 1 c
  refine const_of_algebraic ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero (Fb p) (n := s) (by omega)
    (Fact.out : p.Prime).one_lt, ?_⟩
  rw [pow_one] at h
  rw [map_sub, map_pow, Polynomial.aeval_X, ← map_pow, ← map_pow, h, sub_self]

def perm : RingAut X.F →* Equiv.Perm (Place (Fb p) X.F) :=
  letI : MulAction (RingAut X.F) (Place (Fb p) X.F) :=
    { smul σ := AbsoluteGrothendieck.ClassGroupPTorsion.placeComapOfConstantPreserving σ.symm (map_constants σ.symm.toRingHom)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  MulAction.toPermHom _ _

theorem mem_perm {σ : RingAut X.F} {P : Place (Fb p) X.F} {f : X.F} :
    σ f ∈ (perm σ P).1 ↔ f ∈ P.1 := by
  change σ.symm (σ f) ∈ P.1 ↔ _
  rw [σ.symm_apply_apply]

theorem ord_perm (σ : RingAut X.F) (P : Place (Fb p) X.F) (f : X.F) :
    ord (perm σ P) (σ f) = ord P f := AbsoluteGrothendieck.ClassGroupPTorsion.ord_apply_eq_of_mem_iff σ _ _ (fun _ => mem_perm) f

def move (σ : RingAut X.F) : Dv (Fb p) X.F →+ Dv (Fb p) X.F := divisorConorm₂ σ.toRingHom

theorem move_perm (σ : RingAut X.F) (D : Dv (Fb p) X.F) (P : Place (Fb p) X.F) :
    move σ D (perm σ P) = D P := by
  rw [move, con_over (V := P) (SetLike.ext fun _ => mem_perm) (isUnif_uniformizer P)]
  change ord _ (σ _) * _ = _
  rw [ord_perm, ord_unif P (isUnif_uniformizer P), one_mul]

theorem move_single (σ : RingAut X.F) (P : Place (Fb p) X.F) (m : ℤ) :
    move σ (single P m) = single (perm σ P) m := by
  ext Q
  obtain ⟨Q, rfl⟩ := (perm σ).surjective Q
  rw [move_perm, Finsupp.single_apply_left (perm σ).injective]

theorem rep_move (σ : RingAut X.F) {x : J X} {D : Dv (Fb p) X.F} (h : Rep x D) :
    Rep (aJ σ x) (move σ D) := rep_pull_divisorConorm (map_constants _) h

theorem deg_of_rep {x : J X} {D : Dv (Fb p) X.F} (h : Rep x D) : deg D = 0 := (mem_Dz_iff_deg_eq_zero D).1 h.1

theorem exists_rep {D : Dv (Fb p) X.F} (h : deg D = 0) : ∃ x : J X, Rep x D :=
  ⟨_, (mem_Dz_iff_deg_eq_zero D).2 h, rfl⟩

theorem rep_add_principalDivisor {x : J X} {D : Dv (Fb p) X.F} (h : Rep x D) {f : X.F} (hf : f ≠ 0) :
    Rep x (D + dv (Fb p) f) := by
  obtain ⟨y, hy⟩ := exists_rep (D := D + dv (Fb p) f) (by rw [deg_add, deg_of_rep h, deg_principal_divisor_eq_zero₃, add_zero])
  rwa [(divisorClass_eq_iff_isDiv_sub_of_rep hy h).2 ⟨f, by simpa using isDiv_dv_of_ne_zero hf⟩] at hy

def subOne (σ : RingAut X.F) : J X →+ J X := aJ σ - .id _

theorem mem_ker_subOne {x : J X} : x ∈ (subOne φ).ker ↔ aJ φ x = x := sub_eq_zero

theorem subOne_pull {a : X.F →+* Y.F} {ψ : RingAut Y.F} (h : ∀ f, ψ (a f) = a (φ f)) (x : J X) :
    subOne ψ (pull a x) = pull a (subOne φ x) := by
  have : (aJ ψ).comp (pull a) = (pull a).comp (aJ φ) := by
    rw [aJ, aJ, ← divisorClass_pull_comp (map_constants _) (map_constants _),
      ← divisorClass_pull_comp (map_constants _) (map_constants _)]
    exact congrArg _ (RingHom.ext h)
  simpa [subOne] using DFunLike.congr_fun this x

structure IsFrobenius (e : ℕ) (φ : RingAut X.F) : Prop where
  pos : 0 < e
  const (c : Fb p) : φ (algebraMap _ _ c) = algebraMap _ _ (c ^ p ^ e)
  coord : φ (algebraMap (RatFunc (Fb p)) _ .X) = algebraMap (RatFunc (Fb p)) _ .X

theorem IsFrobenius.pow (h : IsFrobenius e φ) {m : ℕ} (hm : 0 < m) : IsFrobenius (e * m) (φ ^ m) :=
  ⟨Nat.mul_pos h.pos hm, fun c => by rw [AbsoluteGrothendieck.ClassGroupPTorsion.pow_apply_algebraMap_const h.const, pow_mul],
    AbsoluteGrothendieck.ClassGroupPTorsion.ringEquiv_pow_apply_of_fixed₂ h.coord m⟩

theorem exists_unique_effective {g : ℕ} (hg : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus (Fb p) X.F g) (P : Place (Fb p) X.F)
    (x : J X) : ∃ m ≤ g, ∃! E, 0 ≤ E ∧ Rep x (E - single P (m : ℤ)) := by
  classical
  have riemann : ∃ E, 0 ≤ E ∧ Rep x (E - single P (g : ℤ)) := by
    obtain ⟨D, hD⟩ := exists_divisorClass_rep x
    have := hg.1 (D + single P (g : ℤ))
    rw [deg_add, deg_single, deg_of_rep hD] at this
    obtain ⟨f, hf, h⟩ := (riemannRochDim_pos_iff (D + single P (g : ℤ))).1 (by omega)
    refine ⟨D + single P (g : ℤ) + dv _ f, fun V => neg_le_iff_add_nonneg'.1 (h V), ?_⟩
    convert rep_add_principalDivisor hD hf using 1
    abel
  have ex : ∃ (m : ℕ) (E : _), 0 ≤ E ∧ Rep x (E - single P (m : ℤ)) := ⟨g, riemann⟩
  have vanish (E) (h0 : 0 ≤ E) (hE : Rep x (E - single P (Nat.find ex : ℤ))) : E P = 0 := by
    by_contra hne
    have hle : single P 1 ≤ E := fun V => by
      have : 0 ≤ E V := h0 V
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · exact this
    have h₁ := deg_mono hle
    have h₂ := deg_of_rep hE
    rw [deg_sub] at h₂
    rw [deg_single] at h₁ h₂
    refine Nat.find_min ex (m := Nat.find ex - 1) (by omega) ⟨_, sub_nonneg.2 hle, ?_⟩
    rwa [sub_sub, ← Finsupp.single_add, show (1 + (Nat.find ex - 1 : ℕ) : ℤ) = Nat.find ex by omega]
  obtain ⟨E, h0, hE⟩ := Nat.find_spec ex
  refine ⟨_, Nat.find_min' ex riemann, E, ⟨h0, hE⟩, fun E' ⟨h0', hE'⟩ => ?_⟩
  obtain ⟨f, -, hf⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep hE' hE).1 rfl
  rw [sub_sub_sub_cancel_right] at hf
  obtain ⟨c, hc⟩ := ord_value P (f := f) one_ne_zero (ord_one P)
    (.inr (by simp [← hf, vanish E h0 hE, vanish E' h0' hE']))
  by_cases h : f - c • 1 = 0
  · ext V
    simpa [sub_eq_zero.1 h, Algebra.smul_def, ord_const, sub_eq_zero] using hf V
  have mem : f - c • 1 ∈ RiemannRochSubmodule₅ E :=
    sub_mem ((mem_riemannRochSpace _ _).2 (.inr fun V => by simpa [← hf] using h0' V))
      (Submodule.smul_mem _ _ ((mem_riemannRochSpace _ _).2 (.inr fun V => by simpa [ord_one] using h0 V)))
  have := vanish (E + dv _ (f - c • 1))
    (fun V => neg_le_iff_add_nonneg'.1 (((mem_riemannRochSpace _ _).1 mem).resolve_left h V))
    (by rw [add_sub_right_comm]; exact rep_add_principalDivisor hE h)
  rw [Finsupp.add_apply, vanish E h0 hE, principalDivisor_apply₂] at this
  have := hc.resolve_left h
  omega

theorem IsFrobenius.finite_ker (h : IsFrobenius e φ) {P : Place (Fb p) X.F} (hP : perm φ P = P) :
    Finite (subOne φ).ker := by
  obtain ⟨g, hg, -⟩ := rrs (Fb p) X.F
  have effective (m : ℕ) := (AbsoluteGrothendieck.ClassGroupPTorsion.zn _ (perm φ) ℚ 1
    (AbsoluteGrothendieck.ClassGroupPTorsion.finite_places_fixed_by_pow p e h.pos φ h.const h.coord _ (ord_perm φ)) (by simp) m).1
  refine Set.Finite.to_subtype (s := ((subOne φ).ker : Set (J X))) <|
    ((Set.finite_le_nat g).biUnion fun m _ => (effective m).biUnion fun E _ =>
      Set.Subsingleton.finite (s := {x : J X | Rep x (E - single P (m : ℤ))})
        fun _ hx _ hy => divisorClass_eq_of_rep_of_rep hx hy).subset fun x hx => ?_
  obtain ⟨m, hm, E, ⟨h0, hE⟩, unique⟩ := exists_unique_effective hg P x
  have fixed : move φ E = E := unique _ ⟨con_nonneg _ h0, by
    simpa only [mem_ker_subOne.1 hx, map_sub, move_single, hP] using rep_move φ hE⟩
  have degree := deg_of_rep hE
  rw [deg_sub, deg_single, sub_eq_zero] at degree
  exact Set.mem_biUnion (x := m) hm (Set.mem_biUnion (x := E)
    ⟨h0, fun V => by rw [← move_perm φ E V, fixed], degree⟩ hE)

end MainClauses.AnabelianReciprocity.PadicSection.Excision.KatzLang
