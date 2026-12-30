import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.SelmerMatrix
noncomputable section
namespace ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
open ArtinSoluble Iwasawa Fld IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {A R R' Ω : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CommRing R'] [Algebra A R'] [Field Ω] [Algebra A Ω] {w : Place p} {Z : Set (Place p)}
set_option linter.unusedSectionVars false
variable {x : S.Λ →+* R} {n : ℕ} {D : Matrix (Fin n) (Fin n) S.Λ} {χ : F.G → F.G} {ℓ : F.G →* R} {b : F.G → R} {a : Place p → R}

def Free (ℓ : F.G → R) (w : Place p) : Prop := ∃ g : F.G, ↑g ∈ w.D ∧ IsUnit (ℓ g - 1)
def Prim (b : F.G → R) : Prop := ∃ g h, IsUnit (b (g * h * g⁻¹ * h⁻¹))
def inv (ℓ : F.G →* R) : F.G →* R := ⟨⟨fun g => ℓ g⁻¹, by simp⟩, by simp [mul_comm]⟩
theorem inv_apply (g) : inv ℓ g = ℓ g⁻¹ := rfl
theorem mul_inv (ℓ : F.G →* R) (g) : ℓ g * ℓ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem map_conj (ℓ : F.G →* R) (g h) : ℓ (g * h * g⁻¹) = ℓ h := by rw [map_mul, map_mul, mul_right_comm, mul_inv, one_mul]
theorem map_comm (ℓ : F.G →* R) (g h) : ℓ (g * h * g⁻¹ * h⁻¹) = 1 := by rw [map_mul, map_conj, mul_inv]
theorem Free.inv (h : Free ℓ w) : Free (inv ℓ) w := let ⟨g, a, b⟩ := h; ⟨g⁻¹, w.D.inv_mem a, by rwa [inv_apply, inv_inv]⟩
theorem Free.unique (h : Free ℓ w) {s t} (hs : ∀ g : F.G, ↑g ∈ w.D → b g = ℓ g * s - s) (ht : ∀ g : F.G, ↑g ∈ w.D → b g = ℓ g * t - t) : s = t :=
  let ⟨g, a, u⟩ := h; u.mul_left_cancel (by linear_combination ht g a - hs g a)
theorem free_iff [IsLocalRing R] : Free (chi x) w ↔ ¬ S.Collides (Pt.centre x) w := by
  simp only [Lev.Collides, not_forall, exists_prop, Ideal.mem_comap, notMem_maximalIdeal, map_sub, map_one]; rfl
theorem centre_field (x : S.Λ →+* Ω) : Pt.centre x = RingHom.ker x := by rw [Pt.centre, maximalIdeal_eq_bot]; rfl

variable (A R) in
theorem exists_residue [IsLocalRing R] [CharP R p] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharP Ω p) (_ : Algebra A Ω) (π : R →ₐ[A] Ω), ∀ r, π r = 0 ↔ ¬ IsUnit r :=
  ⟨ResidueField R, inferInstance, (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (residue R), CharP.cast_eq_zero, map_zero]), inferInstance, IsScalarTower.toAlgHom A R _, residue_eq_zero_iff⟩

theorem Coch.mono (h : Coch S A b) (le : S ≤ T) : Coch T A b := ⟨h.cont, fun g k => h.unr g (inertiaOff_anti le k)⟩
theorem Coch.map (h : Coch S A b) (π : R →ₐ[A] R') : Coch S A fun g => π (b g) := ⟨h.cont.map π.toLinearMap, fun g k => by rw [h.unr g k, map_zero]⟩
theorem Coch.res (h : Coch S A b) (le : F' ≤ F) : Coch (S.above le) A fun g => b (Fld.res le g) := ⟨h.cont.comp (Fld.res le).continuous, fun g => h.unr (Fld.res le g)⟩

namespace Fam
theorem one (f : Fam S A Z ℓ b a) : b 1 = 0 := by simpa using f.mul 1 1
theorem comm (f : Fam S A Z ℓ b a) (g h) : b (g * h * g⁻¹ * h⁻¹) = (ℓ g - 1) * b h - (ℓ h - 1) * b g := by
  have := f.mul (g * h * g⁻¹ * h⁻¹) (h * g)
  rw [map_comm, show g * h * g⁻¹ * h⁻¹ * (h * g) = g * h by group, f.mul g h, f.mul h g] at this
  linear_combination -this
theorem conj (f : Fam S A Z ℓ b a) (g h) : b (g * h * g⁻¹) = ℓ g * b h - (ℓ h - 1) * b g := by
  have := f.mul (g * h * g⁻¹) g
  rw [map_conj, inv_mul_cancel_right, f.mul g h] at this
  linear_combination -this
theorem mono (f : Fam S A Z ℓ b a) (le : S ≤ T) : Fam T A Z ℓ b a := ⟨f.1.mono le, f.mul, f.eq⟩
theorem lower (f : Fam T A (T.set \ E.P) (chi x) b a) (le : S ≤ T) : Fam S A (S.set \ E.P) (chi x) b a :=
  ⟨⟨f.cont, fun g ⟨w, hw, hg⟩ => (em (w ∈ T)).elim (fun h => by rw [f.eq w ⟨h, fun k => hw (P_le S k)⟩ g (w.I_le_D hg), chi_unr x ⟨w, hw, hg⟩]; ring)
    fun h => f.unr g ⟨w, h, hg⟩⟩, f.mul, fun w h => f.eq w ⟨le h.1, h.2⟩⟩
theorem raise (f : Fam S A (S.set \ E.P) ℓ b a) (le : S ≤ T) (fr : ∀ w ∈ T, Free ℓ w) : ∃ a, Fam T A (T.set \ E.P) ℓ b a := by
  suffices ∀ w ∈ T.set \ E.P, ∃ s, ∀ g : F.G, ↑g ∈ w.D → b g = ℓ g * s - s by choose! a h using this; exact ⟨a, f.1.mono le, f.mul, h⟩
  intro w hw
  by_cases h : w ∈ S
  · exact ⟨_, f.eq w ⟨h, hw.2⟩⟩
  obtain ⟨z, hz, u⟩ := fr w hw.1
  obtain ⟨t, ht⟩ := u.exists_right_inv
  exact ⟨t * b z, fun g hg => by linear_combination t * (f.comm z g).symm.trans (f.unr _ ⟨w, h, Place.commutator_mem_I hz hg⟩) - b g * ht⟩
end Fam

section Matrix
variable {B : Type} [CommRing B] {D : Matrix (Fin n) (Fin n) B} {x : B →+* R} {i j : Fin n}

theorem adj_mem (h : x D.det = 0) (j) : D.map x *ᵥ (fun i => x (D.adjugate i j)) = 0 := funext fun i => by
  have : x ((D * D.adjugate) i j) = 0 := by rw [D.mul_adjugate]; simp [h]
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

theorem adj_span (h : x D.det = 0) (u : IsUnit (x (D.adjugate i j))) {v} (hv : D.map x *ᵥ v = 0) : ∃ r : R, v = r • fun i => x (D.adjugate i j) := by
  obtain ⟨r, hr⟩ := u.dvd (a := v i)
  rw [show x (D.adjugate i j) = (D.map x).adjugate i j from congrFun₂ (x.map_adjugate D) i j, Matrix.adjugate_apply, ← Matrix.isUnit_iff_isUnit_det] at u
  refine ⟨r, Matrix.mulVec_injective_of_isUnit u ?_⟩
  rw [Matrix.updateRow_mulVec, Matrix.updateRow_mulVec, Matrix.mulVec_smul, hv, adj_mem h]; simp [hr, mul_comm]

theorem two_ker {x : B →+* Ω} (h : x D.det = 0) (k : ∀ i j, x (D.adjugate i j) = 0) :
    ∃ b : Fin 2 → Fin n → Ω, LinearIndependent Ω b ∧ ∀ a, D.map x *ᵥ b a = 0 :=
  Near.exists_two_ker ((x.map_det D).symm.trans h) ((x.map_adjugate D).symm.trans (Matrix.ext k))

theorem adj_of_form {x : B →+* Ω} (h : x D.det = 0) (l) (hl : ∀ v, D.map x *ᵥ v = 0 → l ⬝ᵥ v = 0 → v = 0) : ∃ i j, x (D.adjugate i j) ≠ 0 := by
  by_contra! k
  obtain ⟨b, li, hb⟩ := two_ker h k
  exact li.ne_zero 1 (hl _ (hb 1) (Fintype.linearIndependent_iff.1 li ![l ⬝ᵥ b 1, -(l ⬝ᵥ b 0)]
    (hl _ (by simp [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, hb]) (by simp [mul_comm])) 0))
end Matrix

variable (S A Z) in
structure IsGen (ℓ b : F.G → R) (a : Place p → R) : Prop extends Fam S A Z ℓ b a where
  prim : Prim b
  span : ∀ b' a', Fam S A Z ℓ b' a' → ∃ r s, ∀ g, b' g = r * b g + (ℓ g * s - s)

namespace Model
variable [CharP R p] (M : Model S Z χ D) (o : Over A x) (e : ∀ g, chi x (χ g) = ℓ g)
include o e

theorem fam {v} (hv : D.map x *ᵥ v = 0) : Fam S A Z ℓ (val x M.B v) (val x M.a v) := by simpa only [e] using ((M.spec o).1 v hv).1

theorem eq_zero (fr : ∀ w ∈ Z, Free ℓ w) (ne : Z.Nonempty) {v} (hv : D.map x *ᵥ v = 0) (h : ∀ g h, val x M.B v (g * h * g⁻¹ * h⁻¹) = 0) : v = 0 := by
  have f := M.fam o e hv
  obtain ⟨z, -, u⟩ := fr _ ne.some_mem
  obtain ⟨t, ht⟩ := u.exists_right_inv
  obtain ⟨s, hs⟩ : ∃ s, ∀ g, val x M.B v g = ℓ g * s - s :=
    ⟨t * val x M.B v z, fun g => by linear_combination t * (f.comm z g).symm.trans (h z g) - val x M.B v g * ht⟩
  exact ((M.spec o).1 v hv).2 s (by simpa only [e] using hs) fun w hw => ⟨1, by rw [one_smul]; exact (fr w hw).unique (f.eq w hw) fun g _ => hs g⟩

include M in
theorem exists_gen [IsLocalRing R] (fr : ∀ w ∈ Z, Free ℓ w) (ne : Z.Nonempty) (h : x D.det = 0) {i j} (u : IsUnit (x (D.adjugate i j))) :
    ∃ b a, IsGen S A Z ℓ b a := by
  refine ⟨_, _, M.fam o e (adj_mem h j), by_contra fun k => ?_, fun b' a' f => ?_⟩
  · obtain ⟨Ω, _, _, _, π, hπ⟩ := exists_residue (p := p) A R
    refine (hπ _).1 (congrFun (M.eq_zero (o.map π) (ℓ := π.toMonoidHom.comp ℓ) (fun g => congrArg π (e g))
      (fun w hw => (fr w hw).imp fun g m => ⟨m.1, by have := m.2.map π; rwa [map_sub, map_one] at this⟩) ne
      (adj_mem (by rw [RingHom.comp_apply, h, map_zero]) j) fun g g' => ?_) i) u
    exact (π.toRingHom.map_dotProduct _ _).symm.trans ((hπ _).2 fun m => k ⟨g, g', m⟩)
  obtain ⟨v, s, hv, k⟩ := (M.spec o).2 b' a' (by simpa only [e] using f)
  obtain ⟨r, rfl⟩ := adj_span h u hv
  exact ⟨r, s, fun g => by rw [k, e, val, dotProduct_smul]; rfl⟩
end Model

theorem strict_ne (S : F.Lev) : (S.set \ E.P).Nonempty := E.nonempty_Pbar.mono (IsBalanced.xi F.le S.isLevel).lower

open Module in
theorem count {ρ : MatRep F.G Unit Ω} (r : ρ.IsRep A S.set) (hZ : IsStable F.G Z) (ne : Z.Nonempty) {m} {z : Fin m → Place p} (hz : IsReps F.G Z z)
    {D : Matrix (Fin n) (Fin n) Ω} {u} (P : Presents (ρ.H1 A S.set Z) D u) :
    finrank Ω (ρ.SelmerClasses A S.set Z) + ∑ i, finrank Ω (localInv ρ.lin (z i)) = finrank Ω (LinearMap.ker (matVecLin Ω D)) + finrank Ω ρ.lin.invariants := by
  have := Selmer.finite_cocycles (E.complex.mono F.le) S.isLevel r
  have h1 := Selmer.finrank_H1 hZ ne r hz (P.equiv Ω).finiteDimensional
  have h2 : finrank Ω (ρ.SelmerClasses A S.set Z) + _ = _ := Selmer.finrank_classes ρ.lin (r.range_cobd_le Z)
  rw [← (P.equiv Ω).finrank_eq] at h1
  rw [finrank_fintype_fun_eq_card] at h2
  linarith

namespace Square
variable (Q : Square S)

theorem det_eq (h : x S.zeta = 0) : x Q.D.det = 0 := (Q.det.map x).eq_zero_iff.1 h

theorem derivationCombination_eq [CharP R p] (h : x S.zeta = 0) {ι : Type} [Fintype ι] {f : ι → _} (hf : ∀ i, IsDir S (f i)) (c) :
    derivationCombination x f c Q.D.det = 0 ↔ derivationCombination x f c S.zeta = 0 := by
  obtain ⟨y, y1, y2⟩ := exists_dual hf c x
  obtain ⟨u, hu⟩ := Q.det
  rw [← hu, ← y2, map_mul, DualNumber.snd_mul, y1, h, zero_mul, zero_add, y1, y2, (u.isUnit.map x).mul_left_eq_zero]

open Module in
theorem finrank_le [Algebra S.Λ Ω] (h : S.IsZero (RingHom.ker (algebraMap S.Λ Ω))) :
    finrank Ω (((universalCharRep S).base Ω).SelmerClasses S.Λ S.set (S.set \ E.P)) ≤ 1 ↔ ∃ i j, algebraMap S.Λ Ω (Q.D.adjugate i j) ≠ 0 := by
  have b := IsBalanced.xi F.le S.isLevel
  obtain ⟨m, z, hz⟩ := b.isPrimeSet.exists_reps
  obtain ⟨u, P⟩ := Q.pres
  have lo w (hw : w ∈ S) : localInv ((universalCharRep S).base Ω).lin w = ⊥ := C.localInv_eq_bot (by
    have := collides_ker.not.1 (h.free w hw)
    push Not at this
    exact this.imp fun g k => by rwa [MatRep.map_apply, Matrix.map_apply, MatRep.ofChar_apply])
  have gl : ((universalCharRep S).base Ω).lin.invariants = ⊥ := le_bot_iff.1 (le_trans (by exact fun v k g _ => k g) (lo _ (strict_ne S).some_mem.1).le)
  have := count (ρ := (universalCharRep S).base Ω) ((C.isRep_universalChar ℤ_[p] S.isLevel).base Ω) b.stable (strict_ne S) hz (P.base_symbol Ω)
  rw [Finset.sum_eq_zero fun i _ => by rw [lo _ (hz.mem i).1, finrank_bot], gl, finrank_bot, add_zero, add_zero] at this
  rw [this]
  have d := Q.det_eq h.zeta_mem
  refine ⟨fun le => ?_, fun ⟨i, j, k⟩ => finrank_le_one ⟨_, adj_mem d j⟩ fun v => (adj_span d k.isUnit v.2).imp fun r e => Subtype.ext e.symm⟩
  by_contra! k
  obtain ⟨b, li, hb⟩ := two_ker d k
  have := (finrank_span_eq_card li).ge.trans ((Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 (by exact hb)))).trans le)
  simp at this

theorem simple_iff {𝔭} (h : S.IsZero 𝔭) : IsSimple S 𝔭 ↔ ∃ i j, Q.D.adjugate i j ∉ 𝔭 := by
  have := h.prime
  have := Q.finrank_le (Ω := 𝔭.ResidueField) (by rwa [Ideal.ker_algebraMap_residueField])
  simp only [Ne, Ideal.algebraMap_residueField_eq_zero] at this
  exact ⟨fun k => this.1 k.2, fun k => ⟨h, this.2 k⟩⟩
end Square

theorem exists_gens [IsLocalRing R] [CharP R p] (o : Over A x) (hx : x S.zeta = 0) (h : IsSimple S (Pt.centre x)) :
    (∃ b a, IsGen S A (S.set \ E.P) (chi x) b a) ∧ ∃ c a, IsGen S A E.P (inv (chi x)) c a := by
  obtain ⟨Q⟩ := nonempty_square S
  obtain ⟨i, j, u⟩ := (Q.simple_iff h.1).1 h
  replace u : IsUnit (x _) := notMem_maximalIdeal.1 u
  exact ⟨Q.M.exists_gen o (fun _ => rfl) (fun w k => free_iff.2 (h.free w k.1)) (strict_ne S) (Q.det_eq hx) u,
    Q.M'.exists_gen o (fun _ => rfl) (fun w k => (free_iff.2 (h.free w (P_le S k))).inv) E.P_nonempty (by rw [Matrix.det_transpose]; exact Q.det_eq hx)
      (i := j) (j := i) (by rwa [← Matrix.adjugate_transpose])⟩

open Module in
theorem det_of_collision {ρ : MatRep F.G Unit Ω} (r : ρ.IsRep A S.set) {ℓ : F.G →* Ω} (e : ∀ g, ρ g () () = ℓ g) (hZ : IsPrimeSet F.G Z) (hw : w ∈ Z)
    {D : Matrix (Fin n) (Fin n) Ω} {u} (P : Presents (ρ.H1 A S.set Z) D u) (c : ∀ g : F.G, ↑g ∈ w.D → ℓ g = 1)
    (h : (∃ g, ℓ g ≠ 1) ∨ ∃ v ∈ Z, v.char ≠ w.char) : D.det = 0 := by
  obtain ⟨m, z, hz⟩ := hZ.exists_reps
  have cnt := count r hZ.stable ⟨w, hw⟩ hz P
  by_contra k
  rw [show LinearMap.ker (matVecLin Ω D) = ⊥ from LinearMap.ker_eq_bot'.2 fun _ => Matrix.eq_zero_of_mulVec_eq_zero k, finrank_bot] at cnt
  obtain ⟨i, y, hy, rfl⟩ := hz.surj w hw
  have one : localInv ρ.lin (z i) = ⊤ := eq_top_iff.2 fun v _ g hg => by
    rw [C.lin_eq, e, ← map_conj ℓ ⟨y, hy⟩, c _ (Place.conj_mem_D_smul.2 hg), one_smul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), one, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_unit] at cnt
  obtain ⟨g, hg⟩ | ⟨v, hv, ne⟩ := h
  · rw [show ρ.lin.invariants = ⊥ from eq_bot_iff.2 fun v k => by_contra fun n => hg (smul_left_injective Ω n (by
      simpa only [C.lin_eq, e, one_smul] using k g)), finrank_bot] at cnt
    omega
  obtain ⟨j, y', -, rfl⟩ := hz.surj v hv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨fun e : j = i => ne (by simp [e]), Finset.mem_univ j⟩)] at cnt
  have := Submodule.finrank_mono (show ρ.lin.invariants ≤ localInv ρ.lin (z j) from fun v k g _ => k g)
  omega

end ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
