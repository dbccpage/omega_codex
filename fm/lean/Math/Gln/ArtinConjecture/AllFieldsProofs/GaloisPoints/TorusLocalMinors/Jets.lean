import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal

section
variable {p : ℕ}

theorem kills {K : Subgroup (𝔾 p)} {S : Set (Place p)} {M : Type} [Monoid M] (f : K →* M)
    (ho : IsOpen (f.ker : Set K)) (hc : ∀ a b, Commute (f a) (f b)) (hp : ∃ N : ℕ, ∀ g, f g ^ p ^ N = 1)
    (hu : ∀ g ∈ inertiaOff K S, f g = 1) {g : K} (hg : g ∈ clKer K S) : f g = 1 := by
  have : clKer K S ≤ f.ker := by
    refine sInf_le ⟨ho, ?_, hp.imp fun N h g => ?_, fun w hw x hx => ?_⟩
    · rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, (hc a b).eq]
      simp only [mul_assoc, ← map_mul]
      simp
    · rw [MonoidHom.mem_ker, map_pow, h g]
    · exact hu x ⟨w, hw, hx⟩
  exact this hg

variable {n : ℕ} {Q : Type} [CommRing Q] (t : Fin n → Q)

def Ent (J : Ideal Q) (y : Mat n Q) : Prop := ∀ i k, y i k ∈ J

theorem Ent.entries_twistedMul_mem_mul {J J' : Ideal Q} {x y : Mat n Q} (hx : Ent J x) (hy : Ent J' y) : Ent (J * J') (triangularAlgebraMul t x y) := fun i k => by
  rw [orderMul_apply]
  exact sum_mem fun m _ => by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hx i m) (hy m k))

theorem ent_add {J : Ideal Q} {x y : Mat n Q} (hx : Ent J x) (hy : Ent J y) : Ent J (x + y) :=
  fun i k => J.add_mem (hx i k) (hy i k)

theorem opow_sub_one {J : Ideal Q} {y : Mat n Q} (hy : Ent J (y - 1)) : ∀ m : ℕ, Ent J (opow t y m - 1)
  | 0 => fun i k => by simp
  | m + 1 => by
    have h1 := opow_sub_one hy m
    have e : opow t y (m + 1) - 1 = triangularAlgebraMul t (opow t y m - 1) y + (y - 1) := by
      have := add_orderMul t (opow t y m - 1) 1 y
      rw [sub_add_cancel, one_orderMul] at this
      rw [opow_succ, this]; abel
    rw [e]
    refine ent_add (fun i k => ?_) hy
    exact Ideal.mul_le_left (J := ⊤) (Ent.entries_twistedMul_mem_mul t (J' := ⊤) h1 (fun _ _ => Submodule.mem_top) i k)

theorem opow_p {J : Ideal Q} (hp : (p : Q) ∈ J) {y : Mat n Q} {J' : Ideal Q} (le : J' ≤ J) (hy : Ent J' (y - 1)) :
    Ent (J' * J) (opow t y p - 1) := by
  have e : opow t y p - 1 = triangularAlgebraMul t (y - 1) (∑ i ∈ Finset.range p, opow t y i) := by
    apply (Ot.of t).injective
    simp only [map_sub, map_sum, Ot.of_algebraMul, Ot.of_one, Ot.of_opow, mul_geom_sum]
  rw [e]
  refine hy.entries_twistedMul_mem_mul t fun i k => ?_
  have h1 : Ent J (y - 1) := fun i k => le (hy i k)
  have e2 : (∑ m ∈ Finset.range p, opow t y m) i k =
      (∑ m ∈ Finset.range p, (opow t y m - 1) i k) + (p : Q) * (1 : Mat n Q) i k := by
    simp [Matrix.sum_apply, Finset.sum_sub_distrib]
  rw [e2]
  exact J.add_mem (sum_mem fun m _ => opow_sub_one t h1 m i k) (J.mul_mem_right _ hp)

def matrixComponentHom : TriangularMonoid t →* Ot t where
  toFun g := Ot.of t ((TriangularMonoid.of t).symm g).y
  map_one' := rfl
  map_mul' _ _ := rfl

def groupCharacter (j : Fin n) : TriangularMonoid t →* Q where
  toFun g := ((TriangularMonoid.of t).symm g).a t j
  map_one' := a_one t j
  map_mul' g h := a_groupMul t _ _ j

theorem gt_e_pow {g : El n Q} (hy : g.y = 1) (j : Fin n) : ∀ m : ℕ,
    ((TriangularMonoid.of t).symm (TriangularMonoid.of t g ^ m)).e j = g.e j * ∑ i ∈ Finset.range m, (1 - t j * g.e j) ^ i
  | 0 => by
    rw [pow_zero, Finset.sum_range_zero, mul_zero]
    rfl
  | m + 1 => by
    have hh : ((TriangularMonoid.of t).symm (TriangularMonoid.of t g ^ m)).y = 1 := by
      have h1 : matrixComponentHom t (TriangularMonoid.of t g ^ m) = 1 := by
        rw [map_pow]
        show Ot.of t g.y ^ m = 1
        rw [hy, Ot.of_one, one_pow]
      exact (Ot.of t).injective h1
    have ih := gt_e_pow hy j m
    rw [pow_succ', Finset.sum_range_succ']
    show (groupLaw₂ t g ((TriangularMonoid.of t).symm (TriangularMonoid.of t g ^ m))).e j = _
    simp only [groupLaw₂, hy, hh, minor_one, (defect_one t j 1).1, ih]
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    ring

theorem gt_exp {J : Ideal Q} {k : ℕ} (hJ : J ^ k = ⊥) (hp : (p : Q) ∈ J) (ht : ∀ j, t j ∈ J) (g : El n Q)
    (hy : Ent J (g.y - 1)) (he : ∀ j, g.e j ∈ J) : TriangularMonoid.of t g ^ p ^ (k + k) = 1 := by
  have s1 : ∀ i : ℕ, Ent (J ^ (i + 1)) ((Ot.of t).symm (matrixComponentHom t (TriangularMonoid.of t g ^ p ^ i)) - 1) := by
    intro i
    induction i with
    | zero =>
      intro a c
      rw [pow_zero, pow_one, pow_one]
      exact hy a c
    | succ i ih =>
      have e : (Ot.of t).symm (matrixComponentHom t (TriangularMonoid.of t g ^ p ^ (i + 1))) = opow t ((Ot.of t).symm (matrixComponentHom t (TriangularMonoid.of t g ^ p ^ i))) p := by
        rw [opow, LinearEquiv.apply_symm_apply, pow_succ, pow_mul, map_pow]
      rw [e, pow_succ J (i + 1)]
      exact opow_p t hp (Ideal.pow_le_self (Nat.succ_ne_zero i)) ih
  set h : El n Q := (TriangularMonoid.of t).symm (TriangularMonoid.of t g ^ p ^ k) with hh
  have y1 : h.y = 1 := by
    ext a c
    have := s1 k a c
    rw [pow_succ, hJ, Ideal.bot_mul, Ideal.mem_bot, Matrix.sub_apply, sub_eq_zero] at this
    exact this
  have s2 : ∀ i : ℕ, ((TriangularMonoid.of t).symm (TriangularMonoid.of t h ^ p ^ i)).y = 1 ∧ ∀ j, ((TriangularMonoid.of t).symm (TriangularMonoid.of t h ^ p ^ i)).e j ∈ J ^ i := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using y1, fun j => by simp⟩
    | succ i ih =>
      set u : El n Q := (TriangularMonoid.of t).symm (TriangularMonoid.of t h ^ p ^ i) with hu
      have ew : TriangularMonoid.of t h ^ p ^ (i + 1) = TriangularMonoid.of t u ^ p := by
        simp only [hu, hh, Equiv.apply_symm_apply, pow_succ p i, pow_mul]
      rw [ew]
      refine ⟨(Ot.of t).injective ?_, fun j => ?_⟩
      · show matrixComponentHom t (TriangularMonoid.of t u ^ p) = 1
        rw [map_pow]
        show Ot.of t u.y ^ p = 1
        rw [ih.1, Ot.of_one, one_pow]
      · rw [gt_e_pow t ih.1 j p, pow_succ]
        refine Ideal.mul_mem_mul (ih.2 j) ?_
        have e3 : ∑ m ∈ Finset.range p, (1 - t j * u.e j) ^ m =
            (∑ m ∈ Finset.range p, ((1 - t j * u.e j) ^ m - 1)) + (p : Q) := by simp [Finset.sum_sub_distrib]
        rw [e3]
        refine J.add_mem (sum_mem fun m _ => ?_) hp
        refine J.mem_of_dvd (sub_one_dvd_pow_sub_one _ m) ?_
        rw [sub_sub_cancel_left]
        exact J.neg_mem (J.mul_mem_right _ (ht j))
  have fin := s2 k
  rw [pow_add, pow_mul]
  apply (TriangularMonoid.of t).symm.injective
  have e0 : TriangularMonoid.of t h = TriangularMonoid.of t g ^ p ^ k := by rw [hh, Equiv.apply_symm_apply]
  rw [e0] at fin
  exact El.ext fin.1 (funext fun j => by have := fin.2 j; rw [hJ] at this; exact (Ideal.mem_bot).1 this)
end

section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {A : Type} [CommRing A] [IsCNL A] {P : GPt F n A}

theorem mem_t (h : IsLocPt b S P) (j : Fin n) : P.t j ∈ maximalIdeal A := by
  simpa [GPt.coord, Frame.o] using h.mem (.t j)
theorem mem_e (h : IsLocPt b S P) (g : F.G) (j : Fin n) : (P.x g).e j ∈ maximalIdeal A := by
  simpa [GPt.coord, Frame.o] using h.mem (.e g j)
theorem mem_η (h : IsLocPt b S P) (v : F.Prime) (i : Fin (n + 1)) : P.η v i ∈ maximalIdeal A := by
  simpa [GPt.coord, Frame.o] using h.mem (.η v i)
theorem mem_y (h : IsLocPt b S P) (g : F.G) (i l : Fin (n + 1)) : ((P.x g).y - 1) i l ∈ maximalIdeal A := by
  simpa [GPt.coord, Frame.o] using h.mem (.y g i l)
theorem mem_p (h : IsLocPt b S P) : (p : A) ∈ maximalIdeal A := h.p_mem

abbrev qk (A : Type) [CommRing A] [IsLocalRing A] (k : ℕ) : A →+* A ⧸ maximalIdeal A ^ k := Ideal.Quotient.mk _

def jet (h : IsLocPt b S P) (k : ℕ) : F.G →* TriangularMonoid (qk A k ∘ P.t) where
  toFun g := TriangularMonoid.of _ ((P.x g).map (qk A k))
  map_one' := by rw [h.one, El.map_one, TriangularMonoid.of_one]
  map_mul' g g' := by rw [h.mul, map_groupMul, TriangularMonoid.of_groupMul]

theorem isCont_nhds {X : Type} [TopologicalSpace X] {f : X → A} (hf : IsCont A f) (x : X) (k : ℕ) :
    ∀ᶠ x' in nhds x, qk A k (f x') = qk A k (f x) := by
  obtain ⟨N, -, -, c⟩ := hf
  filter_upwards [c k x] with x' hx'
  rw [Ideal.Quotient.eq]
  rw [ringJacobson_eq_maximalIdeal] at hx'
  have : maximalIdeal A ^ k • N ≤ maximalIdeal A ^ k := by
    refine Submodule.smul_le.2 fun r hr a _ => ?_
    rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
  exact this hx'

theorem jet_open (h : IsLocPt b S P) (k : ℕ) : IsOpen ((jet h k).ker : Set F.G) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have a1 := Filter.eventually_all.2 fun i : Fin (n + 1) => Filter.eventually_all.2 fun l : Fin (n + 1) =>
    isCont_nhds (h.cont_y i l) 1 k
  have a2 := Filter.eventually_all.2 fun j : Fin n => isCont_nhds (h.cont_e j) 1 k
  filter_upwards [a1, a2] with g g1 g2
  show jet h k g = 1
  rw [← map_one (jet h k)]
  exact congrArg (TriangularMonoid.of _) (El.ext (Matrix.ext g1) (funext g2))

theorem jet_exp (h : IsLocPt b S P) (k : ℕ) : ∃ N : ℕ, ∀ g, jet h k g ^ p ^ N = 1 := by
  refine ⟨k + k, fun g => gt_exp _ (J := (maximalIdeal A).map (qk A k)) ?_ ?_ ?_ _ ?_ ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _
  · rw [← map_natCast (qk A k)]; exact Ideal.mem_map_of_mem _ (mem_p h)
  · exact fun j => Ideal.mem_map_of_mem _ (mem_t h j)
  · intro i l
    have : qk A k (((P.x g).y - 1) i l) = (((P.x g).map (qk A k)).y - 1) i l := by
      simp [Matrix.one_apply, apply_ite (qk A k)]
    rw [← this]
    exact Ideal.mem_map_of_mem _ (mem_y h g i l)
  · exact fun j => Ideal.mem_map_of_mem _ (mem_e h g j)

theorem jet_unr (h : IsLocPt b S P) (k : ℕ) {g : F.G} (hg : g ∈ inertiaOff F.G S.set) : jet h k g = 1 := by
  show TriangularMonoid.of _ ((P.x g).map (qk A k)) = 1
  rw [h.unr g hg, El.map_one, TriangularMonoid.of_one]

theorem eq_of_forall_jetQuotient_eq {a c : A} (h : ∀ k, qk A k a = qk A k c) : a = c := by
  refine sub_eq_zero.1 (IsHausdorff.haus (I := maximalIdeal A) inferInstance _ fun k => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.Quotient.eq.1 (h k)

theorem x_eq_one_of_deep (h : IsLocPt b S P) {v : F.Prime} (hv : Deep v) {g : v.D} (hg : g ∈ clKer v.D Set.univ) :
    P.x (Subgroup.inclusion inf_le_right g) = 1 := by
  have key : ∀ k, jet h k (Subgroup.inclusion inf_le_right g) = 1 := by
    intro k
    let f : v.D →* TriangularMonoid (qk A k ∘ P.t) := (jet h k).comp (Subgroup.inclusion inf_le_right)
    refine kills f ?_ (fun a c => ?_) ((jet_exp h k).imp fun N hN a => hN _) ?_ hg
    · exact (jet_open h k).preimage (continuous_inclusion inf_le_right)
    · refine Commute.map ?_ f
      exact Subtype.ext (Place.IsDeep.commute hv a.2 c.2)
    · rintro a ⟨w, hw, -⟩; exact absurd (Set.mem_univ w) hw
  have key' : ∀ k, (P.x (Subgroup.inclusion inf_le_right g)).map (qk A k) = 1 := key
  refine El.ext (Matrix.ext fun i l => eq_of_forall_jetQuotient_eq fun k => ?_) (funext fun j => eq_of_forall_jetQuotient_eq fun k => ?_)
  · have := congrFun (congrFun (congrArg El.y (key' k)) i) l
    simpa [Matrix.one_apply, apply_ite (qk A k)] using this
  · have := congrFun (congrArg El.e (key' k)) j
    simpa using this

theorem a_has (h : IsLocPt b S P) (j : Fin n) {g : F.G} (hg : g ∈ clKer F.G S.set) : (P.x g).a P.t j = 1 := by
  refine eq_of_forall_jetQuotient_eq fun k => ?_
  let f : F.G →* (A ⧸ maximalIdeal A ^ k) := (groupCharacter _ j).comp (jet h k)
  have e : ∀ g, f g = qk A k ((P.x g).a P.t j) := fun g => by
    show El.a _ ((P.x g).map (qk A k)) j = _
    simp [El.a, map_minor]
  have ho : IsOpen (f.ker : Set F.G) := by
    refine Subgroup.isOpen_mono (fun g hg => ?_) (jet_open h k)
    show groupCharacter _ j (jet h k g) = 1
    rw [MonoidHom.mem_ker.1 hg, map_one]
  rw [map_one, ← e]
  refine kills f ho (fun _ _ => Commute.all _ _) ((jet_exp h k).imp fun N hN a => ?_) (fun a ha => ?_) hg
  · show groupCharacter _ j (jet h k a) ^ p ^ N = 1
    rw [← map_pow, hN, map_one]
  · show groupCharacter _ j (jet h k a) = 1
    rw [jet_unr h k ha, map_one]

end
end ArtinAllFieldsProofs.YTorus2
