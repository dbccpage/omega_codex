import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CodimensionLemmas.LeviDecomposition
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A R R' G : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] (φ : R →+* R')
  (S : F.Lev) (t : Fin n → R) (j : Fin n) (η : TamePrime F → Fin (n + 1) → R)

variable (F n R) in
@[ext] structure Data where
  y : F.G → Mat n R
  k : WildPrime F → Mat n R
  e : F.G → R

@[simps -fullyApplied] def Data.map (W : Data n F R) : Data n F R' := ⟨fun g => (W.y g).map φ, fun v => (W.k v).map φ, fun g => φ (W.e g)⟩
variable (A) in
def IsEntrywiseContinuous [TopologicalSpace G] (y : G → Mat n R) : Prop := ∀ i k, IsCont A (y · i k)

def defectMinorCocycle [Group G] (y : G → Mat n R) (g h : G) : R := defect t j (y g) (y h) * minor t j (y (g * h)⁻¹)

structure IsMul [Group G] (y : G → Mat n R) : Prop where
  one : y 1 = 1
  mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)

structure IsTameMultiplicative (y : F.G → Mat n R) : Prop extends IsMul t y where
  unr : ∀ g ∈ inertiaOff F.G S.set, y g = 1
  chart : ∀ v : TamePrime F, y (tau v.1) = 1 + orderPolyShift t (η v) (y (frob v.1))

structure IsExt (W : Data n F R) : Prop extends IsTameMultiplicative S t η W.y where
  uni : ∀ v, lev j (W.k v) = 1
  para : ∀ v : WildPrime F, ∀ g ∈ Dec v.1, IsParabolicMatrix j (up v.1) (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - W.k v) (W.y g)) (W.k v))
  e_mul : ∀ g h, W.e (g * h) = W.e g + W.e h + defectMinorCocycle t j W.y g h
  e_unr : ∀ g ∈ inertiaOff F.G S.set, W.e g = 0

structure IsConeDataOf (P : Sol F n R) (W : Data n F R) : Prop where
  y : ∀ g, (P.x g).y = W.y g
  e : ∀ g, (P.x g).e j = W.e g * minor P.t j (W.y g)
  k : ∀ v, (P.j v).y = triangularAlgebraMul P.t (W.k v) (lev j (P.j v).y)

variable {S t j η} {W : Data n F R} {P Q : Sol F n R} {x y : G → Mat n R}

theorem map_conj (k y : Mat n R) : (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - k) y) k).map φ = triangularAlgebraMul (φ ∘ t) (triangularAlgebraMul (φ ∘ t) (1 + 1 - k.map φ) (y.map φ)) (k.map φ) := by
  simp [map_orderMul, Matrix.map_sub, Matrix.map_add]

theorem IsTameMultiplicative.map {y} (h : IsTameMultiplicative S t η y) : IsTameMultiplicative S (φ ∘ t) (φ ∘ η ·) fun g => (y g).map φ :=
  ⟨⟨by simp [h.one], fun _ _ => by rw [h.mul, map_orderMul]⟩, fun g m => by simp [h.unr g m], fun v => by simp [h.chart, Matrix.map_add, map_orderPolyShift]⟩

theorem IsExt.map (h : IsExt S t j η W) : IsExt S (φ ∘ t) j (φ ∘ η ·) (W.map φ) :=
  ⟨h.1.map φ, fun v => by simp [← map_lev, h.uni], fun v g m i k o => by simp [← map_conj, h.para v g m i k o], fun _ _ => by simp [h.e_mul, defectMinorCocycle, map_defect, map_minor],
    fun g m => by simp [h.e_unr g m]⟩

theorem IsExt.of_map (i : Function.Injective φ) (h : IsExt S (φ ∘ t) j (φ ∘ η ·) (W.map φ)) : IsExt S t j η W :=
  have I {x y : Mat n R} (e : x.map φ = y.map φ) : x = y := Matrix.map_injective i e
  ⟨⟨⟨I (by simpa using h.one), fun g k => I (by simpa [map_orderMul] using h.mul g k)⟩, fun g m => I (by simpa using h.unr g m),
    fun v => I (by simpa [Matrix.map_add, map_orderPolyShift] using h.chart v)⟩, fun v => I (by simpa [map_lev] using h.uni v),
    fun v g m a b o => i (by simpa [← map_conj] using h.para v g m a b o), fun g k => i (by simpa [defectMinorCocycle, map_defect, map_minor] using h.e_mul g k),
    fun g m => i (by simpa using h.e_unr g m)⟩

theorem IsConeDataOf.map (h : IsConeDataOf j P W) : IsConeDataOf j (P.map φ) (W.map φ) :=
  ⟨fun g => by simp [h.y], fun g => by simp [h.e, map_minor, Loc.map], fun v => (congrArg (Matrix.map · φ) (h.k v)).trans (by rw [map_orderMul, map_lev]; rfl)⟩

namespace IsEntrywiseContinuous
variable [TopologicalSpace G] (a : IsEntrywiseContinuous A x) (b : IsEntrywiseContinuous A y)
theorem const (z : Mat n R) : IsEntrywiseContinuous A fun _ : G => z := fun _ _ => .const _
include a
theorem comp {T : Type} [TopologicalSpace T] {f : T → G} (c : Continuous f) : IsEntrywiseContinuous A fun g => x (f g) := fun i k => (a i k).comp c
include b
theorem mul : IsEntrywiseContinuous A fun g => triangularAlgebraMul t (x g) (y g) := fun i k => by
  simp only [orderMul_apply]; exact IsCont.sum _ fun m _ => ((IsCont.const _).mul (a i m)).mul (b m k)
theorem poly (t j) : (IsCont A fun g => defect t j (x g) (y g)) ∧ IsCont A fun g => minor t j (x g) := by
  let C : Subalgebra R (G → R) := { carrier := {f | IsCont A f}, add_mem' := IsCont.add, mul_mem' := IsCont.mul, algebraMap_mem' := IsCont.const }
  let e (g) : C →+* R := (Pi.evalRingHom _ g).comp C.val.toRingHom
  exact ⟨IsCont.congr (defect (algebraMap R C ∘ t) j (fun i k => ⟨_, a i k⟩) fun i k => ⟨_, b i k⟩).2 fun g => map_defect _ (e g) ..,
    IsCont.congr (minor (algebraMap R C ∘ t) j fun i k => ⟨_, a i k⟩).2 fun g => map_minor _ (e g) ..⟩
end IsEntrywiseContinuous

theorem isCont_element_iff [TopologicalSpace G] {x : G → El n R} : (∀ a : ElementCoordinate n, IsCont R fun g => a.val (x g)) ↔ IsEntrywiseContinuous R (fun g => (x g).y) ∧ ∀ i, IsCont R fun g => (x g).e i :=
  ⟨fun h => ⟨fun i k => ((h (.y i k)).add (.const ((1 : Mat n R) i k))).congr fun _ => sub_add_cancel .., fun i => h (.e i)⟩,
    fun h a => match a with | .y i k => (h.1 i k).sub (.const _) | .e i => h.2 i⟩

theorem defect_assoc (z : t j = 0) (a b c) :
    defect t j (triangularAlgebraMul t a b) c + defect t j a b * minor t j c = defect t j a (triangularAlgebraMul t b c) + minor t j a * defect t j b c := by
  simpa [groupLaw₂] using congrArg (·.e j) (groupMul_assoc t ⟨a, 0⟩ ⟨b, 0⟩ ⟨c, 0⟩)

theorem uni_inv (z : t j = 0) {k : Mat n R} (h : lev j k = 1) (y) : triangularAlgebraMul t k (triangularAlgebraMul t (1 + 1 - k) y) = y ∧ triangularAlgebraMul t (1 + 1 - k) (triangularAlgebraMul t k y) = y := by
  have : lev j (1 + 1 - k) = 1 := by simp [h]
  simp [← orderMul_assoc, uni_mul z h this, uni_mul z this h]

theorem IsMul.norm [Group G] (H : IsMul t y) (z : t j = 0) (g h) : minor t j (y g) * minor t j (y g⁻¹) = 1 ∧ ∀ a b c,
    c = defect t j (y g) (y h) + minor t j (y g) * b + a * minor t j (y h) →
      c * minor t j (y (g * h)⁻¹) = a * minor t j (y g⁻¹) + b * minor t j (y h⁻¹) + defectMinorCocycle t j y g h := by
  have i (g) : minor t j (y g) * minor t j (y g⁻¹) = 1 := by simp [← minor_mul z, ← H.mul, H.one]
  refine ⟨i g, fun a b c e => ?_⟩
  rw [e, defectMinorCocycle, mul_inv_rev, H.mul, minor_mul z]
  linear_combination i g * b * minor t j (y h⁻¹) + i h * a * minor t j (y g⁻¹)

theorem hom_corner [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {x : G → El n R} (H : IsHom t x) (z : t j = 0) : IsMul t (fun g => (x g).y) ∧
    ∃ e : G → R, IsCont R e ∧ (∀ g, (x g).e j = e g * minor t j (x g).y) ∧ ∀ g h, e (g * h) = e g + e h + defectMinorCocycle t j (fun g => (x g).y) g h := by
  have m : IsMul t fun g => (x g).y := ⟨congrArg El.y H.one, fun g h => congrArg El.y (H.mul g h)⟩
  have c := isCont_element_iff.1 H.cont
  exact ⟨m, _, (c.2 j).mul ((c.1.comp continuous_inv).poly c.1 t j).2, fun g => by linear_combination -(m.norm z g g).1 * (x g).e j,
    fun g h => (m.norm z g h).2 _ _ _ (by simp [H.mul, groupLaw₂, z])⟩

theorem isTameMultiplicative_of_isSolution (s : IsSol S P) : IsTameMultiplicative S P.t P.η fun g => (P.x g).y :=
  ⟨⟨congrArg El.y s.rep.one, fun g h => congrArg El.y (s.rep.mul g h)⟩, fun g m => congrArg El.y (s.unr g m), s.chart⟩

theorem IsTameMultiplicative.corner [IsCNL A] (f1 : F.F1) (l1 : S.L1) (hp : (p : A) ∈ nonunits A) {y} (H : IsTameMultiplicative S t η y) (z : t j = 0) (c : IsEntrywiseContinuous A y)
    (loc : ∀ v ∈ S.primes, ∃ s k, lev j k = 1 ∧ ∀ g ∈ Dec v, IsParabolicMatrix j s (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - k) (y g)) k)) :
    ∃ e : F.G → R, IsCont A e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧ ∀ g h, e (g * h) = e g + e h + defectMinorCocycle t j y g h := by
  have ci := (c.poly c t j).2.comp continuous_inv
  refine Gal.exists_cochain f1 l1 hp _ (((c.comp continuous_fst).poly (c.comp continuous_snd) t j).1.mul (ci.comp continuous_mul)) (fun g h l => ?_)
    (fun g h m => by simp [defectMinorCocycle, H.unr h m, defect_one]) fun v m => ?_
  · have a := (H.1.norm z (g * h) l).2 (defect t j (y g) (y h)) 0 _ rfl
    have b := (H.1.norm z g (h * l)).2 0 (defect t j (y h) (y l)) _ rfl
    simp only [defectMinorCocycle, H.mul, mul_assoc g] at a b ⊢
    linear_combination b - a + defect_assoc z (y g) (y h) (y l) * minor t j (y (g * (h * l))⁻¹)
  obtain ⟨s, k, u, pa⟩ := loc v m
  have ck := IsEntrywiseContinuous.const (A := A) (G := F.G) k
  refine ⟨_, (((ck.poly (((IsEntrywiseContinuous.const (1 + 1 - k)).mul (t := t) c).mul (t := t) ck) t j).1.sub (c.poly ck t j).1).mul ci).comp continuous_subtype_val,
    fun ⟨g, mg⟩ ⟨h, mh⟩ => (H.1.norm z g h).2 _ _ _ ?_⟩
  have i₁ := defect_assoc z (y g) (y h) k
  have i₂ := defect_assoc z (y g) k (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - k) (y h)) k)
  have i₃ := defect_assoc z k (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - k) (y g)) k) (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - k) (y h)) k)
  have o : minor t j k = 1 ∧ minor t j (1 + 1 - k) = 1 := by constructor <;> rw [← minor_lev z] <;> simp [u]
  rw [(pa g mg).defect (pa h mh)] at i₃
  simp only [Subgroup.coe_mul, H.mul, orderMul_assoc, uni_inv z u, minor_mul z, o] at i₁ i₂ i₃ ⊢
  linear_combination i₂ - i₁ - i₃

theorem unit_sumElement (z : t j = 0) {g} : IsUnit (TriangularMonoid.of t (sumElement j g)) ↔ IsUnit (TriangularMonoid.of t g) := by simp only [TriangularMonoid.isUnit_iff, sumElement_a z, sumElement_y, ← Summands₂.trailingMinor_zero, tl_toMat_lev z]

theorem exists_inv (z : t j = 0) {g} (u : IsUnit (TriangularMonoid.of t g)) : ∃ i, lev j i = i ∧ triangularAlgebraMul t (lev j g.y) i = 1 ∧ triangularAlgebraMul t i (lev j g.y) = 1 := by
  obtain ⟨i, a, b⟩ : ∃ i, groupLaw₂ t g i = 1 ∧ groupLaw₂ t i g = 1 := isUnit_iff_exists.1 u
  exact ⟨lev j i.y, by simp only [← lev_mul z, ← groupMul_y_eq_algebraMul, a, b]; simp⟩

theorem exists_data (s : IsSol S P) (z : P.t j = 0) (u : ∀ v, IsUnit (TriangularMonoid.of P.t (P.j v))) (tr : ∀ (v : WildPrime F) g i k, Out (up v.1) i k → (P.c v g).y i k = 0) :
    ∃ W, IsConeDataOf j P W ∧ IsExt S P.t j P.η W ∧ IsEntrywiseContinuous R W.y ∧ IsCont R W.e := by
  obtain ⟨-, e, c, he, mul⟩ := hom_corner s.rep z
  choose i l a b using fun v => exists_inv z (u v)
  have un (v) : lev j (triangularAlgebraMul P.t (P.j v).y (i v)) = 1 := by rw [lev_mul z, l, a]
  refine ⟨⟨fun g => (P.x g).y, fun v => triangularAlgebraMul P.t (P.j v).y (i v), e⟩, ⟨fun _ => rfl, he, fun v => by simp [orderMul_assoc, b]⟩,
    ⟨isTameMultiplicative_of_isSolution s, un, fun v g m => ?_, mul, fun g m => by simpa [s.unr g m] using (he g).symm⟩, (isCont_element_iff.1 s.rep.cont).1, c⟩
  have fr : triangularAlgebraMul P.t (P.x g).y _ = triangularAlgebraMul P.t _ _ := congrArg El.y (s.frame v ⟨g, m⟩)
  have := (uni_inv z (un v) (lev j (P.j v).y)).2
  rw [orderMul_assoc, b, orderMul_one] at this
  dsimp only
  rw [← orderMul_assoc, orderMul_assoc _ _ (P.x g).y, fr, ← orderMul_assoc, this]
  exact ((para_of_lev_eq lev_lev).mul fun i k o => tr _ _ _ _ (by revert o; cases up v.1 <;> simp [Off, Out] <;> omega)).mul (para_of_lev_eq (l v))

theorem element_ext_of_sumElement_eq {a b : El n R} (h : sumElement j a = sumElement j b) (y : a.y = b.y) (e : a.e j = b.e j) : a = b :=
  El.ext y (funext fun i => (eq_or_ne i j).elim (· ▸ e) fun ne => by simpa [sumElement_e, ne] using congrArg (·.e i) h)

variable {D : Setting p} {W : Data n D.K R} {P Q : Sol D.K n R} {S : D.K.Lev}

theorem IsConeDataOf.unique (a : IsConeDataOf j P W) (b : IsConeDataOf j Q W) (s : IsSol S P) (s' : IsSol S Q) (u : ∀ v, IsUnit (TriangularMonoid.of Q.t (Q.j v))) (t : P.t = Q.t) (h : sumSol j P = sumSol j Q)
    (e : ∀ v, (P.j v).e j = (Q.j v).e j) : P = Q := by
  have x (g) : P.x g = Q.x g := element_ext_of_sumElement_eq (congrArg (·.x g) h) (by rw [a.y, b.y]) (by rw [a.e, b.e, t])
  have J (v) : P.j v = Q.j v := have k : sumElement j (P.j v) = sumElement j (Q.j v) := congrArg (·.j v) h
    element_ext_of_sumElement_eq k (by rw [a.k, b.k, ← sumElement_y, ← sumElement_y, k, t]) (e v)
  refine Sol.ext (congrArg (·.w) h) (congrArg (·.δ) h) t (funext₂ fun v g => (TriangularMonoid.of Q.t).injective ((u v).mul_left_cancel ?_)) (funext x) (congrArg (·.η) h) (funext J)
  rw [← TriangularMonoid.of_groupMul, ← TriangularMonoid.of_groupMul, ← s'.frame, ← x, ← J, ← t, s.frame]

theorem add_tors {Λ X : Type} [CommRing Λ] [IsCNL Λ] [AddCommGroup X] [Module Λ X] (pm : (p : Λ) ∈ maximalIdeal Λ) {v : F.Prime} {z : Dec v → X} (c : IsCont Λ z)
    (add : ∀ a b, z (a * b) = z a + z b) [IsAddTorsionFree X] (g : Dec v) (t : g.1 ∈ Tors v) : z g = 0 := by
  obtain ⟨k, pos, e⟩ := t.2.exists_pow_eq_one
  have m : g.1.1 ∈ v.D := ⟨g.2, g.1.2⟩
  rw [ArtinSoluble.cl, dif_pos m, ← map_pow] at e
  let ι (a : v.D) : Dec v := ⟨⟨a.1, a.2.2⟩, a.2.1⟩
  let f : v.D →* Multiplicative X := .mk' (fun a => .ofAdd (z (ι a))) fun a b => add (ι a) (ι b)
  obtain ⟨N, fg, mem, ev⟩ : IsCont Λ fun a => (f a).toAdd := c.comp (f := ι) (by fun_prop)
  refine (nsmul_eq_zero_iff_right pos.ne').1 (IsCont.krull fg fun n => ?_)
  let U := (Ring.jacobson Λ ^ n • N).toAddSubgroup.toSubgroup.comap f
  have hU (a) : a ∈ U ↔ (f a).toAdd ∈ Ring.jacobson Λ ^ n • N := .rfl
  have := Subgroup.mem_sInf.1 ((QuotientGroup.eq_one_iff (N := clKer v.D .univ) _).1 e) U ⟨U.isOpen_of_mem_nhds ((ev n 1).mono fun a h => (hU a).2 (by simpa using h)),
    (Abelianization.commutator_subset_ker f).trans (Subgroup.ker_le_comap ..), ⟨n, fun a => by
      rw [hU, map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, ringJacobson_eq_maximalIdeal]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow pm n) (mem a)⟩, by simp⟩
  rwa [hU, map_pow] at this

theorem IsExt.glue [IsCNL R] [IsAddTorsionFree R] (hp : (p : R) ∈ maximalIdeal R) [PComplete p A] (H : IsExt S Q.t j Q.η W) (cy : IsEntrywiseContinuous R W.y) (ce : IsCont R W.e)
    (s : IsSol S Q) (sum : sumSol j Q = Q) (u : ∀ v, IsUnit (TriangularMonoid.of Q.t (Q.j v))) (ly : ∀ g, lev j (W.y g) = (Q.x g).y) (a : WildPrime D.K → R) {wt Z}
    (eq : ∀ r, Cond.Eqn A { wt := wt, zero := Z } Q.toLoc r → r = 0) :
    ∃ P, IsSol S P ∧ P.t = Q.t ∧ sumSol j P = Q ∧ IsConeDataOf j P W ∧ (∀ v, (P.j v).e j = a v) ∧ ∀ r, Cond.Eqn A { wt := wt, zero := Z } P.toLoc r → r = 0 := by
  have z : Q.t j = 0 := (congrArg (·.t j) sum).symm.trans (if_pos rfl)
  have ex {g : El n R} (h : sumElement j g = g) (y) (l : lev j y = g.y) (e) : ∃ x, sumElement j x = g ∧ x.y = y ∧ x.e j = e :=
    ⟨⟨y, Function.update g.e j e⟩, El.ext ((sumElement_y _).trans l) (.trans (by ext; simp +contextual [sumElement_e]) (congrArg El.e h)), by simp⟩
  have sj (v) : sumElement j (Q.j v) = Q.j v := congrArg (·.j v) sum
  choose x xs xy xe using fun g => ex (congrArg (·.x g) sum) _ (ly g) (W.e g * minor Q.t j (W.y g))
  choose J Js Jy Je using fun v => ex (sj v) (triangularAlgebraMul Q.t (W.k v) (Q.j v).y) (by rw [lev_mul z, H.uni, one_orderMul, ← sumElement_y, sj]) (a v)
  have one {g} (a : Q.x g = 1) (b : W.y g = 1) (c : W.e g = 0) : x g = 1 :=
    element_ext_of_sumElement_eq (j := j) (by rw [xs, a]; ext <;> simp [sumElement_y, sumElement_e]) ((xy g).trans b) (by simp [xe, c])
  have hx : IsHom Q.t x := by
    refine ⟨one s.rep.one H.one (by simpa [defectMinorCocycle, H.one, defect_one] using H.e_mul 1 1), fun g h =>
      element_ext_of_sumElement_eq (j := j) (by simp only [sumElement_mul z, xs, s.rep.mul]) (by simp [xy, H.mul]) ?_, isCont_element_iff.2 ⟨by simpa only [xy], fun i => ?_⟩⟩
    · have := (H.1.1.norm z (g * h) 1).1
      simp only [groupLaw₂, xe, xy, z, H.e_mul, defectMinorCocycle, H.mul, minor_mul z] at this ⊢
      linear_combination this * defect Q.t j (W.y g) (W.y h)
    by_cases e : i = j
    · simpa only [e, xe] using ce.mul (cy.poly cy Q.t j).2
    · simpa only [← xs, sumElement_e, if_neg e] using (isCont_element_iff.1 s.rep.cont).2 i
  have uJ (v) : IsUnit (TriangularMonoid.of Q.t (J v)) := (unit_sumElement z).1 ((Js v).symm ▸ u v)
  have exc (v : WildPrime D.K) : ∃ c : Dec v.1 → El n R, IsHom Q.t c ∧ ∀ g : Dec v.1, groupLaw₂ Q.t (x g) (J v) = groupLaw₂ Q.t (J v) (c g) := by
    obtain ⟨i, a, b⟩ : ∃ i, groupLaw₂ Q.t (J v) i = 1 ∧ groupLaw₂ Q.t i (J v) = 1 := isUnit_iff_exists.1 (uJ v)
    replace a (g) : groupLaw₂ Q.t (J v) (groupLaw₂ Q.t i g) = g := by rw [← groupMul_assoc, a, one_groupMul]
    exact ⟨fun g => groupLaw₂ Q.t (groupLaw₂ Q.t i (x g)) (J v), ⟨by simp [hx.one, b], fun _ _ => by simp [hx.mul, groupMul_assoc, a],
      fun e => (InnerPoints.cont_conj hx.cont _ _ _ e).comp continuous_subtype_val⟩, fun _ => by simp [groupMul_assoc, a]⟩
  choose c hc fr using exc
  have cs (v g) : sumElement j (c v g) = Q.c v g := (TriangularMonoid.of Q.t).injective <| (u v).mul_left_cancel <| by
    rw [← TriangularMonoid.of_groupMul, ← TriangularMonoid.of_groupMul, ← s.frame, ← Js, ← xs, ← sumElement_mul z, ← sumElement_mul z, fr]
  have pa (v : WildPrime D.K) (g) : IsParabolicMatrix j (up v.1) (c v g).y := by
    obtain ⟨i, l, -, b⟩ := exists_inv z (uJ v)
    have := ((para_of_lev_eq l).mul (t := Q.t) (H.para v g g.2)).mul (t := Q.t) (para_of_lev_eq (lev_lev (y := (J v).y)))
    have e := congrArg El.y (fr v g)
    rw [← sumElement_y, Js] at this b
    simp only [groupMul_y_eq_algebraMul, xy, Jy, orderMul_assoc] at this b e
    rwa [e, (uni_inv z (H.uni v) _).2, ← orderMul_assoc, b, one_orderMul] at this
  refine ⟨⟨⟨Q.toPar, Q.t, c⟩, x, Q.η, J⟩, ⟨⟨s.chr, hc, fun v g m => ?_⟩, hx, fun g m => one (s.unr g m) (H.unr g m) (H.e_unr g m), by simpa only [xy] using H.chart, s.η_zero, fr⟩,
    rfl, Sol.ext rfl rfl (congrArg (·.t) sum) (funext₂ cs) (funext xs) rfl (funext Js), ⟨xy, xe, fun v => by rw [← sumElement_y, Js, Jy]⟩, Je, fun r h => ?_⟩
  · simpa only [← cs, sumElement_a z, sumElement_y, ← Summands₂.trailingMinor_zero, tl_toMat_lev z] using s.tors v g m
  cases h with
  | w => exact eq _ .w
  | tri v g i k o =>
    have := eq _ (.tri v g i k o)
    rw [← cs, sumElement_y, lev_apply] at this
    split_ifs at this with e
    exacts [this, pa v g i k (by revert o; cases up v.1 <;> simp [Off, Out] <;> omega)]
  | chr v g i => simpa [← cs, sumElement_y, lev_apply] using eq _ (.chr v g i)
  | tors v g i m =>
    obtain e | rfl := ne_or_eq i j
    · simpa [← cs, sumElement_e, e] using eq _ (.tors v g i m)
    obtain ⟨-, e, ce, he, mul⟩ := hom_corner (hc v) z
    rw [he, add_tors hp ce (fun a b => by rw [mul, defectMinorCocycle, (pa v a).defect (pa v b), zero_mul, add_zero]) g m, zero_mul]
  | wt v g i h a b => exact eq _ (.wt v g i h a b)
  | zero i h => exact eq _ (.zero i h)
  | cut _ _ _ _ h => exact h.choose_spec.1.elim
  | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => exact h.elim

end ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas

noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
open ArtinSoluble ArtinSoluble.CA Gal Matrix
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  (S : F.Lev) (f : Bool) (t : Fin (n + 1) → R) (η : TamePrime F → Fin (n + 2) → R) (z : F.G → Mat (n + 1) R) (M : Bool → MatRep F.G (Fin (n + 1)) R)

structure IsEnd : Prop extends IsTameMultiplicative S t η z where
  inn : IsInnerParameter f t
  levi : ∀ g, lev (edge n f) (z g) = z g
  act : ∀ s g, M s g = act f t (z g) (z g⁻¹) s
  reg : ∀ v ∈ S.primes, ¬ Wild v → Deep v ∧ IsUnit (M (!f) (frob v) - 1).det

def ovr (b : Bool → Fin (n + 1) → R) (g : F.G) : Mat (n + 1) R := triangularAlgebraMul t (uni f t b) (z g)

variable {S f t η z M}

theorem IsTameMultiplicative.exists_rep (h : IsTameMultiplicative S t η z) (e : t (edge n f) = 0) (c : IsEntrywiseContinuous A z) (hp : (p : A) ∈ nonunits A) (s) :
    ∃ M : MatRep F.G (Fin (n + 1)) R, M.IsRep A S.set ∧ ∀ g, M g = act f t (z g) (z g⁻¹) s := by
  have c' := c.comp continuous_inv
  refine ⟨⟨⟨fun g => act f t (z g) (z g⁻¹) s, by simp [h.one, act_one]⟩, fun g k => ?_⟩, ⟨hp, fun i k => ?_, fun g m => ?_⟩, fun _ => rfl⟩
  · by_cases k : s = f <;> simp [act, k, h.mul, body_mul e, smul_smul, mul_comm]
  · change IsCont A fun g => act f t (z g) (z g⁻¹) s i k
    unfold act; split_ifs
    exacts [(c _ _).mul ((IsCont.const _).mul (c' _ _)), (c' _ _).mul ((IsCont.const _).mul (c _ _))]
  · change act f t (z g) (z g⁻¹) s = 1; rw [h.unr g m, h.unr _ (Mx.inv_off m), act_one]

namespace IsEnd
variable (h : IsEnd S f t η z M)
include h

theorem over_mul (a b g k) : triangularAlgebraMul t (ovr f t z a g) (ovr f t z b k) = ovr f t z (a + fun s => M s g *ᵥ b s) (g * k) := by
  have : uni f t (fun s => M s g *ᵥ b s) = triangularAlgebraMul t (triangularAlgebraMul t (z g) (uni f t b)) (z g⁻¹) :=
    h.inn.ext (by simp [lev_mul h.inn.zero, h.levi, h.inn.uni_spec, ← h.mul, h.one]) (funext fun s => by simp only [co_conj (h.levi _) (h.levi _), h.inn.uni_spec, h.act])
  simp only [ovr, ← h.inn.uni_add, this, orderMul_assoc, ← h.mul, inv_mul_cancel_left]

theorem over_inv (b g) : triangularAlgebraMul t (ovr f t z b g) (z g⁻¹) = uni f t b := by simp [ovr, orderMul_assoc, ← h.mul, h.one]
theorem over_zero (g) : ovr f t z 0 g = z g := by rw [ovr, h.inn.uni_zero, one_orderMul]

theorem over_conj (σ b g) : triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - uni f t (-σ)) (ovr f t z b g)) (uni f t (-σ)) = ovr f t z (fun s => b s - (M s g *ᵥ σ s - σ s)) g := by
  have e (b) : uni f t b = ovr f t z b 1 := by rw [ovr, h.one, orderMul_one]
  rw [h.inn.uni_neg, e, e, h.over_mul, h.over_mul, one_mul, mul_one]
  congr 1; funext s; simp [mulVec_neg]; abel

theorem para_conj_iff_eq_mulVec_sub (σ b g s) : IsParabolicMatrix (edge n f) s (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - uni f t (-σ)) (ovr f t z b g)) (uni f t (-σ))) ↔ b s = M s g *ᵥ σ s - σ s := by
  have e (b) : IsParabolicMatrix (edge n f) s (ovr f t z b g) ↔ IsParabolicMatrix (edge n f) s (uni f t b) := ⟨fun a => h.over_inv b g ▸ a.mul (para_of_lev_eq (h.levi _)), (·.mul (para_of_lev_eq (h.levi _)))⟩
  rw [h.over_conj, e, h.inn.para_edge_iff_co_eq_zero, (h.inn.uni_spec _).2, sub_eq_zero]

theorem deep_split {s} {b : F.G → _} (mul : ∀ g k, b (g * k) = b g + M s g *ᵥ b k) (v) (m : v ∈ S.primes) (w : ¬ Wild v) : ∃ σ, ∀ g ∈ Dec v, b g = M s g *ᵥ σ - σ := by
  obtain ⟨d, u⟩ := h.reg v m w
  rw [← isUnit_iff_isUnit_det] at u
  replace u : IsUnit (M s (frob v) - 1) := by
    obtain rfl | rfl := s.eq_or_eq_not f
    swap; · exact u
    have := (u.mul ((Group.isUnit (frob v)⁻¹).map (M !s))).neg
    rw [sub_mul, ← map_mul, mul_inv_cancel, _root_.map_one, ← isUnit_transpose] at this
    simpa [h.act, CodimensionLemmas.act, -isUnit_transpose] using this
  obtain ⟨σ, e⟩ := mulVec_surjective_iff_isUnit.2 u (b (frob v))
  refine ⟨σ, fun g m => mulVec_injective_of_isUnit u ?_⟩
  have c : g * frob v = frob v * g := Subtype.ext (Place.IsDeep.commute d ⟨m, g.2⟩ ⟨frob_mem v, (frob v).2⟩)
  have := congrArg b c
  rw [mul, mul, ← e] at this
  simp only [sub_mulVec, one_mulVec] at this ⊢
  simp only [mulVec_sub, mulVec_mulVec, ← map_mul, c] at this ⊢
  linear_combination -this

theorem to_arrows {W} (H : IsExt S t (edge n f) η W) (c : IsEntrywiseContinuous A W.y) (cz : IsEntrywiseContinuous A z) (l : ∀ g, lev (edge n f) (W.y g) = z g) :
    ∃ (b : Bool → _) (σ : Bool → _), (∀ s, IsArrow A S (M s) (b s) (σ s) s) ∧ (∀ g, W.y g = ovr f t z (b · g) g) ∧ ∀ v, W.k v = uni f t (-(σ · v.1)) := by
  obtain ⟨b, hb⟩ : ∃ b : F.G → _, ∀ g, b g = co f t (triangularAlgebraMul t (W.y g) (z g⁻¹)) := ⟨_, fun _ => rfl⟩
  have y (g) : W.y g = ovr f t z (b g) g := by
    rw [ovr, hb, h.inn.uni_co] <;> simp [lev_mul h.inn.zero, l, h.levi, orderMul_assoc, ← h.mul, h.one]
  have mul (s g k) : b (g * k) s = b g s + M s g *ᵥ b k s := by rw [hb, H.mul, y, y, h.over_mul, h.over_inv, (h.inn.uni_spec _).2]; rfl
  choose! σ e using fun s => h.deep_split (b := (b · s)) (mul s)
  have k (v) : W.k v = uni f t (- -co f t (W.k v)) := by rw [neg_neg, h.inn.uni_co (H.uni v)]
  refine ⟨fun s g => b g s, fun s v => if w : Wild v then (-co f t (W.k ⟨v, w⟩)) s else σ s v, fun s => ⟨⟨mul s, .pi fun i => ?_, fun g m => ?_⟩, fun v m u g mg => ?_⟩, y,
    fun v => by simpa only [dif_pos v.2] using k v⟩
  · simp only [hb, co_apply]; split_ifs <;> exact (IsCont.const _).mul (c.mul (cz.comp continuous_inv) _ _)
  · simp [hb, H.unr g m, h.unr _ (Mx.inv_off m), co_one]
  beta_reduce; split_ifs with w
  · rw [← h.para_conj_iff_eq_mulVec_sub, ← k, ← y, ← u]; exact H.para ⟨v, w⟩ g mg
  · exact e s v m w g mg

theorem not_cob [Nontrivial R] {b : F.G → _} (sp : Submodule.span R (.range fun g => ovr f t z (b g) g) = ⊤) (s σ) : ¬ ∀ g, b g s = M s g *ᵥ σ - σ := fun e => by
  have this (y : Mat (n + 1) R) : IsParabolicMatrix (edge n f) s (triangularAlgebraMul t (triangularAlgebraMul t (1 + 1 - uni f t (-fun _ => σ)) y) (uni f t (-fun _ => σ))) := fun i k o => by
    induction Submodule.eq_top_iff'.1 sp y using Submodule.span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; exact (h.para_conj_iff_eq_mulVec_sub ..).2 (e g) i k o
    | zero => simp
    | add _ _ _ _ a b => simp [orderMul_add, add_orderMul, a, b]
    | smul _ _ _ a => simp [orderMul_smul, smul_orderMul, a]
  simpa using (h.para_conj_iff_eq_mulVec_sub _ 1 1 s).1 (this _)

theorem of_arrows [IsCNL A] (f1 : F.F1) (l1 : S.L1) (hp : (p : A) ∈ nonunits A) (cz : IsEntrywiseContinuous A z) (η0 : ∀ v : TamePrime F, v.1 ∉ S.primes → η v = 0) {b : Bool → _} {σ : Bool → _}
    (a : ∀ s, IsArrow A S (M s) (b s) (σ s) s) : IsEntrywiseContinuous A (fun g => ovr f t z (b · g) g) ∧
      ∃ e, IsCont A e ∧ IsExt S t (edge n f) η ⟨fun g => ovr f t z (b · g) g, fun v => uni f t (-(σ · v.1)), e⟩ := by
  have c : IsEntrywiseContinuous A fun g => ovr f t z (b · g) g := .mul (fun i k => by
    let L : (Bool → Fin (n + 1) → R) →ₗ[R] Mat (n + 1) R := by
      refine ⟨⟨(uni f t · - 1), fun _ _ => ?_⟩, fun _ _ => ?_⟩ <;> apply h.inn.ext <;> simp [h.inn.uni_spec, co_one]
    exact (((IsCont.pi (h := fun g s => b s g) fun s => (Mx.isContCocycle_inertiaOff (a s)).cont).map ((entryLinearMap R R i k ∘ₗ L).restrictScalars A)).add
      (.const ((1 : Mat (n + 1) R) i k))).congr fun _ => sub_add_cancel _ _) cz
  have one {g} (e : z g = 1) (k : ∀ s, b s g = 0) : ovr f t z (b · g) g = 1 := by simp only [k]; exact (h.over_zero g).trans e
  have unr (g m) := one (h.unr g m) fun s => (Mx.isContCocycle_inertiaOff (a s)).unr g m
  choose! τ e using fun s => h.deep_split (Mx.col_mul (a s))
  have Y : IsTameMultiplicative S t η fun g => ovr f t z (b · g) g := by
    refine ⟨⟨one h.one fun s => (Mx.isContCocycle_inertiaOff (a s)).one, fun g k => by simp only [h.over_mul, Mx.col_mul (a _)]; rfl⟩, unr, fun v => ?_⟩
    by_cases m : v.1 ∈ S.primes
    swap; · simp [unr (tau v.1) ⟨v.1.place, mt S.mem_primes.2 m, (isTau_tau v.2).1.1.1⟩, η0 v m, orderPolyShift]
    have cj (g mg) := (h.over_conj (τ · v.1) (b · g) g).trans ((congrArg (ovr f t z · g) (funext fun s => sub_eq_zero.2 (e s _ m v.2 g mg))).trans (h.over_zero g))
    have I := uni_inv h.inn.zero (h.inn.uni_spec (-(τ · v.1))).1
    generalize uni f t _ = k at cj I
    have I1 := (I 1).1; rw [orderMul_one] at I1
    replace cj (g) (mg : g ∈ Dec v.1) : ovr f t z (b · g) g = triangularAlgebraMul t (triangularAlgebraMul t k (z g)) (1 + 1 - k) := by simp only [← cj g mg, orderMul_assoc, I, I1, orderMul_one]
    let L : Mat (n + 1) R →ₗ[R] Mat (n + 1) R := ⟨⟨fun y => triangularAlgebraMul t (triangularAlgebraMul t k y) (1 + 1 - k), by simp [orderMul_add, add_orderMul]⟩, by simp [orderMul_smul, smul_orderMul]⟩
    have L1 : L 1 = 1 := by simpa [L]
    have pw (y i) : L (opow t y i) = opow t (L y) i := by
      induction i with | zero => simpa | succ i ih => rw [opow_succ, opow_succ, ← ih]; simp [L, orderMul_assoc, I]
    rw [cj _ (tau_mem v.2), cj _ (frob_mem _), h.chart]
    change L _ = 1 + orderPolyShift t _ (L _)
    simp only [orderPolyShift, map_add, map_sum, _root_.map_smul, pw, map_sub, L1]
  have pa (v m g mg) := (h.para_conj_iff_eq_mulVec_sub (σ · v) (b · g) g (up v)).2 ((a _).split v m rfl g mg)
  obtain ⟨e, ce, u, mul⟩ := Y.corner f1 l1 hp h.inn.zero c fun v m => ⟨_, _, (h.inn.uni_spec _).1, pa v m⟩
  exact ⟨c, e, ce, Y, fun _ => (h.inn.uni_spec _).1, fun v => pa _ (v.2.mem S), mul, u⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas.IsEnd
