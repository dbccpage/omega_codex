import Gln.GaussianModel.ArthurParameters.Chow.FirstChernClass
import Gln.GaussianModel.ArthurParameters.Chow.SectionRatio
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.DivisorRestriction

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open CategoryTheory RamanujanBound.Variety.Mod
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {S T : Set X.Point} {x y : X.Point} {U V P : X.Mod} {d : ℕ} {B : Type*} [AddCommGroup B]
  {l : X.Mod → B} {s t r p r' p' : X.Form}

def herbrand (l : X.Mod → B) (s : X.Form) (V : X.Mod) : B := l (coker (V.mul s)) - l (ker (V.mul s))

def kerMap (f : U ⟶ V) (s : X.Form) : ker (U.mul s) ⟶ ker (V.mul s) :=
  ⟨f.hom.restrict fun v (h : s.val • v = 0) => show s.val • f v = 0 by rw [← map_smul, h, map_zero], f.map_mem⟩

def cokerMap (f : U ⟶ V) (s : X.Form) : coker (U.mul s) ⟶ coker (V.mul s) :=
  ⟨Submodule.mapQ _ _ f.hom (by rintro _ ⟨u, rfl⟩; exact ⟨f u, (map_smul f.hom s.val u).symm⟩), by rintro _ _ ⟨v, h, rfl⟩; exact ⟨f v, f.map_mem h, rfl⟩⟩

theorem isAdditive_herbrand (h : IsAdditive T l) (le : {y ∈ S | s.val ∈ y.ideal} ⊆ T) : IsAdditive S (herbrand l s) := by
  refine ⟨fun {V} n => ?_, fun {U V W} f g o i e sur => ?_⟩
  · have o : V.IsCoherentSupportedIn ∅ := .of_null n
    rw [herbrand, h.null ((coker_on o s).mono inter_subset_left).null, h.null ((ker_on o s).mono inter_subset_left).null, sub_self]
  have sq {U V : X.Mod} (f : U ⟶ V) : f.hom ∘ₗ LinearMap.lsmul X.A U s.val = LinearMap.lsmul X.A V s.val ∘ₗ f.hom := LinearMap.ext (map_smul f.hom _)
  let δ : ker (W.mul s) ⟶ coker (U.mul s) := ⟨SnakeLemma.δ' _ _ _ f.hom g.hom e f.hom g.hom e (sq f) (sq g) _ (LinearMap.exact_subtype_ker_map _) _
    (LinearMap.exact_map_mkQ_range _) sur i, fun {d w} m => by
      obtain ⟨v, m, a⟩ := exists_preimage g (n := w.1) m (sur _)
      obtain ⟨u, m, b⟩ := exists_preimage f ((V.mul s).map_mem m) ((e (s.val • v)).1 ((map_smul g.hom ..).trans (a ▸ w.2)))
      exact ⟨u, m, (SnakeLemma.δ'_eq _ _ _ f.hom g.hom e f.hom g.hom e (sq f) (sq g) _ (LinearMap.exact_subtype_ker_map _) _
        (LinearMap.exact_map_mkQ_range _) sur i w v a u b).symm⟩⟩
  have K {V : X.Mod} (o : V.IsCoherentSupportedIn S) := (ker_on o s).mono le
  have C {V : X.Mod} (o : V.IsCoherentSupportedIn S) := (coker_on o s).mono le
  have e₁ := h.image_of_injOn (K (o.of_injective f i)) (kerMap f s) (.of_injective fun _ _ e => Subtype.ext (i congr($e.1)))
  have e₂ := h.image_add_image (K o) (kerMap f s) (kerMap g s) (.of_exact fun v => ⟨fun z => by
    obtain ⟨u, q⟩ := (e v.1).1 congr($z.1)
    exact ⟨⟨u, i (show f (s.val • u) = f 0 by rw [map_smul, map_zero]; exact q ▸ v.2)⟩, Subtype.ext q⟩,
      by rintro ⟨u, rfl⟩; exact Subtype.ext (e.apply_apply_eq_zero u.1)⟩)
  have e₃ := h.image_add_image (K (o.of_surjective g sur)) (kerMap g s) δ (.of_exact (SnakeLemma.exact_δ'_right _ _ _ f.hom g.hom e f.hom g.hom e (sq f) (sq g) _
    (LinearMap.exact_subtype_ker_map _) _ (LinearMap.exact_subtype_ker_map _) _ (LinearMap.exact_map_mkQ_range _) sur i (kerMap g s).hom rfl Subtype.val_injective))
  have e₄ := h.image_add_image (C (o.of_injective f i)) δ (cokerMap f s) (.of_exact (SnakeLemma.exact_δ'_left _ _ _ f.hom g.hom e f.hom g.hom e (sq f) (sq g) _
    (LinearMap.exact_subtype_ker_map _) _ (LinearMap.exact_map_mkQ_range _) _ (LinearMap.exact_map_mkQ_range _) sur i (cokerMap f s).hom rfl (Submodule.mkQ_surjective _)))
  have sub {U V : X.Mod} (f : U ⟶ V) : (U.mul s).hom.range ≤ (V.mul s).hom.range.comap f.hom := by rintro _ ⟨u, rfl⟩; exact ⟨f u, (map_smul f.hom s.val u).symm⟩
  have e₅ := h.image_add_image (C o) (cokerMap f s) (cokerMap g s) (.of_exact ((Function.Exact.exact_mapQ_iff (f := f.hom) (g := g.hom) e (sub f) (sub g)).2 (by
    rintro _ ⟨-, w, rfl⟩
    obtain ⟨v, rfl⟩ := sur w
    exact ⟨s.val • v, ⟨v, rfl⟩, map_smul g.hom ..⟩)))
  have e₆ := h.image_of_surjOn (C (o.of_surjective g sur)) (cokerMap g s) (.of_surjective (by
    rintro ⟨w⟩; obtain ⟨v, rfl⟩ := sur w; exact ⟨Submodule.mkQ _ v, rfl⟩))
  rw [herbrand, herbrand, herbrand, ← e₁, ← e₂, ← e₃, ← e₄, ← e₅, ← e₆]
  abel

theorem herbrand_of_injective (h : IsAdditive T l) (i : Injective (V.mul s).hom) : herbrand l s V = l (coker (V.mul s)) := by
  rw [herbrand, h.null (V := ker (V.mul s)) fun v => (show 0 = v from Subtype.ext (i ((map_zero _).trans v.2.symm))) ▸ zero_mem _, sub_zero]

theorem herbrand_of_on (h : IsAdditive T l) (o : V.IsCoherentSupportedIn T) : herbrand l s V = l (V.twist s.deg) - l V := by
  rw [herbrand, ← neg_sub, h.ker_sub_coker o (o.twist _), neg_sub]

theorem eq_of_surjective (h : IsAdditive S l) (o : U.IsCoherentSupportedIn S) (o' : V.IsCoherentSupportedIn S) (a : P ⟶ U) (b : P ⟶ V) (sa : Surjective a.hom) (sb : Surjective b.hom)
    (e : ∀ m, a m = 0 ↔ b m = 0) : l U = l V := Gysin.eq_of_quotients h o o' a b (.of_surjective sa) (.of_surjective sb)
  (fun x _ m z => ⟨1, x.ideal.one_notMem, by rw [(e m).1 z, smul_zero]⟩) fun x _ m z => ⟨1, x.ideal.one_notMem, by rw [(e m).2 z, smul_zero]⟩

theorem herbrand_comm (h : IsAdditive T l) (o : V.IsCoherentSupportedIn S) (le : ∀ y ∈ S, s.val ∈ y.ideal → t.val ∈ y.ideal → y ∈ T) (i : Injective (V.mul s).hom)
    (j : Injective (V.mul t).hom) : herbrand l s (coker (V.mul t)) = herbrand l t (coker (V.mul s)) := by
  refine congrArg₂ (· - ·) ?_ ?_
  · have key (s t : X.Form) (g) (e : g = s.deg + t.deg) : ∃ u : V.twist g ⟶ coker ((coker (V.mul t)).mul s), Surjective u.hom ∧
        ∀ m : V, u m = 0 ↔ ∃ a b : V, s.val • a + t.val • b = m := by
      refine ⟨⟨Submodule.mkQ _ ∘ₗ Submodule.mkQ (V.mul t).hom.range, fun {_ v} m => ⟨_, ⟨v, V.mem_of_eq m (by rw [e, add_assoc]), rfl⟩, rfl⟩⟩,
        (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective (V.mul t).hom.range), fun m => (Submodule.Quotient.mk_eq_zero _).trans ?_⟩
      exact (Submodule.mkQ_surjective (V.mul t).hom.range).exists.trans <| exists_congr fun a => eq_comm.trans <|
        (Submodule.Quotient.eq (V.mul t).hom.range (x := m) (y := s.val • a)).trans (exists_congr fun b => eq_sub_iff_add_eq')
    obtain ⟨⟨a, sa, p⟩, b, sb, q⟩ := And.intro (key s t _ rfl) (key t s _ (add_comm s.deg t.deg))
    exact eq_of_surjective h ((coker_on (coker_on o t) s).mono fun y m => le y m.1.1 m.2 m.1.2) ((coker_on (coker_on o s) t).mono fun y m => le y m.1.1 m.1.2 m.2)
      a b sa sb fun m => (p m).trans (.trans (by rw [exists_comm]; simp only [add_comm]) (q m).symm)
  have key (s t : X.Form) (P : X.Mod) (a : P ⟶ V.twist t.deg) (e : ∀ v : V, (∃ m, a m = v) ↔ ∃ w : V, t.val • w = s.val • v) :
      ∃ u : P ⟶ ker ((coker (V.mul t)).mul s), Surjective u.hom ∧ ∀ m, u m = 0 ↔ ∃ w : V, t.val • w = a m := by
    refine ⟨Mod.lift (a ≫ toQuot _ (V.mul t).hom.range) _ fun m => (Submodule.Quotient.mk_eq_zero (V.mul t).hom.range).2 ((e _).1 ⟨m, rfl⟩), ?_,
      fun m => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero (V.mul t).hom.range)⟩
    rintro ⟨⟨v⟩, z⟩
    obtain ⟨m, rfl⟩ := (e v).2 ((Submodule.Quotient.mk_eq_zero (V.mul t).hom.range).1 z)
    exact ⟨m, rfl⟩
  let φ : (V.twist t.deg).prod (V.twist s.deg) ⟶ V.twist (s.deg + t.deg) :=
    ⟨s.val • LinearMap.fst X.A V V - t.val • LinearMap.snd X.A V V, fun m => sub_mem (V.smul_mem' s.mem m.1) (V.smul_mem' t.mem m.2)⟩
  have rel (m : ker φ) : s.val • m.1.1 = t.val • m.1.2 := sub_eq_zero.1 m.2
  obtain ⟨a, sa, p⟩ := key s t (ker φ) ⟨LinearMap.fst X.A V V ∘ₗ φ.hom.ker.subtype, (·.1)⟩ fun v =>
    ⟨fun ⟨m, e⟩ => ⟨m.1.2, e ▸ (rel m).symm⟩, fun ⟨w, e⟩ => ⟨⟨(v, w), sub_eq_zero.2 e.symm⟩, rfl⟩⟩
  obtain ⟨b, sb, q⟩ := key t s (ker φ) ⟨LinearMap.snd X.A V V ∘ₗ φ.hom.ker.subtype, (·.2)⟩ fun v =>
    ⟨fun ⟨m, e⟩ => ⟨m.1.1, e ▸ rel m⟩, fun ⟨w, e⟩ => ⟨⟨(w, v), sub_eq_zero.2 e⟩, rfl⟩⟩
  refine eq_of_surjective h ((ker_on (coker_on o t) s).mono fun y m => le y m.1.1 m.2 m.1.2) ((ker_on (coker_on o s) t).mono fun y m => le y m.1.1 m.1.2 m.2)
    a b sa sb fun m => (p m).trans (.trans (exists_congr fun w => i.eq_iff.symm.trans (.trans ?_ j.eq_iff)) (q m).symm)
  exact Eq.congr (smul_comm s.val t.val w) (rel m)

variable [IsAlgClosed k]

namespace Divisor
variable {D E : Divisor X} {z z' : Cycle X}

theorem meet_div (a : s.val ∉ x.ideal) (b : t.val ∉ x.ideal) (le : ∀ y, x ⋖ y → s.val ∈ y.ideal → t.val ∈ y.ideal → y ∈ T) :
    (ofForm s).meet (div x t) ≡ (ofForm t).meet (div x s) [SMOD rat T] := by
  obtain lt | ge := lt_or_ge x.dim 2
  · have (s) {t : X.Form} (b : t.val ∉ x.ideal) : (ofForm s).meet (div x t) = 0 := by
      simpa using on_mem (N := on ∅) (ofForm s).meet (div_on b) fun y p => on_mono (meet_single_on (D := ofForm s) trivial) fun _ q => by
        have := Point.dim_covBy p.1; have := Point.dim_covBy q.1; omega
    rw [this s b, this t a]
  obtain ⟨d, dim⟩ := Nat.exists_eq_add_of_le' ge
  let S := {y | x < y ∧ s.val ∈ y.ideal ∧ t.val ∈ y.ideal}
  have u : IsUpperSet S := fun _ _ l h => ⟨h.1.trans_le l, l h.2.1, l h.2.2⟩
  obtain ⟨L, h, val⟩ := exists_class (S := S) T d (fun _ m => Ioi_subset dim.le m.1) fun y m e => le y (covBy_iff.2 ⟨m.1.le, by omega⟩) m.2.1 m.2.2
  have cut {y : X.Point} (e : y.dim = d + 1) {s : X.Form} (n : s.val ∉ y.ideal) (g) : L (coker ((y.sheaf.twist g).mul s)) = (rat T).mkQ (div y s) := by
    rw [val _ ((coker_on_Ioi (y.over.on.twist g) n).mono (Ioi_subset e.le)), div_eq_cycle e]; rfl
  have key {s t : X.Form} (b : t.val ∉ x.ideal) (m : ∀ y, x < y → s.val ∈ y.ideal → t.val ∈ y.ideal → y ∈ S) :
      herbrand L s (coker (x.sheaf.mul t)) = (rat T).mkQ ((ofForm s).meet (div x t)) := by
    rw [div_eq_cycle dim]
    refine additive_eq_cycle (S := {y | x < y ∧ t.val ∈ y.ideal}) (isAdditive_herbrand h fun y p => m y p.1.1 p.2 p.1.2) (fun _ _ l h => ⟨h.1.trans_le l, l h.2⟩)
      (fun _ m => Ioi_subset dim.le m.1) ((rat T).mkQ ∘ₗ (ofForm s).meet) (fun y p e => ?_) (fun y _ lt => ?_)
      ((coker_on_Ioi x.over.on b).inter ((coker_on x.over.on t).mono inter_subset_right))
    swap
    · have o := sheaf_on isUpperSet_upTo (Nat.le_of_lt_succ lt)
      rw [herbrand, val _ ((o.twist _).quot _), val _ (o.sub _)]
      exact (herbrand_of_on (s := s) ((isAdditive_cycle d).map (rat T).mkQ) o).trans (sub_self _)
    by_cases n : s.val ∈ y.ideal
    · obtain ⟨r, q, f, eq⟩ := exists_meet (D := ofForm s) (x := y) trivial
      have o := sheaf_on u (m y p.1 n p.2)
      have A := h.ext ((o.twist _).twist _) (isExt_mul f.num 0)
      have B := h.ext ((o.twist _).twist _) (isExt_mul f.den s.deg)
      rw [h.twist_twist o, cut e f.num, h.twist_zero o, add_zero, f.deg, ofForm_deg] at A
      rw [h.twist_twist o, cut e f.den] at B
      rw [herbrand_of_on h o, LinearMap.comp_apply, eq, map_sub]
      linear_combination (norm := abel) A - B
    · rw [herbrand_of_injective (V := y.sheaf) (s := s) h (smul_injective n), val _ ((coker_on_Ioi y.over.on n).mono (Ioi_subset e.le)), LinearMap.comp_apply, meet_ofForm n, div_eq_cycle e]
  exact (key b fun _ p q r => ⟨p, q, r⟩).symm.trans <| .trans (herbrand_comm h x.over.on
    (fun y l p q => ⟨lt_of_le_of_ne l fun (e : x = y) => a (e ▸ p), p, q⟩) (smul_injective a) (smul_injective b)) (key a fun _ p q r => ⟨p, r, q⟩)

namespace Frac

theorem mem_on (h : D.Frac x r p) : div x r - div x p ∈ on {y | x ⋖ y ∧ (r.val ∈ y.ideal ∨ p.val ∈ y.ideal)} :=
  sub_mem (on_mono (div_on h.num) fun _ => And.imp_right .inl) (on_mono (div_on h.den) fun _ => And.imp_right .inr)

theorem on_zeros (h : D.Frac x r p) : div x r - div x p ∈ on {y | x ⋖ y ∧ y ∈ D.zeros} := by
  by_cases z : x ∈ D.zeros
  exacts [on_mono h.mem_on fun _ m => ⟨m.1, D.isUpperSet_zeros m.1.le z⟩, h.meet_eq z ▸ meet_single_on h.mem]

theorem notMem (h : D.Frac x r p) (l : x ≤ y) (z : y ∉ D.zeros) (n : p.val ∉ y.ideal) : r.val ∉ y.ideal :=
  mt (mem_zeros (D.upper l h.mem) ((h.ratio (mt (D.isUpperSet_zeros l) z)).mono l) n).2 z

theorem compare (h : D.Frac x r p) (o : z ∈ on {y | x ≤ y ∧ (y ∉ S → y ∉ D.zeros ∧ p.val ∉ y.ideal)}) :
    D.meet z ≡ (ofForm r).meet z - (ofForm p).meet z [SMOD rat S] := on_smod _ ((ofForm r).meet - (ofForm p).meet) o fun y ⟨l, m⟩ => by
  have := meet_prod (S := S) (x := y) (D := ofForm r) (E := ![ofForm p, D]) trivial (by simpa using D.upper l h.mem) (by simpa using h.deg) one_ne_zero fun n =>
    ⟨by simpa using h.notMem l (m n).1 (m n).2, fun v q => by simp [← h.ratio (mt (D.isUpperSet_zeros l) (m n).1) v (l.trans q), mul_comm]⟩
  simpa using (this.sub (.refl ((ofForm p).meet (.single y 1)))).symm

theorem move (h : D.Frac x r p) (fin : T.Finite) (le : T ⊆ Ici x \ D.zeros) :
    ∃ r' p', D.Frac x r' p' ∧ div x r - div x p = div x r' - div x p' ∧ ∀ y ∈ T, p'.val ∉ y.ideal := by
  by_cases z : x ∈ D.zeros
  · exact ⟨r, p, h, rfl, fun y m => absurd (D.isUpperSet_zeros (le m).1 z) (le m).2⟩
  obtain ⟨r', p', h', n⟩ := exists_frac h.mem fin fun _ m => (le m).1
  exact ⟨r', p', h', (h.meet_eq z).symm.trans (h'.meet_eq z), n⟩

theorem comm (f : D.Frac x r p) (g : E.Frac x r' p') (le : ∀ y, x ⋖ y → y ∈ D.zeros → y ∈ E.zeros → y ∈ S) :
    E.meet (div x r - div x p) ≡ D.meet (div x r' - div x p') [SMOD rat S] := by
  wlog w : x ∈ E.zeros → x ∈ D.zeros generalizing D E r p r' p'
  · exact (this g f (fun y c a b => le y c b a) (by tauto)).symm
  have fin {s : X.Form} (n : s.val ∉ x.ideal) : {y | x ⋖ y ∧ s.val ∈ y.ideal}.Finite :=
    (div x s).support.finite_toSet.subset fun _ h => Finsupp.mem_support_iff.2 ((div_apply_ne_zero n).2 h)
  obtain ⟨r, p, f, e, A⟩ := f.move (T := {y | x ⋖ y ∧ y ∉ S ∧ y ∈ E.zeros}) ((fin g.num).subset fun y ⟨c, n, z⟩ => ⟨c, mem_iff_eval.2 fun v l => by
    rw [← g.ratio (fun m => n (le y c (D.isUpperSet_zeros c.le (w m)) z)) v (c.le.trans l), z.2 v l, zero_mul]⟩)
    fun y ⟨c, n, z⟩ => ⟨c.le, fun m => n (le y c m z)⟩
  have no (y) (h : x ⋖ y ∧ y ∉ S ∧ (r.val ∈ y.ideal ∨ p.val ∈ y.ideal)) : y ∉ E.zeros := fun z =>
    have a := A y ⟨h.1, h.2.1, z⟩; h.2.2.elim (f.notMem h.1.le (fun m => h.2.1 (le y h.1 m z)) a) a
  obtain ⟨r', p', g, e', B⟩ := g.move (T := {y | x ⋖ y ∧ y ∉ S ∧ (r.val ∈ y.ideal ∨ p.val ∈ y.ideal)})
    (((fin f.num).union (fin f.den)).subset fun _ h => h.2.2.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)) fun y h => ⟨h.1.le, no y h⟩
  have key {s : X.Form} (n : s.val ∉ x.ideal) (h : ∀ y : X.Point, s.val ∈ y.ideal → r.val ∈ y.ideal ∨ p.val ∈ y.ideal) :=
    (meet_div (T := S) g.num n fun y c a b => by_contra fun n => g.notMem c.le (no y ⟨c, n, h y b⟩) (B y ⟨c, n, h y b⟩) a).sub
      (meet_div g.den n fun y c a b => by_contra fun n => B y ⟨c, n, h y b⟩ a)
  rw [e, e']
  refine (g.compare (on_mono f.mem_on fun y h => ⟨h.1.le, fun n => ⟨no y ⟨h.1, n, h.2⟩, B y ⟨h.1, n, h.2⟩⟩⟩)).trans (.trans ?_
    (f.compare (on_mono g.on_zeros fun y h => ⟨h.1.le, fun n => ⟨fun m => n (le y h.1 m h.2), A y ⟨h.1, n, h.2⟩⟩⟩)).symm)
  convert (key f.num fun _ => .inl).sub (key f.den fun _ => .inr) using 1 <;> simp only [map_sub]
  abel

end Frac

theorem meet_comm (u : IsUpperSet S) (a : S ⊆ D.dom) (b : S ⊆ E.dom) (o : z ∈ on S) :
    E.meet (D.meet z) ≡ D.meet (E.meet z) [SMOD rat (S ∩ D.zeros ∩ E.zeros)] := on_smod (E.meet * D.meet) (D.meet * E.meet) o fun x m => by
  obtain ⟨⟨r, p, f, e⟩, r', p', g, e'⟩ := And.intro (exists_meet (a m)) (exists_meet (b m))
  simp only [Module.End.mul_apply, e, e']
  exact f.comm g fun y c p q => ⟨⟨u c.le m, p⟩, q⟩

theorem meet_rat (u : IsUpperSet S) (le : S ⊆ D.dom) (h : z ≡ z' [SMOD rat S]) : D.meet z ≡ D.meet z' [SMOD rat (S ∩ D.zeros)] :=
  map_rat _ h fun x m s t a b e => by
    obtain ⟨r, p, f, -⟩ := exists_meet (le m)
    have key {s : X.Form} (a : s.val ∉ x.ideal) (e : s.deg = t.deg) :=
      f.comm (E := zero 0) (S := S ∩ D.zeros) (r' := s) (p' := t) ⟨trivial, a, b, by simpa, by simp⟩ fun y c p _ => ⟨u c.le m, p⟩
    simpa [SModEq.sub_mem] using (key a e).symm.trans (key b rfl)

end Divisor
end ArthurParameters.Chow
