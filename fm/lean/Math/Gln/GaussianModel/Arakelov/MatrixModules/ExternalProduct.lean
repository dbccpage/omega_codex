import Gln.GaussianModel.Arakelov.MatrixModules.ProductBases

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Finset RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod Legs
open GaussianVarieties.Jets (box_induction)
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
variable {τ : Scale} {k K O Λ Λ' : Type} [CommRing k] [Countable k] [Ring K] [Ring O] [Fintype Λ] [Fintype Λ'] {X Y Y' W : Variety k} [X.Projective] [Y.Projective] [Y'.Projective]
  [W.Projective] {r : ℕ}

def Layout.join (L : Layout Λ) (l : Λ' ↪ Site) : Λ ⊕ Λ' ↪ Site := ⟨_, L.legs.injective.sumElim (l.trans L.spare).injective fun _ _ => L.ne _ _⟩

section
variable {A B : Type} [CommRing A] [CommRing B] {U V U' V' : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (U' i)] [∀ i, Fintype (V' i)]
  (P : Place Λ U) (Q : Place Λ V)

theorem Place.stage_map (l i) (φ : A →+ B) (f : Matrix _ _ A) (p q) : Rows.map φ (P.stage l Q i (f.map Rows.scalar) p q) = P.stage l Q i ((f.map φ).map Rows.scalar) p q := by
  simp only [stage_apply, map_sum, apply_ite (Rows.map φ), map_zero]
  congr! 3
  ext x y
  simp only [Matrix.map_apply, ← (Rows.commute_scalar _ _).eq]
  simp [Rows.mul_row, unit, Rows.shift_single]; split_ifs <;> classical simp [Finsupp.single_apply, apply_ite φ]

theorem Place.mat_mapRing (l) (φ : A →+* B) (f : ∀ i, Matrix _ _ A) (p q) : mapRing (fun _ => φ) (P.mat l Q f p q) = P.mat l Q (f · |>.map φ) p q :=
  mk_congr fun i => P.stage_map Q l i φ.toAddMonoidHom ..

theorem Place.expand_mat (L : Layout Λ) (l) (P' : Place Λ' U') (Q' : Place Λ' V') (φ : ∀ i, B →+ Matrix (U i) (V i) A) (f : ∀ i, Matrix _ _ B) (p q) :
    P.expand L.legs Q φ (shift L.spare (P'.mat l Q' f p.2 q.2)) p.1 q.1 = (P.prod P').mat (L.join l) (Q.prod Q') (fun i => .of fun v w => φ i (f i v.2 w.2) v.1 w.1) p q := by
  rw [show shift L.spare (P'.mat l Q' f p.2 q.2) = _ from congrFun₂ (P'.mat_shift Q' L.spare) p.2 q.2]
  refine .trans (congrFun₂ ((expand_mk P Q φ _).trans (congrArg _ (funext fun i => Matrix.ext fun v w => ?_))) p.1 q.1) (flat_flat P Q P' Q' (L.join l) _ p q).symm
  exact P'.stage_map Q' (l.trans L.spare) i ((Matrix.entryAddMonoidHom A v w).comp (φ i)) (f i) p.2 q.2
end

namespace Digit

theorem flip_outer (f g) : (flip Y X).ring (outer Y X g f) = outer X Y f g := outer_eq ..

namespace Bases
variable (B : Bases Λ Y)

def push (a b : Y.G) : (X.prod Y).A →+ Matrix (B.frame.V a) (B.frame.V b) X.A := (B.frame.push a b).comp (flip X Y).ring.toAddMonoidHom

theorem push_outer (a b f g) : B.push a b (outer X Y f g) = f • (B.frame.mat a b g).map (algebraMap k _) := B.frame.push_box ..
theorem push_fst (a f) : B.push a a ((X.fst Y).ring f) = f • 1 := (B.push_outer a a f 1).trans (by simp [B.basis.mat_eq_one])
theorem push_snd (a b g) : B.push a b ((X.snd Y).ring g) = (B.frame.mat a b g).map (algebraMap k _) := (B.push_outer a b 1 g).trans (one_smul ..)

variable (τ X) in
abbrev expansion : (adm τ X).Expansion (adm τ (X.prod Y)) Λ :=
  letI E := B.frame.product (.ofUnit τ.N .refl) (.ofUnit τ.N .refl) (flip X Y) (.ofUnit τ.N .refl) (.snd X.G Y.G) (.fst ..) fun _ _ => Prod.ext (zero_add _) (add_zero _)
  { Γ a i := B.frame.V (τ.N i • a.2), place a := (B.indexEmbedding a.2).place τ, deg a := a.1, mat _ _ _ := B.push _ _, entries := E.entries, mul := E.mul }

variable (L : Layout Λ) (T : (adm τ X).graded.Mod K) {a a' : X.G} {b b' : Y.G}

def box : (adm τ (X.prod Y)).graded.Mod K := ((B.expansion τ X).rep L).obj T

variable {T} in
def boxMap {S : (adm τ X).graded.Mod K} (φ : S.Hom T) : (B.box L S).Hom (B.box L T) := Rep.map _ φ

theorem rep_const (g h f) : ((B.expansion τ X).rep L).mat g h (const f) = ((B.expansion τ X).place g).mat L.legs ((B.expansion τ X).place h) fun i => B.push _ _ (f i) :=
  (congrArg (Place.expand ..) (shift_const ..)).trans (Place.expand_const ..)

theorem rep_fst (x) : ((B.expansion τ X).rep L).mat (a, b) (a', b) (mapRing (fun _ => (X.fst Y).ring) x) = (L.times (adm τ X) ((B.indexEmbedding b).place τ)).mat a a' x :=
  x.ind fun x => Matrix.ext fun p q => by
    let P : Place Λ fun i : τ => B.frame.V (τ.N i • b) := (B.indexEmbedding b).place τ
    refine .trans ?_ ((Place.flat_smul (l := L.legs) (f := fun _ => 1) P P (fun i => Rows.shift L.spare (x i)) p q).trans (L.commute P P (.mk x) p q).symm)
    refine congrFun₂ ((Place.expand_mk (l := L.legs) P P (fun _ => B.push _ _) fun i => Rows.shift L.spare (Rows.mapRing (X.fst Y).ring (x i))).trans ?_) p q
    refine congrArg _ (funext fun i => Matrix.ext fun v w => ?_)
    refine (congrArg (Rows.map ((Matrix.entryAddMonoidHom X.A v w).comp (B.push _ _))) (Rows.map_shift L.spare (X.fst Y).ring.toAddMonoidHom (x i)).symm).trans ?_
    ext
    refine (congrFun₂ (B.push_fst ..) v w).trans ?_
    by_cases v = w <;> simp [*]

theorem rows_eq (a b) : ((B.expansion τ X).rep L).rows T (a, b) = (L.times _ ((B.indexEmbedding b).place τ)).rows T a := by
  have := B.rep_fst L (τ := τ) (a := a) (a' := a) (b := b) 1
  rw [map_one] at this; exact congrArg (fun f => LinearMap.eqLocus (T.mat a a f) .id) this

def toTimes (b) : ((B.box L T).comap (pull τ (X.fst Y)) (·, b) fun _ _ => Prod.ext rfl (sub_self b).symm).Hom (T.times L ((B.indexEmbedding b).place τ)) :=
  .of (fun a => Submodule.inclusion (B.rows_eq L T a b).le) fun a a' x h m => Subtype.ext <| by
    simp only [h, dite_true]
    exact (Rep.coe_act _ T (a := (a, b)) (b := (a', b)) (Graded.cast ((pull τ (X.fst Y)).mem h) (Prod.ext rfl (sub_self b).symm)) m).trans
      ((congrArg (T.mat a a' · _) (B.rep_fst L x)).trans ((L.times ..).coe_act T h ⟨_, _⟩).symm)

theorem toTimes_bijective : Bijective (B.toTimes L T b a) := (LinearEquiv.ofEq _ _ (B.rows_eq L T a b)).bijective

theorem act_fst {x} (h : x ∈ (adm τ X).graded.deg (a' - a)) (m p) :
    ((B.box L T).act (a, b) (a', b) (mapRing (fun _ => (X.fst Y).ring) x) m).1 p = T.act a a' (shift L.spare x) (m.1 p) := by
  have := (B.toTimes L T b).comm a a' x m
  simp only [h, dite_true] at this
  exact congr(($this).1 p).trans (T.coe_times_act L _ h ..)

theorem koszulInexactness_box_fst_le (μ) (x : Tuple X r) : (B.box L T).koszulDefect μ ((x.pull (X.fst Y)).axes τ) (a, b) ≤ card (B.indexEmbedding b).κ * T.koszulDefect μ (x.axes τ) a :=
  ((x.koszulInexactness_comap_digit_pull _ μ (X.fst Y) (·, b) _).symm.trans (homology_congr μ (B.toTimes L T b) fun _ => B.toTimes_bijective L T)).trans_le (T.koszulDefect_times_le μ L _ _)

theorem mat_slices {U V : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] (l) (P : Place Λ' U) (Q : Place Λ' V) (g h f m q) :
    (T.mat g.1 h.1 ((((B.expansion τ X).place g).prod P).mat (L.join l) (((B.expansion τ X).place h).prod Q) fun i => .of fun v w => B.push _ _ (f i v.2 w.2) v.1 w.1) m ⟨·, q⟩) =
      ∑ p, T.mat _ _ (((B.expansion τ X).rep L).mat g h (P.mat l Q f p q)) (m ⟨·, p⟩) := funext fun _ => by
  simp only [mat_apply, Fintype.sum_prod_type_right, Finset.sum_apply, ← Place.expand_mat]; rfl

theorem coe_mat {ι κ : Type} [Fintype ι] {g h} {f : Matrix ι κ _} (e : (adm τ (X.prod Y)).graded.Maps g h f) (m q) :
    ((B.box L T).mat g h f m q).1 = ∑ p, T.mat _ _ (((B.expansion τ X).rep L).mat g h (f p q)) (m p).1 := by
  rw [mat_apply, Submodule.coe_sum]; exact sum_congr rfl fun p _ => Rep.coe_act _ T (e ..) _

end Bases

structure Carries (ρ : Action O (Admissible (τ := τ) (R := k))) (T : (adm τ X).graded.Mod K) where
  op (a : X.G) : Oᵐᵒᵖ →+* Module.End K (T a)
  legs {x} : x ∈ sized Admissible → ∀ a, T.act a a (mapRing (fun _ => algebraMap k X.A) x) = op a (.op (ρ.op x))
  const (a b f t m) : op b t (T.act a b (const f) m) = T.act a b (const f) (op a t m)

namespace Carries
variable {ρ : Action O (Admissible (τ := τ) (R := k))} {T : (adm τ X).graded.Mod K} (o : Carries ρ T)

abbrev value (a : X.G) : Value O K := ⟨T a, o.op a⟩

theorem mat {U V : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] (l) (P : Place Λ U) (Q : Place Λ V) {f} (h : Entries Admissible f) (a) :
    T.mat a a (P.mat l Q fun i => (f i).map (algebraMap k _)) = (o.value a).mat (ρ.mat l P Q f) :=
  congrArg LinearMap.pi (funext fun q => sum_congr rfl fun p _ => by rw [← Place.mat_mapRing, o.legs (P.mat_mem Q h ..)]; rfl)

structure Fibred (B : Bases Λ Y) (l : Λ ↪ Site) (N : (adm τ W).graded.Mod K) (p : Variety.Map W X) (q : Variety.Map W Y) (d : X.G → Y.G → W.G) where
  deg (a b) : d a b = p.deg a + q.deg b
  app (a b) : N (d a b) →ₗ[K] (B.indexEmbedding b).κ → T a
  injective (a b) : Injective (app a b)
  range (a b) : (app a b).range = Sections.top ⟨B, ρ, l⟩ (o.value a) b
  fst {a a' b f} : (adm τ X).deg (a' - a) f → ∀ m, app a' b (N.act _ _ (.const (p.ring <| f ·)) m) = T.act a a' (.const f) ∘ app a b m
  snd {a b b' f} : (adm τ Y).deg (b' - b) f → ∀ m, app a b' (N.act _ _ (.const (q.ring <| f ·)) m) = (o.value a).mat (Sections.mul ⟨B, ρ, l⟩ b b' f) (app a b m)
  map : T.Hom T → N.Hom N
  app_map (φ a b m) : app a b (map φ _ m) = φ a ∘ app a b m

theorem mat_snd (B : Bases Λ Y) (L) (a b b') {f} (h : Admissible f) :
    T.mat a a (((B.expansion τ X).rep L).mat (a, b) (a, b') (.const ((X.snd Y).ring <| f ·))) = (o.value a).mat (Sections.mul ⟨B, ρ, L.legs⟩ b b' f) :=
  (congrArg _ ((B.rep_const ..).trans (congrArg _ (funext fun _ => B.push_snd ..)))).trans (o.mat L.legs _ _ (B.frame.entries_mat h) a)

def once (B : Bases Λ Y) (L) : o.Fibred B L.legs (B.box L T) (X.fst Y) (X.snd Y) Prod.mk where
  deg _ _ := .symm (Prod.ext (add_zero _) (zero_add _))
  app _ _ := Submodule.subtype _
  injective _ _ := Subtype.val_injective
  range a b := (Submodule.range_subtype _).trans <| congrArg (LinearMap.eqLocus · _) <| .trans (by simp only [Pi.one_apply, map_one]; exact congrArg _ (congrArg _ (map_one Legs.const).symm))
    (o.mat_snd B L a b b (Sections.one_mem b).1)
  fst h m := funext fun p => by simpa only [mapRing_const, shift_const] using! B.act_fst L T (const_mem h) m p
  snd {a b b' _} h m := (Rep.coe_act _ T (a := (a, b)) (b := (a, b')) (Graded.cast (a := (X.snd Y).deg (b' - b)) (const_mem (adm_map (X.snd Y) h)) (Prod.ext (sub_self a).symm rfl)) m).trans
    congr($(o.mat_snd B L a b b' h.1) m.1)
  map := B.boxMap L
  app_map _ _ _ _ := rfl

variable (X Y Y') in
abbrev _root_.Arakelov.Digit.lastTwo : Variety.Map ((X.prod Y).prod Y') (Y.prod Y') := ((X.snd Y).comp ((X.prod Y).fst Y')).pair ((X.prod Y).snd Y')

theorem _root_.Arakelov.Digit.lastTwo_deg (b) : (lastTwo X Y Y').deg b = ((0, b.1), b.2) := Prod.ext (add_zero _) (zero_add _)

theorem _root_.Arakelov.Digit.lastTwo_mem {a} {b b' : (Y.prod Y').G} {f} (h : (adm τ (Y.prod Y')).deg (b' - b) f) :
    .const ((lastTwo X Y Y').ring <| f ·) ∈ (adm τ ((X.prod Y).prod Y')).graded.deg (((a, b'.1), b'.2) - ((a, b.1), b.2)) :=
  Graded.cast (a := (lastTwo X Y Y').deg (b' - b)) (const_mem (adm_map _ h)) ((lastTwo_deg _).trans (Prod.ext (Prod.ext (sub_self a).symm rfl) rfl))

theorem _root_.Arakelov.Digit.push_push (B : Bases Λ Y) (B' : Bases Λ' Y') (b b' f v w) :
    B.push b.1 b'.1 (B'.push b.2 b'.2 ((lastTwo X Y Y').ring f) v.2 w.2) v.1 w.1 = algebraMap k _ ((B.frame.prod B'.frame).mat b b' f v w) := by
  refine box_induction (fun x y => ?_) (fun _ _ u v => by simp only [map_add, Matrix.add_apply, u, v]) f
  rw [outer_eq, Frame.prod_mat, show (lastTwo X Y Y').ring (outer Y Y' x y) = outer _ Y' ((X.snd Y).ring x) y from
    (mul_comm (((X.prod Y).fst Y').ring ((X.snd Y).ring x)) _).trans (outer_eq ..), B'.push_outer, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]
  erw [← (X.snd Y).alg.toLinearMap.map_smul, B.push_snd]
  simp [Frame.mat_apply, mul_comm]

theorem twice_mat (B : Bases Λ Y) (B' : Bases Λ' Y') (L : Layout Λ) (L' : Layout Λ') (a) (b b' : (Y.prod Y').G) {f} (h : Admissible f) (m q) :
    ((o.value a).mat (Sections.mul ⟨B.prod B', ρ, L.join L'.legs⟩ b b' f) m ⟨·, q⟩) = ∑ p, T.mat a a (((B.expansion τ X).rep L).mat (a, b.1) (a, b'.1)
      (((B'.expansion τ (X.prod Y)).rep L').mat ((a, b.1), b.2) ((a, b'.1), b'.2) (.const ((lastTwo X Y Y').ring <| f ·)) p q)) (m ⟨·, p⟩) := by
  rw [B'.rep_const]
  refine .trans ?_ (B.mat_slices L T L'.legs ((B'.expansion τ (X.prod Y)).place ((a, b.1), b.2)) ((B'.expansion τ (X.prod Y)).place ((a, b'.1), b'.2)) (a, b.1) (a, b'.1)
    (fun i => B'.push _ _ ((lastTwo X Y Y').ring (f i))) m q)
  have := o.mat (L.join L'.legs) (((B.prod B').indexEmbedding b).place τ) (((B.prod B').indexEmbedding b').place τ) ((B.prod B').frame.entries_mat (a := b) (b := b') h) a
  refine funext fun p => congrFun (LinearMap.congr_fun (this.symm.trans (congrArg (T.mat a a) (Place.mat_congr _ _ (.of_forall fun i => Matrix.ext fun v w => ?_)))) m) (p, q)
  exact (push_push B B' (τ.N i • b) (τ.N i • b') (f i) v w).symm

def twice (B : Bases Λ Y) (B' : Bases Λ' Y') (L L') :
    o.Fibred (B.prod B') (Layout.join L L'.legs) (B'.box L' (B.box L T)) ((X.fst Y).comp ((X.prod Y).fst Y')) (lastTwo X Y Y') fun a b => ((a, b.1), b.2) where
  deg _ _ := by rw [lastTwo_deg]; exact .symm (Prod.ext (Prod.ext (add_zero _) (zero_add _)) (zero_add _))
  app _ _ := ⟨⟨fun m p => (m.1 p.2).1 p.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  injective _ _ _ _ e := Subtype.ext (funext fun q => Subtype.ext (funext fun p => congrFun e (p, q)))
  range a b := by
    have eq := o.twice_mat B B' L L' a b b (Sections.one_mem b).1
    rw [show Legs.const ((lastTwo X Y Y').ring <| (1 : τ → _) ·) = 1 from map_one (Legs.const.comp ((lastTwo X Y Y').ring.compLeft τ))] at eq
    have maps := ((B'.expansion τ (X.prod Y)).rep L').maps (Rep.one_mem ((a, b.1), b.2))
    have key (m : (B'.indexEmbedding b.2).κ → B.box L T (a, b.1)) (q) := (eq (fun p => (m p.2).1 p.1) q).trans (B.coe_mat L T maps m q).symm
    refine le_antisymm (fun _ ⟨m, e⟩ => e ▸ funext fun q => (congrFun (key m.1 q.2) q.1).trans congr(($(m.2) q.2).1 q.1)) fun m h => ?_
    exact ⟨Rep.proj _ _ ((a, b.1), b.2) fun q => ⟨(m ⟨·, q⟩), Set.mem_of_eq_of_mem ((funext fun p => congrFun h (p, q)).symm.trans (eq m q))
      (sum_mem fun p _ => ((B.expansion τ X).rep L).mat_mem T (maps p q) _)⟩, funext fun q => (congrFun (key _ q.2) q.1).symm.trans (congrFun h q)⟩
  fst {a a' b f} h m := funext fun p => by
    have := B'.act_fst L' _ (a := (a, b.1)) (a' := (a', b.1)) (Graded.cast (a := (X.fst Y).deg (a' - a)) (const_mem (adm_map (X.fst Y) h)) (Prod.ext rfl (sub_self _).symm)) m p.2
    rw [mapRing_const, shift_const] at this
    exact congr(($this).1 p.1).trans (congrFun ((o.once B L).fst h _) _)
  snd {a b b' _} h m := funext fun q => congrFun (congr(($(Rep.coe_act _ _ (lastTwo_mem h) m) q.2).1).trans
    ((B.coe_mat L T (Rep.maps _ (lastTwo_mem h)) m.1 q.2).trans (o.twice_mat B B' L L' a b b' h.1 (fun p => (m.1 p.2).1 p.1) q.2).symm)) q.1
  map φ := B'.boxMap L' (B.boxMap L φ)
  app_map _ _ _ _ := rfl

variable {o} in
def Fibred.retract {B : Bases Λ Y} {l N} {p : Variety.Map W X} {q d} (F : o.Fibred B l N p q d) {s : Variety.Map Y Y'} (r : Retract s) :
    o.Fibred (r.bases B) l N p (s.comp q) fun a b => d a (s.deg b) :=
  have eq (a b f) : Sections.mul ⟨r.bases B, ρ, l⟩ a b f = Sections.mul ⟨B, ρ, l⟩ _ _ (s.ring <| f ·) := by
    simpa only [← r.frame_mat] using! r.op_eq ⟨B, ρ, l⟩ a b fun i _ _ => B.frame.mat _ _ (s.ring (f i))
  { deg _ _ := F.deg .., app _ _ := F.app .., injective _ _ := F.injective _ _, fst := F.fst, map := F.map, app_map _ _ _ := F.app_map _ _ _
    range a b := (F.range ..).trans (by simp only [Sections.top, eq, Pi.one_apply, map_one]; rfl)
    snd {a b b' f} h m := (F.snd (b' := s.deg b') (f := (s.ring <| f ·)) (by simpa using adm_map s h) m).trans (congrArg ((o.value a).mat · _) (eq b b' f).symm) }

end Carries
end Digit
end Arakelov
