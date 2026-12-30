import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Jets
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Division

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open RamanujanBound Variety Filter
variable {k : Type} [Field k] [IsAlgClosed k] [hp : Fact (ringChar k).Prime] {X : Variety k} [X.Projective]
  {Γ : Type} [Group Γ] {C : X.Covering Γ} {S S₂ : Set X.Point} {g : X.G} {f : Γ → Jets X} {T U : C.Piece} {x : X.Point} {γ : Γ} {n : ℕ}
open Covering

def Linked (S S₂ : Set X.Point) : Prop := ∀ p : X.Point → Prop, (∀ y ∈ S ∩ S₂, IsMax y → p y) →
  (∀ x ∈ S, ∀ y ≥ x, ∀ z ≥ x, IsMax y → p y → p z) → ∀ y ∈ S, IsMax y → p y

def Extends (S S₂ : Set X.Point) : Prop := ∀ g f, IsFormal (S ∩ S₂) g f → ∃ f', IsFormal S g f' ∧ Same (S ∩ S₂) f' f

theorem Linked.same (h : Linked S S₂) (nice : Nice S) {f f' : Jets X} (p : IsFormal S g f) (q : IsFormal S g f') (e : Same (S ∩ S₂) f f') : Same S f f' :=
  .of_max <| h _ (fun _ m _ => e.at m) fun _ m _ l _ l' max e =>
    have sub : Set.Ici _ ⊆ S := fun _ => Point.mem_of_isClosed nice.1 m
    ((p.mono sub).identity (q.mono sub) (nice.Ici m) l max e).at l'

variable (C S₂) in
structure NestedBallCover where
  balls : Set C.Piece
  cover : ∀ x ∈ C.Z, ∀ γ, ∃ P ∈ balls, (x, γ) ∈ P.pts
  linked : ∀ P ∈ balls, Linked P.base S₂
  large : ∀ P ∈ balls, ∃ T : C.Piece, Extends T.base S₂ ∧ ∀ Q ∈ balls, ∀ p ∈ P.pts, p ∈ Q.pts → Q ≤ T

variable (C S g f) in
def Lifted : Prop := ∀ x ∈ S, ∀ γ, IsFormal (.Ici x) g fun v => f (γ * C.move x v.pt) v

variable (T f) in
def onPiece : Jets X := fun v => f (Classical.epsilon fun γ => (v.pt, γ) ∈ T.pts) v

theorem onPiece_eq {v : X.Coords k} (h : (v.pt, γ) ∈ T.pts) : onPiece f T v = f γ v :=
  congrArg (f · v) (T.unique (Classical.epsilon_spec (p := fun γ => (v.pt, γ) ∈ T.pts) ⟨γ, h⟩) h)

theorem Lifted.on (h : Lifted C S g f) (nice : Nice S) (T : C.Piece) : IsFormal (T.base ∩ S) g (onPiece f T) :=
  .of_components (nice.mono (T.closed.inter nice.1) Set.inter_subset_right) fun x ⟨⟨γ, m⟩, z⟩ => (h x z γ).same (.of_eq fun _ l => onPiece_eq (T.spec m l))

theorem Lifted.base (h : Lifted C C.Z g f) (nice : Nice C.Z) (T : C.Piece) : IsFormal T.base g (onPiece f T) :=
  (h.on nice T).mono (Set.subset_inter le_rfl T.base_subset)

theorem NestedBallCover.extend (H : NestedBallCover C S₂) (nice : Nice C.Z) (nice₂ : Nice S₂) (sub : S₂ ⊆ C.Z) (h : Lifted C S₂ g f) :
    ∃ f', Lifted C C.Z g f' ∧ ∀ γ, Same S₂ (f' γ) (f γ) := by
  have : Nonempty C.Piece := ⟨⊥⟩
  choose! P ball mem using H.cover
  have this (P) (m : P ∈ H.balls) : ∃ F, ∀ Q ∈ H.balls, ∀ p ∈ P.pts, p ∈ Q.pts → IsFormal Q.base g F ∧ Same (Q.base ∩ S₂) F (onPiece f Q) := by
    obtain ⟨T, ext, le⟩ := H.large P m
    obtain ⟨F, a, b⟩ := ext _ _ (h.on nice₂ T)
    refine ⟨F, fun Q m p i j => ?_⟩
    replace le := le Q m p i j
    exact ⟨a.mono (Piece.base_mono le), (b.mono (by gcongr)).trans (.of_eq fun v ⟨⟨γ, m⟩, _⟩ => (onPiece_eq (le m)).trans (onPiece_eq m).symm)⟩
  choose! F good using this
  have self (x z γ) := good _ (ball x z γ) _ (ball x z γ) _ (mem x z γ) (mem x z γ)
  refine ⟨fun γ v => F (P v.pt γ) v, fun x z γ => ((self x z γ).1.mono fun _ l => ⟨_, Piece.spec _ (mem x z γ) l⟩).same fun n v l => ?_, fun γ n v z => ?_⟩
  · have z' := mem_zeros_of_le z l
    obtain ⟨a, b⟩ := self _ z' (γ * C.move x v.pt)
    obtain ⟨c, d⟩ := good _ (ball x z γ) _ (ball _ z' _) _ (Piece.spec _ (mem x z γ) l) (mem _ z' _)
    exact (H.linked _ (ball _ z' _)).same (nice.mono (Piece.closed _) (Piece.base_subset _)) a c (b.trans d.symm) n v ⟨_, mem _ z' _⟩
  · simpa only [Pi.sub_apply, onPiece_eq (mem _ (sub z) γ)] using (self _ (sub z) γ).2 n v ⟨⟨_, mem _ (sub z) γ⟩, z⟩

theorem NestedBallCover.weakLefschetz_of_nestedBallCover {I : Ideal X.A} [X.Homog I] (H : NestedBallCover C (X.zeros I)) (nice : Nice C.Z) (rad : X.vanishing C.Z = C.I)
    (rad₂ : X.vanishing (X.zeros I) = I) (le : C.I ≤ I) (lef : X.WeakLefschetz₃ C.I) : X.WeakLefschetz₃ I := by
  have nice₂ := nice.mono (isClosed_zeros I) (zeros_anti le)
  refine ⟨?_, fun g x z => (lef.out g x (le.trans z)).imp fun s => And.imp_right fun rat F hF => ?_⟩
  · obtain ⟨x, z⟩ := lef.nonempty
    obtain ⟨y, l, max⟩ := x.exists_isMax
    obtain ⟨P, ball, m⟩ := H.cover y (mem_zeros_of_le z l) 1
    exact H.linked P ball (fun _ => (X.zeros I).Nonempty) (fun y m _ => ⟨y, m.2⟩) (by simp +contextual) y ⟨_, m⟩ max
  choose N deep using exists_pow_le_thick I
  choose! f lim using fun (v : X.Coords k) (z : v.pt ∈ X.zeros I) => exists_limit (v := v) (fun n => X.Approx F (N n))
    (fun n => exists_approx F _ _) fun n n' a b m m' l p q => error_of_near z <| by
    obtain h | h := le_total (N n) (N n')
    · exact Point.near_mono (by simpa using deep n) (p.compat (q.mono h) _)
    · exact Point.near_mono (by simpa using (deep n').trans (thick_anti l)) ((p.mono h).compat q _)
  have near {n a m} (h : X.Approx F (N n) a m) : Near (X.zeros I) f n a m := fun v z => lim v z _ _ _ h
  have formal : IsFormal (X.zeros I) g f := fun n x => have ⟨s, a, m, b, c⟩ := Mod.exists_approx hF (N n) x; ⟨s, a, m, b, near c⟩
  obtain ⟨f', L, same⟩ := H.extend (f := fun _ => f) nice nice₂ (zeros_anti le) fun _ z _ => formal.mono fun _ => mem_zeros_of_le z
  have inv (δ) : Same C.Z (f' 1) (f' δ) := fun n v z => by
    obtain ⟨P, ball, m⟩ := H.cover _ z 1
    simpa only [Pi.sub_apply, onPiece_eq m, mul_one] using (H.linked P ball).same (nice.mono P.closed P.base_subset) (L.base nice P)
      (Lifted.base (f := fun γ => f' (δ * γ)) (fun x z γ => by simpa only [mul_assoc] using L x z (δ * γ)) nice P)
      (fun n v z => (same _).trans (same _).symm n v z.2) n v ⟨_, m⟩
  have all : IsFormal C.Z g (f' 1) := .of_components nice fun x z => (L x z 1).same fun n v l => inv _ n v (mem_zeros_of_le z l)
  obtain ⟨F', hF', approx⟩ := all.exists_formal nice rad
  refine (rat F' hF').imp fun (r : X.A) e => sub_eq_zero.1 (formal_eq_zero_of_near fun n y _ => ?_)
  obtain ⟨⟨a, ha, m, p⟩, b, hb, m', -, q⟩ := And.intro (exists_approx (M := X.A) F (n + N n) y) (all n y)
  refine ⟨a, ha, _, Point.near_of_smul hb ?_, ((p.mono le_self_add).smul s.val).sub (approx_toFormal r n _)⟩
  have i := Point.near_mono (T := I ^ n • ⊤) (by gcongr) ((smul_eq_toFormal.1 e n).compat (approx _ _ _ q) y)
  have j := Point.near_mono (T := I ^ n • ⊤) (by simpa [rad₂] using thick_le_pow)
    (nice₂.near (((near (p.mono le_add_self)).same (same 1)).compat (q.mono (zeros_anti le))) y)
  convert sub_mem (Submodule.smul_mem _ s.val j) (Submodule.smul_mem _ a.val i) using 1
  simp only [smul_eq_mul]; ring

open Symbols

variable (C) in
def Expands (φ : C.Germs X.A) (f : Γ → Jets X) : Prop :=
  ∀ (q : Spot C) n, ∃ s : X.Form, s.val ∉ q.pt.ideal ∧ ∃ m, s.val • φ - C.toGerms m ∈ q.near n ∧ Near {q.pt} (f q.sheet) n s.val m

theorem exists_jets {φ} (h : φ ∈ C.formal X.O g) : ∃ f, Lifted C C.Z g f ∧ Expands C φ f := by
  let R (y : X.Point) (γ n) (a m : X.A) := ∀ N, (a • φ - C.toGerms m) y N γ ∈ (thick y.ideal n • ⊤ : Submodule X.A _)
  have cover (x) (z : x ∈ C.Z) (γ n) (y : X.Point) : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ m ∈ X.deg (s.deg + g), ∀ y ≥ x, R y (γ * C.move x y) n s.val m := by
    obtain ⟨s, ne, m, d, v⟩ := exists_numerator_at (T := C.closure x z γ) (J := thick x.ideal n) (M := X.O) flatOn_of_flat
      (by simp [zeros_thick, zeros_ideal]) h y
    exact ⟨s, ne, m, add_comm g _ ▸ d, fun y l N => Submodule.smul_mono_left (thick_mono l) (mem_vanish.1 v y _ ⟨l, rfl⟩ N)⟩
  have self (x) (z : x ∈ C.Z) (γ n) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, R x γ n s.val m :=
    have ⟨s, a, m, _, c⟩ := cover x z γ n x; ⟨s, a, m, by simpa only [C.move_self z, mul_one] using c x le_rfl⟩
  choose! f lim using fun γ (v : X.Coords k) (z : v.pt ∈ C.Z) => exists_limit (R v.pt γ) (self _ z γ) fun n n' a b m m' l p q => by
    obtain ⟨N, le⟩ := exists_pow_le_thick C.I n
    refine error_of_near (J := v.pt.ideal) (le_refl v.pt.ideal) (Point.near_mono (Ideal.mul_le_inf.trans (inf_le_left.trans (sup_le (le.trans (thick_mono z)) le_rfl)))
      (Point.one_tmul_mem.1 ?_))
    convert sub_mem (Submodule.smul_mem _ a (Submodule.smul_mono_left (thick_anti l) (q N))) (Submodule.smul_mem _ b (p N)) using 1
    simp only [← smul_eq_mul, TensorProduct.tmul_sub, TensorProduct.tmul_smul, Pi.sub_apply, Pi.smul_apply, toGerms_apply]; module
  exact ⟨f, fun x z γ n y => have ⟨s, a, m, b, c⟩ := cover x z γ n y; ⟨s, a, m, b, fun v l => lim _ v (mem_zeros_of_le z l) _ _ _ (c _ l)⟩,
    fun q n => have ⟨s, a, m, c⟩ := self _ q.mem q.sheet n
    ⟨s, a, m, mem_near.2 fun N => Submodule.smul_mono_left thick_le_pow (c N), fun v (e : _ = _) => lim _ v (e ▸ q.mem) _ _ _ (e ▸ c)⟩⟩

theorem near_of_around (nice : Nice C.Z) (rad : X.vanishing C.Z = C.I) (h : T.Around x γ) {m} (z : ∀ v : X.Coords k, v.pt ∈ T.base → m ∈ error v n) :
    m ∈ x.near (C.I ^ n • ⊤) := by
  obtain ⟨J, _, sub, -, t, ht, le⟩ := h.exists_ideal 1
  refine Point.near_of_smul (s := t ^ ringChar k ^ n) (mt (x.isPrime.mem_of_pow_mem _) ht)
    (Point.near_mono (by simpa [rad] using thick_le_pow) (nice.near (n := n) (fun v mem => ?_) x))
  by_cases e : v.eval t.val = 0
  · exact Ideal.mul_mem_right _ _ (pow_mem_thick e n)
  · exact Ideal.mul_mem_left _ _ (z v (sub (v.mem_zeros.2 fun a m => by simpa [e] using v.mem_zeros.1 mem _ ((pow_one C.I).le (le a m)))))

theorem Lifted.exists_germs [small : C.Small] (h : Lifted C C.Z g f) (nice : Nice C.Z) (rad : X.vanishing C.Z = C.I) :
    ∃ φ ∈ C.formal X.O g, Expands C φ f := by
  choose T around using small.out
  choose s ne m deg near using fun x n γ => h.base nice (T x γ) n x
  choose c e using fun x n γ => exists_quotient (C.I ^ n) (ne x n γ) (m x n γ)
  let φ : C.Germs X.A := fun x n γ => c x n γ ⊗ₜ 1
  have eq (x n γ) : (s x n γ).val • φ x n γ = 1 ⊗ₜ m x n γ := by
    rw [TensorProduct.smul_tmul', e, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  clear_value φ
  have mem : φ ∈ C.formal X.O g := fun y n γ => ⟨_, ne y n γ, _, add_comm _ g ▸ deg y n γ, fun x _ l i le δ e => by
    rw [← Point.germ_cancel (ne x i δ), Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_comm, eq, toGerms_apply, ← TensorProduct.tmul_smul,
      ← TensorProduct.tmul_smul, ← sub_eq_zero, ← TensorProduct.tmul_sub]
    have both : (T x δ ⊓ T y γ).Around x δ := fun u z a ε b => ⟨around x δ u z a ε b, Piece.Around.of_le (by rw [e]; exact around y γ) l u z a ε b⟩
    refine Point.one_tmul_eq_zero.2 (near_of_around nice rad both (((near x i δ).mono (Piece.base_mono inf_le_left)).compat ?_))
    exact (((near y n γ).of_le le).mono (Piece.base_mono inf_le_right)).same (.of_eq fun v ⟨_, a, b⟩ => (onPiece_eq a).trans (onPiece_eq b).symm)⟩
  refine ⟨φ, mem, fun q n => ⟨_, ne q.pt n q.sheet, m q.pt n q.sheet,
    mem_near_of_germ (M := X.O) (sub_mem (smul_mem_formal (Form.mem _) mem rfl) (toGerms_mem (M := X.O) (deg ..))) (by simp [eq]), ?_⟩⟩
  have := (around q.pt q.sheet).mem q.mem
  exact ((near q.pt n q.sheet).mono (Set.singleton_subset_iff.2 (Piece.mem_base.2 ⟨_, this⟩))).same (.of_eq fun v (e : _ = _) => (onPiece_eq (by rwa [e])).symm)

end ArthurParameters.Carrier.Extend
