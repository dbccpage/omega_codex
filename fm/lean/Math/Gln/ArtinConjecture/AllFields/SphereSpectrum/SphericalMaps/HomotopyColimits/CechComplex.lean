import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.HomotopyColimits.StrictKanExtension
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct Classical DirectSum
namespace ArtinAllFields.SphereSpectrum.HomotopyColimitChains
open Ch
open ArtinSoluble.Z.K hiding ExactAt cob
variable {p : ℕ} [Fact p.Prime] {V M N : Type} [AddCommGroup M] [Module (ZMod p) M] [AddCommGroup N] [Module (ZMod p) N]

theorem chase (D δ : N →+ N) (τ : ℕ → N → N) (γ : N →+ M) (D' : M →+ M) (dd : ∀ x, D (D x) = 0) (δδ : ∀ x, δ (δ x) = 0) (c : ∀ x, δ (D x) = D (δ x))
    (γD : ∀ x, γ (D x) = D' (γ x)) (γδ : ∀ x, γ (δ x) = 0) (τ0 : ∀ x, τ 0 x = 0) (τD : ∀ n x, D (τ (n + 1) x) = τ n (D x))
    (τδ : ∀ n x, δ (τ n x) = τ n (δ x)) (top : ∀ x, ∃ n, τ n x = x) (col : ∀ x, D x = 0 → ∃ y, D y = x)
    (row : ∀ x m, δ x = 0 → γ x = 0 → ∃ y, δ y = x ∧ γ y = m) (m) (z : D' m = 0) : ∃ w, D' w = m := by
  have key n : ∀ x, D (δ x) = 0 → D' (γ x) = 0 → ∃ a b, τ n x = δ a + D b := by
    induction n with
    | zero => exact fun x _ _ => ⟨0, 0, by simp [τ0]⟩
    | succ n ih =>
      intro x h k
      obtain ⟨y, h, k⟩ := row (D x) 0 (by rwa [c]) (by rwa [γD])
      obtain ⟨a, b, e⟩ := ih y (by rw [h, dd]) (by simp [k])
      obtain ⟨w, e⟩ := col (τ (n + 1) x - δ b) (by simp [τD, ← h, ← τδ, e, δδ, c])
      exact ⟨b, w, by simp [e]⟩
  obtain ⟨x, h, rfl⟩ := row 0 m (by simp) (by simp)
  obtain ⟨n, k⟩ := top x
  obtain ⟨a, b, e⟩ := key n x (by simp [h]) z
  exact ⟨γ b, by rw [← k, e, map_add, γδ, γD, zero_add]⟩

variable [DifferentialGrading M] [DifferentialGrading N]

def tr (h : IsDifferentialGraded (ZMod p) M) (n : ℤ) : M →+ M := (h.exists_glue fun i => if i < n then .id else 0).choose.toAddMonoidHom

theorem tr_apply (h : IsDifferentialGraded (ZMod p) M) (n : ℤ) {i x} (m : x ∈ DifferentialGrading.X i) : tr h n x = if i < n then x else 0 :=
  ((h.exists_glue fun i => if i < n then .id else 0).choose_spec i x m).trans (by split_ifs <;> rfl)

variable (V) in
structure NonemptyVertexList where
  l : List V
  ne : l ≠ []

instance : Preorder (NonemptyVertexList V) where
  le a b := b.l ⊆ a.l
  le_refl _ := List.Subset.refl _
  le_trans _ _ _ a b := List.Subset.trans b a

variable (X Y : Cx p (NonemptyVertexList V))

def CechDirectSum : Type := ⨁ l, X.M l
instance : AddCommGroup (CechDirectSum X) := inferInstanceAs (AddCommGroup (⨁ l, X.M l))
instance : Module (ZMod p) (CechDirectSum X) := inferInstanceAs (Module (ZMod p) (⨁ l, X.M l))

namespace CechDirectSum
variable {X Y} {A : Type} [AddCommGroup A]
def of (l) : X.M l →+ CechDirectSum X := DirectSum.of X.M l
def out (f : ∀ l, X.M l →+ A) : CechDirectSum X →+ A := DirectSum.toAddMonoid f
@[simp] theorem out_of (f : ∀ l, X.M l →+ A) (l x) : out f (of l x) = f l x := DirectSum.toAddMonoid_of _ _ _

theorem ind {T : CechDirectSum X → Prop} (h : ∀ l x, T (of l x)) (zero : T 0 := by simp only [map_zero])
    (add : ∀ y z, T y → T z → T (y + z) := by intro _ _ a b; simp only [map_add, a, b, add_zero]) : ∀ x, T x :=
  fun x => DirectSum.induction_on (motive := T) x zero h add

theorem ind' {T : CechDirectSum X → Prop} (h : ∀ l n, ∀ x ∈ DifferentialGrading.X n, T (of l x)) (zero : T 0 := by simp only [map_zero])
    (add : ∀ y z, T y → T z → T (y + z) := by intro _ _ a b; simp only [map_add, a, b, add_zero]) : ∀ x, T x :=
  ind (fun l => (X.isDG l).induct (h l) fun _ _ => by rw [map_add]; exact add _ _) zero add

def map (f : ∀ l, X.M l →+ Y.M l) : CechDirectSum X →+ CechDirectSum Y := DirectSum.map f
@[simp] theorem map_of (f : ∀ l, X.M l →+ Y.M l) (l x) : map f (of l x) = of l (f l x) := DirectSum.map_of _ _ _

def face (l : NonemptyVertexList V) (t : List V) : X.M l →+ CechDirectSum X :=
  if h : t ≠ [] ∧ t ⊆ l.l then (of ⟨t, h.1⟩).comp (X.map (homOfLE (y := NonemptyVertexList.mk t h.1) h.2)) else 0

@[simp] theorem face_nil (l) (x : X.M l) : face l [] x = 0 := by simp [face]
theorem face_eq {l t : NonemptyVertexList V} (θ : l ⟶ t) (x) : face l t.l x = of t (X.map θ x) := by rw [face, dif_pos ⟨t.ne, θ.le⟩]; rfl

def δ : CechDirectSum X →+ CechDirectSum X := out fun l => .mk' (fun x => cob (face l · x) l.l) (by simp [cob_add])

theorem δ_of (f : CechDirectSum X →+ A) {l x} (c : List V → A) (z : c [] = 0) (h : ∀ t (θ : l ⟶ t), f (of t (X.map θ x)) = c t.l) :
    f (δ (of l x)) = cob c l.l := by
  rw [δ, out_of, AddMonoidHom.mk'_apply, map_cob]
  refine cob_congr fun t le _ => ?_
  by_cases ne : t = []
  · simp [ne, z]
  · exact (congrArg f (face_eq (homOfLE (y := NonemptyVertexList.mk t ne) le) x)).trans (h _ _)

theorem δδ : ∀ x : CechDirectSum X, δ (δ x) = 0 := ind fun l x =>
  (δ_of δ (cob (face l · x)) rfl fun t θ => δ_of (.id _) _ (face_nil l x) fun t' θ' => by rw [face_eq (θ ≫ θ'), X.map_comp]; rfl).trans cob_cob

theorem δ_map (f : ∀ l, X.M l →+ Y.M l) (nat : ∀ l t (θ : l ⟶ t) x, f t (X.map θ x) = Y.map θ (f l x)) : ∀ x, δ (map f x) = map f (δ x) :=
  ind fun l x => by
    rw [δ_of (map f) (face l · (f l x)) (face_nil _ _) fun t θ => by rw [map_of, nat, face_eq θ], map_of, δ, out_of]; rfl

def D : CechDirectSum X →+ CechDirectSum X := map fun _ => d
def τ (n : ℤ) : CechDirectSum X →+ CechDirectSum X := map fun l => tr (X.isDG l) n
def aug (γ : ∀ l, X.M l →ₗ[ZMod p] M) : CechDirectSum X →+ M := out fun l => if l.l.length = 1 then (γ l).toAddMonoidHom else 0

variable {γ : ∀ l, X.M l →ₗ[ZMod p] M}

theorem aug_of (l x) : aug γ (of l x) = if l.l.length = 1 then γ l x else 0 := by rw [aug, out_of]; split_ifs <;> rfl
theorem DD : ∀ x : CechDirectSum X, D (D x) = 0 := ind fun l x => by simp [D, (X.isDG l).dd]
theorem δD : ∀ x : CechDirectSum X, δ (D x) = D (δ x) := δ_map _ fun _ _ => X.d_map
theorem δτ (n) : ∀ x : CechDirectSum X, δ (τ n x) = τ n (δ x) := δ_map _ fun l t θ => (X.isDG l).induct
  (fun i x m => by rw [tr_apply _ _ m, tr_apply _ _ (FreeDiagramCells.map_mem X θ m)]; split_ifs <;> simp) (by simp +contextual)
theorem Dτ (n) : ∀ x : CechDirectSum X, D (τ n x) = τ (n - 1) (D x) := ind' fun l i x m => by
  by_cases h : i < n <;> simp [D, τ, tr_apply _ _ m, tr_apply _ _ ((X.isDG l).d_mem m), h]
theorem τ0 {n} (h : n ≤ 0) : ∀ x : CechDirectSum X, τ n x = 0 := ind' fun l i x m => by
  by_cases h : i < n
  · simp [show x = 0 by rwa [(X.isDG l).neg i (by omega)] at m]
  · simp [τ, tr_apply _ _ m, h]
theorem τ_top : ∀ x : CechDirectSum X, ∃ k, ∀ n, k < n → τ n x = x := ind' (fun l i x m => ⟨i, fun n h => by simp [τ, tr_apply _ _ m, h]⟩) (by simp)
  fun _ _ ⟨i, a⟩ ⟨j, b⟩ => ⟨max i j, fun n h => by rw [map_add, a n (by omega), b n (by omega)]⟩
theorem aug_D (h : IsCover X γ) : ∀ x, aug γ (D x) = d (aug γ x) := ind fun l x => by
  simp only [D, map_of, aug_of]; split_ifs <;> simp [h.comm]

theorem cob_ite (a : A) (l : List V) : cob (fun t => if t = [] then a else 0) l = if l.length = 1 then a else 0 := by
  cases l <;> simp [cob_cons]

theorem aug_δ (h : IsCover X γ) : ∀ x, aug γ (δ x) = 0 := ind fun l x =>
  (δ_of _ (cob fun t => if t = [] then γ l x else 0) rfl fun t θ => by rw [aug_of, cob_ite, h.nat]).trans cob_cob

variable (γ) in
def Exact : Prop := ∀ x m, δ x = 0 → aug γ x = 0 → ∃ y, δ y = x ∧ aug γ y = m

theorem exact (h : IsCover X γ) {G : Type} (v : G → V) (Ok : G → List V → Prop) (el : G → ∀ l, X.M l)
    (nat : ∀ g l t (θ : l ⟶ t), Ok g l.l → Ok g t.l ∧ X.map θ (el g l) = el g t) (cone : ∀ g l, Ok g l → Ok g (v g :: l))
    (gen : ∀ l {T : X.M l → Prop}, T 0 → (∀ y z, T y → T z → T (y + z)) → (∀ g, Ok g l.l → T (el g l)) → ∀ x, T x)
    (hH : ∀ l, ∃ H : X.M l →ₗ[ZMod p] CechDirectSum X, ∀ g, Ok g l.l → H (el g l) = of ⟨v g :: l.l, List.cons_ne_nil _ _⟩ (el g _))
    (hs : ∃ s : M →ₗ[ZMod p] CechDirectSum X, ∀ g l, Ok g l.l → s (γ l (el g l)) = of ⟨[v g], List.cons_ne_nil _ _⟩ (el g _)) : Exact γ := by
  choose H hH using hH
  obtain ⟨s, hs⟩ := hs
  obtain ⟨c, c0, hc⟩ : ∃ c : G → List V → CechDirectSum X, (∀ g, c g [] = 0) ∧ ∀ g l, of l (el g l) = c g l.l :=
    ⟨fun g t => if h : t = [] then 0 else of ⟨t, h⟩ (el g _), by simp, fun g l => by simp [l.ne]⟩
  have bd g l (k : Ok g l.l) : δ (of l (el g l)) = cob (c g) l.l := δ_of (.id _) _ (c0 g) fun t θ => by rw [(nat g l t θ k).2, hc]; rfl
  let K := out fun l => (H l).toAddMonoidHom
  have hK l x : K (of l x) = H l x := out_of _ _ _
  have key : ∀ x, (δ.comp K + K.comp δ + s.toAddMonoidHom.comp (aug γ)) x = x :=
    ind fun l => gen l (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add, a, b]) fun g k => by
      change δ (K _) + K (δ _) + s (aug γ _) = _
      rw [hK, hH l g k, bd g _ (cone g _ k), δ_of K (fun t => c g (v g :: t) - if t = [] then c g [v g] else 0) (by simp) fun t θ => by
        rw [(nat g l t θ k).2, hK, hH t g (nat g l t θ k).1, hc, if_neg t.ne, sub_zero], cob_sub, cob_ite, aug_of, apply_ite s, hs g l k]
      simp [hc, cob_cons]
  have su : ∀ m, m ∈ δ.ker.map (aug γ) := h.ind (zero_mem _) (fun _ _ => add_mem) fun l =>
    gen l (by rw [map_zero]; exact zero_mem _) (fun _ _ => by rw [map_add]; exact add_mem) fun g k => by
      have θ : l ⟶ ⟨[l.l.head l.ne], List.cons_ne_nil _ _⟩ := homOfLE (show [_] ⊆ l.l by simp)
      obtain ⟨k, e⟩ := nat g _ _ θ k
      exact ⟨_, (bd g _ k).trans (by simp [cob_cons, c0]), by rw [aug_of, ← e, h.nat]; rfl⟩
  intro x m a b
  obtain ⟨y, z : δ y = 0, e⟩ := su (m - aug γ (K x))
  exact ⟨y + K x, by simpa [a, b, z] using key x, by simp [e]⟩

theorem exact_free (h : IsColim X γ) (fr : X.Free) : Exact γ := by
  obtain ⟨B, o, x, bs⟩ := fr
  obtain ⟨el, e⟩ : ∃ el : B → ∀ l, X.M l, ∀ b l (θ : o b ⟶ l), el b l = X.map θ (x b) :=
    ⟨fun b l => if h : o b ≤ l then X.map h.hom (x b) else 0, fun b l θ => dif_pos θ.le⟩
  refine exact h.1 (fun b => (o b).l.head (o b).ne) (fun b l => l ⊆ (o b).l) el
    (fun b l t θ k => ⟨List.Subset.trans θ.le k, by rw [e b l (homOfLE k), ← X.map_comp, ← e]⟩) (by simp)
    (fun l T z a k => FreeDiagramCells.induct bs z a fun b θ => e b l θ ▸ k b θ.le)
    (fun l => (constr bs l fun t => of ⟨(o t.1).l.head (o t.1).ne :: l.l, List.cons_ne_nil _ _⟩ (el t.1 _)).imp fun H a b k => by
      rw [e b l (homOfLE k), a]) ?_
  obtain ⟨H, nat, a⟩ := FreeDiagramCells.extend bs (.const _ (CechDirectSum X)) fun b => of ⟨[(o b).l.head (o b).ne], List.cons_ne_nil _ _⟩ (el b _)
  exact (h.desc H nat).imp fun s hs b l k => by rw [hs, e b l (homOfLE k), nat, a]; rfl

theorem cone_exact (ε : ∀ l, X.M l →+ Y.M l) (h : ∀ l x y, d x = 0 → ε l x - d y = 0 → ∃ a b, d a = x ∧ ε l a - d b = y) (x : ⨁ l, X.M l)
    (y : ⨁ l, Y.M l) (hx : D (X := X) x = 0) (hy : map ε x - D y = 0) : ∃ a b, D a = x ∧ map ε a - D b = y := by
  choose a b ha hb using fun l => h l (x l) (y l) (congrArg (fun z : ⨁ l, X.M l => z l) hx) (congrArg (fun z : ⨁ l, Y.M l => z l) hy)
  have sum {X : Cx p (NonemptyVertexList V)} (x : ⨁ l, X.M l) {s} (h : x.support ⊆ s) : ∑ l ∈ s, of l (x l) = x :=
    (Finset.sum_subset (f := fun l => of l (x l)) h (by simp +contextual)).symm.trans (DirectSum.sum_support_of x)
  refine ⟨∑ l ∈ x.support ∪ y.support, of l (a l), ∑ l ∈ x.support ∪ y.support, of l (b l), ?_⟩
  simp only [D, map_sum, map_of, ← Finset.sum_sub_distrib, ← map_sub, ha, hb]
  exact ⟨sum x Finset.subset_union_left, sum y Finset.subset_union_right⟩

theorem Exact.ho (ex : Exact γ) (cv : IsCover X γ) : IsHocolim X γ := by
  intro R N _ _ _ γ' h co hh e
  let ε l : R.P.M l →+ X.M l := .mk' (R.ε l) (R.isMap.add l)
  have εδ := δ_map ε fun _ _ => R.isMap.nat
  have εD : ∀ x, D (map ε x) = map ε (D x) := ind fun l x => by simp only [D, map_of]; exact congrArg _ (R.isMap.comm l x)
  have ετ n : ∀ x, map ε (τ n x) = τ n (map ε x) := ind' fun l i x m => by
    by_cases h : i < n <;> simp [τ, tr_apply _ _ m, tr_apply _ _ (show ε l x ∈ _ from R.isMap.deg l m), h]
  have εγ : ∀ x, aug γ (map ε x) = h (aug γ' x) := ind fun l x => by simp only [map_of, aug_of]; split_ifs <;> simp [e, ε]
  refine (IsQuasiIsomorphism.iff_cone hh).2 (chase (N := CechDirectSum R.P × CechDirectSum X) (.mk' (fun z => (D z.1, map ε z.1 - D z.2)) fun _ _ => by simp; abel) (δ.prodMap δ)
    (fun n z => (τ (n - 1) z.1, τ n z.2)) ((aug γ').prodMap (aug γ)) _ (by simp [DD, εD]) (by simp [δδ]) (by simp [δD, εδ])
    (by simp [IsQuasiIsomorphism.cone, aug_D cv, aug_D co.1, εγ]) (by simp [aug_δ cv, aug_δ co.1]) (by simp [τ0]) (by simp [Dτ, ετ]) (by simp [δτ])
    (fun z => ?_) (fun z k => ?_) fun z m a b => ?_)
  · obtain ⟨i, a⟩ := τ_top z.1
    obtain ⟨j, b⟩ := τ_top z.2
    exact ⟨i.toNat + j.toNat + 2, Prod.ext (a _ (by omega)) (b _ (by omega))⟩
  · obtain ⟨a, b, h, k⟩ := cone_exact ε (fun l x y a b =>
      let ⟨w, k⟩ := (IsQuasiIsomorphism.iff_cone (R.isMap.isHom l)).1 (R.qis l) (x, y) (Prod.ext a b); ⟨w.1, w.2, Prod.mk.inj k⟩)
      z.1 z.2 congr($(k).1) congr($(k).2)
    exact ⟨(a, b), Prod.ext h k⟩
  · obtain ⟨x, h, k⟩ := exact_free co R.free z.1 m.1 congr($(a).1) congr($(b).1)
    obtain ⟨y, h', k'⟩ := ex z.2 m.2 congr($(a).2) congr($(b).2)
    exact ⟨(x, y), Prod.ext h h', Prod.ext k k'⟩

end CechDirectSum
end ArtinAllFields.SphereSpectrum.HomotopyColimitChains
