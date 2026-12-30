import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.OrientedSpheres
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {V W M : Type} [AddCommGroup M] {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)]
  {B : I → Type} [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)]
open ArtinSoluble.Z.K hiding ExactAt cob

variable (J V) in
structure Act where
  act : ∀ {i j : J}, (i ⟶ j) → V → V
  act_id : ∀ j x, act (𝟙 j) x = x
  act_comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k) x, act (φ ≫ ψ) x = act ψ (act φ x)

namespace Act

variable (J V) in
@[simps] def triv : Act J V := ⟨fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simps] def smul (G V : Type) [Monoid G] [MulAction G V] : Act (SingleObj G) V :=
  ⟨fun (g : G) x => g • x, fun _ => one_smul G, fun (g h : G) => mul_smul h g⟩

@[simps] def comap (T : Act J V) (u : I ⥤ J) : Act I V := ⟨fun φ => T.act (u.map φ), by simp [T.act_id], by simp [T.act_comp]⟩

@[simps] def prod (T : Act J V) (U : Act J W) : Act J (V × W) := ⟨fun φ => Prod.map (T.act φ) (U.act φ), by simp [act_id], by simp [act_comp]⟩

@[simp] theorem list_id (T : Act J V) (j) (s : List V) : s.map (T.act (𝟙 j)) = s := List.map_id'' (T.act_id j) s

theorem list_comp (T : Act J V) {i j k} (φ : i ⟶ j) (ψ : j ⟶ k) (s : List V) : s.map (T.act (φ ≫ ψ)) = (s.map (T.act φ)).map (T.act ψ) := by
  simp [T.act_comp]

end Act

variable (p V A) in
structure Fam extends Act J V, MeanDiagram p A where
  sub : ∀ j, List V → AddSubgroup (A j)
  null : ∀ j, List V → AddSubgroup (A j)
  sub_anti : ∀ j ⦃t s⦄, t ≠ [] → t ⊆ s → sub j s ≤ sub j t
  null_anti : ∀ j ⦃t s⦄, t ≠ [] → t ⊆ s → null j s ≤ null j t
  sub_act : ∀ {i j} (φ : i ⟶ j) s, s ≠ [] → ∀ a ∈ sub i s, map φ a ∈ sub j (s.map (act φ))
  null_act : ∀ {i j} (φ : i ⟶ j) s, s ≠ [] → ∀ a ∈ sub i s, a ∈ null i s → map φ a ∈ null j (s.map (act φ))
  pair : ∀ j s, s ≠ [] → MeanPair p (sub j s : Set (A j)) (null j s)

namespace Fam

@[simps toAct toMeanDiagram sub null] def bar (T : Act J V) (X : MeanDiagram p A) : Fam p V A :=
  ⟨T, X, fun _ _ => ⊤, fun _ _ => ⊥, by simp, by simp, by simp, by simp, fun _ _ _ => .bot ⟨fun _ _ => trivial⟩ fun _ _ => .rfl⟩

variable (F : Fam p V A)

@[simps toAct toMeanDiagram sub null] def comap (u : I ⥤ J) : Fam p V fun i => A (u.obj i) :=
  ⟨F.toAct.comap u, F.toMeanDiagram.comap u, fun _ => F.sub _, fun _ => F.null _, fun _ => F.sub_anti _, fun _ => F.null_anti _,
    fun _ => F.sub_act _, fun _ => F.null_act _, fun _ => F.pair _⟩

structure Hom (E : Fam p W B) (F : Fam p V A) (w : I ⥤ J) (π : W → V) (f : ∀ i, List W → B i → A (w.obj i)) : Prop where
  act : ∀ {i j} (φ : i ⟶ j) x, π (E.act φ x) = F.act (w.map φ) (π x)
  sub : ∀ i s, s ≠ [] → ∀ a ∈ E.sub i s, f i s a ∈ F.sub _ (s.map π)
  null : ∀ i s, s ≠ [] → ∀ a ∈ E.sub i s, a ∈ E.null i s → f i s a ∈ F.null _ (s.map π)
  add : ∀ i s, s ≠ [] → ∀ a ∈ E.sub i s, ∀ b ∈ E.sub i s, f i s (a + b) - (f i s a + f i s b) ∈ F.null _ (s.map π)
  face : ∀ i t s, t ≠ [] → t ⊆ s → ∀ a ∈ E.sub i s, f i t a - f i s a ∈ F.null _ (t.map π)
  nat : ∀ {i j} (φ : i ⟶ j) s, s ≠ [] → ∀ a ∈ E.sub i s,
    f j (s.map (E.act φ)) (E.map φ a) - F.map (w.map φ) (f i s a) ∈ F.null _ ((s.map (E.act φ)).map π)
  mean : ∀ i s, s ≠ [] → ∀ v : Fin p → B i, (∀ k, v k ∈ E.sub i s) → f i s (mean v) - mean (fun k => f i s (v k)) ∈ F.null _ (s.map π)

theorem Hom.strict {E : Fam p W B} {F : Fam p V A} {w : I ⥤ J} {π : W → V} (f : ∀ i, B i → A (w.obj i))
    (act : ∀ {i j} (φ : i ⟶ j) x, π (E.act φ x) = F.act (w.map φ) (π x)) (sub : ∀ i s, s ≠ [] → ∀ a ∈ E.sub i s, f i a ∈ F.sub _ (s.map π))
    (null : ∀ i s, s ≠ [] → ∀ a ∈ E.sub i s, a ∈ E.null i s → f i a ∈ F.null _ (s.map π)) (add : ∀ i a b, f i (a + b) = f i a + f i b)
    (nat : ∀ {i j} (φ : i ⟶ j) a, f j (E.map φ a) = F.map (w.map φ) (f i a)) (mean : ∀ i, IsMean p (f i)) : E.Hom F w π fun i _ => f i :=
  ⟨act, sub, null, by simp [add], by simp, by simp [nat], fun i _ _ v _ => by simp [mean i v]⟩

structure IsCo (j : J) (η : List V → A j → M) : Prop where
  nil : ∀ a, η [] a = 0
  add : ∀ s, s ≠ [] → ∀ a ∈ F.sub j s, ∀ b ∈ F.sub j s, η s (a + b) = η s a + η s b
  null : ∀ s, s ≠ [] → ∀ a ∈ F.sub j s, a ∈ F.null j s → η s a = 0

structure IsCochain {C : J → Type} [∀ j, AddCommGroup (C j)] (X : Dg C) (n : ℕ) (c : ∀ j, List V → A j → C j) : Prop where
  add : ∀ j s, s.length = n + 1 → ∀ a ∈ F.sub j s, ∀ b ∈ F.sub j s, c j s (a + b) = c j s a + c j s b
  null : ∀ j s, s.length = n + 1 → ∀ a ∈ F.sub j s, a ∈ F.null j s → c j s a = 0
  nat : ∀ {i j} (φ : i ⟶ j) s, s.length = n + 1 → ∀ a ∈ F.sub i s, c j (s.map (F.act φ)) (F.map φ a) = X.map φ (c i s a)

structure IsCocycle {C : J → Type} [∀ j, AddCommGroup (C j)] (X : Dg C) (n : ℕ) (c : ∀ j, List V → A j → C j) : Prop
    extends F.IsCochain X n c where
  closed : ∀ j s, s.length = n + 2 → ∀ a ∈ F.sub j s, cob (c j · a) s = 0

variable [∀ j, Module (ZMod p) (A j)]

def sys (j : J) : Sys (ZMod p) Unit V (A j) :=
  ⟨fun _ x => x, fun _ a => a, fun s => AddSubgroup.toZModSubmodule p (F.sub j s), fun s => AddSubgroup.toZModSubmodule p (F.null j s)⟩

theorem valid (j) : (F.sys j).Valid :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => LinearMap.id.isLinear, fun _ => rfl, fun _ _ _ => rfl, F.sub_anti j, F.null_anti j,
    by simp [sys], by simp [sys]⟩

protected abbrev FamilyChains (j : J) : Type := (F.sys j).Ch

abbrev of (j : J) (s : List V) (a : A j) : F.FamilyChains j := (F.sys j).of s a

theorem isCo_of (j) : F.IsCo j (F.of j) := ⟨fun _ => Sys.of_nil, fun s _ => ((F.sys j).isCo_of.lin s).add, fun _ _ _ _ h => Sys.of_null h⟩

variable {F} {j : J} {s : List V} {a b : A j}

theorem of_add (ha : a ∈ F.sub j s) (hb : b ∈ F.sub j s) : F.of j s (a + b) = F.of j s a + F.of j s b := ((F.sys j).isCo_of.lin s).add a ha b hb

theorem of_null (h : a ∈ F.null j s) : F.of j s a = 0 := Sys.of_null h

theorem of_eq (ha : a ∈ F.sub j s) (hb : b ∈ F.sub j s) (h : a - b ∈ F.null j s) : F.of j s a = F.of j s b := by
  rw [← sub_add_cancel a b, of_add (sub_mem ha hb) hb, of_null h, zero_add]

theorem d_of (ha : a ∈ F.sub j s) : d (F.of j s a) = cob (F.of j · a) s := (F.valid j).d_of ha

@[elab_as_elim] theorem ind {P : F.FamilyChains j → Prop} (zero : P 0) (of : ∀ s, s ≠ [] → ∀ a ∈ F.sub j s, P (F.of j s a))
    (add : ∀ x y, P x → P y → P (x + y)) (x : F.FamilyChains j) : P x :=
  Sys.Ch.ind (fun s a m => by by_cases h : s = []; exacts [by simpa [h], of s h a m]) add x

theorem ext (f g : F.FamilyChains j → M) (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ s, s ≠ [] → ∀ a ∈ F.sub j s, f (F.of j s a) = g (F.of j s a)) : ∀ x, f x = g x :=
  ind ((AddMonoidHom.mk' f hf).map_zero.trans (AddMonoidHom.mk' g hg).map_zero.symm) h (by simp +contextual [hf, hg])

variable [Fact p.Prime]

theorem _root_.ArtinAllFields.SphereSpectrum.linOn_of_add {N : Type} [AddCommGroup N] [Module (ZMod p) N] [Module (ZMod p) M] {S : Submodule (ZMod p) N} {f : N → M}
    (h : ∀ a ∈ S, ∀ b ∈ S, f (a + b) = f a + f b) : LinOn S f :=
  ⟨h, fun r a m => ZMod.map_smul (AddMonoidHom.mk' (fun a : S => f a) fun a b => h _ a.2 _ b.2) r ⟨a, m⟩⟩

theorem IsCo.sys [Module (ZMod p) M] {η : List V → A j → M} (h : F.IsCo j η) : (F.sys j).IsCo η := by
  refine ⟨h.nil, fun s => linOn_of_add ?_, fun s => ?_, by simp [Fam.sys]⟩ <;> by_cases e : s = []
  exacts [by simp [e, h.nil], h.add s e, by simp [e, h.nil], h.null s e]

theorem IsCo.desc_of [Module (ZMod p) M] {η : List V → A j → M} (h : F.IsCo j η) (m : a ∈ F.sub j s) : (F.sys j).desc η (F.of j s a) = η s a :=
  h.sys.desc_of m

variable (F) in
def push {i j : J} (φ : i ⟶ j) : F.FamilyChains i →+ F.FamilyChains j := ((F.sys i).map (F.sys j) (F.act φ) (F.map φ)).toAddMonoidHom

theorem isMap_sys {i j : J} (φ : i ⟶ j) : (F.sys i).IsMap (F.sys j) id (F.act φ) (F.map φ) :=
  ⟨fun _ _ => rfl, fun _ _ => linOn_of_add (by simp), fun _ _ _ _ _ => rfl, F.sub_act φ, F.null_act φ⟩

theorem push_of {k} (φ : j ⟶ k) (m : a ∈ F.sub j s) : F.push φ (F.of j s a) = F.of k (s.map (F.act φ)) (F.map φ a) := (isMap_sys φ).map_of m

variable (F) in
abbrev cx : Cx p J where
  M := F.FamilyChains
  isDG j := (F.valid j).isDifferentialGraded₂
  map := F.push
  isHom φ := (isMap_sys φ).isHom (F.valid _) (F.valid _)
  map_id j := ext _ _ (by simp) (by simp) fun s _ a m => by rw [push_of _ m, F.list_id, F.map_id]
  map_comp φ ψ := ext _ _ (by simp) (by simp) fun s n a m => by
    rw [push_of _ m, push_of _ m, push_of _ (F.sub_act φ s n a m), F.list_comp, F.map_comp]

section
variable (F) (u : J ⥤ K) (Y : Cx p K) (e : ℤ) (η : ∀ j, List V → A j → Y.M (u.obj j))

structure NatCo : Prop where
  co : ∀ j, F.IsCo j (η j)
  deg : ∀ j s, s ≠ [] → ∀ a ∈ F.sub j s, η j s a ∈ DifferentialGrading.X (s.length - 1 + e)
  nat : ∀ {i j} (φ : i ⟶ j) s, s ≠ [] → ∀ a ∈ F.sub i s, η j (s.map (F.act φ)) (F.map φ a) = Y.map (u.map φ) (η i s a)

structure MapCo : Prop extends F.NatCo u Y e η where
  closed : ∀ j s, s ≠ [] → ∀ a ∈ F.sub j s, d (η j s a) = cob (η j · a) s

variable {F u Y e η}

theorem NatCo.isNat (h : F.NatCo u Y e η) : IsNat u F.cx Y e fun j => (F.sys j).desc (η j) := by
  refine ⟨fun _ => map_add _, fun j n x => Sys.mem_of_deg _ fun s a m l => ?_, fun φ => ext _ _ (by simp) (by simp) fun s n a m => ?_⟩
  · by_cases z : s = []
    · simp [z]
    · rw [(h.co j).desc_of m]; simpa [l] using h.deg j s z a m
  · rw [push_of φ m, (h.co _).desc_of m, (h.co _).desc_of (F.sub_act φ s n a m), h.nat φ s n a m]

theorem MapCo.isMap (h : F.MapCo u Y e η) : IsMap u F.cx Y e fun j => (F.sys j).desc (η j) :=
  ⟨h.isNat, fun j => ext _ _ (by simp) (by simp) fun s n a m => by
    rw [(h.co j).desc_of m, (h.co j).sys.desc_d (F.valid j) m, h.closed j s n a m]⟩

theorem cob_congr' {c c' : List V → M} (m : a ∈ F.sub j s) (z : c [] = c' []) (h : ∀ t, t ≠ [] → t ⊆ s → a ∈ F.sub j t → c t = c' t) :
    cob c s = cob c' s := cob_congr fun t le _ => by by_cases n : t = []; exacts [n ▸ z, h t n le (F.sub_anti j n le m)]

theorem mapCo_of_isMap {f} (h : IsMap u F.cx Y e f) (nil : ∀ j a, η j [] a = 0) (k : ∀ j s, s ≠ [] → ∀ a ∈ F.sub j s, f j (F.of j s a) = η j s a) :
    F.MapCo u Y e η := by
  refine ⟨⟨fun j => ⟨nil j, fun s n a ha b hb => ?_, fun s n a m z => ?_⟩, fun j s n a m => ?_, fun φ s n a m => ?_⟩, fun j s n a m => ?_⟩
  · rw [← k j s n _ (add_mem ha hb), of_add ha hb, h.add, k j s n a ha, k j s n b hb]
  · rw [← k j s n a m, of_null z, h.map_zero]
  · exact k j s n a m ▸ h.deg j (Sys.of_mem (by simp))
  · rw [← k _ s n a m, ← h.nat, push_of φ m, k _ _ (by simpa) _ (F.sub_act φ s n a m)]
  · rw [← k j s n a m, h.comm, d_of m]
    exact (map_cob (h.lm j) _ _).trans (cob_congr' m (by simp [nil]) fun t n _ m => k j t n a m)
end

section
variable {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Module (ZMod p) (C j)] {X : Dg C} {n : ℕ} {c : ∀ j, List V → A j → C j}

variable (F n c) in
def ev (j : J) : F.FamilyChains j →ₗ[ZMod p] C j := (F.sys j).desc fun s a => if s.length = n + 1 then c j s a else 0

theorem IsCochain.isCo (h : F.IsCochain X n c) (j) : F.IsCo j fun s a => if s.length = n + 1 then c j s a else 0 :=
  ⟨by simp, fun s _ a ha b hb => by split_ifs with l; exacts [h.add j s l a ha b hb, by simp], fun s _ a m z => ite_eq_right_iff.2 fun l => h.null j s l a m z⟩

theorem IsCochain.ev_of (h : F.IsCochain X n c) (m : a ∈ F.sub j s) : F.ev n c j (F.of j s a) = if s.length = n + 1 then c j s a else 0 :=
  (h.isCo j).desc_of m

theorem IsCochain.ev_d (h : F.IsCochain X n c) (m : a ∈ F.sub j s) : F.ev n c j (d (F.of j s a)) = if s.length = n + 2 then cob (c j · a) s else 0 := by
  refine ((h.isCo j).sys.desc_d (F.valid j) m).trans ?_
  split_ifs
  exacts [cob_congr fun t _ l => if_pos (by omega), (cob_congr fun t _ l => if_neg (by omega)).trans cob_zero]

theorem IsCochain.isNat (h : F.IsCochain X n c) : IsNat (𝟭 J) F.cx (X.cx p) (-n) fun j => F.ev n c j := by
  refine NatCo.isNat (u := 𝟭 J) (Y := X.cx p) ⟨h.isCo, fun j s _ a m => Dg.mem_complex_degree_iff.2 ?_, fun φ s _ a m => ?_⟩
  · by_cases l : s.length = n + 1; exacts [.inl (by omega), .inr (if_neg l)]
  · simp only [List.length_map]; split_ifs with l; exacts [h.nat φ s l a m, (map_zero _).symm]

theorem IsCocycle.ev_d_eq (h : F.IsCocycle X n c) : ∀ x, F.ev n c j (d x) = 0 :=
  ext _ _ (by simp) (by simp) fun s _ a m => (h.ev_d m).trans (ite_eq_right_iff.2 fun l => h.closed j s l a m)

theorem IsCocycle.isMap (h : F.IsCocycle X n c) : IsMap (𝟭 J) F.cx (X.cx p) (-n) fun j => F.ev n c j := ⟨h.isNat, fun _ x => (h.ev_d_eq x).symm⟩
end

end Fam
end ArtinAllFields.SphereSpectrum
