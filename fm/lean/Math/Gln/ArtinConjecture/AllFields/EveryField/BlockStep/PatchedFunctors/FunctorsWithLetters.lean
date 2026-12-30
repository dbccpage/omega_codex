import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Descent
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Basic
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsTransfer
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory ArtinAllFields.CyclicPatchedModules Sh IsLocalRing
open ArtinAllFields.OperatorCalculus (tens)
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

section
variable {𝔄 𝔅 : Type*} [Ring 𝔄] [Ring 𝔅] [Module A 𝔄] [Module A 𝔅] (A) (ρ : 𝔄 → 𝔅 → Prop)

structure IsAlgebraCompatible : Prop where
  one : ρ 1 1
  add : ∀ {a b c d}, ρ a b → ρ c d → ρ (a + c) (b + d)
  mul : ∀ {a b c d}, ρ a b → ρ c d → ρ (a * c) (b * d)
  smul : ∀ (c : A) {a b}, ρ a b → ρ (c • a) (c • b)

variable {A ρ} (h : IsAlgebraCompatible A ρ) {a : ι → 𝔄} {b : ι → 𝔅} (e : ∀ ν, ρ (a ν) (b ν))
include h e

theorem IsAlgebraCompatible.sum (s : Finset ι) : ρ (s.sum a) (s.sum b) := Finset.sum_hom_rel (by simpa using h.smul 0 h.one) fun ν _ _ => h.add (e ν)
theorem IsAlgebraCompatible.prod (w : List ι) : ρ (w.map a).prod (w.map b).prod := w.rec h.one fun ν _ => h.mul (e ν)
theorem IsAlgebraCompatible.rel_evalWords {k : Type} [Zero k] (f : k → A) (P) : ρ (evalWords f a P) (evalWords f b P) := h.sum (fun w => h.smul _ (h.prod e w)) _
theorem IsAlgebraCompatible.z (f : k → A) (t : Table p ι₀ ι k O) : ρ (t.z f a) (t.z f b) := by
  have c := h.rel_evalWords (fun ν => e (t.lift ν)) f
  have l : ρ (evalLetters f a t.ℓ) (evalLetters f b t.ℓ) := h.sum (fun w => h.smul _ (e w)) _
  exact h.mul (h.mul (h.mul (c _) (c _)) (by simpa using h.prod (fun _ => l) (List.range (p - 1)))) (c _)
end

section
variable (A) {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒟] [Linear A 𝒟]

theorem cl_of [Preadditive 𝒞] [Linear A 𝒞] {X : 𝒞} {Y : 𝒟} (ρ : (X ⟶ X) → (Y ⟶ Y) → Prop) (one : ρ (𝟙 _) (𝟙 _)) (add : ∀ {a b c d}, ρ a b → ρ c d → ρ (a + c) (b + d))
    (mul : ∀ {a b c d}, ρ a b → ρ c d → ρ (c ≫ a) (d ≫ b)) (smul : ∀ (c : A) {a b}, ρ a b → ρ (c • a) (c • b)) : IsAlgebraCompatible (𝔄 := End X) (𝔅 := End Y) A ρ := ⟨one, add, mul, smul⟩

theorem cl_sq {X Y : 𝒟} (f : X ⟶ Y) : IsAlgebraCompatible A fun (a : End X) (b : End Y) => a ≫ f = f ≫ b :=
  cl_of A _ (by simp) (by simp +contextual) (fun a b => by simp [a, reassoc_of% b]) (by simp +contextual)

theorem cl_app (Φ : 𝒞 ⥤ 𝒟) (V) : IsAlgebraCompatible A fun (a : End Φ) (b : End (Φ.obj V)) => a.app V = b := by apply cl_of <;> simp +contextual

theorem cl_map [Preadditive 𝒞] [Linear A 𝒞] (Φ : 𝒞 ⥤ 𝒟) [Φ.Additive] [Φ.Linear A] (V) : IsAlgebraCompatible A fun (a : End V) (b : End (Φ.obj V)) => Φ.map a = b := by apply cl_of <;> simp +contextual

theorem cl_tot [Preadditive 𝒞] (Φ : 𝒞 ⥤ CyclicPatchedModules.Cx A) [Φ.Additive] (π) : IsAlgebraCompatible A fun (a : End Φ) (b : End ((tot Φ).obj π)) => (totMap a).app π = b := by
  apply cl_of <;> simp +contextual [totMap_id, totMap_comp, totMap_add, totMap_smul]
end

theorem nilOn_of {W X W' X' : CyclicPatchedModules.Cx A} {𝔟} {f : W ⟶ X} {z : X ⟶ X} (h : NilOn 𝔟 f z) (a : W' ⟶ W) (b : X ⟶ X') {f'} (e : a ≫ f ≫ b = f') {z' : End X'} {u : A} (un : IsUnit u)
    (c : z ≫ b = b ≫ (u • z' : End X')) : NilOn 𝔟 f' z' := fun j i w m => by
  have d {Y Z : CyclicPatchedModules.Cx A} (f : Y ⟶ Z) (i j v) : dif Z i j ((f.f i).hom v) = (f.f j).hom (dif Y i j v) := congr($(f.comm i j).hom v)
  obtain ⟨n, h⟩ := h j i ((a.f i).hom w) (by rw [cyc, Submodule.mem_comap, d]; exact Submodule.smul_top_le_comap_smul_top _ _ m)
  have c := (cl_sq A b).prod (fun _ => c) (List.range n)
  simp only [List.map_const', List.prod_replicate, List.length_range, smul_pow] at c
  have le : boundary₂ X (𝔟 ^ j) i ≤ (boundary₂ X' (𝔟 ^ j) i).comap (b.f i).hom :=
    sup_le (by rintro _ ⟨v, rfl⟩; exact Submodule.mem_sup_left ⟨_, d ..⟩) fun _ m => Submodule.mem_sup_right (Submodule.smul_top_le_comap_smul_top _ _ m)
  subst e
  exact ⟨n, (Submodule.smul_mem_iff_of_isUnit _ (un.pow n)).1 (congr(($(c).f i).hom ((f.f i).hom ((a.f i).hom w)) ∈ boundary₂ X' (𝔟 ^ j) i).mp (le h))⟩

theorem split_map {A' : Type} [CommRing A'] (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A') [G.Additive] {X Y Z : CyclicPatchedModules.Cx A} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSplit f g) :
    IsSplit ((onComplexes G).map f) ((onComplexes G).map g) := ⟨by rw [← Functor.map_comp, h.1, Functor.map_zero], fun i => let ⟨r, s, a⟩ := h.2 i; ⟨G.map r, G.map s,
  show G.map (f.f i) ≫ G.map r = 𝟙 _ ∧ G.map s ≫ G.map (g.f i) = 𝟙 _ ∧ G.map r ≫ G.map (f.f i) + G.map (g.f i) ≫ G.map s = 𝟙 _ by
    simp only [← G.map_comp, ← G.map_add, a, G.map_id, and_self]⟩⟩

def Quo (p : ℕ) {M N : Type} [AddCommGroup M] [Zero N] (f : M → N) : Prop := Function.Surjective f ∧ Function.Exact (fun v : M => p • v) f

variable (𝒞 : Type 1) [Category.{0} 𝒞] [Preadditive 𝒞]

variable (ι A) in
structure Fn where
  Φ : 𝒞 ⥤ CyclicPatchedModules.Cx A
  [add : Φ.Additive]
  op : ι → End Φ
  above : ∀ V, ∀ i > 0, Limits.IsZero ((Φ.obj V).X i)
attribute [instance] Fn.add

variable (ι A) in
structure Pre where
  (E B W X : Fn ι A 𝒞) (incl : B.Φ ⟶ W.Φ) (proj : W.Φ ⟶ X.Φ)
  op_incl : ∀ ν, B.op ν ≫ incl = incl ≫ W.op ν
  op_proj : ∀ ν, W.op ν ≫ proj = proj ≫ X.op ν

variable {𝒞} (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A) [G.Additive]

abbrev Fn.map (Y : Fn ι A 𝒞) : Fn ι A 𝒞 := ⟨Y.Φ ⋙ onComplexes G, fun ν => Functor.whiskerRight (Y.op ν) _, fun V i h => G.map_isZero (Y.above V i h)⟩

def nats (E : 𝒞 ⥤ CyclicPatchedModules.Cx A) (𝒮 : Set A) : Subring (∀ V, DegreewiseAddEnd (E.obj V)) where
  carrier := {ε | (∀ V V' (f : V ⟶ V') i v, ε V' i (((E.map f).f i).hom v) = ((E.map f).f i).hom (ε V i v)) ∧ (∀ V, (ε V).IsChainEndomorphism) ∧ ∀ V, ∀ c ∈ 𝒮, (ε V).Lin c}
  one_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  zero_mem' := ⟨fun _ _ _ _ _ => (map_zero _).symm, fun _ _ _ _ => (map_zero _).symm, fun _ _ _ _ _ => (smul_zero _).symm⟩
  mul_mem' {x _} a b := ⟨fun _ _ _ _ _ => (congrArg (x _ _) (b.1 ..)).trans (a.1 ..), fun _ _ _ _ => (congrArg (x _ _) (b.2.1 _ _ _ _)).trans (a.2.1 _ _ _ _),
    fun V c m i v => (congrArg (x _ _) (b.2.2 V c m i v)).trans (a.2.2 V c m i _)⟩
  add_mem' a b := ⟨fun V W f i v => congr($(a.1 V W f i v) + $(b.1 V W f i v)).trans (map_add ..).symm, fun V i j v => congr($(a.2.1 V i j v) + $(b.2.1 V i j v)).trans (map_add ..).symm,
    fun V c m i v => congr($(a.2.2 V c m i v) + $(b.2.2 V c m i v)).trans (smul_add ..).symm⟩
  neg_mem' a := ⟨fun V W f i v => congr(-$(a.1 V W f i v)).trans (map_neg ..).symm, fun V i j v => congr(-$(a.2.1 V i j v)).trans (map_neg ..).symm,
    fun V c m i v => congr(-$(a.2.2 V c m i v)).trans (smul_neg ..).symm⟩

theorem of_mem {E : 𝒞 ⥤ CyclicPatchedModules.Cx A} (𝒮) (T : End E) : (fun V => .of (T.app V)) ∈ nats E 𝒮 :=
  ⟨fun _ _ f i v => congr(($(T.naturality f).f i).hom v), fun V i j v => congr($((T.app V).comm i j).hom v).symm, fun V c _ i => ((T.app V).f i).hom.map_smul c⟩

namespace Pre
variable (Y : Pre ι A 𝒞)

abbrev obj (V : 𝒞) : BoundarySequence A := ⟨Y.E.Φ.obj V, _, _, _, Y.incl.app V, Y.proj.app V⟩
abbrev op (V : 𝒞) (ν : ι) : (Y.obj V).SequenceOperator := ⟨(Y.E.op ν).app V, (Y.B.op ν).app V, (Y.W.op ν).app V, (Y.X.op ν).app V, congr($(Y.op_incl ν).app V), congr($(Y.op_proj ν).app V)⟩
abbrev map : Pre ι A 𝒞 := ⟨Y.E.map G, Y.B.map G, Y.W.map G, Y.X.map G, Functor.whiskerRight Y.incl _, Functor.whiskerRight Y.proj _,
  fun ν => NatTrans.ext (funext fun V => ((Y.op V ν).map (onComplexes G)).incl), fun ν => NatTrans.ext (funext fun V => ((Y.op V ν).map (onComplexes G)).proj)⟩

def All (P : Fn ι A 𝒞 → Prop) : Prop := P Y.E ∧ P Y.B ∧ P Y.W ∧ P Y.X

variable {Y} in
theorem All.imp {P Q} (h : Y.All P) (k : ∀ Z, P Z → Q Z) : Y.All Q := ⟨k _ h.1, k _ h.2.1, k _ h.2.2.1, k _ h.2.2.2⟩

variable {Y} in
theorem All.list {P} {Q : (𝒞 ⥤ CyclicPatchedModules.Cx A) → Prop} (h : Y.All P) (k : ∀ Z, P Z → Q Z.Φ) : ∀ Φ ∈ [Y.E.Φ, Y.B.Φ, Y.W.Φ, Y.X.Φ], Q Φ := by simpa [All] using h.imp k

variable (p) (P : ModuleCat.{0} A → Prop)

def Red (V V' : 𝒞) : Prop := IsSplit (Y.incl.app V) (Y.proj.app V) ∧ ∃ f : V ⟶ V', Y.All fun Z => ∀ i, P ((Z.Φ.obj V).X i) ∧ Quo p ((Z.Φ.map f).f i).hom

def Res (𝔅 : Set 𝒞) (π : ℤ → 𝒞) : Prop := ∃ 𝒬 : Set 𝒞, (∀ k, ∃ V ∈ 𝒬, Y.Red p P (π k) V) ∧ ∀ V ∈ 𝒬, IsSplit (Y.incl.app V) (Y.proj.app V) ∧
  ∃ V'' ∈ 𝒬, ∃ V' ∈ 𝒬, ∃ (a : V'' ⟶ V') (b : V' ⟶ V), Y.All (fun Z => IsSplit (Z.Φ.map a) (Z.Φ.map b)) ∧ ∃ V₀ ∈ 𝔅, Y.Red p P V₀ V'

variable {p P Y} {𝔅 : Set 𝒞}

theorem Res.map {π} (h : Y.Res p P 𝔅 π) (Q : ModuleCat.{0} A → Prop) (k : ∀ (M N : ModuleCat A) (f : M ⟶ N), P M ∧ Quo p f.hom → Q (G.obj M) ∧ Quo p (G.map f).hom) : (Y.map G).Res p Q 𝔅 π := by
  have red {V V'} (h : Y.Red p P V V') : (Y.map G).Red p Q V V' := ⟨split_map G h.1, h.2.imp fun f h => have := h.imp fun Z h i => k _ _ _ (h i); this⟩
  obtain ⟨𝒬, a, b⟩ := h
  refine ⟨𝒬, fun k => (a k).imp fun _ h => ⟨h.1, red h.2⟩, fun V m => ?_⟩
  obtain ⟨s, _, m, _, m', a, b, e, _, m₀, r⟩ := b V m
  have := e.imp fun Z h => split_map G h
  exact ⟨split_map G s, _, m, _, m', a, b, this, _, m₀, red r⟩

variable (Y) (t : Table p ι₀ ι k O) (π : A →+* O) (ϖ : A) (𝔅)

def Laws (u : Fin r → A) (a : Fin r) : Prop := ∃ (g : ℤ) (φ : ∀ V, Finset (Fin r) → Mat (Y.B.Φ.obj V) (Y.E.Φ.obj V)), (∀ V, IsKos g u (φ V)) ∧
  (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j (((Y.B.Φ.map f).f i).hom y) = ((Y.E.Φ.map f).f j).hom (φ V J i j y)) ∧
  ∀ V ∈ 𝔅, ∃ (Φ : Maps r (Y.obj V)) (dZ polar b : _), Φ.Laws p (.span {ϖ}) g (Y.op V t.Z).E dZ (Y.op V) t.own polar b (φ V) ∧ ↑t.ℓ.support ⊆ polar ∧
    dZ a.succ = (Y.op V t.Za).E ∧ dZ 0 = (Y.op V t.Zσ).E ∧ ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (Y.op V ν).E) P : End _))

variable {Y t π ϖ 𝔅} {u : Fin r → A} {a : Fin r}

theorem Laws.map [G.Linear A] (h : Y.Laws 𝔅 t π ϖ u a) : (Y.map G).Laws 𝔅 t π ϖ u a := by
  obtain ⟨g, φ, kos, nat, h⟩ := h
  have lin {M N : ModuleCat A} (a : A) (u : M ⟶ N) : G.map (a • u) = RingHom.id A a • G.map u := G.map_smul a u
  refine ⟨g, fun V J => functorGradedMap G (φ V J), fun V => (kos V).map lin, fun V V' f J i j y => ?_, fun V m => ?_⟩
  · have : (Y.B.Φ.map f).f i ≫ ModuleCat.ofHom (φ V' J i j) = ModuleCat.ofHom (φ V J i j) ≫ (Y.E.Φ.map f).f j := ModuleCat.hom_ext (LinearMap.ext (nat V V' f J i j))
    exact congr($((CommSq.map G ⟨this⟩).w).hom y)
  · obtain ⟨Φ, dZ, po, b, l, s, e, e', n⟩ := h V m
    refine ⟨_, _, po, b, l.map lin (𝔟' := .span {ϖ}) le_rfl, s, congrArg (onComplexes G).map e, congrArg (onComplexes G).map e', fun P z => ?_⟩
    exact congr(Null _ 0 (mat $((cl_map A (onComplexes G) _).rel_evalWords (a := fun ν => (Y.op V ν).E) (fun _ => rfl) id P))).mp (null_map lin (𝔟' := .span {ϖ}) le_rfl (n P z))


end Pre

end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
