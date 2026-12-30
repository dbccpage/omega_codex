import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.Foundations.Classes.Transport

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv

variable {Ω Ω' Ω'' : Lin} {P : Class Ω} {S T : Set Site}

abbrev Auto (Ω : Lin) : Type := (Ω.Map Unit Unit)ˣ

variable {a b : Auto Ω}

namespace Auto

theorem graph_inj : a.1.graph = b.1.graph ↔ a = b := Lin.Map.graph_injective.eq_iff.trans Units.val_inj

theorem graph_one : (1 : Auto Ω).1.graph = relOfMat 1 := by rw [← Lin.Map.graph_ofMat]; simp

theorem graph_mul (a b : Auto Ω) : (a * b).1.graph = a.1.graph.relComp b.1.graph := Lin.Map.graph_comp ..

theorem graph_inv (a : Auto Ω) : a⁻¹.1.graph = a.1.graph.relSymm := rel_ext fun x y => by
  simp only [rel_relSymm, Lin.Map.rel_graph]
  constructor <;> rintro rfl <;> simp [← Lin.Map.mul_apply]

theorem bijective (a : Auto Ω) : Function.Bijective a.1 := Lin.Map.isUnit_iff.1 a.isUnit

def ofMap (f : Ω.Map Unit Unit) (h : Function.Bijective f) : Auto Ω := (Lin.Map.isUnit_iff.2 h).unit

@[simp] theorem val_ofMap (f : Ω.Map Unit Unit) (h) : (ofMap f h).1 = f := rfl

theorem graphIso (a : Auto Ω) : Maass.GraphIso a.1.graph ⊥ ⊤ ⊥ ⊤ :=
  ⟨by simp, by rw [← relPreimage_bot]; exact a.1.injective_iff.1 (bijective a).1,
    by rw [← relImage_top]; exact a.1.surjective_iff.1 (bijective a).2, by simp⟩

theorem exists_graph {G : Ω.Sub (Unit ⊕ Unit)} (h : Maass.GraphIso G ⊥ ⊤ ⊥ ⊤) : ∃ a : Auto Ω, a.1.graph = G :=
  ⟨ofMap (.ofGraph G h.source h.slack) ⟨by simp [Lin.Map.injective_iff, Lin.Map.preimage, relPreimage_bot, h.kernel],
    by simp [Lin.Map.surjective_iff, Lin.Map.image, relImage_top, h.target]⟩, Lin.Map.graph_ofGraph G h.source h.slack⟩

theorem one_mem (P : Class Ω) : P (1 : Auto Ω).1.graph := Class.HasMap.one

theorem mul_mem (h : P a.1.graph) (k : P b.1.graph) : P (a * b).1.graph := Class.HasMap.comp h k

theorem inv_mem (h : P a.1.graph) : P a⁻¹.1.graph := graph_inv a ▸ P.relSymm h

theorem pow_mem (h : P a.1.graph) : ∀ m : ℕ, P (a ^ m).1.graph
  | 0 => one_mem P
  | m + 1 => pow_succ a m ▸ mul_mem (pow_mem h m) h

open Classical in
def map (σ : PHom P Ω') (a : Auto Ω) : Auto Ω' := if h : P a.1.graph then ofMap (σ.onMap a.1) (σ.onMap_bijective h (bijective a)) else 1

theorem val_map (σ : PHom P Ω') (h : P a.1.graph) : (map σ a).1 = σ.onMap a.1 := by simp [map, h]

theorem graph_map (σ : PHom P Ω') (h : P a.1.graph) : (map σ a).1.graph = σ a.1.graph := by rw [val_map σ h, σ.graph_onMap h]

@[simp] protected theorem map_one (σ : PHom P Ω') : map σ 1 = 1 := Units.ext (by rw [val_map σ (one_mem P)]; simp)

protected theorem map_mul (σ : PHom P Ω') (h : P a.1.graph) (k : P b.1.graph) : map σ (a * b) = map σ a * map σ b := Units.ext <| by
  rw [val_map σ (mul_mem h k), Units.val_mul, Units.val_mul, val_map σ h, val_map σ k]; exact σ.onMap_comp h k

protected theorem map_inv (σ : PHom P Ω') (h : P a.1.graph) : map σ a⁻¹ = (map σ a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Auto.map_mul σ (inv_mem h) h]; simp)

protected theorem map_pow (σ : PHom P Ω') (h : P a.1.graph) : ∀ m : ℕ, map σ (a ^ m) = map σ a ^ m
  | 0 => by simp
  | m + 1 => by rw [pow_succ, Auto.map_mul σ (pow_mem h m) h, Auto.map_pow σ h m, pow_succ]

def hom (σ : Hom Ω Ω') : Auto Ω →* Auto Ω' := Units.map (σ.onEnd Unit).toMonoidHom

theorem val_hom (σ : Hom Ω Ω') (a : Auto Ω) : (hom σ a).1 = σ.onMap a.1 := rfl

theorem graph_hom (σ : Hom Ω Ω') (a : Auto Ω) : (hom σ a).1.graph = σ a.1.graph := (σ.map_graph ..).symm

def copy [Sited Ω] (g : Perm Site) : Auto Ω →* Auto Ω := hom (perm g).toHom

theorem graph_copy [Sited Ω] (g) (a : Auto Ω) : (copy g a).1.graph = perm g a.1.graph := graph_hom ..

end Auto

theorem commute_of_indep [Tensor Ω] {f g : Ω.Map Unit Unit} (i : Indep f.graph g.graph) : Commute f g := Lin.Map.ext fun x => by
  obtain ⟨z, m, e⟩ := (map_tens i .fst).le (x := fun p => Sum.elim x (g x) p.2) (by simp [Lin.Map.mem_graph])
  simp only [SetLike.mem_coe, Lin.Sub.mem_group, Lin.Sub.mem_tens, Lin.Map.mem_graph] at m
  replace e u v : z (.inl u, v) = Sum.elim x (g x) v := by simpa using congrFun e (u, v)
  simp only [e] at m
  exact (m.1 (.inr ())).trans ((congrArg _ (m.1 (.inl ()))).trans (m.2 (.inr ()))).symm

theorem Auto.commute [Tensor Ω] (i : Indep a.1.graph b.1.graph) : Commute a b := (commute_of_indep i).units_of_val

section
variable [Sited Ω]

variable (Ω) in
def InvertibleMatrixClass.setoid : Setoid (Auto Ω) where
  r a b := ∃ g, perm g a.1.graph = b.1.graph
  iseqv := ⟨fun _ => ⟨1, perm_one _⟩, fun ⟨g, e⟩ => ⟨g⁻¹, by rw [← e, perm_inv_perm]⟩, fun ⟨g, e⟩ ⟨h, f⟩ => ⟨h * g, by rw [perm_mul, e, f]⟩⟩

variable (Ω) in
def InvertibleMatrixClass : Type := Quotient (InvertibleMatrixClass.setoid Ω)

def matrixClass (a : Auto Ω) : InvertibleMatrixClass Ω := Quotient.mk _ a

theorem matrixClass_eq_iff : matrixClass a = matrixClass b ↔ ∃ g, perm g a.1.graph = b.1.graph := Quotient.eq

@[simp] theorem matrixClass_copy (g) (a : Auto Ω) : matrixClass (Auto.copy g a) = matrixClass a := (matrixClass_eq_iff.2 ⟨g, (Auto.graph_copy g a).symm⟩).symm

namespace InvertibleMatrixClass

@[irreducible] def rep (X : InvertibleMatrixClass Ω) : Auto Ω := Quotient.out X

def graph (X : InvertibleMatrixClass Ω) : Ω.Sub (Unit ⊕ Unit) := X.rep.1.graph

@[simp] theorem matrixClass_rep (X : InvertibleMatrixClass Ω) : matrixClass X.rep = X := by unfold rep; exact Quotient.out_eq X

theorem exists_rep (X : InvertibleMatrixClass Ω) : ∃ a, matrixClass a = X := ⟨_, X.matrixClass_rep⟩

theorem exists_perm (a : Auto Ω) : ∃ g, perm g a.1.graph = (matrixClass a).graph := matrixClass_eq_iff.1 (matrixClass_rep _).symm

theorem exists_off (X : InvertibleMatrixClass Ω) (c : S.Countable) : ∃ a : Auto Ω, On Sᶜ a.1.graph ∧ matrixClass a = X :=
  have ⟨g, o⟩ := exists_on_compl c X.graph
  ⟨Auto.copy g X.rep, by rwa [Auto.graph_copy], by simp⟩

theorem exists_indep (X : InvertibleMatrixClass Ω) (a b : Auto Ω) : ∃ c : Auto Ω, Indep a.1.graph c.1.graph ∧ Indep b.1.graph c.1.graph ∧ matrixClass c = X := by
  obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on a.1.graph).and (eventually_on b.1.graph))
  exact (X.exists_off s).imp fun c h => ⟨⟨S, o, h.1⟩, ⟨S, o', h.1⟩, h.2⟩

instance instOne : One (InvertibleMatrixClass Ω) := ⟨matrixClass 1⟩
instance instInhabited : Inhabited (InvertibleMatrixClass Ω) := ⟨1⟩
instance instInv : Inv (InvertibleMatrixClass Ω) := ⟨fun X => matrixClass X.rep⁻¹⟩
instance instMul : Mul (InvertibleMatrixClass Ω) := ⟨fun X Y => matrixClass (X.rep * (Y.exists_indep X.rep 1).choose)⟩

end InvertibleMatrixClass

@[simp] theorem matrixClass_one : matrixClass (1 : Auto Ω) = 1 := rfl

@[simp] theorem matrixClass_inv (a : Auto Ω) : matrixClass a⁻¹ = (matrixClass a)⁻¹ :=
  matrixClass_eq_iff.2 ((InvertibleMatrixClass.exists_perm a).imp fun g e => by rw [Auto.graph_inv, Auto.graph_inv, Hom.map_relSymm, e, InvertibleMatrixClass.graph])

theorem matrixClass_mul_of_indep (i : Indep a.1.graph b.1.graph) : matrixClass (a * b) = matrixClass a * matrixClass b := by
  suffices ∀ a' b' : Auto Ω, Indep a'.1.graph b'.1.graph → matrixClass a' = matrixClass a → matrixClass b' = matrixClass b → matrixClass (a * b) = matrixClass (a' * b') from
    have h := ((matrixClass b).exists_indep (matrixClass a).rep 1).choose_spec
    this _ _ h.1 (by simp) h.2.2
  intro a' b' j e f
  obtain ⟨g, e⟩ := matrixClass_eq_iff.1 e.symm
  obtain ⟨h, f⟩ := matrixClass_eq_iff.1 f.symm
  obtain ⟨S, T, s, t, d, x, y⟩ := i.exists_countable
  obtain ⟨U, x', y'⟩ := j
  rw [← e, on_perm] at x'; rw [← f, on_perm] at y'
  obtain ⟨k, p, q⟩ := Site.exists_glue₂ (S := S ∩ g ⁻¹' U) (T := T ∩ h ⁻¹' Uᶜ) (s.mono Set.inter_subset_left) (t.mono Set.inter_subset_left) g h
    (d.mono inf_le_left inf_le_left) ((disjoint_compl_right (a := U)).mono (Set.image_subset_iff.2 Set.inter_subset_right)
      (Set.image_subset_iff.2 Set.inter_subset_right))
  exact matrixClass_eq_iff.2 ⟨k, by rw [Auto.graph_mul, Auto.graph_mul, Hom.map_relComp, On.congr (On.inter x x') p, On.congr (On.inter y y') q, e, f]⟩

theorem Auto.indep_mul {ι : Type} [Finite ι] {X : Ω.Sub ι} (i : Indep a.1.graph X) (j : Indep b.1.graph X) : Indep (a * b).1.graph X :=
  Auto.mul_mem (P := Apart X) i j

theorem Auto.indep_inv {ι : Type} [Finite ι] {X : Ω.Sub ι} (i : Indep a.1.graph X) : Indep a⁻¹.1.graph X := Auto.inv_mem (P := Apart X) i

end

namespace InvertibleMatrixClass
variable [Tensor Ω] [Tensor Ω'] [Tensor Ω'']

theorem exists_triple (X Y Z : InvertibleMatrixClass Ω) : ∃ a b c : Auto Ω, Indep a.1.graph b.1.graph ∧ Indep a.1.graph c.1.graph ∧ Indep b.1.graph c.1.graph ∧
    matrixClass a = X ∧ matrixClass b = Y ∧ matrixClass c = Z :=
  have ⟨b, i, _, e⟩ := Y.exists_indep X.rep 1
  have ⟨c, j, k, f⟩ := Z.exists_indep X.rep b
  ⟨_, b, c, i, j, k, X.matrixClass_rep, e, f⟩

theorem exists_pair (X Y : InvertibleMatrixClass Ω) : ∃ a b : Auto Ω, Indep a.1.graph b.1.graph ∧ matrixClass a = X ∧ matrixClass b = Y :=
  have ⟨b, i, _, e⟩ := Y.exists_indep X.rep 1
  ⟨_, b, i, X.matrixClass_rep, e⟩

instance : CommMonoid (InvertibleMatrixClass Ω) where
  mul_comm X Y := by obtain ⟨a, b, i, rfl, rfl⟩ := exists_pair X Y; rw [← matrixClass_mul_of_indep i, ← matrixClass_mul_of_indep i.symm, Auto.commute i]
  mul_assoc X Y Z := by
    obtain ⟨a, b, c, i, j, k, rfl, rfl, rfl⟩ := exists_triple X Y Z
    rw [← matrixClass_mul_of_indep i, ← matrixClass_mul_of_indep k, ← matrixClass_mul_of_indep (Auto.indep_mul j k), ← matrixClass_mul_of_indep (Auto.indep_mul i.symm j.symm).symm, mul_assoc]
  one_mul X := by obtain ⟨a, rfl⟩ := X.exists_rep; rw [← matrixClass_one, ← matrixClass_mul_of_indep (Auto.one_mem (Apart _)), one_mul]
  mul_one X := by obtain ⟨a, rfl⟩ := X.exists_rep; rw [← matrixClass_one, ← matrixClass_mul_of_indep (Indep.symm (Auto.one_mem (Apart _))), mul_one]

instance : DivisionCommMonoid (InvertibleMatrixClass Ω) where
  inv_inv X := by obtain ⟨a, rfl⟩ := X.exists_rep; rw [← matrixClass_inv, ← matrixClass_inv, inv_inv]
  mul_inv_rev X Y := by
    obtain ⟨a, b, i, rfl, rfl⟩ := exists_pair X Y
    rw [← matrixClass_mul_of_indep i, ← matrixClass_inv, mul_inv_rev, matrixClass_mul_of_indep (Auto.indep_inv (Auto.indep_inv i).symm), matrixClass_inv, matrixClass_inv]
  inv_eq_of_mul X Y h := by
    obtain ⟨a, b, i, rfl, rfl⟩ := exists_pair X Y
    obtain ⟨g, e⟩ := matrixClass_eq_iff.1 ((matrixClass_mul_of_indep i).trans h).symm
    rw [Auto.graph_one, Hom.map_relOfMat, ← Auto.graph_one, Auto.graph_inj] at e
    rw [← matrixClass_inv, inv_eq_of_mul_eq_one_right e.symm]
  mul_comm := mul_comm

variable {F F' : SubField Ω} {X Y : InvertibleMatrixClass Ω} {β : Type*}

def Over (X : InvertibleMatrixClass Ω) (F : SubField Ω) : Prop := F X.graph

@[simp] theorem over_matrixClass_iff : (matrixClass a).Over F ↔ F a.1.graph := by obtain ⟨g, e⟩ := exists_perm a; rw [Over, ← e, SubField.perm_iff]

@[simp] theorem over_top : X.Over ⊤ := trivial

@[simp] theorem Over.one : (1 : InvertibleMatrixClass Ω).Over F := over_matrixClass_iff.2 (Auto.one_mem _)

theorem Over.mono (h : X.Over F) (l : F ≤ F') : X.Over F' := l h

theorem Over.inv (h : X.Over F) : X⁻¹.Over F := over_matrixClass_iff.2 (Auto.inv_mem h)

theorem Over.mul (x : X.Over F) (y : Y.Over F) : (X * Y).Over F := by
  obtain ⟨a, b, i, rfl, rfl⟩ := exists_pair X Y
  rw [← matrixClass_mul_of_indep i]; rw [over_matrixClass_iff] at *; exact Auto.mul_mem x y

theorem Over.div (x : X.Over F) (y : Y.Over F) : (X / Y).Over F := x.mul y.inv

theorem Over.prod {A : Finset β} {X : β → InvertibleMatrixClass Ω} (h : ∀ a ∈ A, (X a).Over F) : (∏ a ∈ A, X a).Over F :=
  Finset.prod_induction _ (Over · F) (fun _ _ => mul) one h

theorem Over.pow (x : X.Over F) (m : ℕ) : (X ^ m).Over F := by simpa using Over.prod (A := .range m) fun _ _ => x

def map (σ : PartialFieldEmb F Ω') (X : InvertibleMatrixClass Ω) : InvertibleMatrixClass Ω' := matrixClass (Auto.map σ.toPHom X.rep)

variable (σ : PartialFieldEmb F Ω')

theorem map_matrixClass (h : F a.1.graph) : (matrixClass a).map σ = matrixClass (Auto.map σ.toPHom a) := by
  obtain ⟨g, e⟩ := exists_perm a
  exact (matrixClass_eq_iff.2 ⟨g, by rw [Auto.graph_map _ h, Auto.graph_map _ (over_matrixClass_iff.2 h), ← σ.map_perm g h, e, graph]⟩).symm

theorem map_eq {b : Auto Ω'} (h : F a.1.graph) (e : σ a.1.graph = b.1.graph) : (matrixClass a).map σ = matrixClass b := by
  rw [map_matrixClass σ h, Auto.graph_inj.1 ((Auto.graph_map _ h).trans e)]

theorem exists_graph_map (x : X.Over F) : ∃ g, perm g (σ X.graph) = (X.map σ).graph := by
  rw [graph, ← Auto.graph_map _ x]; exact exists_perm _

@[simp] protected theorem map_one : (1 : InvertibleMatrixClass Ω).map σ = 1 := by rw [← matrixClass_one, map_matrixClass σ (Auto.one_mem _)]; simp

protected theorem map_inv (x : X.Over F) : X⁻¹.map σ = (X.map σ)⁻¹ :=
  (map_matrixClass σ (Auto.inv_mem x)).trans (by rw [Auto.map_inv _ x, matrixClass_inv, map])

protected theorem map_mul (x : X.Over F) (y : Y.Over F) : (X * Y).map σ = X.map σ * Y.map σ := by
  obtain ⟨a, b, i, rfl, rfl⟩ := exists_pair X Y
  rw [over_matrixClass_iff] at x y
  rw [← matrixClass_mul_of_indep i, map_matrixClass σ (Auto.mul_mem x y), map_matrixClass σ x, map_matrixClass σ y, Auto.map_mul _ x y, matrixClass_mul_of_indep]
  have o {S} {G : Ω.Sub (Unit ⊕ Unit)} (m : F G) : On S G → On S (σ G) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← σ.map_perm g m, e g h]⟩
  rw [Auto.graph_map _ x, Auto.graph_map _ y]
  exact i.imp fun _ h => ⟨o x h.1, o y h.2⟩

protected theorem map_div (x : X.Over F) (y : Y.Over F) : (X / Y).map σ = X.map σ / Y.map σ := by
  rw [div_eq_mul_inv, InvertibleMatrixClass.map_mul σ x y.inv, InvertibleMatrixClass.map_inv σ y, div_eq_mul_inv]

protected theorem map_prod {A : Finset β} {X : β → InvertibleMatrixClass Ω} (h : ∀ a ∈ A, (X a).Over F) : (∏ a ∈ A, X a).map σ = ∏ a ∈ A, (X a).map σ := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a A _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.prod_cons, InvertibleMatrixClass.map_mul σ h.1 (.prod h.2), ih h.2]

protected theorem map_pow (x : X.Over F) (m : ℕ) : (X ^ m).map σ = X.map σ ^ m := by simpa using InvertibleMatrixClass.map_prod σ (A := .range m) fun _ _ => x

theorem Over.map {N : SubField Ω'} (x : X.Over F) (h : N (σ X.graph)) : (X.map σ).Over N := over_matrixClass_iff.2 (by rwa [Auto.graph_map _ x])

theorem matrixClass_hom_rep (σ : SitedFieldEmbedding Ω Ω') (a : Auto Ω) : matrixClass (Auto.hom σ.toHom (matrixClass a).rep) = matrixClass (Auto.hom σ.toHom a) := by
  obtain ⟨g, e⟩ := exists_perm a
  exact (matrixClass_eq_iff.2 ⟨g, by rw [Auto.graph_hom, Auto.graph_hom, ← σ.map_perm, e, graph]⟩).symm

def emb (σ : SitedFieldEmbedding Ω Ω') : InvertibleMatrixClass Ω →* InvertibleMatrixClass Ω' where
  toFun X := matrixClass (Auto.hom σ.toHom X.rep)
  map_one' := by rw [← matrixClass_one, matrixClass_hom_rep, MonoidHom.map_one, matrixClass_one]
  map_mul' X Y := by
    obtain ⟨a, b, i, rfl, rfl⟩ := exists_pair X Y
    rw [← matrixClass_mul_of_indep i, matrixClass_hom_rep, matrixClass_hom_rep, matrixClass_hom_rep, map_mul, matrixClass_mul_of_indep]
    rw [Auto.graph_hom, Auto.graph_hom]
    exact i.imp fun _ h => ⟨σ.on h.1, σ.on h.2⟩

theorem emb_matrixClass (σ : SitedFieldEmbedding Ω Ω') (a : Auto Ω) : emb σ (matrixClass a) = matrixClass (Auto.hom σ.toHom a) := matrixClass_hom_rep σ a

theorem emb_eq (σ : SitedFieldEmbedding Ω Ω') {b : Auto Ω'} (e : σ a.1.graph = b.1.graph) : emb σ (matrixClass a) = matrixClass b := by
  rw [emb_matrixClass, Auto.graph_inj.1 ((Auto.graph_hom ..).trans e)]

theorem exists_graph_emb (σ : SitedFieldEmbedding Ω Ω') (X : InvertibleMatrixClass Ω) : ∃ g, perm g (σ X.graph) = (emb σ X).graph := by
  rw [graph, ← Auto.graph_hom]; exact exists_perm _

theorem emb_comp (τ : SitedFieldEmbedding Ω' Ω'') (σ : SitedFieldEmbedding Ω Ω') (X : InvertibleMatrixClass Ω) : emb (τ.comp σ) X = emb τ (emb σ X) := by
  obtain ⟨a, rfl⟩ := X.exists_rep
  rw [emb_matrixClass σ, emb_matrixClass τ]; exact emb_eq _ (by simp only [Auto.graph_hom, SitedFieldEmbedding.comp_apply])

@[simp] theorem emb_id (X : InvertibleMatrixClass Ω) : emb (.id Ω) X = X := by obtain ⟨a, rfl⟩ := X.exists_rep; exact emb_eq _ rfl

end InvertibleMatrixClass
end Grand
