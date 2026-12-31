import Gln.GaussianModel.Cohomology.Varieties.Coordinates
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology.Statement.Variety
open Filter MvPolynomial Function
open RamanujanBound.Variety (Map)
open scoped Classical

variable {k : Type} [Field k] {X Y Z T : Variety k} {U V W S : RamanujanBound.Variety k}

variable [X.Graded] [Y.Graded] [Z.Graded] [T.Graded]

instance : (X ⊠ Y).Graded := by
  have key {X Z : Variety k} [X.Graded] (f : X.ι → Z.ι) (h : X.ideal.map (subst f) ≤ Z.ideal) :
      (∀ᶠ j in atTop, ∀ i, Z.coord (f i) j = 0) ∧ X.ideal.map (subst f) ≤ .span {f ∈ Z.ideal | ∃ g, f ∈ Z.forms g} := by
    rw [Ideal.map_le_iff_le_comap] at h ⊢
    exact ⟨(Graded.finite (X := X)).mono fun j z i => Z.reduce_eq_zero.2 (by simpa [subst] using h (X.reduce_eq_zero.1 (z i))),
      Graded.homogeneous.trans (Ideal.span_le.2 fun p ⟨a, _, b⟩ => Ideal.subset_span ⟨h a, _, subst_mem f b⟩)⟩
  have a := key (X := X) (Z := X ⊠ Y) .inl le_sup_left
  have b := key (X := Y) (Z := X ⊠ Y) .inr le_sup_right
  exact ⟨(a.1.and b.1).mono fun _ h => Sum.forall.2 h, sup_le a.2 b.2⟩

variable (X) in
def form (i : X.ι) (j : ℕ) : X.var.Form := ⟨(X.system i).deg, X.coord i j, _, isWeightedHomogeneous_X k _ (i, j), rfl⟩

theorem form_comp (f : Map V U) (g : Map W V) (s) : (f.comp g).form s = g.form (f.form s) := rfl

theorem hom_form (f : X.ι → Y.ι) (h i j) : (hom f h).form (X.form i j) = Y.form (f i) j :=
  RamanujanBound.Variety.Form.ext Finsupp.mapDomain_single (congrArg Y.reduce (rename_X (Prod.map f id) (i, j)))

theorem ring_reduce (f : Map V X.var) [f.Linear] (p) : f.ring (X.reduce p) = aeval (fun s => (f.form (X.form s.1 s.2)).val) p :=
  DFunLike.congr_fun (aeval_unique (f.alg.comp X.reduce)) p

theorem map_ext {f g : Map V X.var} [f.Linear] [g.Linear] (h : ∀ i j, f.form (X.form i j) = g.form (X.form i j)) : f = g :=
  Map.ext (RingHom.ext (X.reduce_surjective.forall.2 fun p => by rw [ring_reduce f, ring_reduce g]; simp only [h]))
    (Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int congr(($(h i 0)).deg))

theorem exists_map (x : X.ι → ℕ → V.Form) (deg : ∀ i j, (x i j).deg = (x i 0).deg) (rel : X.ideal ≤ RingHom.ker (aeval (R := k) fun s => (x s.1 s.2).val))
    (irr : ∀ P : Ideal V.A, P.IsPrime → ¬V.irr ≤ P → ∀ i, ∃ j, (x i j).val ∉ P) : ∃ f : Map V X.var, f.Linear ∧ ∀ i j, f.form (X.form i j) = x i j := by
  obtain ⟨φ, e⟩ : ∃ φ : X.var.A →ₐ[k] V.A, ∀ p, φ (X.reduce p) = aeval (fun s => (x s.1 s.2).val) p := ⟨Ideal.Quotient.liftₐ X.ideal _ rel, fun _ => rfl⟩
  obtain ⟨δ, d⟩ : ∃ δ : X.Degree →+ V.G, ∀ i j, δ (.single i 1) = (x i j).deg :=
    ⟨(Finsupp.linearCombination ℤ fun i => (x i 0).deg).toAddMonoidHom, fun i j => by simp [deg i j]⟩
  have c (i j) : φ (X.coord i j) = (x i j).val := (e _).trans (aeval_X ..)
  refine ⟨⟨φ, δ, ?_, ?_⟩, ⟨φ.commutes⟩, fun i j => RamanujanBound.Variety.Form.ext (d i j) (c i j)⟩
  · rintro g _ ⟨p, m, rfl⟩
    exact Set.mem_of_eq_of_mem (e p) (V.aeval_mem δ (fun s => d s.1 s.2 ▸ (x s.1 s.2).mem) m)
  · rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨l, p⟩ => by_contra fun n =>
      X.isPoint_iff.1 (fun i => (irr P p n i).imp fun j n m => n (c i j ▸ m)) (Ideal.map_le_iff_le_comap.1 l)

theorem exists_form_notMem (f : Map V X.var) {P : Ideal V.A} (p : P.IsPrime) (n : ¬V.irr ≤ P) : ∀ i, ∃ j, (f.form (X.form i j)).val ∉ P :=
  (X.isPoint_iff (P := P.comap f.ring)).2 fun h => n (f.irr_le.trans (p.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 h)))

omit [Y.Graded] in
theorem map_le_ker (f : X.ι → Y.ι) (g : Map V X.var) [g.Linear] (x : Y.ι × ℕ → V.A) (h : ∀ i j, x (f i, j) = (g.form (X.form i j)).val) :
    X.ideal.map (subst f) ≤ RingHom.ker (aeval (R := k) x) := Ideal.map_le_iff_le_comap.2 fun p m => show aeval x (subst f p) = 0 by
  rw [subst, aeval_rename, show x ∘ Prod.map f id = _ from funext fun s => h s.1 s.2, ← ring_reduce, X.reduce_eq_zero.2 m]
  exact map_zero _

variable (X V) in
structure Model where
  hom : Map V X.var
  inv : Map X.var V
  [hom_linear : hom.Linear]
  [inv_linear : inv.Linear]
  hom_inv : hom.comp inv = .id _
  inv_hom : inv.comp hom = .id _

attribute [instance] Model.hom_linear Model.inv_linear

theorem exists_model (f : Map V X.var) [f.Linear] (r : Bijective f.ring) (d : Bijective f.deg) (l : X.var.irr ≤ V.irr.comap f.ring) :
    ∃ m : X.Model V, m.hom = f := by
  let φ := AlgEquiv.ofBijective f.alg r
  let δ := AddEquiv.ofBijective f.deg d
  let g : Map X.var V := ⟨φ.symm, δ.symm, fun {g a} m => by
    obtain ⟨g, rfl⟩ := δ.surjective g
    obtain ⟨a, rfl⟩ := φ.surjective a
    simpa [← r.1 ((V.O.proj_of_mem m).symm.trans (X.var.O.proj_comm V.O f.ring d.1 (fun _ _ => f.map_mem) g a))] using X.var.O.proj_mem g a,
    fun a m => Ideal.le_radical (Set.mem_of_eq_of_mem (φ.symm_apply_apply a).symm (Ideal.mem_map_of_mem (φ.symm : V.A →+* X.var.A) (l m)))⟩
  have : g.Linear := ⟨φ.symm.commutes⟩
  exact ⟨⟨f, g, Map.ext (RingHom.ext φ.symm_apply_apply) (AddMonoidHom.ext δ.symm_apply_apply),
    Map.ext (RingHom.ext φ.apply_symm_apply) (AddMonoidHom.ext δ.apply_symm_apply)⟩, rfl⟩

namespace Model
variable (m : X.Model V) (n : Y.Model W)

variable (X) in
@[simps] def refl : X.Model X.var := ⟨.id _, .id _, rfl, rfl⟩

def form (i : X.ι) (j : ℕ) : V.Form := m.hom.form (X.form i j)

theorem exists_prod : ∃ p : (X ⊠ Y).Model (V.prod W),
    ∀ i j, p.form i j = Sum.elim (fun i => (V.fst W).form (m.form i j)) (fun i => (V.snd W).form (n.form i j)) i := by
  let a := m.hom.comp (V.fst W)
  let b := n.hom.comp (V.snd W)
  obtain ⟨f, _, e⟩ := exists_map (X := X ⊠ Y) (fun i j => Sum.elim (fun i => a.form (X.form i j)) (fun i => b.form (Y.form i j)) i)
    (by rintro (i | i) j <;> rfl) (sup_le (map_le_ker (Y := X ⊠ Y) .inl a _ fun _ _ => rfl) (map_le_ker (Y := X ⊠ Y) .inr b _ fun _ _ => rfl))
    fun P p h => Sum.forall.2 ⟨exists_form_notMem a p h, exists_form_notMem b p h⟩
  let l := Variety.hom (X := X) (Y := X ⊠ Y) .inl le_sup_left
  let r := Variety.hom (X := Y) (Y := X ⊠ Y) .inr le_sup_right
  have hl : l.comp f = a := map_ext fun i j => by rw [form_comp, hom_form, e]; rfl
  have hr : r.comp f = b := map_ext fun i j => by rw [form_comp, hom_form, e]; rfl
  obtain ⟨g, _, gl, gr⟩ : ∃ g : Map (X ⊠ Y).var (V.prod W), g.Linear ∧ (V.fst W).comp g = m.inv.comp l ∧ (V.snd W).comp g = n.inv.comp r :=
    ⟨(m.inv.comp l).pair (n.inv.comp r), inferInstance, Map.fst_pair .., Map.snd_pair ..⟩
  refine ⟨⟨f, g, map_ext ?_, Map.prod_ext ?_ ?_⟩, e⟩
  · rintro (i | i) j <;> rw [form_comp, e]
    · exact (congrArg (·.form (X.form i j)) ((congrArg m.hom.comp gl).trans (congrArg (·.comp l) m.hom_inv))).trans (hom_form (X := X) (Y := X ⊠ Y) .inl le_sup_left i j)
    · exact (congrArg (·.form (Y.form i j)) ((congrArg n.hom.comp gr).trans (congrArg (·.comp r) n.hom_inv))).trans (hom_form (X := Y) (Y := X ⊠ Y) .inr le_sup_right i j)
  · exact (congrArg (·.comp f) gl).trans ((congrArg m.inv.comp hl).trans (congrArg (·.comp (V.fst W)) m.inv_hom))
  · exact (congrArg (·.comp f) gr).trans ((congrArg n.inv.comp hr).trans (congrArg (·.comp (V.snd W)) n.inv_hom))

@[irreducible] def prod : (X ⊠ Y).Model (V.prod W) := (m.exists_prod n).choose

@[simp] theorem form_inl (i j) : (m.prod n).form (.inl i) j = (V.fst W).form (m.form i j) := by unfold prod; exact (m.exists_prod n).choose_spec ..
@[simp] theorem form_inr (i j) : (m.prod n).form (.inr i) j = (V.snd W).form (n.form i j) := by unfold prod; exact (m.exists_prod n).choose_spec ..

end Model

variable (m : X.Model V) (n : Y.Model W) {p : Z.Model U} {q : T.Model S}

def Lifts (f : X.ι → Y.ι) (g : Map W V) : Prop := ∃ h, (hom f h).comp n.hom = m.hom.comp g

variable {m n} in
theorem Lifts.form {f g} (h : Lifts m n f g) (i j) : n.form (f i) j = g.form (m.form i j) :=
  (congrArg n.hom.form (hom_form f h.1 i j)).symm.trans (congrArg (·.form (X.form i j)) h.2)

variable {m n} in
theorem Lifts.of_form {f} {g : Map W V} [g.Linear] (h : ∀ i j, n.form (f i) j = g.form (m.form i j)) : Lifts m n f g := by
  refine ⟨fun p z => Y.reduce_eq_zero.1 ?_, map_ext fun i j => by rw [form_comp, hom_form]; exact h i j⟩
  have := (ring_reduce n.hom p).trans (map_le_ker f (m.hom.comp g) (fun s => (n.form s.1 s.2).val) (fun i j => congr(($(h i j)).val)) z)
  exact congr(($n.hom_inv).ring (Y.reduce p)).symm.trans ((congrArg n.inv.ring this).trans (map_zero _))

namespace Lifts

theorem refl (f : X.ι → Y.ι) (h) : Lifts (.refl X) (.refl Y) f (hom f h) := ⟨h, rfl⟩
protected theorem id : Lifts m m id (.id V) := of_form fun _ _ => rfl
theorem fst : Lifts m (m.prod n) Sum.inl (V.fst W) := of_form (m.form_inl n)
theorem snd : Lifts n (m.prod n) Sum.inr (V.snd W) := of_form (m.form_inr n)

variable {m n}

theorem comp {f f'} {g : Map W V} {g' : Map U W} [g.Linear] [g'.Linear] (a : Lifts m n f g) (b : Lifts n p f' g') : Lifts m p (f' ∘ f) (g.comp g') :=
  of_form fun i j => (b.form _ j).trans (congrArg g'.form (a.form i j))

theorem pair {f f'} {g : Map U V} {g' : Map U W} [g.Linear] [g'.Linear] (a : Lifts m p f g) (b : Lifts n p f' g') :
    Lifts (m.prod n) p (Sum.elim f f') (g.pair g') := of_form <| by
  rintro (i | i) j
  · rw [Model.form_inl, ← form_comp, Map.fst_pair]; exact a.form i j
  · rw [Model.form_inr, ← form_comp, Map.snd_pair]; exact b.form i j

theorem prodMap {f f'} {g : Map U V} {g' : Map S W} [g.Linear] [g'.Linear] (a : Lifts m p f g) (b : Lifts n q f' g') :
    Lifts (m.prod n) (p.prod q) (Sum.map f f') (g.prodMap g') := (a.comp (fst p q)).pair (b.comp (snd p q))

end Lifts
end GaussianCohomology.Statement.Variety
