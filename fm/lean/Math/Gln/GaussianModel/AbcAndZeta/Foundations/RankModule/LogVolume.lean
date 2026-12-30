import Gln.ForMathlib.LinearAlgebra.Rank.Sylvester
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Completion

open Matrix MetricLattice

variable {R T : Type} [CommRing R] {ι κ μ : Type}

theorem Matrix.mulVec_surjective_fromBlocks_zero₂₁ {κ' ι'} [Fintype ι] [Fintype ι']
    {v : Matrix κ ι R} {u}
    {v' : Matrix κ' ι' R} (h : v.mulVec.Surjective) (h' : v'.mulVec.Surjective) :
    (fromBlocks v u 0 v').mulVec.Surjective := by
  refine Sum.forall_fun_iff_forall_elim.2 fun y y' => ?_
  obtain ⟨x', rfl⟩ := h' y'
  obtain ⟨x, eq⟩ := h (y - u *ᵥ x')
  exact ⟨Sum.elim x x', by simp [fromBlocks_mulVec, eq]⟩

theorem Matrix.mulVec_surjective_map {R' : Type} [CommRing R'] (τ : R →+* R') [Fintype ι]
    [Fintype κ] {v : Matrix κ ι R} (onto : v.mulVec.Surjective) : (v.map τ).mulVec.Surjective := by
  classical
  simp only [mulVec_surjective_iff_exists_right_inverse] at *
  exact onto.imp' (·.map τ) fun _ eq => by simp [← Matrix.map_mul, eq]

attribute [-simp] mulVec_mulVec
attribute [local simp ←] mulVec_mulVec
attribute [local simp] fromBlocks_mulVec Sum.elim_eq_zero_iff

namespace ValuedModule

variable (R T) in
abbrev LabelledMatrixFun := ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ

variable {vol : LabelledMatrixFun R T}

namespace PositivePrimitiveFormula

variable (vol) in
def degree [Fintype ι] (w : PositivePrimitiveFormula R T ι) : ℝ := vol w.rows w.label - vol w.eqn w.label

variable {w : PositivePrimitiveFormula R T ι} {w' : PositivePrimitiveFormula R T κ} {w'' : PositivePrimitiveFormula R T μ}

theorem surjective_rows : w.rows.mulVec.Surjective := by
  simpa [Function.Surjective, Sum.forall_fun_iff_forall_elim, Sum.elim_eq_iff] using w.onto

theorem surjective_eqn : w.eqn.mulVec.Surjective := fun e => (w.onto e 0).imp fun _ => And.left

variable [Fintype ι] [Preorder T] [Fintype κ]

def hom (w : PositivePrimitiveFormula R T ι) (w' : PositivePrimitiveFormula R T κ) : Submodule R (Matrix κ ι R) where
  carrier := {t | ∃ θ : Matrix w'.Var w.Var R, θ.RespectsLabels w.label w'.label ∧
    ∀ x, w.eqn *ᵥ x = 0 → w'.eqn *ᵥ θ *ᵥ x = 0 ∧ w'.out *ᵥ θ *ᵥ x = t *ᵥ w.out *ᵥ x}
  zero_mem' := ⟨0, by simp [RespectsLabels]⟩
  add_mem' := fun ⟨θ, hθ, h⟩ ⟨θ', hθ', h'⟩ =>
    ⟨θ + θ', by grind [RespectsLabels, Matrix.add_apply],
      by simp +contextual [add_mulVec, mulVec_add, h, h']⟩
  smul_mem' c _ := fun ⟨θ, hθ, h⟩ => ⟨c • θ, fun k i ne => hθ k i (right_ne_zero_of_mul ne),
    by simp +contextual [smul_mulVec, mulVec_smul, h]⟩

theorem one_mem_relabel_hom [DecidableEq ι] {f : T → T} (le : ∀ a, f a ≤ a) :
    1 ∈ (w.relabel f).hom w := by
  classical
  exact ⟨1, .one fun _ => le _, by simp⟩

theorem mul_mem_hom {s : Matrix μ κ R} {t} : s ∈ w'.hom w'' → t ∈ w.hom w' → s * t ∈ w.hom w'' := by
  intro ⟨θ', hθ', h'⟩ ⟨θ, hθ, h⟩
  exact ⟨θ' * θ, hθ'.mul hθ, by simp +contextual [*]⟩

theorem mem_mapSup_hom {s : Matrix μ κ R} {t} :
    s ∈ (w.mapSup t w').hom w'' ↔ s * t ∈ w.hom w'' ∧ s ∈ w'.hom w'' := by
  constructor
  · intro ⟨θ, hθ, h⟩
    obtain ⟨θ, θ', rfl⟩ : ∃ θ₁ θ₂, fromCols θ₁ θ₂ = θ := ⟨_, _, fromCols_toCols θ⟩
    exact ⟨⟨θ, (hθ · <| .inl ·), fun x => by simpa using h (Sum.elim x 0)⟩,
      θ', (hθ · <| .inr ·), fun x => by simpa using h (Sum.elim 0 x)⟩
  · intro ⟨⟨θ, hθ, h⟩, θ', hθ', h'⟩
    exact ⟨fromCols θ θ', fun j => Sum.rec (hθ j) (hθ' j), by simp +contextual [mulVec_add, h, h']⟩

theorem mem_hom_infComap [Fintype μ] {s : Matrix ι μ R} {t} :
    s ∈ w''.hom (w.infComap t w') ↔ s ∈ w''.hom w ∧ t * s ∈ w''.hom w' := by
  have solves (y : w.Var → R) (y' : w'.Var → R) (z) :
      (w.infComap t w').eqn *ᵥ Sum.elim y (-y') = 0 ∧
        (w.infComap t w').out *ᵥ Sum.elim y (-y') = z ↔
        (w.eqn *ᵥ y = 0 ∧ w.out *ᵥ y = z) ∧ w'.eqn *ᵥ y' = 0 ∧ w'.out *ᵥ y' = t *ᵥ z := by
    simp [mulVec_neg, add_neg_eq_zero]
    grind
  constructor
  · intro ⟨θ, hθ, h⟩
    obtain ⟨θ, θ', rfl⟩ : ∃ θ₁ θ₂, fromRows θ₁ (-θ₂) = θ :=
      ⟨_, -_, by rw [neg_neg, fromRows_toRows]⟩
    simp only [fromRows_mulVec θ, neg_mulVec, solves] at h
    refine ⟨⟨θ, fun j => hθ (.inl j), fun x zero => (h x zero).1⟩, θ',
      fun j => ?_, fun x zero => ?_⟩
    · simpa using hθ (.inr j)
    · simpa using (h x zero).2
  · intro ⟨⟨θ, hθ, h⟩, θ', hθ', h'⟩
    refine ⟨fromRows θ (-θ'), Sum.rec hθ (by simpa using! hθ'), fun x zero => ?_⟩
    rw [fromRows_mulVec θ, neg_mulVec, solves]
    exact ⟨h x zero, by simpa using h' x zero⟩

end PositivePrimitiveFormula

open PositivePrimitiveFormula

variable [Preorder T]

variable (vol) in
structure IsLogVolume : Prop where
  mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] (l : Matrix κ' κ R)
    {v : Matrix κ ι R} (θ : Matrix ι ι' R) {a a'}, θ.RespectsLabels a' a →
    Fintype.card κ' = Fintype.card κ → v.mulVec.Surjective → (l * v * θ).mulVec.Surjective →
    vol (l * v * θ) a' ≤ vol v a
  add_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R} u
    {v' : Matrix κ' ι' R} a a', v.mulVec.Surjective → v'.mulVec.Surjective →
    vol v a + vol v' a' ≤ vol (fromBlocks v u 0 v') (Sum.elim a a')
  fromBlocks_eq : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} a a', v.mulVec.Surjective → v'.mulVec.Surjective →
    vol (fromBlocks v 0 0 v') (Sum.elim a a') = vol v a + vol v' a'

namespace IsLogVolume

variable [Fintype ι] [Fintype κ] (h : IsLogVolume vol)
include h

theorem vol_le_of_ker_mul_le_ker {κ' ι'} [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} (θ : Matrix ι ι' R) {a a'} (respects : θ.RespectsLabels a' a)
    (hv : (v * θ).mulVec.Surjective) (hv' : v'.mulVec.Surjective)
    (ker : ∀ x, v *ᵥ θ *ᵥ x = 0 → v' *ᵥ x = 0)
    (card : Fintype.card κ' = Fintype.card κ := by simp; ring) :
    vol v' a' ≤ vol v a := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have factor : v' * u * v * θ = v' := ext_iff_mulVec.2 fun x => by
    have inverse (y) : v *ᵥ θ *ᵥ u *ᵥ y = y := by simpa using congr($hu *ᵥ y)
    simpa [mulVec_sub, sub_eq_zero, inverse] using ker (u *ᵥ v *ᵥ θ *ᵥ x - x)
  have onto : v.mulVec.Surjective := fun y => (hv y).imp' θ.mulVec (by simp)
  simpa only [factor] using h.mul_mul_le (v' * u) θ respects card onto (by rwa [factor])

theorem eq_of_ker {κ'} [Fintype κ'] {v : Matrix κ ι R} {v' : Matrix κ' ι R} (a)
    (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) (ker : ∀ x, v *ᵥ x = 0 ↔ v' *ᵥ x = 0)
    (card : Fintype.card κ = Fintype.card κ' := by simp; ring) : vol v a = vol v' a := by
  classical
  exact (h.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv (by simp [ker]) card).antisymm
    (h.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv' (by simp [ker]) card.symm)

theorem of_isEmpty {_ : Fintype μ} [IsEmpty μ] (v : Matrix μ ι R) (a) : vol v a = 0 := by
  have onto {κ ι : Type} [IsEmpty κ] [Fintype ι] (v : Matrix κ ι R) : v.mulVec.Surjective :=
    Function.surjective_to_subsingleton _
  have same : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a := by
    apply le_antisymm <;> exact h.vol_le_of_ker_mul_le_ker 0 (by simp [RespectsLabels]) (onto _)
      (onto _) (by simp [funext_iff]) (by simp)
  simpa [same] using h.fromBlocks_eq a a (onto v) (onto v)

theorem degree_of_isEmpty (w : PositivePrimitiveFormula R T ι) [IsEmpty w.Eqn] :
    w.degree vol = vol w.out w.label := by
  rw [degree, h.of_isEmpty w.eqn, sub_zero]
  exact h.eq_of_ker _ surjective_rows (fun y => (w.onto 0 y).imp fun _ => And.right)
    (by simp [funext_iff]) (by simp)

theorem degree_le_degree_of_one_mem_hom [DecidableEq ι] {w w' : PositivePrimitiveFormula R T ι}
    (le : 1 ∈ w.hom w') : w.degree vol ≤ w'.degree vol := by
  classical
  obtain ⟨θ, hθ, solves⟩ := le
  let labels := Sum.elim w.label w'.label
  let triangular := fromBlocks w.rows (fromRows 0 w'.out) 0 w'.eqn
  let diagonal := fromBlocks w.eqn 0 0 w'.rows
  let Q : Matrix (w.Var ⊕ w'.Var) (w.Var ⊕ w'.Var) R := fromBlocks 1 0 θ 1
  have respects : Q.RespectsLabels labels labels := by
    simpa +contextual [Q, labels, RespectsLabels, Matrix.one_apply] using hθ
  have onto : (diagonal * Q).mulVec.Surjective := by
    simpa only [Function.comp_def, mulVec_mulVec] using
      (mulVec_surjective_fromBlocks_zero₂₁ surjective_eqn surjective_rows).comp
        (mulVec_surjective_iff_isUnit.2 (by simp [Q] : IsUnit Q))
  have ker : ∀ x, diagonal *ᵥ Q *ᵥ x = 0 → triangular *ᵥ x = 0 := by
    simp +contextual [diagonal, Q, triangular, mulVec_add, solves, ← Sum.elim_add_add]
  refine sub_le_sub_iff.2 ?_
  calc vol w.rows w.label + vol w'.eqn w'.label ≤ vol triangular labels :=
        h.add_le _ _ _ surjective_rows surjective_eqn
    _ ≤ vol diagonal labels := h.vol_le_of_ker_mul_le_ker Q respects onto
      (mulVec_surjective_fromBlocks_zero₂₁ surjective_rows surjective_eqn) ker
    _ = vol w'.rows w'.label + vol w.eqn w.label :=
      (h.fromBlocks_eq _ _ surjective_eqn surjective_rows).trans (add_comm ..)

theorem degree_add (w : PositivePrimitiveFormula R T ι) (t : Matrix κ ι R) (w' : PositivePrimitiveFormula R T κ) :
    (w.mapSup t w').degree vol + (w.infComap t w').degree vol = w.degree vol + w'.degree vol := by
  have same_rows (a) : vol (w.infComap t w').rows a = vol (fromBlocks w.rows 0 0 w'.rows) a :=
    h.eq_of_ker a surjective_rows
      (mulVec_surjective_fromBlocks_zero₂₁ surjective_rows surjective_rows)
      (by simp +contextual [fromCols_mulVec, and_comm, iff_def])
  simp only [degree, same_rows, h.fromBlocks_eq, surjective_rows, surjective_eqn]
  ring

variable [Nonempty T]

abbrev premodule : Premodule R where
  Obj ι _ := PositivePrimitiveFormula R T ι
  hom := hom
  mapSup w t w' := w.mapSup t w'
  infComap w t w' := w.infComap t w'
  val := degree vol
  nonempty ι _ := by classical exact ⟨box (Classical.arbitrary _)⟩
  one_mem _ := one_mem_relabel_hom le_refl
  mul_mem := mul_mem_hom
  mem_mapSup := mem_mapSup_hom
  mem_infComap := mem_hom_infComap
  val_mono := h.degree_le_degree_of_one_mem_hom
  modular := h.degree_add

open Premodule (toSub mem_toSub_hom toSub_mapSup toSub_infComap val_toSub)

local notation "φ" => toSub (premodule h)

noncomputable def lattice (a : T) : h.premodule.completion.Sub Unit := φ (box fun _ => a)

variable [DecidableEq κ] (b : κ → T)

theorem toSub_box : φ (box b) = Sub.box fun j => h.lattice (b j) := by
  have maps {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {a b}
      {t : Matrix κ ι R} (ht : t.RespectsLabels a b) : t ∈ (φ (box a)).hom (φ (box b)) :=
    mem_toSub_hom ⟨t, ht, by simp⟩
  exact Sub.eq_pi_iff.2 fun j =>
    ⟨maps fun k _ => RespectsLabels.one le_rfl k j,
      maps (by simp +contextual [RespectsLabels, selectionMatrix])⟩

theorem val_box : val (Sub.box fun j => h.lattice (b j)) = vol (1 : Matrix κ κ R) b := by
  rw [← toSub_box, val_toSub]
  exact h.degree_of_isEmpty (box b)

theorem val_mapSup_box (v : Matrix κ ι R) (a : ι → T) :
    val ((Sub.box fun i => h.lattice (a i)).mapSup v (.box fun j => h.lattice (b j))) =
      vol (v.fromCols 1) (Sum.elim a b) := by
  classical
  rw [← toSub_box, ← toSub_box, ← toSub_mapSup, val_toSub]
  simpa using! h.degree_of_isEmpty ((box a).mapSup v (box b))

theorem exists_action {G : Type} [Monoid G] [MulAction G T] (d : G → ℝ)
    (invariant : ∀ (g : G) {κ ι} [Fintype κ] [Fintype ι] {v : Matrix κ ι R}, v.mulVec.Surjective →
      ∀ a, vol v ((g • ·) ∘ a) = vol v a - d g * Fintype.card κ) :
    ∃ c : Action _ G, (∀ g a, (c g).app (h.lattice a) = h.lattice (g • a)) ∧
      ∀ g, (∀ a : T, g • a ≤ a) → ∀ {ι} [Fintype ι] (S : Sub _ ι), (c g).app S ≤ S := by
  classical
  let ψ (g : G) {ι : Type} [Fintype ι] (w : PositivePrimitiveFormula R T ι) := φ (w.relabel (g • ·))
  have shift (g) {ι : Type} [Fintype ι] (w : PositivePrimitiveFormula R T ι) :
      val (ψ g w) = val (φ w) - d g * Fintype.card ι := by
    rw [val_toSub, val_toSub]
    show vol w.rows ((g • ·) ∘ w.label) - vol w.eqn ((g • ·) ∘ w.label) = w.degree vol - _
    rw [invariant g surjective_rows, invariant g surjective_eqn, degree, Fintype.card_sum,
      Nat.cast_add]
    ring
  have commutes (g) {ι κ : Type} [Fintype ι] [Fintype κ] (w : PositivePrimitiveFormula R T ι) (t w') :
      ψ g (w.infComap (κ := κ) t w') = (ψ g w).infComap t (ψ g w') := by
    simp only [ψ, ← toSub_infComap, relabel, Sum.comp_elim]
  have dense (ι) [Fintype ι] := h.premodule.denseRange_toSub ι
  choose r exact agree using fun g => exists_extension_of_denseRange (ψ := ψ g) (.id R) dense
    (fun w t w' => ⟨toSub_infComap .., commutes g w t w'⟩) (by simp [shift])
  let M := h.premodule.completion
  have ext {c c' : M.Hom M} (eq : ∀ ι [Fintype ι] w, c.app (φ w : M.Sub ι) = c'.app (φ w)) :
      c = c' :=
    Hom.ext fun ι _ S => (dense ι).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) (eq ι)
  let c : M.Action G :=
    { toFun g := ⟨r g, exact g⟩
      map_one' := ext fun _ _ w => by simpa only [ψ, one_smul] using! agree 1 w
      map_mul' g g' := ext fun _ _ w => by
        simp only [Hom.mul_app, agree, ψ, mul_smul]
        rfl }
  refine ⟨c, fun g a => agree g _, fun g le _ _ S => ?_⟩
  refine (dense _).induction_on S (isClosed_le (by fun_prop) (by fun_prop)) fun w => ?_
  exact (agree g w).trans_le (Sub.one_mem_hom_iff_le.1 (mem_toSub_hom (one_mem_relabel_hom le)))

end IsLogVolume

end ValuedModule
