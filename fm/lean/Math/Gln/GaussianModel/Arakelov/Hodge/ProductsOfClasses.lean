import Gln.GaussianModel.Arakelov.Hodge.Defs
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Kunneth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module

def cycles (S : Blocks) (m : ℤ) : Submodule ℂ (Form S) := (closed S).toSubmodule ⊓ charge S m

section
variable {S T : Blocks} {m n : ℤ} {a : Form S} {b : Form T}

theorem closed_basic (h : a ∈ closed S) : a ∈ basic S := h.imp fun _ => .imp_left And.left
theorem box_cycles (h : a ∈ cycles S m) (k : b ∈ cycles T n) : box a b ∈ cycles _ (m + n) := ⟨box_closed h.1 k.1, box_charge h.2 k.2⟩
theorem one_cycles : 1 ∈ cycles S 0 := ⟨(closed S).one_mem, by simp [mem_charge]⟩

@[elab_as_elim] theorem cycles_induction {P : Form S → Prop} (h : a ∈ cycles S m) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (pure : ∀ p q : ℕ, p - q = m → ∀ a ∈ closed S, a ∈ type S p q → P a) : P a :=
  Submodule.iSup_induction (motive := P) _ (closed_le h) (fun _ _ h => Submodule.iSup_induction (motive := P) _ h (fun e a h => pure _ _ e a h.1 h.2) zero add) zero add
end

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {U V W : Obj}

def times (a : Form V.S) (b : Form W.S) : Form (V ⊗ W).S := box a b

theorem times_cycles {a b m n} (h : a ∈ cycles V.S m) (k : b ∈ cycles W.S n) : times a b ∈ cycles (V ⊗ W).S (m + n) := box_cycles h k

def cross (x : (super γ).H V) (y : (super γ).H W) : (super γ).H (V ⊗ W) := H.pull (fst ..) x * H.pull (snd ..) y

section
variable {x x' : (super γ).H V} {y y' : (super γ).H W}

theorem chi_cross : (cross x y).chi = x.chi * y.chi := H.chi_box ..

theorem toH_box (x : Λ V.var γ) (y : Λ W.var γ) : toH γ (W := V ⊗ W) (Λ.box x y) = H.pull (snd ..) (toH γ y) * H.pull (fst ..) (toH γ x) := by
  rw [pull_toH, pull_toH, (commute_toH γ _ _).eq, ← map_mul]; exact congrArg _ (Λ.box_def x y)

theorem chi_par : x.par.chi = x.chi := by simpa using (H.chi_swap x 1).symm

theorem chi_iso (e : V ≅ W) (d : V.dim = W.dim) : (H.pull e.hom y).chi = y.chi := by
  simpa using chi_ext γ (u := 1) (v := 1) (f := e.hom) (g := 𝟙 W) (fun a => by rw [mul_one, mul_one]; exact ((normal_scaled γ).chi_iso e a d).trans (congrArg Λ.chi (Λ.pull_id a).symm)) y

theorem chi_nest : (H.pull (snd ..) y * H.pull (fst ..) x * cross x' y').chi = (x * x').chi * (y * y').chi := by
  rw [mul_assoc, H.chi_swap, H.chi_swap y, ← chi_cross]; simp [cross, mul_assoc]

theorem ext_dual (h : ∀ b, (b * x).chi = (b * x').chi) : x = x' := sub_eq_zero.1 (H.eq_zero fun b => by simp [mul_sub, h])

theorem ext_nest {u v : (super γ).H (V ⊗ W)} (h : ∀ x y, (H.pull (snd ..) y * H.pull (fst ..) x * u).chi = (H.pull (snd ..) y * H.pull (fst ..) x * v).chi) : u = v :=
  ext_dual fun b => by
    obtain ⟨b, rfl⟩ : ∃ c, H.pull (lift (snd V W) (fst ..)) c = b := ⟨H.pull (lift (snd ..) (fst ..)) b, by simp⟩
    induction b using H.box_induction <;> simp_all [add_mul]

@[elab_as_elim] theorem par_induction {P : (super γ).H V → Prop} (x) (add : ∀ a b, P a → P b → P (a + b)) (even : ∀ a, a.par = a → P a) (odd : ∀ a, a.par = -a → P a) : P x := by
  convert add ((2⁻¹ : ℂ) • (x + x.par)) ((2⁻¹ : ℂ) • (x - x.par)) (even _ (by simp [add_comm])) (odd _ (by simp [smul_sub])); module

theorem chi_odd (h : x.par = -x) : x.chi = 0 := by simpa [h, CharZero.neg_eq_self_iff] using chi_par (x := x)

theorem exists_parts (h : x.par = x) : ∃ a b, x = toH γ a + Complex.I • toH γ b := by
  have := exists_toH γ x
  rwa [H.of_even, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero] at this

theorem ext_even (p : x.par = x) (q : x'.par = x') (h : ∀ a, (toH γ a * x).chi = (toH γ a * x').chi) : x = x' := ext_dual fun b =>
  par_induction b (by simp +contextual [add_mul]) (fun b e => by obtain ⟨a, b, rfl⟩ := exists_parts e; simp [add_mul, h])
    fun b e => by rw [chi_odd, chi_odd] <;> simp [*]

variable (γ V) in
theorem exists_dual : ∃ D : Dual ℂ ((super γ).H V) →ₗ[ℂ] (super γ).H V, ∀ φ b, (b * D φ).chi = φ b :=
  let e := ((LinearMap.mul ℂ ((super γ).H V)).flip.compr₂ H.chi).linearEquivOfInjective (fun _ _ e => ext_dual fun b => congr($e b)) Subspace.dual_finrank_eq.symm
  ⟨e.symm, fun φ b => congr($(e.apply_symm_apply φ) b)⟩
end

variable [Algebra Qbar ℂ]

namespace Arrow
open MvPolynomial

@[simps hom] def comp (f : Arrow U V) (g : Arrow V W) : Arrow U W := ⟨f.hom ≫ g.hom, g.fn ∘ f.fn, fun s => by
  choose p mem red val using f.lifts
  obtain ⟨q, m, r, v⟩ := g.lifts s
  have all : U.e.reduce.comp (aeval p) = f.hom.map.alg.comp V.e.reduce := algHom_ext fun s => (congrArg U.e.reduce (aeval_X ..)).trans (red s)
  have : aeval p q ∈ U.S.forms Qbar (U.e.degree.symm (f.hom.map.deg (V.e.degree (V.e.degree.symm _)))) :=
    (U.S.space Qbar).aeval_mem (U.e.degree.symm.toAddMonoidHom.comp (f.hom.map.deg.comp V.e.degree.toAddMonoidHom)) mem m
  exact ⟨aeval p q, by rwa [AddEquiv.apply_symm_apply] at this,
    congr($all q).trans (congrArg f.hom.map.ring r), fun x => by simp only [Function.comp, v, comp_aeval_apply, ← val]⟩⟩

theorem degree_inl (i) : (V ⊗ W).e.degree (Pi.single (.inl i) 1) = (CartesianMonoidalCategory.fst V W).map.deg (V.e.degree (Pi.single i 1)) :=
  Prod.ext (congrArg V.e.degree (funext fun j => by by_cases e : j = i; exacts [e ▸ by simp, (Pi.single_eq_of_ne (Sum.inl_injective.ne e) _).trans (by simp [e])]))
    (W.e.degree.map_eq_zero_iff.2 (by ext; simp))

theorem degree_inr (i) : (V ⊗ W).e.degree (Pi.single (.inr i) 1) = (CartesianMonoidalCategory.snd V W).map.deg (W.e.degree (Pi.single i 1)) :=
  Prod.ext (V.e.degree.map_eq_zero_iff.2 (by ext; simp))
    (congrArg W.e.degree (funext fun j => by by_cases e : j = i; exacts [e ▸ by simp, (Pi.single_eq_of_ne (Sum.inr_injective.ne e) _).trans (by simp [e])]))

theorem reduce_inl (i j) : (V ⊗ W).e.reduce (X ⟨.inl i, j⟩) = (CartesianMonoidalCategory.fst V W).map.ring (V.e.reduce (X ⟨i, j⟩)) := by
  have := V.e.prodReduce_inl W.e (X ⟨i, j⟩); rwa [rename_X] at this

theorem reduce_inr (i j) : (V ⊗ W).e.reduce (X ⟨.inr i, j⟩) = (CartesianMonoidalCategory.snd V W).map.ring (W.e.reduce (X ⟨i, j⟩)) := by
  have := V.e.prodReduce_inr W.e (X ⟨i, j⟩); rwa [rename_X] at this

@[simps hom] def lift (f : Arrow U V) (g : Arrow U W) : Arrow U (V ⊗ W) := ⟨CartesianMonoidalCategory.lift f.hom g.hom, fun x => join (f.fn x, g.fn x), by
  rintro ⟨i | i, j⟩
  · have := f.lifts ⟨i, j⟩
    rw [← lift_fst f.hom g.hom] at this
    rwa [degree_inl, reduce_inl]
  · have := g.lifts ⟨i, j⟩
    rw [← lift_snd f.hom g.hom] at this
    rwa [degree_inr, reduce_inr]⟩

variable (V W)

@[simps hom] def id : Arrow V V := ⟨𝟙 V, _root_.id, fun s =>
  ⟨X s, show X s ∈ V.S.forms Qbar (V.e.degree.symm (V.e.degree _)) by rw [AddEquiv.symm_apply_apply]; exact isWeightedHomogeneous_X .., rfl, by simp⟩⟩

@[simps hom] def fst : Arrow (V ⊗ W) V := ⟨CartesianMonoidalCategory.fst .., left, fun ⟨i, j⟩ => by rw [← degree_inl, ← reduce_inl]; exact (id (V ⊗ W)).lifts ⟨.inl i, j⟩⟩

@[simps hom] def snd : Arrow (V ⊗ W) W := ⟨CartesianMonoidalCategory.snd .., right, fun ⟨i, j⟩ => by rw [← degree_inr, ← reduce_inr]; exact (id (V ⊗ W)).lifts ⟨.inr i, j⟩⟩

variable {V W}

@[simp] theorem pull_id (a) : (id V).pull a = a := IsMap.pull_id _
@[simp] theorem pull_comp (f : Arrow U V) (g : Arrow V W) (a) : (f.comp g).pull a = f.pull (g.pull a) := (g.isMap.pull_pull f.isMap).symm
@[simp] theorem pull_fst (f : Arrow U V) (g : Arrow U W) (a) : (f.lift g).pull ((fst V W).pull a) = f.pull a := (pull_comp ..).symm
@[simp] theorem pull_snd (f : Arrow U V) (g : Arrow U W) (a) : (f.lift g).pull ((snd V W).pull a) = g.pull a := (pull_comp ..).symm
theorem times_eq (a : Form V.S) (b : Form W.S) : times a b = (fst V W).pull a * (snd V W).pull b := rfl
theorem pull_cycles (f : Arrow V W) {a m} (h : a ∈ cycles W.S m) : f.pull a ∈ cycles V.S m := ⟨f.isMap.pull_closed h.1, f.isMap.pull_charge h.2⟩

end Arrow

@[simps hom] def Arrow.of (f : V ⟶ W) : Arrow V W :=
  have h (s : W.S.Var) := (V.e.deg_eq (V.e.degree.symm _)).le ((V.e.degree.apply_symm_apply _).symm ▸ f.map.map_mem ((W.e.system s.1).mem s.2))
  ⟨f, fun x s => (h s).choose.aeval x, fun s => ⟨_, (h s).choose_spec.1, (h s).choose_spec.2, fun _ => rfl⟩⟩

theorem mem_cycles {S a p q} (h : a ∈ closed S) (k : a ∈ type S p q) : a ∈ cycles S (p - q) := ⟨h, type_le_charge k⟩

theorem recast {S a m n} (h : a ∈ cycles S m) (e : m = n := by omega) : a ∈ cycles S n := e ▸ h

theorem bar_cycles {S a m} (h : a ∈ cycles S m) : a.bar ∈ cycles S (-m) := ⟨bar_closed h.1, bar_charge h.2⟩

theorem isBlock_id (V : Obj) : IsBlock (𝟙 V) id := (exists_block (X := V) (Y := V) id (fun _ => rfl) fun _ => rfl).elim fun _ h => h.eq_id ▸ h

end Arakelov.Hodge
