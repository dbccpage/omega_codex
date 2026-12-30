import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Inverse.KoszulHomology.Depth
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section

namespace FormsAsCovers.Infinity.True.Inverse.Down

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes MvPolynomial Function
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {r : ℕ} {R : Type} [Ring R] (a : ℤ) (I : Set (Fin (r + 1))) (E : ModuleCat.{0} R) {W : ModuleCat.{0} R} {b e : ℤ} {μ ν : Fin (r + 1) →₀ ℕ}

variable (r) in
abbrev plain : Coords (spaceDeg r) r := ⟨X, (space r).mem, (space r).central⟩

def Valid (b : ℤ) (μ : Fin (r + 1) →₀ ℕ) : Prop := Finsupp.weight (fun _ => (1 : ℤ)) μ = b - a ∧ ∀ i ∈ I, μ i = 0

def piece (b : ℤ) : ModuleCat.{0} R := .of R (Subtype (Valid a I b) →₀ E)

def gen (b : ℤ) (μ : Fin (r + 1) →₀ ℕ) : E ⟶ piece a I E b := if h : Valid a I b μ then ModuleCat.ofHom (Finsupp.lsingle ⟨μ, h⟩) else 0

variable {a I E}

def send (f : (Fin (r + 1) →₀ ℕ) → (E ⟶ W)) : piece a I E b ⟶ W := ModuleCat.ofHom (Finsupp.lsum ℕ fun μ => (f μ.1).hom)

theorem gen_zero (h : ¬Valid a I b μ) : gen a I E b μ = 0 := dite_eq_right h

@[reassoc] theorem gen_send (h : Valid a I b μ) (f : _ → (E ⟶ W)) : gen a I E b μ ≫ send f = f μ := by
  rw [gen, dite_eq_left h]; exact ModuleCat.hom_ext (Finsupp.lsum_comp_lsingle ..)

theorem piece_ext {f g : piece a I E b ⟶ W} (h : ∀ μ, Valid a I b μ → gen a I E b μ ≫ f = gen a I E b μ ≫ g) : f = g :=
  ModuleCat.hom_ext (Finsupp.lhom_ext' fun μ => by have := h μ μ.2; rw [gen, dite_eq_left μ.2] at this; exact congrArg ModuleCat.Hom.hom this)

variable (a I E b e) in
def raise : MvPolynomial (Fin (r + 1)) ℤ →+ (piece a I E b ⟶ piece a I E e) :=
  ((basisMonomials _ ℤ).constr ℤ fun ν => send (a := a) (I := I) (b := b) fun μ => gen a I E e (ν + μ)).toAddMonoidHom

@[reassoc] theorem gen_raise (h : Finsupp.weight (fun _ => (1 : ℤ)) ν = e - b) (c : ℤ) : gen a I E b μ ≫ raise a I E b e (monomial ν c) = c • gen a I E e (ν + μ) := by
  rw [show monomial ν c = c • basisMonomials _ ℤ ν by simp [smul_monomial, -zsmul_eq_mul], map_zsmul, Preadditive.comp_zsmul]
  refine congrArg _ ((congrArg _ (Module.Basis.constr_basis _ ℕ ..)).trans ?_)
  by_cases v : Valid a I b μ
  · exact gen_send v _
  · rw [gen_zero v, zero_comp, gen_zero fun k => v ⟨by have := k.1; rw [map_add] at this; omega, fun i m => (Nat.add_eq_zero_iff.1 (k.2 i m)).2⟩]

attribute [irreducible] piece gen send raise

theorem by_monomials {p : MvPolynomial (Fin (r + 1)) ℤ → Prop} {x} (h : x ∈ spaceDeg r b) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (one : ∀ ν c, Finsupp.weight (fun _ => (1 : ℤ)) ν = b → p (monomial ν c)) : p x := by
  induction h using IsWeightedHomogeneous.induction_on <;> simp [*]

attribute [elab_as_elim] by_monomials

variable (a I E) in
abbrev freeOn : GrMod (spaceDeg r) (ModuleCat.{0} R) := .mk' (piece a I E) (fun b e x _ => raise a I E b e x) (by simp)
  (fun b _ => piece_ext fun μ _ => (gen_raise (ν := 0) (by simp) 1).trans (by simp)) fun b e k x y p q _ => by
  clear * - p q
  refine by_monomials p (by simp) (by simp +contextual [mul_add]) fun ν c p => by_monomials q (by simp) (by simp +contextual [add_mul]) fun κ d q => piece_ext fun μ _ => ?_
  rw [monomial_mul_monomial, gen_raise (by simp [p, q]), gen_raise_assoc p, Preadditive.zsmul_comp, gen_raise q, smul_smul, mul_comm, add_assoc]

def freeHom {N : GrMod (spaceDeg r) (ModuleCat.{0} R)} (f : ∀ b, _ → (E ⟶ N.obj b)) (z : ∀ b μ, ¬Valid a I b μ → f b μ = 0)
    (h : ∀ b e μ ν c, Finsupp.weight (fun _ => (1 : ℤ)) ν = e - b → f b μ ≫ N.act b e (monomial ν c) = c • f e (ν + μ)) : freeOn a I E ⟶ N :=
  GrMod.homMk (fun b => send (f b)) fun b e x m => by
  rw [GrMod.mk'_act m]
  refine by_monomials m (by simp) (by simp +contextual) fun ν c p => piece_ext fun μ v => ?_
  rw [gen_raise_assoc p, gen_send_assoc v, h _ _ _ _ _ p, Preadditive.zsmul_comp]
  by_cases v : Valid a I e (ν + μ); exacts [by rw [gen_send v], by rw [gen_zero v, z _ _ v, zero_comp]]

theorem gen_act (h : Finsupp.weight (fun _ => (1 : ℤ)) ν = e - b) (c : ℤ) : gen a I E b μ ≫ (freeOn a I E).act b e (monomial ν c) = c • gen a I E e (ν + μ) := by
  rw [GrMod.mk'_act (isWeightedHomogeneous_monomial _ _ _ h), gen_raise h]

variable (a I R) in
def freeF : ModuleCat.{0} R ⥤ GrMod (spaceDeg r) (ModuleCat.{0} R) where
  obj := freeOn a I
  map f := freeHom (fun b μ => f ≫ gen a I _ b μ) (by simp +contextual [gen_zero]) fun _ _ _ _ _ p => by rw [Category.assoc, gen_act p, Preadditive.comp_zsmul]
  map_id _ := GrMod.hom_ext fun _ => piece_ext fun _ v => gen_send v _
  map_comp _ _ := GrMod.hom_ext fun _ => piece_ext fun _ v => show _ ≫ send _ = _ ≫ send _ ≫ send _ by simp [gen_send v, gen_send_assoc v]

instance : (freeF R a I).Additive := ⟨GrMod.hom_ext fun _ => piece_ext fun _ v => show _ ≫ send _ = _ ≫ (send _ + send _) by simp [gen_send v]⟩

variable [BigLength R] {K : CochainComplex (ModuleCat.{0} R) ℤ} {j : ℤ}

theorem gradedHomologyLength_eq_zero_of_isZero {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : ℤ → S} [GradedRing 𝒜] {K : GradedComplex 𝒜 R} (h : IsZero ((K.X j).obj b)) : rl K b j = 0 :=
  gradedHomologyLength_eq_elength_part.trans (elength_zero (ShortComplex.isZero_homology_of_isZero_X₂ _ h))

theorem gradedHomologyLength_free_eq_zero (h : ∀ μ, ¬Valid a I b μ) : rl (((freeF R a I).mapHomologicalComplex _).obj K) b j = 0 :=
  gradedHomologyLength_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2 (piece_ext fun μ v => absurd v (h μ)))

theorem kl_free {l : List (Fin (r + 1))} (nd : l.Nodup) (h : ∀ i, i ∈ I ↔ i ∉ l) (ne : b ≠ a) :
    kl (l.map (plain r).axes.cen) (((freeF R a I).mapHomologicalComplex _).obj K) b j = 0 := by
  induction l generalizing I with
  | nil => exact gradedHomologyLength_free_eq_zero fun μ v => by have := v.1; rw [show μ = 0 from Finsupp.ext fun i => v.2 i (by simp [h]), map_zero] at this; omega
  | cons i l ih =>
  rw [List.nodup_cons] at nd
  have val {b μ} : Valid a (insert i I) b μ ↔ Valid a I b μ ∧ μ i = 0 := by simp [Valid]; tauto
  have up {b μ} : Valid a I b (.single i 1 + μ) ↔ Valid a I (b + -1) μ := and_congr (by simp [Finsupp.weight_single]; omega)
    (forall₂_congr fun k m => by simp [show i ≠ k by rintro rfl; simp [h] at m])
  let p : freeF R a I ⟶ freeF R a (insert i I) := ⟨fun E => freeHom (gen a (insert i I) E) (fun _ _ v => gen_zero fun k => v (val.1 k).1) fun _ _ _ _ _ p => gen_act p _,
    fun E F f => GrMod.hom_ext fun b => piece_ext fun μ v => show _ ≫ send _ ≫ send _ = _ ≫ send _ ≫ send _ by
      by_cases k : Valid a (insert i I) b μ <;> simp [gen_send_assoc, gen_send, gen_zero, v, k]⟩
  refine (kl_quotient _ ((p.mapHomologicalComplex _).app K) fun j b => ?_).trans (ih nd.2 (by simp only [Set.mem_insert_iff, h]; grind))
  let x : piece a I (K.X j) (b + -1) ⟶ piece a I (K.X j) b := (freeOn a I (K.X j)).act (b + -1) b (X i)
  let q : piece a I (K.X j) b ⟶ piece a (insert i I) (K.X j) b := send (gen a _ _ b)
  let s : piece a (insert i I) (K.X j) b ⟶ piece a I (K.X j) b := send (gen a _ _ b)
  let t : piece a I (K.X j) b ⟶ piece a I (K.X j) (b + -1) := send fun μ => if μ i = 0 then 0 else gen a _ _ _ (μ - .single i 1)
  have act μ : gen a I _ _ μ ≫ x = gen a I _ b (.single i 1 + μ) := (gen_act (by simp [Finsupp.weight_single]) 1).trans (one_smul ..)
  have ex := ShortComplex.Splitting.shortExact (S := .mk x q (piece_ext fun μ v => by rw [reassoc_of% act, gen_send (up.2 v), gen_zero (by simp [val]), comp_zero]))
    ⟨t, s, piece_ext fun μ v => by simp [reassoc_of% act, t, gen_send (up.2 v)], piece_ext fun μ v => by simp [s, q, gen_send_assoc v, gen_send (val.1 v).1],
      piece_ext fun μ v => by
      by_cases z : μ i = 0 <;> simp [t, q, s, gen_send_assoc, gen_send, gen_zero, val, v, z, act]
      rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))]⟩
  exact ⟨ex.moduleCat_injective_f, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ex.exact, ex.moduleCat_surjective_g⟩

variable (a) in
theorem exists_free (V : GradedComplex (spaceDeg r) R) : ∃ F V', Tri F V V' ∧ (∀ j, rl V' a j = 0) ∧ (∀ b < a, ∀ j, rl F b j = 0) ∧ ∀ b ≠ a, ∀ j, kl (all (plain r)) F b j = 0 := by
  let ε : GrMod.eval (spaceDeg r) _ a ⋙ freeF R a ∅ ⟶ 𝟭 _ := ⟨fun N => freeHom (N := N) (fun b μ => N.act a b (monomial μ 1))
    (fun b μ v => GrMod.act_of_ne _ (isWeightedHomogeneous_monomial _ _ _ rfl) fun e => v ⟨by omega, by simp⟩) fun b e μ ν c p =>
      (N.act_comp' (isWeightedHomogeneous_monomial _ _ _ p) _ _).trans (by rw [← map_zsmul, smul_monomial, monomial_mul_monomial]; rfl),
    fun M N f => GrMod.hom_ext fun b => piece_ext fun μ v => show _ ≫ send _ ≫ send _ = _ ≫ send _ ≫ f.app b by
      rw [gen_send_assoc v, gen_send_assoc v, Category.assoc, gen_send v]; exact (f.comm ..).symm⟩
  have pos (μ : Fin (r + 1) →₀ ℕ) : Finsupp.weight (fun _ => (1 : ℤ)) μ = μ.degree := by simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
  refine ⟨_, _, tri_cone ((ε.mapHomologicalComplex _).app V), fun j => gradedHomologyLength_cone_eq_zero ?_, fun b l j => gradedHomologyLength_free_eq_zero (K := (part _ R a).obj V) fun μ v => by have := pos μ ▸ v.1; omega,
    fun b n j => by rw [all, List.ofFn_eq_map]; exact kl_free (K := (part _ R a).obj V) (List.nodup_finRange _) (by simp) n⟩
  have v : Valid (r := r) a ∅ a 0 := by simp [Valid]
  refine @quasiIso_of_isIso _ _ _ _ _ _ _ _ (@HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun j =>
    ⟨gen a ∅ _ a 0, piece_ext fun μ k => ?_, (gen_send v _).trans ((V.X j).act_one a)⟩) _ _
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by have := pos μ ▸ k.1; omega)
  exact (gen_send_assoc v _ _).trans (congrArg (· ≫ _) ((V.X j).act_one a))

end FormsAsCovers.Infinity.True.Inverse.Down
