import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.PuppeSequence
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.MilnorSquares
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Function Set unitInterval

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

def co (f : C(X, Y)) : C(Y, ℂ) →+* C(X, ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ f).toRingHom

@[simp] theorem co_apply (f : C(X, Y)) (φ x) : co f φ x = φ (f x) := rfl

theorem k0_map_map_of_comm_square {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D] {f : B →+* A} {g : C →+* A} {u : D →+* B}
    {v : D →+* C} {x} (h : ∀ d, f (u d) = g (v d)) : K0.map f (K0.map u x) = K0.map g (K0.map v x) := by
  rw [K0_map_map, K0_map_map, show f.comp u = g.comp v from RingHom.ext h]

theorem descend [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) (φ : C(X, ℂ)) (h : ∀ x y, f x = f y → φ x = φ y) :
    ∃ ψ : C(Y, ℂ), ∀ x, ψ (f x) = φ x := by
  let q : C(X, range f) := ⟨rangeFactorization f, f.continuous.rangeFactorization⟩
  have hq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous rangeFactorization_surjective
  have h' : FactorsThrough φ q := fun x y e => h x y (congrArg Subtype.val e)
  obtain ⟨ψ, hψ⟩ := (hq.lift φ h').exists_restrict_eq (isCompact_range f.continuous).isClosed
  exact ⟨ψ, fun x => (DFunLike.congr_fun hψ (q x)).trans (DFunLike.congr_fun (hq.lift_comp φ h') x)⟩

theorem descend₂ [CompactSpace X] [CompactSpace Z] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) (g : C(Z, Y)) (φ : C(X, ℂ)) (χ : C(Z, ℂ))
    (h₁ : ∀ x y, f x = f y → φ x = φ y) (h₂ : Injective g) (h₃ : ∀ x z, f x = g z → φ x = χ z) :
    ∃ ψ : C(Y, ℂ), (∀ x, ψ (f x) = φ x) ∧ ∀ z, ψ (g z) = χ z := by
  obtain ⟨ψ, h⟩ := descend ⟨Sum.elim f g, by fun_prop⟩ ⟨Sum.elim φ χ, by fun_prop⟩ (by
    rintro (x | x) (y | y) e
    exacts [h₁ x y e, h₃ x y e, (h₃ y x e.symm).symm, congrArg χ (h₂ e)])
  exact ⟨ψ, fun x => h (.inl x), fun z => h (.inr z)⟩

theorem descend_rel [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) {B : Set Y} (hB : IsClosed B) (φ : C(X, ℂ)) (χ : C(Y, ℂ))
    (h₁ : ∀ x y, f x ∉ B → f x = f y → x = y) (h₃ : ∀ x, f x ∈ B → φ x = χ (f x)) : ∃ ψ : C(Y, ℂ), co f ψ = φ ∧ ∀ y ∈ B, ψ y = χ y := by
  have := isCompact_iff_compactSpace.1 hB.isCompact
  obtain ⟨ψ, h, h'⟩ := descend₂ f (⟨Subtype.val, by fun_prop⟩ : C(B, Y)) φ (χ.restrict B) 
    (fun x y e => (em (f x ∈ B)).elim (fun k => by rw [h₃ x k, h₃ y (e ▸ k), e]) fun k => by rw [h₁ x y k e]) Subtype.val_injective
    (by rintro x ⟨y, hy⟩ (rfl : f x = y); exact h₃ x hy)
  exact ⟨ψ, ContinuousMap.ext h, fun y hy => h' ⟨y, hy⟩⟩

theorem milnor_of_glue [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [CompactSpace W] [T2Space Y] [T2Space W]
    {f : C(X, Y)} {g : C(X, Z)} {u : C(Y, W)} {v : C(Z, W)} (s : IsGlue f g u v) : Milnor (co f) (co g) (co u) (co v) where
  comm d := by ext; simp [s.comm]
  surj φ := (descend f φ fun _ _ e => congrArg φ (s.inj_f e)).imp fun _ => ContinuousMap.ext
  ex b c h := by
    have h3 (y z) (e : u y = v z) : b y = c z := by
      obtain ⟨x, rfl⟩ := s.mem y z e
      exact (DFunLike.congr_fun h x).trans (congrArg c (s.inj_v ((s.comm x).symm.trans e)))
    obtain ⟨ψ, h1, h2⟩ := descend₂ u v b c (fun x y e => by
      by_cases k : ∃ z, u x = v z
      · grind
      · refine congrArg b (s.injOn ?_ ?_ e) <;> rintro ⟨a, rfl⟩
        exacts [k ⟨_, s.comm a⟩, k ⟨_, e.trans (s.comm a)⟩]) s.inj_v h3
    exact ⟨ψ, ContinuousMap.ext h1, ContinuousMap.ext h2⟩
  inj d d' h h' := by
    ext w
    obtain ⟨y, rfl⟩ | ⟨z, rfl⟩ := s.cover w
    exacts [DFunLike.congr_fun h y, DFunLike.congr_fun h' z]

def dblSubring (A : Set X) : Subring (C(X, ℂ) × C(X, ℂ)) where
  carrier := {φ | ∀ x ∈ A, φ.1 x = φ.2 x}
  mul_mem' := by simp +contextual
  one_mem' := by simp
  add_mem' := by simp +contextual
  zero_mem' := by simp
  neg_mem' := by simp

def Dbl (A : Set X) : Type := dblSubring A

namespace Dbl
variable (A : Set X) {B : Set Y}
instance instCommRing : CommRing (Dbl A) := inferInstanceAs (CommRing (dblSubring A))
instance instTopologicalSpace : TopologicalSpace (Dbl A) := inferInstanceAs (TopologicalSpace (dblSubring A))
instance [CompactSpace X] : IsTopologicalRing (Dbl A) := inferInstanceAs (IsTopologicalRing (dblSubring A))
def fst : Dbl A →+* C(X, ℂ) := (RingHom.fst _ _).comp (dblSubring A).subtype
def snd : Dbl A →+* C(X, ℂ) := (RingHom.snd _ _).comp (dblSubring A).subtype
def diag : C(X, ℂ) →+* Dbl A := ((RingHom.id _).prod (.id _)).codRestrict (dblSubring A) fun _ _ _ => rfl
variable {A}
def mk (φ ψ : C(X, ℂ)) (h : ∀ x ∈ A, φ x = ψ x) : Dbl A := ⟨(φ, ψ), h⟩
theorem prop (a : Dbl A) {x} (h : x ∈ A) : fst A a x = snd A a x := a.2 x h
theorem ext {a b : Dbl A} (h : fst A a = fst A b) (h' : snd A a = snd A b) : a = b := Subtype.ext (Prod.ext h h')
def map (f : C(X, Y)) (h : MapsTo f A B) : Dbl B →+* Dbl A :=
  (((co f).comp (fst B)).prod ((co f).comp (snd B))).codRestrict (dblSubring A) fun a _ k => a.prop (h k)

theorem isOpen_units [CompactSpace X] : IsOpen {a : Dbl A | IsUnit a} := by
  have h1 : Continuous (fst A) := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (snd A) := continuous_snd.comp continuous_subtype_val
  convert (Units.isOpen.preimage h1).inter (Units.isOpen.preimage h2) using 1
  refine Set.ext fun a => ⟨fun (h : IsUnit a) => ⟨h.map (fst A), h.map (snd A)⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨φ, hφ⟩ := IsUnit.exists_right_inv h
  obtain ⟨ψ, hψ⟩ := IsUnit.exists_right_inv h'
  refine isUnit_iff_exists_inv.2 ⟨mk φ ψ fun x hx => ?_, ext hφ hψ⟩
  have e1 : fst A a x * φ x = 1 := DFunLike.congr_fun hφ x
  have e2 : snd A a x * ψ x = 1 := DFunLike.congr_fun hψ x
  rw [a.prop hx] at e1
  exact inv_unique e1 e2
end Dbl

def relativeKIdeal (A : Set X) : Ideal (K0 (Dbl A)) := RingHom.ker (K0.map (Dbl.snd A))

theorem mem_relativeKIdeal {A : Set X} {x} : x ∈ relativeKIdeal A ↔ K0.map (Dbl.snd A) x = 0 := Iff.rfl

theorem snd_map (f : C(X, Y)) {A B} (h : MapsTo f A B) (y) :
    K0.map (Dbl.snd A) (K0.map (Dbl.map f h) y) = K0.map (co f) (K0.map (Dbl.snd B) y) := k0_map_map_of_comm_square fun _ => rfl

def relMap (f : C(X, Y)) (A B) (h : MapsTo f A B) : relativeKIdeal B →+ relativeKIdeal A := .mk'
  (fun y => ⟨K0.map (Dbl.map f h) y, by rw [mem_relativeKIdeal, snd_map, mem_relativeKIdeal.1 y.2, map_zero]⟩) fun _ _ => Subtype.ext (map_add ..)

theorem rel_excision [CompactSpace X] [CompactSpace Y] [T2Space Y] {f : C(X, Y)} {A B hf} (h : RelHomeo f A B) :
    Bijective (relMap f A B hf) := by
  have s : Milnor (Dbl.snd A) (co f) (Dbl.map f hf) (Dbl.snd B) := by
    refine ⟨fun _ => rfl, fun φ => ⟨Dbl.diag A φ, rfl⟩, fun b c e => ?_, fun d d' e e' => Dbl.ext ?_ e'⟩
    · obtain ⟨ψ, h1, h2⟩ := descend_rel f h.closed (Dbl.fst A b) c (fun x y k => h.inj x y fun l => k (hf l))
        fun x k => (b.prop (h.mem x k)).trans (DFunLike.congr_fun e x)
      exact ⟨.mk ψ c h2, Dbl.ext h1 e.symm, rfl⟩
    · ext y
      by_cases k : y ∈ B
      · rw [d.prop k, d'.prop k, e']
      · obtain ⟨x, rfl⟩ := h.surj y k
        exact congrArg (Dbl.fst A · x) e
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_, fun x => ?_⟩
  · exact s.k_inj (.of_split (Dbl.diag A) fun _ => rfl) _ (congrArg Subtype.val hy) y.2
  · obtain ⟨w, h1, h2⟩ := s.k_ex x 0 (by rw [mem_relativeKIdeal.1 x.2, map_zero])
    exact ⟨⟨w, h2⟩, Subtype.ext h1⟩

def RelativeKTheory : PairTheory where
  H A := relativeKIdeal A
  map := relMap
  map_id x := Subtype.ext (K0_map_id x.1)
  map_map x := Subtype.ext (K0_map_map _ _ x.1)
  zero {X Y _ _ f A B hf y} h := by
    refine Subtype.ext (?_ : K0.map (Dbl.map f hf) y = 0)
    rw [show Dbl.map f hf = ((Dbl.diag A).comp (co f)).comp (Dbl.snd B) from
      RingHom.ext fun a => Dbl.ext (ContinuousMap.ext fun x => a.prop (h x)) rfl, ← K0_map_map, mem_relativeKIdeal.1 y.2, map_zero]
  homotopy F h s t y := Subtype.ext (DFunLike.congr_fun (K0_map_eq_of_preconnected Dbl.isOpen_units (fun t => Dbl.map (F.curry t) (h t))
    (fun b => (((Dbl.fst _ b).comp F).curry.continuous.prodMk ((Dbl.snd _ b).comp F).curry.continuous).subtype_mk _) s t) y.1)
  excision := rel_excision
  extend {X Y _ _ _ _ _} f A A' B B' hA hB hf hf' h1 h2 h3 h4 y z e := by
    have s : Milnor (Dbl.map f hf) (Dbl.map _ hA) (Dbl.map _ hB) (Dbl.map f hf') := by
      refine ⟨fun _ => rfl, fun a => ?_, fun b c e => ?_, fun d d' e _ => Dbl.ext (congrArg (Dbl.fst B) e :) (congrArg (Dbl.snd B) e :)⟩
      · obtain ⟨χ, hχ⟩ := descend f (Dbl.snd A a) fun _ _ e => congrArg _ (h1 e)
        obtain ⟨ψ, k1, k2⟩ := descend_rel f h2 (Dbl.fst A a) χ (fun _ _ _ e => h1 e) fun x k => (a.prop (h3 x k)).trans (hχ x).symm
        exact ⟨.mk ψ χ k2, Dbl.ext k1 (ContinuousMap.ext hχ)⟩
      · refine ⟨.mk (Dbl.fst B b) (Dbl.snd B b) fun y hy => ?_, rfl, Dbl.ext (congrArg (Dbl.fst A) e :) (congrArg (Dbl.snd A) e :)⟩
        by_cases k : y ∈ B
        · exact b.prop k
        · obtain ⟨x, hx, rfl⟩ := h4 y hy k
          exact ((congrArg (Dbl.fst A · x) e).trans (c.prop hx)).trans (congrArg (Dbl.snd A · x) e).symm
    obtain ⟨w, k1, k2⟩ := s.k_ex y z (congrArg Subtype.val e)
    have := mem_relativeKIdeal.1 y.2
    rw [← k1, snd_map] at this
    exact ⟨⟨w, (K0_map_id _).symm.trans this⟩, Subtype.ext k1, Subtype.ext k2⟩

instance (A : Set X) : Module (K X) (RelativeKTheory.H A) := Module.compHom (relativeKIdeal A) (K0.map (Dbl.diag A))

theorem relativeKTheory_map_smul (f : C(X, Y)) (A B h) (ξ : K Y) (y) : RelativeKTheory.map f A B h (ξ • y) = pull f ξ • RelativeKTheory.map f A B h y :=
  Subtype.ext ((map_mul (K0.map (Dbl.map f h)) _ _).trans (congrArg (· * _) (k0_map_map_of_comm_square fun _ => rfl)))

def fg {A : Set X} : RelativeKTheory.H A →+ K X := (K0.map (Dbl.fst A)).toAddMonoidHom.comp (relativeKIdeal A).subtype.toAddMonoidHom

theorem fg_map (f : C(X, Y)) (A B h) (y) : fg (RelativeKTheory.map f A B h y) = pull f (fg y) :=
  k0_map_map_of_comm_square (f := Dbl.fst A) (u := Dbl.map f h) (v := Dbl.fst B) (g := co f) fun _ => rfl

theorem fg_smul {A : Set X} (ξ : K X) (y : RelativeKTheory.H A) : fg (ξ • y) = ξ * fg y :=
  (map_mul (K0.map (Dbl.fst A)) _ _).trans (congrArg (· * _) ((K0_map_map _ _ _).trans (K0_map_id ξ)))

variable (X) in
theorem fg_bij : Bijective (fg : RelativeKTheory.Abs X →+ K X) := by
  have h := prod_bijective (Dbl.fst (∅ : Set X)) (Dbl.snd ∅) ⟨fun a b e => Subtype.ext e, fun φ => ⟨.mk φ.1 φ.2 (by simp), rfl⟩⟩
  refine ⟨fun x y e => Subtype.ext (h.1 (Prod.ext e ((mem_relativeKIdeal.1 x.2).trans (mem_relativeKIdeal.1 y.2).symm))), fun x => ?_⟩
  obtain ⟨w, hw⟩ := h.2 (x, 0)
  exact ⟨⟨w, congrArg Prod.snd hw⟩, congrArg Prod.fst hw⟩

theorem fg_out {A : Set X} (r : RelativeKTheory.H A) : fg (RelativeKTheory.out (.id X) r) = fg r := (fg_map ..).trans (K0_map_id _)

theorem exists_fg [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) (hf : Injective f) (ξ : K Y) (h : pull f ξ = 0) :
    ∃ r : RelativeKTheory.H (range f), fg r = ξ := by
  obtain ⟨y, rfl⟩ := (fg_bij Y).2 ξ
  obtain ⟨r, rfl⟩ := RelativeKTheory.exists_rel f hf y ((fg_bij X).1 (by rw [fg_map, h, map_zero]))
  exact ⟨r, (fg_out r).symm⟩

theorem pull_fg (f : C(X, Y)) (r : RelativeKTheory.H (range f)) : pull f (fg r) = 0 := by
  rw [← fg_map f ∅ _ (mapsTo_empty _ _), RelativeKTheory.zero mem_range_self, map_zero]

theorem fg_inj [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) (r : C(Y, X)) (hr : LeftInverse r f) :
    Injective (fg : RelativeKTheory.H (range f) →+ K Y) := by
  refine (injective_iff_map_eq_zero _).2 fun w h => ?_
  obtain ⟨x, rfl⟩ := (RelativeKTheory.exact_rel hr.injective w).1 ((fg_bij Y).1 (by rw [fg_out, h, map_zero]))
  exact (RelativeKTheory.exact_loop _ x).2 ⟨RelativeKTheory.loop.out r x, ((RelativeKTheory.loop.map_map x).trans 
    (RelativeKTheory.loop.map_congr (f := r.comp f) (g := .id X) hr)).trans (RelativeKTheory.loop.map_id x)⟩

theorem mul_eq_zero_of_cover [CompactSpace X] [CompactSpace Z] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) (g : C(Z, Y)) (hf : Injective f)
    (hg : Injective g) (h : ∀ y, y ∈ range f ∨ y ∈ range g) (ξ η : K Y) (h₁ : pull f ξ = 0) (h₂ : pull g η = 0) : ξ * η = 0 := by
  obtain ⟨r, rfl⟩ := exists_fg g hg η h₂
  have := (RelativeKTheory.excision (f := f) (hf := mapsTo_preimage f (range g))
    ⟨(isCompact_range g.continuous).isClosed, fun _ k => k, fun _ _ _ e => hf e, fun y => (h y).resolve_right⟩).1
  rw [← fg_smul, @this (ξ • r) 0 (by rw [relativeKTheory_map_smul, h₁, zero_smul, map_zero]), map_zero]

end ArtinAllFields.ComplexKTheory.KTheoryExactness
