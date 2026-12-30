import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.EndOperators
noncomputable section
open scoped Classical TensorProduct DualNumber Pointwise
namespace ArtinAllFields.EF.Rat.CompressionRigidity.EisensteinClass
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta Filter Topology
variable {p n N q : ℕ} [Fact p.Prime] {K R W M P : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] (X : Side p K) {S : Set (Pl K)}

def DualNumberModule (M : Type) : Type := M × M

namespace DualNumberModule
instance instAddCommGroup : AddCommGroup (DualNumberModule M) := inferInstanceAs (AddCommGroup (M × M))
def mk (x y : M) : DualNumberModule M := (x, y)
def a : DualNumberModule M →+ M := .fst M M
def b : DualNumberModule M →+ M := .snd M M
@[simp] theorem a_mk (x y : M) : a (mk x y) = x := rfl
@[simp] theorem b_mk (x y : M) : b (mk x y) = y := rfl
@[ext] theorem ext {x y : DualNumberModule M} (h : a x = a y) (k : b x = b y) : x = y := Prod.ext h k
instance : SMul R[ε] (DualNumberModule M) := ⟨fun c x => mk (c.fst • a x) (c.fst • b x + c.snd • a x)⟩
@[simp] theorem a_smul (c : R[ε]) (x : DualNumberModule M) : a (c • x) = c.fst • a x := rfl
@[simp] theorem b_smul (c : R[ε]) (x : DualNumberModule M) : b (c • x) = c.fst • b x + c.snd • a x := rfl
instance : Module R[ε] (DualNumberModule M) := .ofMinimalAxioms (by intros; ext <;> simp; module) (by intros; ext <;> simp <;> module) (by intros; ext <;> simp <;> module) (by intros; ext <;> simp)

theorem exists_b (G : DualNumberModule M →ₗ[R[ε]] DualNumberModule P) : ∃ h : M →ₗ[R] P, ∀ z, b (G z) = h (a z) + a (G (mk (b z) 0)) := by
  refine ⟨⟨⟨fun x => b (G (mk x 0)), fun x y => ?_⟩, fun r x => ?_⟩, fun z => ?_⟩
  · simp [show mk (x + y) 0 = mk x 0 + mk y 0 by ext <;> simp]
  · simp [show mk (r • x) 0 = (.inl r : R[ε]) • mk x 0 by ext <;> simp]
  · conv_lhs => rw [show z = mk (a z) 0 + (ε : R[ε]) • mk (b z) 0 by ext <;> simp]
    simp

variable (R M P) in
theorem exists_mul : ∃ m : DualNumberModule M →ₗ[R[ε]] DualNumberModule P →ₗ[R[ε]] DualNumberModule (M ⊗[R] P), ∀ x y, m x y = mk (a x ⊗ₜ a y) (a x ⊗ₜ b y + b x ⊗ₜ a y) := by
  refine ⟨.mk₂ _ (fun x y => mk (a x ⊗ₜ a y) (a x ⊗ₜ b y + b x ⊗ₜ a y)) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;> intros <;> ext <;>
    simp [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul'] <;> abel
end DualNumberModule

variable {W' : Type} [AddCommGroup W'] [Module R[ε] W'] (w : W' ≃ₗ[R[ε]] DualNumberModule W)

variable (R) in
def dualNumberFst₂ : R[ε] →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
def rd : W' →ₛₗ[dualNumberFst₂ R] W := ⟨⟨fun x => DualNumberModule.a (w x), by simp⟩, by simp [dualNumberFst₂]⟩
def fa (f : GA K N → W') (a : GA K N) : W := DualNumberModule.a (w (f a))
def fb (ψ : GA K N → R) (f : GA K N → W') (a : GA K N) : W := DualNumberModule.b (w (f a)) + ψ a • DualNumberModule.a (w (f a))
def lf (ψ : GA K N → R) (f : GA K N → W) (a : GA K N) : W' := w.symm (.mk (f a) (-ψ a • f a))
@[simp] theorem fa_lf_eq_self (ψ) (f : GA K N → W) : fa w (lf w ψ f) = f := by ext; simp [fa, lf]
@[simp] theorem fb_lf_eq_zero (ψ) (f : GA K N → W) : fb w ψ (lf w ψ f) = 0 := by ext; simp [fb, lf]

theorem eq_iff (r : R) {x y : W'} : x = y ↔ DualNumberModule.a (w x) = DualNumberModule.a (w y) ∧ DualNumberModule.b (w x) + r • DualNumberModule.a (w x) = DualNumberModule.b (w y) + r • DualNumberModule.a (w y) :=
  w.injective.eq_iff.symm.trans (DualNumberModule.ext_iff.trans (by simp +contextual))

variable (φ : GA K N → R) (Ψ : OrdinaryCoefficientSystem N K R W) (Ψ' : OrdinaryCoefficientSystem N K R[ε] W')

def hd (s : List (SubspaceFlagVertex K N)) (a : GA K N) : R := φ ((X.emb s.headI.g)⁻¹ * a)

theorem hd_map_smul {s} (ne : s ≠ []) (γ : GeneralLinearOver K N) : hd X φ (s.map (γ • ·)) = fun a => hd X φ s ((X.emb γ)⁻¹ * a) := by
  obtain ⟨v, s, rfl⟩ := List.exists_cons_of_ne_nil ne
  ext; simp [hd, show (γ • v).g = γ * v.g from rfl, mul_assoc]

structure IsCoefficientDeformation : Prop where
  v : Ψ.Valid
  v' : Ψ'.Valid
  sub : ∀ s t f, f ∈ Ψ'.sub s ↔ fa w f ∈ Ψ.sub s ∧ fb w (hd X φ t) f ∈ Ψ.sub s
  null : ∀ s, ∃ A, Ψ.null s = vanish R W A ∧ Ψ'.null s = vanish _ W' A
  act : Ψ.act = (· • ·) ∧ Ψ'.act = (· • ·) ∧ (Ψ.ρ = fun γ f a => f ((X.emb γ)⁻¹ * a)) ∧ Ψ'.ρ = fun γ f a => f ((X.emb γ)⁻¹ * a)

structure Split where
  E : Ψ'.Ch ≃ₗ[R[ε]] DualNumberModule Ψ.Ch
  C : Module.End R Ψ.Ch
  a_d : ∀ y, DualNumberModule.a (E (d y)) = d (DualNumberModule.a (E y))
  b_d : ∀ y, DualNumberModule.b (E (d y)) = d (DualNumberModule.b (E y)) + C (DualNumberModule.a (E y))
  E_of : ∀ s, ∀ f ∈ Ψ'.sub s, E (Ψ'.of s f) = .mk (Ψ.of s (fa w f)) (Ψ.of s (fb w (hd X φ s) f))
  C_of : ∀ s, ∀ f ∈ Ψ.sub s, C (Ψ.of s f) = Ψ.of s.tail ((hd X φ s.tail - hd X φ s) • f)

variable {X w φ Ψ Ψ'}

theorem of_nil (f) : Ψ.of [] f = 0 := (Sys.isCo_of Ψ).nil f
theorem of_zero (s) : Ψ.of s 0 = 0 := ((Sys.isCo_of Ψ).lin s).zero
theorem sub_le (v : Ψ.Valid) {s t} (ne : t ≠ []) (le : t ⊆ s) : Ψ.sub s ≤ Ψ.sub t := by apply v.7 <;> assumption
theorem of_mem {s f} (m : f ∈ Ψ.sub s) : Ψ.of s f ∈ DifferentialGrading.X (s.length - 1) := AddSubgroup.subset_closure ⟨s, f, m, by simp, rfl⟩

theorem of_comb {s f g h} (a : f ∈ Ψ.sub s) (b : g ∈ Ψ.sub s) (r t : R) (e : ∀ x, h x = r • f x + t • g x) : Ψ.of s h = r • Ψ.of s f + t • Ψ.of s g := by
  have l := (Sys.isCo_of Ψ).lin s
  rw [← l.smul r f a, ← l.smul t g b, ← l.add _ (Submodule.smul_mem _ _ a) _ (Submodule.smul_mem _ _ b)]; exact congrArg _ (funext e)

theorem of_add {s f g h} (a : f ∈ Ψ.sub s) (b : g ∈ Ψ.sub s) (e : ∀ x, h x = f x + g x) : Ψ.of s h = Ψ.of s f + Ψ.of s g := by simpa using of_comb a b 1 1 (by simpa)
theorem of_smul {s f h} (a : f ∈ Ψ.sub s) (r : R) (e : ∀ x, h x = r • f x) : Ψ.of s h = r • Ψ.of s f := by simpa using of_comb a a r 0 (by simpa)

theorem Split.d_C (σ : Split X w φ Ψ Ψ') (h : IsCoefficientDeformation X w φ Ψ Ψ') (x) : d (σ.C x) = -σ.C (d x) := by
  have := σ.b_d (d (σ.E.symm (.mk x 0)))
  rw [h.v'.isDifferentialGraded₂.dd] at this
  simpa [σ.a_d, σ.b_d, eq_neg_iff_add_eq_zero] using this.symm

namespace IsCoefficientDeformation
variable (h : IsCoefficientDeformation X w φ Ψ Ψ')
include h

theorem lift_mem_sub {s f} (m : f ∈ Ψ.sub s) : lf w (hd X φ s) f ∈ Ψ'.sub s := (h.sub s s _).2 (by simpa)

theorem cap_mem {s f} (m : f ∈ Ψ.sub s) (ne : s.tail ≠ []) : (hd X φ s.tail - hd X φ s) • f ∈ Ψ.sub s.tail := sub_le h.v ne s.tail_subset <| by
  convert ((h.sub s s.tail _).1 (h.lift_mem_sub m)).2 using 1; ext; simp [fb, lf]; module

theorem null_mem {s f} (m : f ∈ Ψ'.null s) (ψ) : fa w f ∈ Ψ.null s ∧ fb w ψ f ∈ Ψ.null s := by
  obtain ⟨A, a, b⟩ := h.null s
  constructor <;> exact a.ge fun x k => by simp [fa, fb, show f x = 0 from b.le m x k]

theorem exists_equiv : ∃ E : Ψ'.Ch ≃ₗ[R[ε]] DualNumberModule Ψ.Ch, ∀ s, ∀ f ∈ Ψ'.sub s, E (Ψ'.of s f) = .mk (Ψ.of s (fa w f)) (Ψ.of s (fb w (hd X φ s) f)) := by
  have sb {s f} := (h.sub s s f).1
  have c : Ψ'.IsCo fun s f => DualNumberModule.mk (Ψ.of s (fa w f)) (Ψ.of s (fb w (hd X φ s) f)) := by
    refine ⟨fun _ => DualNumberModule.ext (of_nil _) (of_nil _), fun s => ⟨fun f a g b => DualNumberModule.ext (of_add (sb a).1 (sb b).1 (by simp [fa])) (of_add (sb a).2 (sb b).2 fun _ => by simp [fb]; abel),
      fun r f a => DualNumberModule.ext (of_smul (sb a).1 r.fst (by simp [fa])) (of_comb (sb a).2 (sb a).1 r.fst r.snd fun _ => by simp [fa, fb]; module)⟩,
      fun s f _ m => DualNumberModule.ext (h.v.of_null_le (h.null_mem m 0).1 fun _ => id) (h.v.of_null_le (h.null_mem m _).2 fun _ => id), fun γ s f m _ => ?_⟩
    rcases eq_or_ne s [] with rfl | ne; · simp only [List.map_nil, of_nil]
    rw [← h.v.of_act γ (sb m).1, ← h.v.of_act γ (sb m).2]
    simp only [h.act, hd_map_smul X φ ne]; rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : Ψ.Ch →+ Ψ'.Ch, ∀ {s f}, f ∈ Ψ.sub s → σ (Ψ.of s f) = Ψ'.of s (lf w (hd X φ s) f) := by
    let _ : Module R Ψ'.Ch := .compHom _ (TrivSqZeroExt.inlHom R R)
    suffices c : Ψ.IsCo fun s f => Ψ'.of s (lf w (hd X φ s) f) from ⟨(Ψ.desc _).toAddMonoidHom, c.desc_of⟩
    refine ⟨fun _ => of_nil _, fun s => ⟨fun f a g b => of_add (h.lift_mem_sub a) (h.lift_mem_sub b) fun _ => (eq_iff w 0).2 (by simp [lf]),
      fun r f a => of_smul (h.lift_mem_sub a) (.inl r) fun _ => (eq_iff w 0).2 (by simp [lf]; module)⟩, fun s f _ m => ?_, fun γ s f m _ => ?_⟩
    · obtain ⟨A, a, b⟩ := h.null s
      exact h.v'.of_null_le (b.ge fun x k => show _ = 0 from (eq_iff w 0).2 (by simp [lf, show f x = 0 from a.le m x k])) fun _ => id
    rcases eq_or_ne s [] with rfl | ne; · simp only [List.map_nil, of_nil]
    rw [← h.v'.of_act γ (h.lift_mem_sub m)]
    simp only [h.act, hd_map_smul X φ ne]; rfl
  have e s f (m : f ∈ Ψ'.sub s) := c.desc_of m
  generalize Ψ'.desc (M := DualNumberModule Ψ.Ch) _ = F at e
  have k x : F (σ x) = .mk x 0 := by
    induction x using Sys.Ch.ind with
    | add _ _ a b => ext <;> simp [a, b]
    | of s f m => rw [hσ m, e _ _ (h.lift_mem_sub m), fa_lf_eq_self, fb_lf_eq_zero, of_zero]
  refine ⟨⟨F, fun z => σ (DualNumberModule.a z) + (ε : R[ε]) • σ (DualNumberModule.b z), fun y => show σ (DualNumberModule.a (F y)) + _ • σ (DualNumberModule.b (F y)) = y from ?_, fun z => by ext <;> simp [k]⟩, e⟩
  induction y using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, smul_add]; rw [add_add_add_comm, a, b]
  | of s f m => rw [e s f m, DualNumberModule.a_mk, DualNumberModule.b_mk, hσ (sb m).1, hσ (sb m).2, of_comb (h := f) (h.lift_mem_sub (sb m).1) (h.lift_mem_sub (sb m).2) 1 ε fun _ => (eq_iff w 0).2 (by simp [lf, fa, fb]), one_smul]

theorem split : Nonempty (Split X w φ Ψ Ψ') := by
  obtain ⟨E, e⟩ := h.exists_equiv
  have key {s f} (m : f ∈ Ψ'.sub s) : E (d (Ψ'.of s f)) = .mk (d (Ψ.of s (fa w f))) (d (Ψ.of s (fb w (hd X φ s) f)) + Ψ.of s.tail ((hd X φ s.tail - hd X φ s) • fa w f)) := by
    obtain ⟨a, b⟩ := (h.sub s s f).1 m
    have e' t (le : t ⊆ s) (_ : t.length + 1 = s.length) : E (Ψ'.of t f) = .mk (Ψ.of t (fa w f)) (Ψ.of t (fb w (hd X φ t) f)) := by
      rcases eq_or_ne t [] with rfl | ne
      exacts [by simp only [of_nil]; exact map_zero E, e t f (sub_le h.v' ne le m)]
    rw [h.v'.d_of m, h.v.d_of a, h.v.d_of b, ArtinSoluble.Z.K.map_cob E, ArtinSoluble.Z.K.cob_congr e']
    refine DualNumberModule.ext (ArtinSoluble.Z.K.map_cob DualNumberModule.a ..) ((ArtinSoluble.Z.K.map_cob DualNumberModule.b ..).trans ?_)
    obtain _ | ⟨v, t⟩ := s; · simp [of_nil, ArtinSoluble.Z.K.cob]
    refine .trans (congrArg (· - _) ?_) (add_sub_right_comm (Ψ.of t (fb w (hd X φ (v :: t)) f)) _ (cob (fun u => Ψ.of (v :: u) (fb w (hd X φ (v :: t)) f)) t))
    rcases eq_or_ne t [] with rfl | ne; · simp [of_nil]
    exact of_add (sub_le h.v ne (List.subset_cons_self ..) b) (h.cap_mem a ne) fun _ => by simp [fa, fb]; module
  obtain ⟨C, hC⟩ := DualNumberModule.exists_b (E.toLinearMap ∘ₗ h.v'.isDifferentialGraded₂.dLin ∘ₗ E.symm.toLinearMap)
  have ad y : DualNumberModule.a (E (d y)) = d (DualNumberModule.a (E y)) := by
    induction y using Sys.Ch.ind with
    | add _ _ a b => simp only [map_add, a, b]
    | of s f m => rw [key m, e s f m, DualNumberModule.a_mk, DualNumberModule.a_mk]
  have bd y : DualNumberModule.b (E (d y)) = d (DualNumberModule.b (E y)) + C (DualNumberModule.a (E y)) := by simpa [show ∀ x, h.v'.isDifferentialGraded₂.dLin x = d x from fun _ => rfl, ad, add_comm] using hC (E y)
  refine ⟨E, C, ad, bd, e, fun s f m => ?_⟩
  simpa only [key (h.lift_mem_sub m), e _ _ (h.lift_mem_sub m), DualNumberModule.a_mk, DualNumberModule.b_mk, fa_lf_eq_self, add_right_inj] using (bd (Ψ'.of s (lf w (hd X φ s) f))).symm

theorem change (σ : Split X w φ Ψ Ψ') (y) : Cx.change (rd w) Ψ' Ψ y = DualNumberModule.a (σ.E y) := by
  have c : IsChange (rd w) Ψ' Ψ := ⟨by simp only [h.act], fun _ _ => by simp only [h.act]; rfl, fun s f m => ((h.sub s s f).1 m).1, fun _ _ m => (h.null_mem m 0).1⟩
  induction y using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, a, b]
  | of s f m => rw [c.of m, σ.E_of s f m]; rfl

theorem deg (σ : Split X w φ Ψ Ψ') : Deg (-1) σ.C := fun i => (AddSubgroup.closure_le ((DifferentialGrading.X (i + -1)).comap σ.C.toAddMonoidHom)).2 <| by
  rintro _ ⟨s, f, m, l, rfl⟩
  show σ.C _ ∈ DifferentialGrading.X _
  rw [σ.C_of s f m]
  by_cases ne : s.tail = []; · rw [ne, of_nil]; exact zero_mem _
  exact AddSubgroup.subset_closure ⟨_, _, h.cap_mem m ne, by have := List.length_pos_iff.2 ne; rw [List.length_tail] at *; omega, rfl⟩
end IsCoefficientDeformation

variable (Ψ) in
def sg : Module.End R Ψ.Ch := Ψ.scale fun i => (i.negOnePow : ℤ)

theorem sign_eq_negOnePow_smul {i x} (m : x ∈ DifferentialGrading.X i) : sg Ψ x = (i.negOnePow : ℤ) • x := (Sys.scale_apply _ m).trans (Int.cast_smul_eq_zsmul ..)

theorem d_sign₂ (v : Ψ.Valid) : ∀ x, d (sg Ψ x) = -sg Ψ (d x) :=
  v.isDifferentialGraded₂.induct (fun i x m => by simp [sign_eq_negOnePow_smul m, sign_eq_negOnePow_smul (v.isDifferentialGraded₂.d_mem m), Int.negOnePow_sub]) fun _ _ a b => by simp only [map_add, a, b, neg_add]

theorem d_tmul_leibniz (v : Ψ.Valid) [DifferentialGrading P] (h : IsDifferentialGraded R P) (y : P) : ∀ x, d (x ⊗ₜ[R] y) = d x ⊗ₜ y + sg Ψ x ⊗ₜ[R] d y := by
  refine v.isDifferentialGraded₂.induct (fun i x m => ?_) fun _ _ a b => by simp only [map_add, TensorProduct.add_tmul, a, b]; abel
  rcases lt_or_ge i 0 with l | l
  · simp [show x = 0 from (v.isDifferentialGraded₂.neg i l).le m]
  lift i to ℕ using l
  rw [d_tmul v.isDifferentialGraded₂ h m, sign_eq_negOnePow_smul m, Int.coe_negOnePow_natCast, TensorProduct.smul_tmul']

theorem IsCoefficientDeformation.splitting_sign (h : IsCoefficientDeformation X w φ Ψ Ψ') (σ : Split X w φ Ψ Ψ') (y) : σ.E (sg Ψ' y) = .mk (sg Ψ (DualNumberModule.a (σ.E y))) (sg Ψ (DualNumberModule.b (σ.E y))) := by
  induction y using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, a, b]; rfl
  | of s f m => rw [sign_eq_negOnePow_smul (of_mem m), map_zsmul, σ.E_of s f m, DualNumberModule.a_mk, DualNumberModule.b_mk, sign_eq_negOnePow_smul (of_mem ((h.sub s s f).1 m).1), sign_eq_negOnePow_smul (of_mem ((h.sub s s f).1 m).2)]; rfl

theorem exists_natural {M' P' : Type} [AddCommGroup M'] [Module R[ε] M'] [AddCommGroup P'] [Module R[ε] P'] {u : M' ≃ₗ[R[ε]] DualNumberModule M} {v : P' ≃ₗ[R[ε]] DualNumberModule P}
    {A : OrdinaryCoefficientSystem n K R M} {B : OrdinaryCoefficientSystem q K R P} {A' B' ψ} (h : IsCoefficientDeformation X w φ Ψ Ψ') (hA : IsCoefficientDeformation X u 0 A A') (hB : IsCoefficientDeformation X v ψ B B') (σ : Split X w φ Ψ Ψ') (β : Split X v ψ B B')
    (f : Ψ.Ch →ₗ[R] A.Ch ⊗[R] B.Ch) (f' : Ψ'.Ch →ₗ[R[ε]] A'.Ch ⊗[R[ε]] B'.Ch) (cm : ∀ x, d (f' x) = f' (d x))
    (e : ∀ x, f (change (rd w) _ _ x) = TensorProduct.map (change (rd u) _ _) (change (rd v) _ _) (f' x)) :
    ∃ k : Ψ.Ch →ₗ[R] A.Ch ⊗[R] B.Ch, ∀ x, f (σ.C x) = d (k x) + TensorProduct.map (sg A) β.C (f x) - k (d x) := by
  obtain ⟨α⟩ := hA.split
  have z : α.C = 0 := Sys.hom_ext fun s _ f m => (α.C_of s f m).trans (.trans (congrArg _ (by ext; simp [hd])) (of_zero _))
  obtain ⟨G, hG⟩ : ∃ G : A'.Ch ⊗[R[ε]] B'.Ch →ₗ[R[ε]] DualNumberModule (A.Ch ⊗[R] B.Ch), ∀ t, DualNumberModule.a (G t) = TensorProduct.map (change (rd u) _ _) (change (rd v) _ _) t ∧
      DualNumberModule.b (G (d t)) = d (DualNumberModule.b (G t)) + TensorProduct.map (sg A) β.C (DualNumberModule.a (G t)) := by
    obtain ⟨m, hm⟩ := DualNumberModule.exists_mul R A.Ch B.Ch
    refine ⟨TensorProduct.lift (m.compl₁₂ α.E.toLinearMap β.E.toLinearMap), fun t => ?_⟩
    induction t with
    | zero => simp
    | add x y a b => simp only [map_add, a, b, true_and]; abel
    | tmul x y =>
      simp [d_tmul_leibniz hA.v' hB.v'.isDifferentialGraded₂, d_tmul_leibniz hA.v hB.v.isDifferentialGraded₂, hm, hA.change α, hB.change β, Split.a_d, Split.b_d, hA.splitting_sign, z, TensorProduct.tmul_add]; abel
  have ea y : DualNumberModule.a (G (f' y)) = f (DualNumberModule.a (σ.E y)) := by rw [(hG _).1, ← e, h.change σ]
  obtain ⟨k, hk⟩ := DualNumberModule.exists_b (G ∘ₗ f' ∘ₗ σ.E.symm.toLinearMap)
  have eb y : DualNumberModule.b (G (f' y)) = k (DualNumberModule.a (σ.E y)) + f (DualNumberModule.b (σ.E y)) := by simpa [ea] using hk (σ.E y)
  exact ⟨k, fun x => eq_sub_of_add_eq' (by simpa [cm, ea, eb, σ.a_d, σ.b_d] using (hG (f' (σ.E.symm (.mk x 0)))).2)⟩

theorem zero_iff (ψ) {f : GA K N → W'} {a} : f a = 0 ↔ fa w f a = 0 ∧ fb w ψ f a = 0 := (eq_iff w (ψ a)).trans (by simp [fa, fb])

variable {π : Submodule R (GA K N → W)} {π' : Submodule R[ε] (GA K N → W')}

theorem isCoefficientDeformation_sys (off : ∀ u ∈ cong p K N, ∀ a, φ (a * part Sᶜ u) = φ a) (sm : ∀ᶠ x in 𝓝 1, ∀ a, φ (x * a) = φ a)
    (h : ∀ b (f : GA K N → W'), (∀ x, (fun a => f (x * part S a)) ∈ π') ↔ (∀ x, (fun a => fa w f (x * part S a)) ∈ π) ∧ ∀ x, (fun a => fb w (fun a => φ (b * a)) f (x * part S a)) ∈ π) (A) :
    IsCoefficientDeformation X w φ (X.sys (coef S (cong p K N) π) A) (X.sys (coef S (cong p K N) π') A) := by
  refine ⟨X.valid_sys, X.valid_sys, fun _ t f => ?_, fun _ => ⟨_, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  unfold hd
  generalize (X.emb t.headI.g)⁻¹ = b
  have and {a b c a' b' c' : Prop} (h : a ↔ b ∧ c) (k : a' ↔ b' ∧ c') := (h.and k).trans and_and_and_comm
  have eq {x y} (e : φ (b * x) = φ (b * y)) : f x = f y ↔ fa w f x = fa w f y ∧ fb w (fun a => φ (b * a)) f x = fb w (fun a => φ (b * a)) f y := by
    simp only [fb, e]; exact eq_iff w _
  refine and (h b f) (and ?_ (and ?_ ⟨fun ⟨C, c, z⟩ => ⟨⟨C, c, fun a n => ((zero_iff 0).1 (z a n)).1⟩, C, c, fun a n => ((zero_iff _).1 (z a n)).2⟩,
    fun ⟨⟨C, c, z⟩, C', c', z'⟩ => ⟨_, c.union c', fun a n => (zero_iff _).2 ⟨z a (n ∘ .inl), z' a (n ∘ .inr)⟩⟩⟩))
  · simp only [← forall_and]; exact forall₃_congr fun u m a => eq (by rw [← mul_assoc, off u m])
  · simp only [← eventually_and, ← forall_and]
    exact eventually_congr ((((IsTopologicalGroup.continuous_conj b).tendsto' 1 1 (by simp)).eventually sm).mono fun x e =>
      forall_congr' fun a => eq (by simpa only [mul_assoc, inv_mul_cancel_left] using e (b * a)))

theorem IsCoefficientDeformation.rel {A} (h : IsCoefficientDeformation X w φ (X.sys (coef S (cong p K N) π) A) (X.sys (coef S (cong p K N) π') A)) (A₀) :
    IsCoefficientDeformation X w φ (X.rel (coef S (cong p K N) π) A₀ A) (X.rel (coef S (cong p K N) π') A₀ A) :=
  ⟨X.valid_rel, X.valid_rel, fun s t f => ((h.sub s t f).and ((forall₂_congr fun a (_ : a ∈ X.alive A₀ s) => zero_iff (w := w) (hd X φ t) (f := f) (a := a)).trans
    forall₂_and)).trans and_and_and_comm, h.null, h.act⟩

end ArtinAllFields.EF.Rat.CompressionRigidity.EisensteinClass
