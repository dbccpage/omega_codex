import Gln.GaussianModel.Cohomology.Family.Smooth.HomogeneousMatrices
import Gln.GaussianModel.Cohomology.Family.Smooth.Hall
import Gln.GaussianModel.Cohomology.Classes.ModuleProduct

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter Finset Function CategoryTheory RamanujanBound RamanujanBound.Variety
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField)
open AddMonoidAlgebra (single)
variable {k R J ι κ μ : Type} [Field k] [Fintype J] [Fintype ι] [Fintype κ]

variable (k) in
def xm (m : J →₀ ℕ) : (space k J).A := MvPolynomial.monomial m 1

@[simp] theorem monomialForm_zero : xm k (0 : J →₀ ℕ) = 1 := rfl
theorem monomialForm_add (m l : J →₀ ℕ) : xm k (m + l) = xm k m * xm k l := ((MvPolynomial.monomial_mul_monomial ..).trans (by rw [mul_one]; rfl)).symm
theorem monomialForm_mem_deg (m : J →₀ ℕ) : xm k m ∈ (space k J).deg (wt m) := MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl

theorem monomial_smul_mem_deg {E : (space k J).Mod} {v : E} {a b : ℤ} {m : J →₀ ℕ} (h : v ∈ E.deg a) (e : wt m + a = b) : xm k m • v ∈ E.deg b := E.smul_mem' (monomialForm_mem_deg m) h e

variable [OpField R] [Algebra k R] {E F K L N : (space k J).Rep R} {S : Set Site} (j : R →+* Far R S) {α : ι → ℤ} {β : κ → ℤ} {A : Matrix ι κ (Pol R J)} {a b n : ℤ}

variable (E) in
def mon (m : J →₀ ℕ) : E →ₗ[R] E := ⟨⟨(xm k m • ·), smul_add _⟩, fun _ _ => smul_comm ..⟩

@[simp] theorem mon_apply (m) (v : E) : mon E m v = xm k m • v := rfl

variable (E a) in
def inPart : E.Part a →ₗ[R] E := ⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem inPart_apply (v) : inPart E a v = v.1 := rfl

variable (E a) in
def toPart : E →ₗ[R] E.Part a := ⟨⟨fun v => ⟨E.proj a v, E.proj_mem ..⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun r v => Rep.Part.ext <|
  E.proj_comm E.toMod (E.act r) (e := id) injective_id (fun _ _ => E.act_mem r) ..⟩

variable (E) in
class Tame : Prop where
  finite (a : ℤ) : Module.Finite R (E.Part a)
  projective (a : ℤ) : Module.Projective R (E.Part a)

attribute [instance] Tame.finite Tame.projective

variable (E) in
theorem Tame.countableDualBasis [Tame E] : HasCountableDualBasis R E := by
  classical
  let e : (Π₀ a : ℤ, E.Part a) →ₗ[R] E := DFinsupp.lsum ℕ (inPart E)
  have p x a : toPart E a (e x) = x a := by
    suffices toPart E a ∘ₗ e = DFinsupp.lapply a from congr($this x)
    refine DFinsupp.lhom_ext fun b v => Rep.Part.ext ?_
    obtain rfl | n := eq_or_ne b a
    · simpa [e, toPart] using E.proj_of_mem v.2
    · simpa [e, toPart, n] using E.proj_of_ne v.2 n
  have gen (T : Submodule R E) (h : ∀ a v, inPart E a v ∈ T) : ∀ v, v ∈ T := E.induction (fun a v m => h a ⟨v, m⟩) fun _ _ => add_mem
  choose s h using fun a : ℤ => (Tame.finite (E := E) a).1
  refine countableDualBasis_iff.2 ⟨.of_equiv (.ofBijective e ⟨fun x y h => DFinsupp.ext fun a => by rw [← p, h, p], gen e.range fun a v => ⟨.single a v, by simp [e]⟩⟩),
    ⋃ a, inPart E a '' s a, Set.countable_iUnion fun a => (s a).countable_toSet.image _, Submodule.eq_top_iff'.2 (gen _ fun a v => ?_)⟩
  exact Submodule.span_mono (Set.subset_iUnion _ a) (Submodule.apply_mem_span_image_of_mem_span _ (h a ▸ trivial))

variable (E S) in
structure Lives : Prop where
  countableDualBasis : HasCountableDualBasis R E
  acts : Acts R E S
  mon (m : J →₀ ℕ) : Fixed S (mon E m)
  part (a : ℤ) : Fixed S (inPart E a)

variable (E) in
theorem eventually_lives [Tame E] : ∀ᶠ S in Site.large, Lives E S := by
  have s := Tame.countableDualBasis E
  filter_upwards [s.acts, eventually_countable_forall.2 fun m => eventually_fixed (mon E m) s s,
    eventually_countable_forall.2 fun a => eventually_fixed (inPart E a) (countableDualBasis ..) s] with S using .mk s

variable (S) in
def Keeps (u : E ⟶ F) : Prop := Fixed S u.lin

theorem eventually_keeps [Tame E] [Tame F] (u : E ⟶ F) : ∀ᶠ S in Site.large, Keeps S u := eventually_fixed _ (Tame.countableDualBasis E) (Tame.countableDualBasis F)

variable (E) in
def rmul : Pol R J →+ E →ₗ[R] E := (Finsupp.liftAddHom fun m => .mk' (fun c => mon E m ∘ₗ spect E (j c).1) fun _ _ => by ext; simp).comp
  AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] theorem rmul_single (m c) (v : E) : rmul E j (single m c) v = xm k m • spect E (j c).1 v := by simp [rmul]

variable (E) in
def vm : Matrix ι κ (Pol R J) →+ (ι → E) →+ κ → E :=
  .mk' (fun A => .mk' (fun v t => ∑ s, rmul E j (A s t) (v s)) fun _ _ => by ext; simp [sum_add_distrib]) fun _ _ => by ext; simp [sum_add_distrib]

omit [Fintype κ] in
theorem vecMulAction_apply (v : ι → E) (t) : vm E j A v t = ∑ s, rmul E j (A s t) (v s) := rfl

variable (E) in
def IsHomogeneousVector (α : ι → ℤ) (v : ι → E) : Prop := ∀ s, v s ∈ E.deg (α s)

variable {j}

theorem Lives.rmul_mul (h : Lives E S) (f g) (v : E) : rmul E j (f * g) v = rmul E j g (rmul E j f v) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ p q => simp [add_mul, p, q]
  | single m c => induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ p q => simp only [mul_add, map_add, LinearMap.add_apply, p, q]
    | single l d => have := h.mon m (j d); simp only [mon_apply] at this; simp [← this, h.acts _ _ _, add_comm m, monomialForm_add, mul_smul]

theorem Lives.mul (h : Lives E S) (A : Matrix ι κ (Pol R J)) (B : Matrix κ μ _) (v) : vm E j B (vm E j A v) = vm E j (A * B) v := by
  ext; simpa [vecMulAction_apply, Matrix.mul_apply, h.rmul_mul] using sum_comm

theorem Lives.one [DecidableEq ι] (h : Lives E S) (v) : vm E j (1 : Matrix ι ι _) v = v := by
  ext t; rw [vecMulAction_apply, sum_eq_single t] <;> simp +contextual [AddMonoidAlgebra.one_def, h.countableDualBasis.one]

theorem Lives.spect_mem (h : Lives E S) (c : Far R S) {v : E} (m : v ∈ E.deg a) : spect E c.1 v ∈ E.deg a := h.part a c ⟨v, m⟩ ▸ Rep.Part.mem _

omit [Fintype κ] in
theorem Lives.mem (h : Lives E S) (g : Graded α β A) {v} (m : IsHomogeneousVector E α v) : IsHomogeneousVector E β (vm E j A v) := fun t => sum_mem fun s _ => by
  have := g s t
  generalize A s t = f at this
  induction this with
  | zero => simp
  | add _ _ p q => simpa using add_mem p q
  | single c e => rw [rmul_single]; exact monomial_smul_mem_deg (h.spect_mem _ (m s)) (by omega)

omit [Fintype κ] in
theorem Keeps.vm {u : E ⟶ F} (h : Keeps S u) (v : ι → E) (t) : u (vm E j A v t) = vm F j A (fun s => u (v s)) t := by
  simp only [vecMulAction_apply, map_sum]
  refine sum_congr rfl fun s _ => (A s t).induction_linear (by simp) (by simp +contextual) fun m c => ?_
  rw [rmul_single, rmul_single, map_smul]; exact congrArg _ (h _ _)

variable (j N) in
def ExactAt {E F G : Obj n} (A : Mat R J E F) (B : Mat R J F G) : Prop := ∀ v, IsHomogeneousVector N F.tw v → vm N j B.1 v = 0 → ∃ u, IsHomogeneousVector N E.tw u ∧ vm N j A.1 u = v

omit [Fintype ι] in
theorem IsHomogeneousVector.lift {u : E ⟶ F} {v} (h : IsHomogeneousVector F α v) (r : ∀ s, ∃ x, u x = v s) : ∃ x, IsHomogeneousVector E α x ∧ (fun s => u (x s)) = v := by
  choose x m e using fun s => Mod.exists_preimage u.mod (h s) (r s)
  exact ⟨x, m, funext e⟩

variable (L n) in
structure FreeAt : Prop where
  gen (a : ℤ) : ∀ x ∈ L.deg a, ∃ w : Mono J (a - n) → L, (∀ m, w m ∈ L.deg n) ∧ ∑ m, xm k m.1 • w m = x
  coef (m : J →₀ ℕ) : ∃ c : L →+ L, ∀ v ∈ L.deg n, c (xm k m • v) = v ∧ ∀ l ≠ m, c (xm k l • v) = 0

theorem FreeAt.factor (free : FreeAt L n) (h : Lives L S) {x : ι → L} (m : IsHomogeneousVector L (fun _ => a) x) (z : vm L j A x = 0) :
    ∃ (μ : Type) (_ : Fintype μ) (u : μ → L) (B : Matrix μ ι (Pol R J)), IsHomogeneousVector L (fun _ => n) u ∧ Graded (fun _ => n) (fun _ => a) B ∧ vm L j B u = x ∧ B * A = 0 := by
  classical
  obtain ⟨μ, _, u, B, mu, g, rfl⟩ : ∃ (μ : Type) (_ : Fintype μ) (u : μ → L) (B : _), IsHomogeneousVector L (fun _ => n) u ∧ Graded (fun _ => n) (fun _ => a) B ∧ vm L j B u = x := by
    choose w m e using fun s => free.gen a _ (m s)
    refine ⟨ι × Mono J (a - n), inferInstance, fun p => w p.1 p.2, .of fun p s => single p.2.1 (if p.1 = s then 1 else 0), fun _ => m ..,
      fun p _ => .single _ p.2.2, funext fun s => ?_⟩
    rw [vecMulAction_apply, Fintype.sum_prod_type, sum_eq_single s] <;> simp +contextual [h.countableDualBasis.one, e]
  rw [h.mul] at z
  let T := univ.biUnion fun p : μ × κ => ((B * A) p.1 p.2).coeff.support
  let C : R →+* Pol R J := AddMonoidAlgebra.singleZeroRingHom
  let Q : Matrix μ (κ × T) R := .of fun s p => ((B * A) s p.1).coeff p.2
  have o : vm L j (Q.map C) u = 0 := funext fun p => by
    obtain ⟨c, e⟩ := free.coef p.2.1
    refine .trans (.symm ((map_sum ..).trans (sum_congr rfl fun s _ => ?_))) (congr(c ($z p.1)).trans c.map_zero)
    change _ = rmul L j (single 0 (((B * A) s p.1).coeff p.2)) _
    refine ((B * A) s p.1).induction_linear (by simp) (fun _ _ a b => by simp [a, b]) fun l r => ?_
    have := e _ (h.spect_mem (j r) (mu s))
    obtain rfl | n := eq_or_ne l p.2.1
    · simp [this.1]
    · simp [this.2 l n, n]
  obtain ⟨Q', e⟩ := exists_quasi_matrix Q
  have zero : (1 - Q * Q') * Q = 0 := by simp [Matrix.sub_mul, e]
  refine ⟨μ, inferInstance, u, (1 - Q * Q').map C * B, mu, .mul (β := fun _ => n) (fun _ _ => .single _ (by simp)) g, ?_, ?_⟩
  · rw [← h.mul, Matrix.map_sub _ C.map_sub, Matrix.map_mul, Matrix.map_one _ C.map_zero C.map_one, map_sub]; simp [← h.mul, o, h.one]
  generalize 1 - Q * Q' = P at zero
  rw [Matrix.mul_assoc]; ext s t l
  suffices ∑ i, P s i * ((B * A) i t).coeff l = 0 by rw [Matrix.mul_apply]; simpa [C, AddMonoidAlgebra.coeff_single_zero_mul] using this
  by_cases d : l ∈ T
  · exact congr($zero s (t, ⟨l, d⟩))
  · simp only [T, mem_biUnion, mem_univ, true_and, Finsupp.mem_support_iff, not_exists, not_not, Prod.forall] at d; simp [d]

variable (K j) in
def Refines (P : ∀ {E F G : Obj n}, Mat R J E F → Mat R J F G → Prop) : Prop := ∀ {E F G : Obj n} (A : Mat R J E F) (B : Mat R J F G), A.1 * B.1 = 0 →
  ∃ (E' F' G' H : Obj n) (A' : Mat R J E' F') (B' : Mat R J F' G') (C : Mat R J G' H) (e : Mat R J E' E) (f : Mat R J F' F),
    A'.1 * B'.1 = 0 ∧ A'.1 * f.1 = e.1 * A.1 ∧ (∃ g : Matrix G'.ι G.ι (Pol R J), B'.1 * g = f.1 * B.1) ∧ Tail P B' C ∧
      ∀ u, IsHomogeneousVector K E.tw u → vm K j A.1 u = 0 → ∃ u', IsHomogeneousVector K E'.tw u' ∧ vm K j A'.1 u' = 0 ∧ vm K j e.1 u' = u

theorem Refines.pure {P : ∀ {E F G : Obj n}, Mat R J E F → Mat R J F G → Prop} (h : Refines K j P)
    (pos : ∀ {E F G : Obj n} (A : Mat R J E F) (B : Mat R J F G), Tail P A B → ExactAt N j A B) {i : N ⟶ E} {d : E ⟶ L} {q : L ⟶ K}
    (inj : Injective i.hom) (id : Exact i.hom d.hom) (dq : Exact d.hom q.hom) (onto : ∀ a ≥ n, ∀ v ∈ K.deg a, ∃ x, q x = v) (free : FreeAt L n)
    (lN : Lives N S) (lE : Lives E S) (lL : Lives L S) (ki : Keeps S i) (kd : Keeps S d) (kq : Keeps S q) (na : n ≤ a) (nb : n ≤ b)
    {B : Matrix ι κ (Pol R J)} (gB : Graded (fun _ => a) (fun _ => b) B) {x} (mx : IsHomogeneousVector E (fun _ => a) x) (z : ∀ t, d (vm E j B x t) = 0) :
    ∃ y, IsHomogeneousVector N (fun _ => a) y ∧ ∀ t, i (vm N j B y t) = vm E j B x t := by
  obtain ⟨μ, _, u, A, mu, gA, uA, AB⟩ := free.factor (j := j) (A := B) lL (fun s => d.mod.map_mem (mx s)) (funext fun t => (kd.vm ..).symm.trans (z t))
  obtain ⟨E', F', G', H, A', B', C, e, f, AB', sq, ⟨g, sq'⟩, tail, cyc⟩ :=
    h (E := ⟨μ, _, fun _ => le_rfl⟩) (F := ⟨ι, _, fun _ => na⟩) (G := ⟨κ, _, fun _ => nb⟩) ⟨A, gA⟩ ⟨B, gB⟩ AB
  obtain ⟨e, ge⟩ := e; obtain ⟨f, gf⟩ := f; dsimp only at e f g ge gf sq sq' cyc
  obtain ⟨l, mk, lA, le⟩ := cyc _ (fun s => q.mod.map_mem (mu s)) (funext fun t => by rw [← kq.vm, uA]; exact dq.apply_apply_eq_zero _)
  obtain ⟨l, ml, rfl⟩ := mk.lift fun s => onto _ (E'.le s) _ (mk s)
  obtain ⟨x', mx', dx'⟩ := (lL.mem (j := j) A'.2 ml).lift (u := d) fun s => (dq _).1 ((kq.vm ..).trans congr($lA s))
  obtain ⟨w, mw, iw⟩ := (lE.mem (j := j) B'.2 mx').lift (u := i) fun s => (id _).1 ((kd.vm ..).trans (by simp [dx', lL.mul, AB']))
  obtain ⟨y', my', rfl⟩ := pos _ _ tail w mw (funext fun t => inj ((ki.vm ..).trans (by simp [iw, lE.mul, tail.zero])))
  obtain ⟨x₂, m₂, d₂⟩ := IsHomogeneousVector.lift (u := d) (v := u - vm L j e l) (fun s => sub_mem (mu s) (lL.mem ge ml s)) fun s => (dq _).1 <|
    (map_sub ..).trans (sub_eq_zero.2 ((kq.vm ..).trans congr($le s)).symm)
  obtain ⟨y, my, iy⟩ := IsHomogeneousVector.lift (u := i) (v := x - vm E j A x₂ - vm E j f x') (fun s => sub_mem (sub_mem (mx s) (lE.mem gA m₂ s)) (lE.mem gf mx' s))
    fun s => (id _).1 (by simp [kd.vm, d₂, dx', lL.mul, sq, uA])
  refine ⟨y + vm N j f y', fun s => add_mem (my s) (lN.mem gf my' s), fun t => ?_⟩
  rw [map_add, lN.mul, ← sq', ← lN.mul, Pi.add_apply, map_add, ki.vm, ki.vm, iy, iw]
  simp [lE.mul, AB, sq']

end GaussianCohomology.Family.Smooth
