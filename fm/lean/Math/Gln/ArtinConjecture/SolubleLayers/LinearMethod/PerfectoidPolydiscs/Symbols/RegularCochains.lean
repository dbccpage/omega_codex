import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.CochainSymbols
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R] {φ ψ : AlexanderSpanierDeRhamCochain p R} {x : Pt p R} {k l : ℤ} {r B : ℝ} {u : R}
  {g : Pt p R → ℂ_[p]}

theorem bdd_null (h : φ ∈ deRhamComplex.null x) (b : 0 ≤ B := by positivity) : φ ∈ AlexanderSpanierDeRhamCochain.bdd x B := AlexanderSpanierDeRhamCochain.bdd_of_small (AlexanderSpanierDeRhamCochain.small_of_null h) b

variable (p R)
def Reg : Subring (AlexanderSpanierDeRhamCochain p R) where
  carrier := {φ | ∀ x, φ ∈ deRhamComplex.reg x}
  zero_mem' _ := zero_mem _
  one_mem' x := by rw [← map_one AlexanderSpanierDeRhamCochain.step]; exact AlexanderSpanierDeRhamCochain.reg_step 1
  add_mem' a b x := add_mem (a x) (b x)
  neg_mem' a x := neg_mem (a x)
  mul_mem' a b x := AlexanderSpanierDeRhamCochain.reg_mul (a x) (b x)

theorem exists_quot : ∃ (A : Type) (_ : Ring A) (f : Reg p R →+* A), Function.Surjective f ∧ ∀ a b, f a = f b ↔ ∀ x, a.1 - b.1 ∈ AlexanderSpanierDeRhamCochain.bdd x 0 := by
  let I : Ideal (Reg p R) := ⟨⟨⟨{a | ∀ x, a.1 ∈ AlexanderSpanierDeRhamCochain.bdd x 0}, fun a b x => (AlexanderSpanierDeRhamCochain.bdd x 0).add_mem (a x) (b x)⟩, fun x => (AlexanderSpanierDeRhamCochain.bdd x 0).zero_mem⟩,
    fun c _ h x => (AlexanderSpanierDeRhamCochain.reg_mul_bdd (c.2 x) (h x)).1⟩
  have : I.IsTwoSided := ⟨fun c h x => (AlexanderSpanierDeRhamCochain.reg_mul_bdd (c.2 x) (h x)).2⟩
  exact ⟨_, _, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, fun _ _ => Ideal.Quotient.eq⟩

def 𝔸 : Type := (exists_quot p R).choose
instance : Ring (𝔸 p R) := (exists_quot p R).choose_spec.choose
variable {p R}
def cl : Reg p R →+* 𝔸 p R := (exists_quot p R).choose_spec.choose_spec.choose
theorem cl_surj : Function.Surjective (cl : _ → 𝔸 p R) := (exists_quot p R).choose_spec.choose_spec.choose_spec.1
theorem cl_eq {a b : Reg p R} : cl a = cl b ↔ ∀ x, a.1 - b.1 ∈ AlexanderSpanierDeRhamCochain.bdd x 0 := (exists_quot p R).choose_spec.choose_spec.choose_spec.2 a b

def regularVar (u : R) : Reg p R := ⟨AlexanderSpanierDeRhamCochain.var u, fun _ => AlexanderSpanierDeRhamCochain.reg_var u⟩
def regularDifferential : Reg p R →+ Reg p R := .mk' (fun a => ⟨AlexanderSpanierDeRhamCochain.D a.1, fun x => AlexanderSpanierDeRhamCochain.reg_D (a.2 x)⟩) fun _ _ => Subtype.ext (AlexanderSpanierDeRhamCochain.D.map_add _ _)
def regularStepHom : (Pt p R → ℂ_[p]) →+* Reg p R := RingHom.codRestrict AlexanderSpanierDeRhamCochain.step.toRingHom _ fun g _ => AlexanderSpanierDeRhamCochain.reg_step g

theorem poly_X (u : R) : (AlexanderSpanierDeRhamCochain.poly id (.X u) : AlexanderSpanierDeRhamCochain p R) = AlexanderSpanierDeRhamCochain.var u := congrArg AlexanderSpanierDeRhamCochain.fn (MvPolynomial.aeval_X _ u)
theorem cl_poly {a : Reg p R} (P : MvPolynomial R ℂ_[p]) (h : AlexanderSpanierDeRhamCochain.poly id P = a.1) (e : P.aeval id = u := by simp) : cl (regularVar u) = cl a :=
  cl_eq.2 fun x => by
    have := AlexanderSpanierDeRhamCochain.bdd_poly (x := x) id (.X u - P)
    rwa [map_sub (AlexanderSpanierDeRhamCochain.poly id), poly_X, h, map_sub, e, MvPolynomial.aeval_X, id, sub_self, map_zero] at this

instance : Algebra R (𝔸 p R) := RingHom.toAlgebra' (.mk' ⟨⟨fun u => cl (regularVar u), (cl_poly 1 (map_one _)).trans cl.map_one⟩,
  fun u v => (cl_poly (.X u * .X v) (by rw [map_mul, poly_X, poly_X]; rfl)).trans (cl.map_mul _ _)⟩
  fun u v => (cl_poly (.X u + .X v) (by rw [map_add, poly_X, poly_X]; rfl)).trans (cl.map_add (regularVar u) (regularVar v)))
  fun u => cl_surj.forall.2 fun a => Commute.map (x := regularVar u) (y := a) (Subtype.ext (AlexanderSpanierDeRhamCochain.fn_comm _ _)) cl

theorem smul_cl (u : R) (a : Reg p R) : u • cl a = cl (regularVar u * a) := (cl.map_mul _ _).symm

variable (p R) in
theorem exists_d : ∃ d : 𝔸 p R →ₗ[R] 𝔸 p R, ∀ a, d (cl a) = cl (regularDifferential a) := by
  obtain ⟨d, h⟩ : ∃ d : 𝔸 p R → 𝔸 p R, ∀ a, d (cl a) = cl (regularDifferential a) := ⟨fun a => cl (regularDifferential (cl_surj a).choose), fun a => cl_eq.2 fun x => by
    have := AlexanderSpanierDeRhamCochain.bdd_D (cl_eq.1 (cl_surj (cl a)).choose_spec x); rwa [AlexanderSpanierDeRhamCochain.D.map_sub] at this⟩
  refine ⟨⟨⟨d, cl_surj.forall₂.2 fun a b => by rw [← cl.map_add, h, h, h, regularDifferential.map_add, cl.map_add]⟩, fun u => cl_surj.forall.2 fun a => ?_⟩, h⟩
  simp only [smul_cl, h, RingHom.id_apply]
  refine cl_eq.2 fun x => show AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.fn (.X u) * a.1) - AlexanderSpanierDeRhamCochain.fn (.X u) * AlexanderSpanierDeRhamCochain.D a.1 ∈ _ from ?_
  rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_fn _), zpow_zero, one_smul, add_sub_cancel_right]
  exact (AlexanderSpanierDeRhamCochain.reg_mul_bdd (a.2 x) (AlexanderSpanierDeRhamCochain.bdd_of_small (AlexanderSpanierDeRhamCochain.small_D_fn (x.isAnalytic_coord u)) le_rfl)).2

def d : 𝔸 p R →ₗ[R] 𝔸 p R := (exists_d p R).choose
theorem d_cl (a : Reg p R) : d (cl a) = cl (regularDifferential a) := (exists_d p R).choose_spec a
@[simp] theorem d_d (a : 𝔸 p R) : d (d a) = 0 := by
  obtain ⟨a, rfl⟩ := cl_surj a
  rw [d_cl, d_cl, show regularDifferential (regularDifferential a) = 0 from Subtype.ext (AlexanderSpanierDeRhamCochain.D_D _), cl.map_zero]
@[simp] theorem d_one : d (1 : 𝔸 p R) = 0 := by rw [← cl.map_one, d_cl, show regularDifferential (1 : Reg p R) = 0 from Subtype.ext AlexanderSpanierDeRhamCochain.D_one, cl.map_zero]

def st : (Pt p R → ℂ_[p]) →+* 𝔸 p R := cl.comp regularStepHom
theorem st_smul (c : ℂ_[p]) (g : Pt p R → ℂ_[p]) : st (c • g) = algebraMap _ R c • st g := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (cl_poly (a := regularStepHom (algebraMap _ _ c)) (.C c) (((AlexanderSpanierDeRhamCochain.poly id).commutes c).trans (AlexanderSpanierDeRhamCochain.step.commutes c).symm)).symm

def Rep (k : ℤ) (φ : AlexanderSpanierDeRhamCochain p R) (a : 𝔸 p R) : Prop := φ ∈ deRhamComplex.deg k ∧ ∃ b : Reg p R, b.1 = φ ∧ cl b = a

variable {a b : 𝔸 p R}
theorem Rep.add : Rep k φ a → Rep k ψ b → Rep k (φ + ψ) (a + b) := by
  rintro ⟨h, a, rfl, rfl⟩ ⟨h', b, rfl, rfl⟩; exact ⟨add_mem h h', a + b, rfl, cl.map_add _ _⟩
theorem Rep.mul {m} (h : Rep k φ a) (h' : Rep l ψ b) (e : k + l = m := by omega) : Rep m (φ * ψ) (a * b) := by
  subst e; obtain ⟨h, a, rfl, rfl⟩ := h; obtain ⟨h', b, rfl, rfl⟩ := h'; exact ⟨AlexanderSpanierDeRhamCochain.deg_mul h h', a * b, rfl, cl.map_mul _ _⟩
theorem Rep.smul (h : Rep k φ a) (u : R) : Rep k (AlexanderSpanierDeRhamCochain.var u * φ) (u • a) := Rep.mul (k := 0) ⟨AlexanderSpanierDeRhamCochain.deg_fn _, regularVar u, rfl, rfl⟩ h
theorem Rep.D : Rep k φ a → Rep (k + 1) (AlexanderSpanierDeRhamCochain.D φ) (d a) := by rintro ⟨h, a, rfl, rfl⟩; exact ⟨AlexanderSpanierDeRhamCochain.deg_D h, regularDifferential a, rfl, (d_cl a).symm⟩
theorem Rep.reg : Rep k φ a → φ ∈ deRhamComplex.reg x := fun ⟨_, a, e, _⟩ => e ▸ a.2 x
theorem rep_st (h : (Set.range g).Finite) : Rep 0 (AlexanderSpanierDeRhamCochain.step g) (st g) := ⟨AlexanderSpanierDeRhamCochain.deg_step h, regularStepHom g, rfl, rfl⟩
theorem rep_one : Rep 0 (1 : AlexanderSpanierDeRhamCochain p R) 1 := by rw [← map_one AlexanderSpanierDeRhamCochain.step, ← map_one st]; exact rep_st Set.finite_range_const
theorem rep_zero : Rep k (0 : AlexanderSpanierDeRhamCochain p R) 0 := ⟨zero_mem _, 0, rfl, cl.map_zero⟩
theorem Rep.const (h : Rep k φ a) (c : ℂ_[p]) : Rep k (c • φ) (algebraMap _ R c • a) := by
  have := (rep_st (g := c • (1 : Pt p R → ℂ_[p])) (Set.finite_range_const (c := c * 1))).mul h (zero_add k)
  rwa [st_smul, map_smul AlexanderSpanierDeRhamCochain.step, map_one AlexanderSpanierDeRhamCochain.step, st.map_one, smul_one_mul, smul_one_mul] at this

def Deg (k : ℤ) : Submodule R (𝔸 p R) :=
  ⟨⟨⟨{a | ∃ φ, Rep k φ a}, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩⟩, _, rep_zero⟩, fun u _ ⟨_, h⟩ => ⟨_, h.smul u⟩⟩
theorem Rep.deg (h : Rep k φ a) : a ∈ Deg k := ⟨_, h⟩
theorem deg_mul {m} (h : a ∈ Deg k) (h' : b ∈ Deg l) (e : k + l = m := by omega) : a * b ∈ Deg m := (h.choose_spec.mul h'.choose_spec e).deg
theorem deg_d (h : a ∈ Deg k) : d a ∈ Deg (k + 1) := h.choose_spec.D.deg
theorem d_mul (h : a ∈ Deg 0) (b) : d (a * b) = d a * b + a * d b := by
  obtain ⟨_, h, a, rfl, rfl⟩ := h; obtain ⟨b, rfl⟩ := cl_surj b
  simp only [← cl.map_mul, ← cl.map_add, d_cl]
  exact congrArg cl (Subtype.ext ((AlexanderSpanierDeRhamCochain.D_mul h _).trans (by rw [zpow_zero, one_smul]; rfl)))
theorem d_d_mul (h : a ∈ Deg 0) (b) : d (d a * b) = -(d a * d b) := by
  rw [eq_neg_iff_add_eq_zero, ← d_d (a * b), d_mul h, map_add, d_mul h, d_d, mul_zero, add_zero]

def NullNear (x : Pt p R) : Submodule R (𝔸 p R) where
  carrier := {a | ∃ b, cl b = a ∧ ∀ᶠ y in 𝓝 x, b.1 ∈ AlexanderSpanierDeRhamCochain.bdd y 0}
  zero_mem' := ⟨0, cl.map_zero, .of_forall fun y => (AlexanderSpanierDeRhamCochain.bdd y 0).zero_mem⟩
  add_mem' := by rintro _ _ ⟨a, rfl, h⟩ ⟨b, rfl, k⟩; exact ⟨_, cl.map_add a b, (h.and k).mono fun y h => (AlexanderSpanierDeRhamCochain.bdd y 0).add_mem h.1 h.2⟩
  smul_mem' := by rintro u _ ⟨a, rfl, h⟩; exact ⟨_, (smul_cl u a).symm, h.mono fun y h => (AlexanderSpanierDeRhamCochain.reg_mul_bdd (AlexanderSpanierDeRhamCochain.reg_var u) h).1⟩
theorem mul_mem_nullNear (h : a ∈ NullNear x) (b) : a * b ∈ NullNear x := by
  obtain ⟨a, rfl, h⟩ := h; obtain ⟨b, rfl⟩ := cl_surj b; exact ⟨_, cl.map_mul a b, h.mono fun y h => (AlexanderSpanierDeRhamCochain.reg_mul_bdd (b.2 y) h).2⟩
theorem mul_mem_null₂ (b) (h : a ∈ NullNear x) : b * a ∈ NullNear x := by
  obtain ⟨a, rfl, h⟩ := h; obtain ⟨b, rfl⟩ := cl_surj b; exact ⟨_, cl.map_mul b a, h.mono fun y h => (AlexanderSpanierDeRhamCochain.reg_mul_bdd (b.2 y) h).1⟩
theorem d_mem_nullNear : a ∈ NullNear x → d a ∈ NullNear x := by rintro ⟨a, rfl, h⟩; exact ⟨_, (d_cl a).symm, h.mono fun _ => AlexanderSpanierDeRhamCochain.bdd_D⟩
theorem isOpen_setOf_mem_null (a : 𝔸 p R) : IsOpen {x | a ∈ NullNear x} := isOpen_iff_mem_nhds.2 fun _ ⟨b, e, h⟩ => h.eventually_nhds.mono fun _ h => ⟨b, e, h⟩
theorem mem_nullNear_of_eventually_eq_zero (h : ∀ᶠ y in 𝓝 x, g y = 0) : st g ∈ NullNear x := ⟨regularStepHom g, rfl, h.eventually_nhds.mono fun _ h => bdd_null (AlexanderSpanierDeRhamCochain.null_step h)⟩
theorem d_st {c} (h : ∀ᶠ y in 𝓝 x, g y = c) : d (st g) ∈ NullNear x :=
  ⟨_, (d_cl (regularStepHom g)).symm, h.eventually_nhds.mono fun _ h => bdd_null (AlexanderSpanierDeRhamCochain.null_D_step h)⟩
theorem Rep.sub_bdd : Rep k φ a → Rep l ψ b → a - b ∈ NullNear x → φ - ψ ∈ AlexanderSpanierDeRhamCochain.bdd x 0 := by
  rintro ⟨-, a, rfl, rfl⟩ ⟨-, b, rfl, rfl⟩ ⟨c, e, h⟩
  have := add_mem (cl_eq.1 ((cl.map_sub a b).trans e.symm) x) h.self_of_nhds
  rwa [sub_add_cancel] at this
theorem Rep.bdd (h : Rep k φ a) (n : a ∈ NullNear x) : φ ∈ AlexanderSpanierDeRhamCochain.bdd x 0 := sub_zero φ ▸ h.sub_bdd (l := 0) rep_zero (by rwa [sub_zero])

structure IsSig (r : ℝ) (u : R) (σ : 𝔸 p R) : Prop where
  rep : Rep 0 (AlexanderSpanierDeRhamCochain.inv (r / 2) u * (AlexanderSpanierDeRhamCochain.ind {x | x u ≤ r} - 1)) σ
  rep_d : Rep 1 (AlexanderSpanierDeRhamCochain.inv (r / 2) u * AlexanderSpanierDeRhamCochain.radialCocycle r u) (d σ)
  out : ∀ x : Pt p R, r < x u → 1 + u • σ ∈ NullNear x ∧ d σ ∈ NullNear x

variable (p) in
def sig (r : ℝ) (u : R) : 𝔸 p R := Classical.epsilon (IsSig r u)

variable (p) in
theorem isSig (h : 0 < r) (u : R) : IsSig r u (sig p r u) := by
  have T (x : Pt p R) := (Pt.continuous_val u).tendsto x
  obtain ⟨c, hc⟩ : ∃ c : Reg p R, c.1 = AlexanderSpanierDeRhamCochain.ind {x | x u ≤ r} - 1 := ⟨regularStepHom (Set.indicator _ 1) - 1, rfl⟩
  have dc : AlexanderSpanierDeRhamCochain.D c.1 = AlexanderSpanierDeRhamCochain.radialCocycle r u := by rw [hc, AlexanderSpanierDeRhamCochain.D.map_sub, AlexanderSpanierDeRhamCochain.D_one, sub_zero]; rfl
  have H (x : Pt p R) : r / 2 < x u ∨ c.1 ∈ deRhamComplex.null x := (lt_or_ge _ _).imp id fun l => by
    rw [hc, AlexanderSpanierDeRhamCochain.ind, ← map_one AlexanderSpanierDeRhamCochain.step, ← map_sub]
    exact AlexanderSpanierDeRhamCochain.null_step (((T x).eventually_le_const (l.trans_lt (half_lt_self h))).mono fun _ h => by simp [h])
  obtain ⟨s, hs⟩ : ∃ s : Reg p R, s.1 = AlexanderSpanierDeRhamCochain.inv (r / 2) u * c.1 :=
    ⟨⟨_, fun x => (H x).elim (fun l => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_inv l) (c.2 x)) fun n => AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.mul_null _ n)⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ s : Reg p R, s.1 = AlexanderSpanierDeRhamCochain.inv (r / 2) u * AlexanderSpanierDeRhamCochain.D c.1 :=
    ⟨⟨_, fun x => (H x).elim (fun l => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_inv l) (AlexanderSpanierDeRhamCochain.reg_D (c.2 x))) fun n => AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_D n))⟩, rfl⟩
  have e : d (cl s) = cl t := (d_cl s).trans <| cl_eq.2 fun x => show AlexanderSpanierDeRhamCochain.D s.1 - _ ∈ _ by
    rw [hs, ht, AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_fn _), zpow_zero, one_smul, add_sub_cancel_right]
    exact (H x).elim (fun l => (AlexanderSpanierDeRhamCochain.reg_mul_bdd (c.2 x) (AlexanderSpanierDeRhamCochain.bdd_of_small (AlexanderSpanierDeRhamCochain.small_D_fn (Pt.isAnalytic_cylinderInv l)) le_rfl)).2) fun n => bdd_null (AlexanderSpanierDeRhamCochain.mul_null _ n)
  rw [dc] at ht; rw [hc] at hs
  have dg {k} {φ : AlexanderSpanierDeRhamCochain p R} (h : φ ∈ deRhamComplex.deg k) : AlexanderSpanierDeRhamCochain.inv (r / 2) u * φ ∈ deRhamComplex.deg k := by rw [← zero_add k]; exact AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) h
  refine Classical.epsilon_spec (p := IsSig r u) ⟨cl s, ⟨dg (sub_mem (AlexanderSpanierDeRhamCochain.deg_ind _) rep_one.1), s, hs, rfl⟩,
    ⟨dg (AlexanderSpanierDeRhamCochain.cocycle_rim (Z := ∅) r u).deg, t, ht, e.symm⟩, fun x l =>
      ⟨⟨1 + regularVar u * s, by rw [cl.map_add, cl.map_one, smul_cl], ?_⟩, t, e.symm, ?_⟩⟩ <;>
    refine ((T x).eventually_const_lt l).mono fun y l => bdd_null ?_
  · show 1 + AlexanderSpanierDeRhamCochain.fn (.X u) * s.1 ∈ _
    rw [hs, ← mul_assoc, mul_sub, mul_one, AlexanderSpanierDeRhamCochain.inv, ← map_mul, ← add_comm_sub, ← map_one AlexanderSpanierDeRhamCochain.fn, ← map_sub]
    refine add_mem (AlexanderSpanierDeRhamCochain.null_fn (((y.tendsto_coord u).eventually_const_lt l).mono fun v l => ?_))
      (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_ind (((T y).eventually_const_lt l).mono fun _ h => h.not_ge)))
    simp [CylinderFunction.inv_apply, h, (half_lt_self h).trans l, norm_pos_iff.1 (h.trans l)]
  · rw [ht]; exact AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne l.ne')

end ArtinSoluble.L.BerkovichSpaces.CochainSymbols
