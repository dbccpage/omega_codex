import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RootSubgroups
import Mathlib.LinearAlgebra.FreeModule.PID

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (α : C.Root) (f : R →+* S)

theorem det_points {g} (h : g ∈ G.points R) : g.1.det = 1 := by
  have key (α) (c : R) : GeneralLinearGroup.det (G.x α c) = 1 := by
    obtain ⟨k, -, e⟩ := Polynomial.isUnit_iff.1 (GeneralLinearGroup.det (G.x α (.X : Polynomial ℤ))).isUnit
    have (c : R) : (GeneralLinearGroup.det (G.x α c)).1 = k := by
      have := congr($(GeneralLinearGroup.map_det (Polynomial.eval₂RingHom (Int.castRingHom R) c) (G.x α .X)).1)
      rw [Units.coe_map, ← e, map_x] at this
      simpa using this
    ext; rw [this, ← this 0]; simp
  exact congr($(show GeneralLinearGroup.det g = 1 from G.points_le (H := GeneralLinearGroup.det.ker) (by simp [key]) h).1)

def ev (g : Matrix n n R) : MvPolynomial (n × n) ℤ →+* R := (MvPolynomial.aeval fun p : n × n => g p.1 p.2).toRingHom

@[simp] theorem ev_X (g : Matrix n n R) (p) : ev g (.X p) = g p.1 p.2 := by simp [ev]
theorem map_ev (g : Matrix n n R) (P) : f (ev g P) = ev (g.map f) P := by
  rw [← RingHom.comp_apply]; congr 1; ext <;> simp

variable (n) in
def generic : Matrix n n (MvPolynomial (n × n) ℤ) := of fun a b => .X (a, b)

@[simp] theorem map_generic (g : Matrix n n R) : (generic n).map (ev g) = g := by ext; simp [generic]

def ideal : Ideal (MvPolynomial (n × n) ℤ) where
  carrier := {P | ∀ h ∈ G.points ℤ, ev h.1 P = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem exists_comul (P : MvPolynomial (n × n) ℤ) : ∃ (J : Type) (_ : Fintype J) (p q : J → MvPolynomial (n × n) ℤ),
    ∀ (R : Type) [CommRing R] (g h : Matrix n n R), ev (g * h) P = ∑ j, ev g (p j) * ev h (q j) := by
  let Q : MvPolynomial (n × n) (MvPolynomial (n × n) ℤ) := ev ((generic n).map MvPolynomial.C * of fun a b => .X (a, b)) P
  refine ⟨Q.support, inferInstance, fun m => Q.coeff m, fun m => ∏ i, .X i ^ m.1 i, fun R _ g h => ?_⟩
  have : MvPolynomial.eval₂Hom (ev g) (fun p : n × n => h p.1 p.2) Q = ev (g * h) P := by
    rw [map_ev, Matrix.map_mul]; congr 3 <;> ext <;> simp [generic]
  rw [← this, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', ← Finset.sum_coe_sort]
  simp

theorem ev_mul {g h : Matrix n n R} (hg : ∀ P ∈ G.ideal, ev g P = 0) (hh : ∀ P ∈ G.ideal, ev h P = 0) {P} (m : P ∈ G.ideal) : ev (g * h) P = 0 := by
  obtain ⟨J, _, p, q, e⟩ := exists_comul P
  let v (j : J) (s : G.points ℤ) : ℤ := ev s.1.1 (p j)
  let M := Submodule.span ℤ (Set.range v)
  have : Module.Finite ℤ M := .span_of_finite ℤ (Set.finite_range v)
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  have (k : _) : ∃ B, ∀ s : G.points ℤ, ev s.1.1 B = (b k).1 s := by
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (b k).2
    exact ⟨∑ j, c j * p j, by simp [← e, v]⟩
  choose B hB using this
  have (j : _) : ∃ c : Fin d → ℤ, ∀ s : G.points ℤ, ev s.1.1 (p j) = ∑ k, c k * (b k).1 s :=
    have ⟨c, e⟩ := (b.mem_submodule_iff' (x := v j)).1 (Submodule.subset_span ⟨j, rfl⟩)
    ⟨c, fun s => by simpa using congr_fun e s⟩
  choose c hc using this
  have left (j) : ev g (p j) = ∑ k, c j k * ev g (B k) := by
    simpa [sub_eq_zero] using hg (p j - ∑ k, c j k * B k) fun s m => by simp [hc j ⟨s, m⟩, hB _ ⟨s, m⟩]
  have right (k) : ∑ j, c j k * ev h (q j) = 0 := by
    simpa using hh (∑ j, c j k * q j) fun t mt => by
      refine Fintype.linearIndependent_iff.1 (b.linearIndependent.map' M.subtype M.ker_subtype) (fun k => ev t.1 (∑ j, c j k * q j)) (funext fun s => ?_) k
      refine .trans ?_ (m _ (mul_mem s.2 mt))
      simp [e, hc, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_right_comm _ (ev _ _)])
  simp only [e, left, Finset.sum_mul]
  exact Finset.sum_comm.trans (by simp [mul_right_comm _ (ev g _), ← Finset.sum_mul, right])

theorem det_mem_ideal : (generic n).det - 1 ∈ G.ideal := fun h m => by simp [RingHom.map_det, G.det_points m]

theorem inv_eq_adjugate {g : GL n R} (h : g.1.det = 1) : g⁻¹.1 = g.1.adjugate := by simp [Matrix.inv_def, h]

variable (R) in
def scheme : Subgroup (GL n R) where
  carrier := {g | ∀ P : MvPolynomial (n × n) ℤ, (∀ h ∈ G.points ℤ, P.aeval (fun p => h p.1 p.2) = 0) → P.aeval (fun p => g p.1 p.2) = 0}
  one_mem' P h := by
    change ev (1 : Matrix n n R) P = 0
    simpa [show ev (1 : Matrix n n ℤ) P = 0 from h 1 (one_mem _)] using (map_ev (Int.castRingHom R) 1 P).symm
  mul_mem' p q _ m := G.ev_mul p q m
  inv_mem' {g} h P m := by
    have key {R : Type} [CommRing R] {g : GL n R} (h : g.1.det = 1) : ev g⁻¹.1 P = ev g.1 (ev (generic n).adjugate P) := by
      rw [map_ev, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, inv_eq_adjugate h]; simp
    have : ev g.1 _ = 0 := h _ G.det_mem_ideal
    exact (key (by simpa [RingHom.map_det, sub_eq_zero] using this)).trans (h _ fun k q => (key (G.det_points q)).symm.trans (m _ (inv_mem q)))

theorem mem_scheme {g} : g ∈ G.scheme R ↔ ∀ P ∈ G.ideal, ev g.1 P = 0 := .rfl

theorem det_eq_one {g} (h : g ∈ G.scheme R) : g.1.det = 1 := by
  simpa [RingHom.map_det, sub_eq_zero] using G.mem_scheme.1 h _ G.det_mem_ideal

theorem map_mem_scheme {g} (h : g ∈ G.scheme R) : GeneralLinearGroup.map f g ∈ G.scheme S :=
  G.mem_scheme.2 fun P m => by rw [coe_map, ← map_ev, G.mem_scheme.1 h P m, map_zero]

theorem mem_scheme_of_maps {J : Type} {S : J → Type} [∀ j, CommRing (S j)] (f : ∀ j, R →+* S j) (inj : ∀ c, (∀ j, f j c = 0) → c = 0) {g}
    (h : ∀ j, GeneralLinearGroup.map (f j) g ∈ G.scheme (S j)) : g ∈ G.scheme R :=
  G.mem_scheme.2 fun P m => inj _ fun j => (map_ev _ _ _).trans (h j P m)

theorem mem_scheme_of_map (inj : Function.Injective f) {g} (h : GeneralLinearGroup.map f g ∈ G.scheme S) : g ∈ G.scheme R :=
  G.mem_scheme_of_maps (fun _ : Unit => f) (by simp [map_eq_zero_iff f inj]) fun _ => h

theorem points_le_scheme : G.points R ≤ G.scheme R := by
  have key (α) (c : R) : G.x α c ∈ G.scheme R := by
    have : G.x α .X ∈ G.scheme (Polynomial ℤ) := G.mem_scheme_of_maps Polynomial.evalRingHom Polynomial.zero_of_eval_zero
      fun k P m => m _ (G.map_mem_points _ (G.x_mem _ _))
    simpa [map_x] using G.map_mem_scheme (Polynomial.eval₂RingHom (Int.castRingHom R) c) this
  exact G.points_le (by simp [key])

theorem sl_mem (m) : G.sl α m ∈ G.scheme R :=
  G.mem_scheme_of_maps (fun J : MaximalSpectrum R => algebraMap R (Localization.AtPrime J.1))
    (fun c h => eq_zero_of_localization c fun J p => h ⟨J, p⟩) fun J => by rw [map_sl]; exact G.points_le_scheme (G.sl_mem_points _ _)

instance : G.ideal.IsPrime where
  ne_top' e := by simpa using (e ▸ Submodule.mem_top : 1 ∈ G.ideal) 1 (one_mem _)
  mem_or_mem' {P Q} m := by
    let φ (k : ℤ) := GeneralLinearGroup.map (n := n) (Polynomial.evalRingHom k)
    have path {k l : ℤ} (p : Polynomial ℤ) (h : p.eval k = 0 ∧ p.eval l = 1) : G.points ℤ ≤ (G.points _ ⊓ (φ k).ker).map (φ l) :=
      G.points_le fun i c => by constructor <;> exact ⟨G.x _ (p * c), ⟨G.x_mem _ _, by simp [φ, map_x, h]⟩, by simp [φ, map_x, h]; rfl⟩
    refine or_iff_not_imp_left.2 fun no h mh => by_contra fun ne => no fun g mg => ?_
    obtain ⟨g, ⟨pg, e : _ = 1⟩, rfl⟩ := path (k := 0) (l := 1) .X (by simp) mg
    obtain ⟨h, ⟨ph, f : _ = 1⟩, rfl⟩ := path (k := 1) (l := 0) (1 - .X) (by simp) mh
    have at' (k P) : (ev (g * h).1 P).eval k = ev (φ k g * φ k h).1 P := by rw [← map_mul]; exact map_ev (Polynomial.evalRingHom k) _ _
    have : ev (g * h).1 (P * Q) = 0 := Polynomial.zero_of_eval_zero _ fun k =>
      (at' _ _).trans (m _ (mul_mem (G.map_mem_points _ pg) (G.map_mem_points _ ph)))
    obtain z | z := mul_eq_zero.1 (map_mul (ev (g * h).1) P Q ▸ this)
    · simpa only [z, f, mul_one, Polynomial.eval_zero] using (at' 1 P).symm
    · exact (ne (by simpa only [z, e, one_mul, Polynomial.eval_zero] using (at' 0 Q).symm)).elim

end ArthurParameters.Chevalley
