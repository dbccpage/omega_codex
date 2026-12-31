import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.FreeResolution
import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.AdditiveExtension
import Gln.GaussianModel.Cohomology.Classes.Pushforward

noncomputable section
namespace GaussianCohomology.Cx
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cut Set
open scoped ENNReal

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E F G : Cx X R}
  {L M N : X.Rep R} {K : CochainComplex (X.Rep R) ℤ} {b t t' : ℕ} {j n : ℤ} {a h : X.G}

def Low (m : ℕ) (E : Cx X R) : Prop := isFin _ E ∧ ∀ᶠ b in atTop, E.Degrees b (Icc (-m) 0)

namespace Low
variable {m : ℕ}

theorem of_degrees (f : isFin _ E) (d : E.Degrees b (Icc (-m) 0)) : Low m E := ⟨f, (eventually_ge_atTop b).mono fun _ l => d.mono l⟩

theorem closed (m : ℕ) : ExtClosed (Low (X := X) (R := R) m) :=
  ⟨fun z => of_degrees (b := 0) (.of_isZero z) (.zero z), fun t e g => ⟨t.fin₂ e.1 g.1, (e.2.and g.2).mono fun _ h => .ext₂ t h.1 h.2⟩⟩

theorem mono : Monotone (Low (X := X) (R := R)) := fun _ _ _ _ h => ⟨h.1, h.2.mono fun _ d => d.mono⟩

theorem of (s : M.IsSheaf) : Low m ((of X R).obj M) := (exists_degrees_of s).elim fun _ d => of_degrees (isFin_of s) (d.mono le_rfl)

theorem exists_syzygy (l : Low (m + 1) E) : ∃ (F : _) (L : X.Rep R), IsExt F ((Cx.of X R).obj L) E ∧ Low m F ∧ L.IsSheaf := by
  obtain ⟨b, d⟩ := l.2.exists
  obtain ⟨F, L, t, s, z, e, -⟩ := (Cx.exists_syzygy X b).choose_spec R E l.1 d.mono
  exact ⟨F, L, t, of_degrees (t.fin₁ (isFin_of s) l.1) ((e.inter (.ext₁ t z (d.mono (J := Ici (-m - 1))) (L := Ici (-m)))).mono le_rfl), s⟩

theorem shift (l : Low m E) (n : ℕ) : Low (m + n) (E⟦(n : ℤ)⟧) := ⟨isFin_shift.2 l.1, l.2.mono fun _ d => d.shift n⟩

theorem eventually (f : isFin _ E) : ∃ N : ℕ, ∀ n ≥ N, ∃ m, Low m (E⟦(n : ℤ)⟧) :=
  f.degrees.imp fun N d n _ => ⟨N + n, of_degrees (isFin_shift.2 f) (d.shift n)⟩

theorem isSheaf (l : Low 0 E) : ((H X R 0).obj E).IsSheaf := l.2.exists.elim fun _ d => isSheaf_H (n := 0) l.1 (d.mono le_rfl) 0

end Low

open ZeroObject in
@[elab_as_elim] theorem fin_induction {P : Cx X R → Prop} (sheaf : ∀ M : X.Rep R, M.IsSheaf → P ((of X R).obj M))
    (ext : ∀ E F G, IsExt E F G → isFin _ E → isFin _ G → P F → (P E ↔ P G)) (f : isFin _ E) : P E := by
  have z := isZero_zero (X.Rep R)
  have shift {E F : Cx X R} (f : isFin _ E) (e : E⟦(1 : ℤ)⟧ ≅ F) : P E ↔ P F :=
    ext _ _ _ ((IsExt.id_zero E ((of X R).map_isZero z)).rot.iso₃ e) f ((isFin_shift.2 f).of_iso e) (sheaf _ (isSheaf_of_isZero z))
  have iso {E F : Cx X R} (f : isFin _ E) (e : E ≅ F) : P E ↔ P F := (shift f (Functor.mapIso _ e)).trans (shift (f.of_iso e) (.refl _)).symm
  have low m : ∀ E, Low m E → P E := by
    induction m with
    | zero => exact fun E l => l.2.exists.elim fun _ d => (iso l.1 (iso_H (d.mono le_rfl)).some).2 (sheaf _ l.isSheaf)
    | succ m ih => exact fun E l => have ⟨F, L, t, f, s⟩ := l.exists_syzygy; (ext _ _ _ t f.1 l.1 (sheaf _ s)).1 (ih _ f)
  have all (n : ℕ) : P E ↔ P (E⟦(n : ℤ)⟧) := by
    induction n with
    | zero => exact iso f ((shiftFunctorZero _ ℤ).app E).symm
    | succ n ih => exact ih.trans (shift (isFin_shift.2 f) ((shiftFunctorAdd _ (n : ℤ) 1).app E).symm)
  obtain ⟨N, h⟩ := Low.eventually f
  exact (h N le_rfl).elim fun m l => (all N).2 (low m _ l)

def Additive {B : Type*} [AddCommGroup B] (ν : Cx X R → B) : Prop := ∀ ⦃E F G⦄, IsExt E F G → isFin _ E → isFin _ G → ν F = ν E + ν G

theorem closed_isFin : ExtClosed (isFin (Cx X R)) := ⟨.of_isZero, (·.fin₂)⟩

theorem Additive.unique {B : Type*} [AddCommGroup B] {ν ν' : Cx X R → B} (a : Additive ν) (a' : Additive ν')
    (e : ∀ M : X.Rep R, M.IsSheaf → ν ((of X R).obj M) = ν' ((of X R).obj M)) (f : isFin _ E) : ν E = ν' E :=
  fin_induction e (fun _ _ _ t e g h => by rw [a t e g, a' t e g] at h; grind) f

theorem exists_additive {B : Type*} [AddCommGroup B] {μ : X.Rep R → B} (a : Variety.Rep.Additive μ) :
    ∃ ν : Cx X R → B, Additive ν ∧ (∀ M : X.Rep R, M.IsSheaf → ν ((of X R).obj M) = μ M) ∧ ∀ E, ¬isFin _ E → ν E = 0 := by
  have zero : AddOn (Low 0) fun E => μ ((H X R 0).obj E) := fun E F G t e g => (e.2.and g.2).exists.elim fun b h =>
    a (short_H t (h.1.mono le_rfl) (h.2.mono le_rfl)) e.isSheaf ((Low.closed 0).ext t e g).isSheaf g.isSheaf
  obtain ⟨μ', a', e⟩ := zero.union Low.closed Low.mono fun m μ a => a.step (Low.closed _) (Low.closed _) (Low.mono m.le_succ _)
    (fun E l => have ⟨F, L, t, f, s⟩ := l.exists_syzygy; ⟨F, _, t, f, .of s⟩)
    fun t f l e => ⟨f.1, by filter_upwards [f.2, l.2, e.2] with b f l e using (f.inter (.ext₁ t l e (L := Ici (-m)))).mono⟩
  obtain ⟨ν, add, e'⟩ := a'.shifts (P' := isFin _) ⟨fun z => ⟨0, (Low.closed 0).zero z⟩, fun t ⟨m, e⟩ ⟨n, g⟩ =>
    ⟨m + n, (Low.closed _).ext t (Low.mono (by omega) _ e) (Low.mono (by omega) _ g)⟩⟩ (fun _ => Low.eventually) fun E ⟨_, l⟩ n => ⟨_, l.shift n⟩
  classical
  refine ⟨fun E => if isFin _ E then ν E else 0, fun E F G t e g => by simpa only [e, g, t.fin₂ e g, ite_true] using add t e g, fun M s => ?_, fun _ n => ite_eq_right n⟩
  exact (ite_eq_left (isFin_of s)).trans ((e' _ ⟨0, .of s⟩).trans ((e _ (.of s)).trans (a.like (like_H_of s) s).symm))

@[irreducible] def _root_.GaussianCohomology.Cut.Derived.cl (E : Cx X R) : ClassSpace X R := (exists_additive (ClassSpace.additive_cl (X := X) (R := R))).choose E

private theorem spec : Additive (Derived.cl (X := X) (R := R)) ∧ (∀ M : X.Rep R, M.IsSheaf → ((of X R).obj M).cl = M.cl) ∧ ∀ E : Cx X R, ¬isFin _ E → E.cl = 0 := by
  unfold Derived.cl; exact (exists_additive ClassSpace.additive_cl).choose_spec

theorem _root_.RamanujanBound.IsExt.cl (T : IsExt E F G) (e : isFin _ E) (g : isFin _ G) : F.cl = E.cl + G.cl := spec.1 T e g
theorem cl_of (s : M.IsSheaf) : ((of X R).obj M).cl = M.cl := spec.2.1 M s
theorem cl_of_not (f : ¬isFin _ E) : E.cl = 0 := spec.2.2 E f
theorem cl_of_isZero (z : IsZero E) : E.cl = 0 := AddOn.zero spec.1 closed_isFin z

theorem cl_congr (e : E ≅ F) : E.cl = F.cl := by
  by_cases f : isFin _ F
  exacts [AddOn.iso spec.1 closed_isFin e.symm f, (cl_of_not (mt (isFin.of_iso · e) f)).trans (cl_of_not f).symm]

theorem cl_shift (E : Cx X R) (n : ℤ) : Derived.cl (E⟦n⟧) = (-1 : ℝ) ^ n • E.cl := by
  by_cases f : isFin _ E
  · have s (n : ℤ) : Derived.cl (E⟦n + 1⟧) = -Derived.cl (E⟦n⟧) := AddOn.shift_succ spec.1 closed_isFin (isFin_shift.2 f) (isFin_shift.2 f)
    induction n using Int.induction_on with
    | zero => simpa using cl_congr ((shiftFunctorZero _ ℤ).app E)
    | succ n ih => rw [s, ih, zpow_add_one₀ (by simp)]; simp
    | pred n ih => rw [← neg_inj, ← s, sub_add_cancel, ih, zpow_sub_one₀ (by simp)]; simp
  · rw [cl_of_not f, cl_of_not (by simpa), smul_zero]

theorem cl_H (f : isFin _ E) (d : E.Degrees b {0}) : ((H X R 0).obj E).cl = E.cl := ((cl_congr (iso_H d).some).trans (cl_of (isSheaf_H f d 0))).symm

theorem cl_map {k' R' : Type} [Field k'] {Y : Variety k'} [Y.Projective] [Ring R'] [Norm R'] [Neumann R'] [Algebra k' R'] (Φ : Cx X R ⥤ Cx Y R') [Φ.CommShift ℤ]
    [Φ.IsTriangulated] [KeepsFin Φ] (T : ClassSpace X R →L[ℝ] ClassSpace Y R') (h : ∀ M : X.Rep R, M.IsSheaf → (Φ.obj ((of X R).obj M)).cl = T M.cl) (f : isFin _ E) :
    (Φ.obj E).cl = T E.cl :=
  Additive.unique (ν := fun E => (Φ.obj E).cl) (ν' := fun E => T E.cl) (fun _ _ _ t e g => (t.map Φ).cl (KeepsFin.fin e) (KeepsFin.fin g))
    (fun _ _ _ t e g => (congrArg T (t.cl e g)).trans (map_add ..)) (fun M s => (h M s).trans (congrArg T (cl_of s).symm)) f

theorem cl_twist (f : isFin _ E) (g : X.G) : ((twist X R g).obj E).cl = ClassSpace.twist g E.cl :=
  cl_map _ _ (fun M s => (cl_congr ((twistOf X R g).app M)).trans ((cl_of (s.twist g)).trans (ClassSpace.twist_cl ..).symm)) f

theorem cl_push (φ : Map X Y) [φ.Linear] [φ.Affine] (f : isFin _ E) : ((push R φ).obj E).cl = ClassSpace.push φ E.cl :=
  cl_map _ _ (fun M s => (cl_congr ((pushOf R φ).app M)).trans
    ((cl_of (ClassSpace.isSheaf_push_of_le φ Map.Affine.out s)).trans (ClassSpace.push_cl_of_le φ Map.Affine.out s).symm)) f

theorem chi_cl (f : isFin _ E) (g : X.G) : ClassSpace.chi (ClassSpace.twist g E.cl) = ∑ᶠ j : ℤ, (-1) ^ j * (E.hl g j).toReal := by
  refine Additive.unique (ν := fun E => ClassSpace.chi (ClassSpace.twist g E.cl)) (ν' := fun E : Cx X R => ∑ᶠ j : ℤ, (-1) ^ j * (E.hl g j).toReal)
    (fun _ _ _ t e g => by simp only [t.cl e g, map_add]) (fun _ _ _ t e e' => ?_) (fun M s => ?_) f
  · simpa only [Axes.Large.chi, Polar.cohomologyDim_toLarge] using Axes.Large.chi_add (t.map ((polar X).toLarge R)) e e' g
  · rw [cl_of s, ClassSpace.chi_twist_cl s, finsum_eq_sum_of_support_subset (s := (Finset.range X.width).map Nat.castEmbedding), Finset.sum_map]
    · exact Finset.sum_congr rfl fun i _ => by simp [cohomologyDim_of_sheaf s, Variety.Rep.dimH]
    · refine support_subset_iff'.2 fun j m => ?_
      obtain l | l := lt_or_ge j 0
      · simp [cohomologyDim_of_eq_zero_of_neg _ _ l]
      · lift j to ℕ using l
        simp [cohomologyDim_of_sheaf s, M.dimH_of_width (i := j) (by simpa using m)]

variable (X) in
theorem exists_lift.{u} : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (ν : Cx X R → B), Additive ν → ∀ c ≥ (0 : ℝ), (∀ E, isFin _ E → ‖ν E‖ ≤ c * (esize E).toReal) →
      ∃ T : ClassSpace X R →L[ℝ] B, (∀ x, ‖T x‖ ≤ c * C * ‖x‖) ∧ ∀ E, isFin _ E → T (Derived.cl E) = ν E := by
  refine (exists_esize_of_le X).imp fun C ⟨p, h⟩ => ⟨p, fun R _ _ _ _ B _ _ _ ν a c q l => ?_⟩
  refine (ClassSpace.exists_lift (μ := fun M => ν ((of X R).obj M)) (fun _ _ _ s e _ g => a (isExt_of_short s) (isFin_of e) (isFin_of g)) (mul_nonneg q p)
    fun M r => by have s := r.isSheaf X.ample_pol; grw [l _ (isFin_of s), (h R M s).1, mul_assoc]).imp fun T ⟨b, e⟩ => ⟨b, fun E f => ?_⟩
  exact Additive.unique (ν := fun E => T E.cl) (fun _ _ _ t e g => by simp only [t.cl e g, map_add]) a (fun M s => by rw [cl_of s, e M s]) f

variable (X) in
theorem exists_norm_cl_le_of_degrees (b m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R), isFin _ E →
    E.Degrees b (Icc (-m) 0) → ‖E.cl‖ ≤ C * (esize E).toReal := by
  induction m generalizing b with
  | zero =>
    refine (ClassSpace.exists_norm_cl_le X.ample_pol (b • X.pol)).imp fun C ⟨p, h⟩ => ⟨p, fun R _ _ _ _ E f d => ?_⟩
    have d : E.Degrees b {0} := d.mono
    grw [← cl_H f d, h R _ (regularFrom_H f d), ((exists_esize_of_le X).choose_spec.2 R _ (isSheaf_H f d 0)).2, ← esize_iso (iso_H d).some]
  | succ m ih =>
    obtain ⟨C, p, h⟩ := ih (b + gap X + gap X)
    obtain ⟨D, z⟩ := exists_syzygy X b
    refine ⟨C * (2 * D + 1), by positivity, fun R _ _ _ _ E f d => ?_⟩
    obtain ⟨F, L, t, s, z, e, l⟩ := z R E f d.mono
    have f' := t.fin₁ (isFin_of s) f
    replace l := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) f.ne) l
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at l
    grw [← sub_eq_of_eq_add' (t.cl f' f), norm_sub_le, h R _ (isFin_of s) z.mono, h R F f' (e.inter (.ext₁ t z (d.mono (J := Ici (-m - 1))) (L := Ici (-m)))).mono,
      ENNReal.toReal_le_add t.esize_left_le_add (isFin_of s).ne f.ne, l]
    exact le_of_eq (by ring)

end GaussianCohomology.Cx
