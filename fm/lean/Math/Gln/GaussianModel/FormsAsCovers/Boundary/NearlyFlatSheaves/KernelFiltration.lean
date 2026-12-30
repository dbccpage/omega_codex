import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.ConeSlices
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Stability D} {A B C W : D} {θ : ℝ}

def fib (f : A ⟶ B) : D := (IsTri.cocone f).choose

def fibι (f : A ⟶ B) : fib f ⟶ A := (IsTri.cocone f).choose_spec.choose

theorem tri_fib (f : A ⟶ B) : IsTri (fibι f) f := (IsTri.cocone f).choose_spec.choose_spec

variable [IsTriangulated D]

theorem mass_le_rk (h : σ.Between (θ - π / 2) (θ + π / 2) W) : σ.mass W + σ.proj (θ + π / 2) W ≤ σ.proj θ W + 2 * σ.rk (θ + π / 2) W := by
  rw [← le_sub_iff_add_le, ← mul_one (σ.mass W), σ.proj_eq_integral, σ.proj_eq_integral, Stability.rk, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add, ← MeasureTheory.integral_sub]
  refine σ.mass_mul_le_integral (σ.integrable (by fun_prop) _) ((σ.ae_of_between h).mono fun x ⟨_, _⟩ => ?_)
  have a := abs_cos_eq (x := x - (θ + π / 2)) (abs_le.2 ⟨by linarith, by linarith⟩)
  have b := cos_nonneg_of_mem_Icc (x := x - θ) ⟨by linarith, by linarith⟩
  rw [add_sub_assoc, ← a, ← sub_sub, cos_sub_pi_div_two]
  nlinarith [sin_sq_add_cos_sq (x - θ), sq_abs (sin (x - θ)), abs_nonneg (sin (x - θ))]
  all_goals exact σ.integrable (by fun_prop) _

theorem mass_coker_le (t : IsExt A B W) (a : σ.Between θ (θ + π / 2) A) (b : σ.Between θ (θ + π / 2) B) (w : σ.above (θ - π / 2) W) :
    σ.proj θ A ≤ σ.proj θ B ∧ σ.mass W ≤ σ.proj θ B - σ.proj θ A + σ.proj (θ + π / 2) A + σ.proj (θ + π / 2) B := by
  have w : σ.Between (θ - π / 2) (θ + π / 2) W := ⟨w, t.below₃ a.2 b.2⟩
  have x := σ.rk_le₃ t (θ + π / 2)
  rw [σ.rk_of_below a.2, σ.rk_eq_proj (E := B) ⟨b.1.mono, b.2.mono⟩] at x
  constructor <;> linarith [mass_le_rk w, σ.proj_nonneg w, σ.proj_additive θ t, σ.proj_additive (θ + π / 2) t]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {y z K : Form 𝒜} {Z : Set (Form 𝒜)} {θ : ℝ} {M N X : 𝔸.Mod R} {g : G}

variable (σ g) in
structure IsFlat : Prop where
  below {θ : ℝ} {X : 𝔸.Mod R} : σ.below θ X → σ.below θ ((tw g).obj X)
  above {θ : ℝ} {X : 𝔸.Mod R} : σ.above θ X → σ.above θ ((tw g).obj X)
  proj (θ : ℝ) (X : 𝔸.Mod R) : σ.proj θ ((tw g).obj X) = σ.proj θ X

theorem IsFlat.mass (h : IsFlat σ g) (X) : σ.mass ((tw g).obj X) = σ.mass X := by
  have e (θ a) : σ.proj θ (σ.lo a ((tw g).obj X)) = σ.proj θ (σ.lo a X) := ((σ.proj_additive θ).iso
    (Slicing.Cuts.loIso ⟨(σ.isExt a X).map (tw g), h.below (σ.below_lo ..), h.above (σ.above_hi ..)⟩)).trans (h.proj ..)
  exact mul_left_cancel₀ two_ne_zero (by simp only [← σ.integral_rk, σ.rk_eq_sub, e])

theorem IsFlat.isCone (h : IsFlat σ y.g) : IsCone σ (res y) where
  ext t := FinPart.isExt_iff.2 (ext_times _ (FinPart.isExt_iff.1 t))
  below b := (ext_res ..).below₃ b (h.below b)
  above a := (ext_res ..).above₃ a (h.above a).mono
  proj θ X := by linarith [σ.proj_additive θ (ext_res y X), h.proj θ X]

theorem tri_res (y : Form 𝒜) (X : 𝔸.Mod R) : IsTri (mulBy y X) (ObjectProperty.homMk (toCone _) : _ ⟶ res y X) := FinPart.isTri_iff.2 (tri_cone _)

@[reassoc] theorem comp_mulBy (f : M ⟶ N) : f ≫ mulBy y N = mulBy y M ≫ (tw y.g).map f := ObjectProperty.hom_ext _ (comp_times _)

variable (σ y θ M N) in
structure Image where
  p : M ⟶ N
  i : N ⟶ (tw y.g).obj M
  comm : p ≫ i = mulBy y M
  ker : ∃ q : N ⟶ σ.lo (θ - π / 2) (res y M), IsTri p q
  coker : ∃ q : _ ⟶ σ.hi (θ - π / 2) (res y M), IsTri i q
  flat : IsFlat σ y.g
  src : σ.Between θ (θ + π / 4) M

theorem exists_image (f : IsFlat σ y.g) (b : σ.Between θ (θ + π / 4) M) : ∃ N, Nonempty (Image σ y θ M N) :=
  have ⟨N, p, i, e, _, t, q⟩ := σ.exists_image (θ := θ - π / 2) (tri_res y M) b.2.mono (f.above b.1).mono
  ⟨N, ⟨⟨p, i, e, q, ⟨_, t⟩, f, b⟩⟩⟩

namespace Image
variable (h : Image σ y θ M N)
include h

theorem tgt : σ.Between θ (θ + π / 4) N :=
  ⟨h.coker.choose_spec.isExt.above₁ (h.flat.above h.src.1) (σ.above_hi ..), h.ker.choose_spec.isExt.below₂ h.src.2 (σ.below_lo ..).mono⟩

def kerIso : (σ.lo (θ - π / 2) (res y M))⟦(-1 : ℤ)⟧ ≅ fib h.p := (h.ker.choose_spec.inv.choose_spec.cocone_unique (tri_fib _)).choose

theorem layer : σ.Between θ (θ + π / 2) (fib h.p) := ⟨(tri_fib _).isExt.above₁ h.src.1 h.tgt.1, ((σ.below_lo ..).shift (-1)).of_iso h.kerIso⟩

theorem mass_layer : σ.mass (fib h.p) ≤ σ.mass (res y M) := by
  rw [← σ.mass_iso h.kerIso, σ.isNorm.shift, σ.mass_cuts (σ.cuts (θ - π / 2) (res y M))]; simp

theorem within (s : Respects σ K Z) (w : Within K Z M) : Within K Z N := by
  obtain ⟨q, t⟩ := h.coker
  have v := (s.avoids (σ.cuts (θ - π / 2) (res y M)) ((avoidsClass K).ext₃ (ext_cone _) w.1 (w.1.twist _))).2
  exact ⟨(avoidsClass K).ext₁ (FinPart.isExt_iff.1 t.isExt) (w.1.twist _) v,
    fun z m => kills_sub t h.tgt.2 (s.slight z m v (σ.above_hi ..)) (Kills.tgt (kills_twist_obj.2 (w.2 z m)))⟩

theorem kills (s : Slight σ 1 z.g) (k : Kills (y * z) (𝟙 M.obj)) : Kills z (𝟙 N.obj) := by
  refine kills_sub h.coker.choose_spec h.tgt.2 (s (avoids_one _) (σ.above_hi ..)) (kills_quot (tri_fib h.p) h.layer.2 (s (avoids_one _) (h.flat.above h.src.1)) ?_)
  rw [kills_mul, Category.id_comp] at k
  exact (congrArg (fun f => Kills z f.hom) h.comm).mpr k

@[reassoc] theorem comm' : h.i ≫ (tw y.g).map h.p = mulBy y N :=
  (tri_fib h.p).cancel_right ((h.layer.2.shift (θ := θ) 1).perp (h.flat.above h.tgt.1)) (by rw [reassoc_of% h.comm, comp_mulBy])

end Image

variable {N : ℕ → 𝔸.Mod R} (h : ∀ k, Image σ y θ (N k) (N (k + 1)))

def power : ∀ k, N 0 ⟶ N (k + 1)
  | 0 => (h 0).p
  | k + 1 => power k ≫ (h (k + 1)).p

abbrev shiftedPower (k : ℕ) : N 1 ⟶ N (k + 2) := power (N := fun k => N (k + 1)) (fun k => h (k + 1)) k

theorem power_succ (k) : (h 0).p ≫ shiftedPower h k = power h (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Category.assoc ..).symm.trans (ih =≫ _)

theorem tail_comp_i_eq_comp_map_power (k) : shiftedPower h k ≫ (h (k + 1)).i = (h 0).i ≫ (tw y.g).map (power h k) := by
  induction k with
  | zero => exact (h 1).comm.trans (h 0).comm'.symm
  | succ k ih => rw [power, Functor.map_comp, ← reassoc_of% ih, (h _).comm', ← (h _).comm]; exact Category.assoc ..

theorem exists_isTri_fiber_power (k) : ∃ (u : fib (power h k) ⟶ fib (power h (k + 1))) (v : _ ⟶ fib (h (k + 1)).p), IsTri u v ∧ u ≫ fibι _ = fibι _ :=
  have ⟨u, v, t, e, _⟩ := (tri_fib (power h k)).octahedral_cocone (tri_fib (h (k + 1)).p) (tri_fib (power h (k + 1))); ⟨u, v, t, e⟩

theorem between_power (k) : σ.Between θ (θ + π / 2) (fib (power h k)) := by
  induction k with
  | zero => exact (h 0).layer
  | succ k ih => exact have ⟨_, _, t, _⟩ := exists_isTri_fiber_power h k; ⟨t.isExt.above₂ ih.1 (h _).layer.1, t.isExt.below₂ ih.2 (h _).layer.2⟩

theorem exists_ladder : ∃ A : Ladder y σ.toSlicing (θ - π / 2), A.Q = (fib <| power h ·) ∧ A.I = (fib <| shiftedPower h ·) := by
  have f := (h 0).flat
  choose ι v tι eι using exists_isTri_fiber_power h
  let j (k) : fib (power h 0) ⟶ fib (power h k) := k.rec (𝟙 _) fun k j => j ≫ ι k
  have ej (k) : j k ≫ fibι _ = fibι _ := by
    induction k with
    | zero => exact Category.id_comp _
    | succ k ih => exact (Category.assoc ..).trans ((j k ≫= eι k).trans ih)
  choose u q tq eu eq using fun k => (tri_fib (h 0).p).octahedral_cocone (tri_fib (shiftedPower h k)) (s := fibι (power h (k + 1))) (by rw [power_succ]; exact tri_fib _)
  choose e ee using fun k => ((tri_fib (power h k)).map (tw y.g)).lift (fibι (shiftedPower h k) ≫ (h 0).i)
    (by rw [Category.assoc, ← tail_comp_i_eq_comp_map_power, (tri_fib _).zero_assoc, zero_comp])
  refine ⟨⟨_, _, ι, j, rfl, fun _ => rfl, q, fun k => ?_, e, fun k => ?_, ?_, fun k => (between_power h k).2.mono, fun k => (f.above (between_power h k).1).mono,
    fun k => ?_, fun k => (f.above ((h _).layer.1.of_iso (tι k).coneIso.symm)).mono⟩, rfl, rfl⟩
  · rw [(tri_fib (power h (k + 1))).cancel_left ((h 0).layer.2.perp ((h _).tgt.1.shift (θ := θ + π / 2) (-1))) ((ej _).trans (eu k).symm)]
    exact tq k
  · refine ((tri_fib (power h (k + 1))).map (tw y.g)).cancel_left ((between_power h _).2.perp ((f.above (h _).tgt.1).shift (θ := θ + π / 2) (-1))) ?_
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, eι, ee, reassoc_of% eq, (h 0).comm, comp_mulBy]
  · refine kills_sub (tri_fib (h 0).p) (h 0).layer.2 (f.above (h 0).tgt.1) ?_
    exact congrArg (·.hom) (show fibι (h 0).p ≫ mulBy y _ = 0 by rw [← (h 0).comm, (tri_fib _).zero_assoc, zero_comp])
  · obtain ⟨_, _, a, -⟩ := (tri_fib (shiftedPower h k)).exists_octahedron (h 0).coker.choose_spec (tri_cone _)
    obtain ⟨_, _, b, -⟩ := (tri_cone (e k)).exists_octahedron ((tri_fib (power h k)).map (tw y.g)) (tri_cone _)
    exact b.isExt.above₁ (ee k ▸ a.isExt.above₂ (h _).tgt.1.mono (σ.above_hi ..)) (f.above (h _).tgt.1)

end FormsAsCovers.Boundary.Flat
