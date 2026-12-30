import Gln.GaussianModel.Cohomology.Complexes.Sections
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme

noncomputable section
namespace GaussianCohomology
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cut
open scoped ENNReal

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {r : ℕ}

namespace Cx

variable {E F G : Cx X R} {f : E ⟶ F} {g : F ⟶ G} {M L : X.Rep R} {K K' : CochainComplex (X.Rep R) ℤ} {a h : X.G} {i j : ℤ}

def _root_.GaussianCohomology.Cut.Derived.hl (E : Cx X R) (a : X.G) (j : ℤ) : ℝ≥0∞ := moduleLength R (((H X R j).obj E).Part a)

def hrank (f : E ⟶ F) (a : X.G) (j : ℤ) : ℝ≥0∞ := moduleLength R (((H X R j).map f).part a).range

theorem space_H (h : E.hl a j ≠ ∞) : Module.Finite R (((H X R j).obj E).Part a) ∧ Module.Projective R (((H X R j).obj E).Part a) :=
  have : FinDim R (((Γ X R).obj (E⟦j⟧)).Part a) := ⟨h⟩; space_Γ (E⟦j⟧) a

theorem cohomologyDim_eq_zero_iff : E.hl a j = 0 ↔ Subsingleton (((H X R j).obj E).Part a) :=
  ⟨fun h => subsingleton_of_forall_eq 0 fun x => Γ_eq_zero (null_iff.1 h x), fun _ => moduleLength_of_subsingleton⟩

theorem hrank_eq_zero_iff : hrank f a j = 0 ↔ ((H X R j).map f).part a = 0 :=
  ⟨fun h => LinearMap.ext fun x => Γ_eq_zero (null_sub.1 h _ ⟨x, rfl⟩), fun h => by rw [hrank, h, LinearMap.range_zero, moduleLength_of_subsingleton]⟩

theorem hrank_eq (f : E ⟶ F) (a j) : hrank f a j = erank ((H X R j ⋙ partF R a).map f) := rfl

@[simp] theorem hrank_id (E : Cx X R) (a j) : hrank (𝟙 E) a j = E.hl a j := by rw [hrank_eq, CategoryTheory.Functor.map_id, imageLength_id]; rfl

theorem hrank_congr {E' F' : Cx X R} {g : E' ⟶ F'} (e : Arrow.mk f ≅ .mk g) (a j) : hrank f a j = hrank g a j := by
  have l {E F E' F' : Cx X R} {f : E ⟶ F} {g : E' ⟶ F'} (e : Arrow.mk f ≅ .mk g) : hrank f a j ≤ hrank g a j := by
    obtain ⟨u, v, w⟩ := (Axes.Through.of_iso e).map (H X R j ⋙ partF R a)
    grw [hrank_eq, hrank_eq, ← w, imageLength_comp_le_right, imageLength_comp_le_left]
  exact (l e).antisymm (l e.symm)

theorem hrank_Q (u : K ⟶ K') (h : ∀ n, (K.X n).Good a) (h' : ∀ n, (K'.X n).Good a) (j) :
    hrank ((Q X R).map u) a j = erank ((HomologicalComplex.homologyFunctor _ _ j ⋙ partF R a).map u) := by
  have e : ((H X R j).map ((Q X R).map u)).part a ∘ₗ ((toH X R j).app K).part a = ((toH X R j).app K').part a ∘ₗ (HomologicalComplex.homologyMap u j).part a :=
    congr(Variety.Rep.Hom.part $((toH X R j).naturality u) a).symm
  exact ((nullIso_toCohomology ((polar X).sat_of_good h) j).moduleLength_range_comp_of_nullIso _).symm.trans <|
    (congrArg (fun A : Submodule R _ => moduleLength R A) ((congrArg LinearMap.range e).trans (LinearMap.range_comp ..))).trans ((nullIso_toCohomology ((polar X).sat_of_good h') j).moduleLength_map_of_nullIso _)

@[simp] theorem _root_.GaussianCohomology.Cut.Polar.hrank_toLarge (S : Polar X r) (f : E ⟶ F) (a j) : Axes.Large.hrank ((S.toLarge R).map f) a j = hrank f a j := by
  obtain ⟨K, L, u, h, h', ⟨e⟩⟩ := exists_arrow f
  rw [hrank_congr e, hrank_Q u (h a) (h' a)]
  exact (Axes.RankFn.congr _ ((S.toLarge R).mapArrow.mapIso e ≪≫ Arrow.isoOfNatIso (S.toLargeQ R) (.mk u))).trans <|
    (Axes.Large.hrank_Q _ (S.sat_of_good (h a)) (S.sat_of_good (h' a)) j).trans <| Axes.Large.imageLength_natIso
      (Functor.isoWhiskerLeft (partsC X R) (Serre.homologyIso (GrMod.eval _ _ a) j) ≪≫ Functor.isoWhiskerRight (Serre.homologyIso (parts X R) j) (GrMod.eval _ _ a)) u

@[simp] theorem _root_.GaussianCohomology.Cut.Polar.cohomologyDim_toLarge (S : Polar X r) (E : Cx X R) (a j) : ((S.toLarge R).obj E).hl a j = E.hl a j := by
  rw [← hrank_id, ← S.hrank_toLarge, CategoryTheory.Functor.map_id]; rfl

theorem cohomologyLength_congr (e : E ≅ F) (a j) : E.hl a j = F.hl a j := objectLength_congr ((H X R j ⋙ partF R a).mapIso e)

theorem cohomologyLength_eq_rank_add_rank (t : IsTri f g) (a j) : F.hl a j = hrank f a j + hrank g a j := by simpa using Axes.Large.cohomologyLength_eq_hrank_add (t.map ((polar X).toLarge R)) a j

theorem cohomologyLength_middle_le_add (t : IsExt E F G) (a j) : F.hl a j ≤ E.hl a j + G.hl a j := by simpa using Axes.Large.cohomologyLength_le_add (t.map ((polar X).toLarge R)) a j

@[simp] theorem cohomologyLength_shift (E : Cx X R) (n : ℤ) (a j) : Derived.hl (E⟦n⟧) a j = E.hl a (j + n) :=
  objectLength_congr ((partF R a).mapIso ((HShift X R n j _ (add_comm ..)).app E))

theorem cohomologyLength_left_le_add (t : IsExt E F G) (a j) : E.hl a j ≤ G.hl a (j - 1) + F.hl a j := (cohomologyLength_middle_le_add t.inv a j).trans_eq (by rw [cohomologyLength_shift]; rfl)

theorem cohomologyLength_right_le_add (t : IsExt E F G) (a j) : G.hl a j ≤ F.hl a j + E.hl a (j + 1) := by simpa using cohomologyLength_middle_le_add t.rot a j

@[simp] theorem hrank_twist (f : E ⟶ F) (g a j) : hrank ((twist X R g).map f) a j = hrank f (a + g) j := by
  simp only [← (polar X).hrank_toLarge]
  exact (Axes.RankFn.congr _ (Arrow.isoOfNatIso ((polar X).toLargeTwist R g) (.mk f))).trans (Axes.hrank_twist ..)

@[simp] theorem cohomologyLength_twist (E : Cx X R) (g a j) : ((twist X R g).obj E).hl a j = E.hl (a + g) j := by simpa using hrank_twist (𝟙 E) g a j

@[simp] theorem cohomologyLength_biprod (E F : Cx X R) (a j) : Derived.hl (E ⊞ F) a j = E.hl a j + F.hl a j :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (H X R j ⋙ partF R a)
  (objectLength_congr ((H X R j ⋙ partF R a).mapBiprod E F)).trans (objectLength_biprod ..)

theorem isZero_iff : IsZero E ↔ ∀ a j, E.hl a j = 0 := by simp [← (polar X).isZero_toLarge, Axes.Large.isZero_iff]

theorem cohomologyLength_eq_length_homology (h : ∀ n, (K.X n).Good a) (j) : ((Q X R).obj K).hl a j = moduleLength R ((K.homology j).Part a) := (nullIso_toCohomology ((polar X).sat_of_good h) j).moduleLength_eq_of_nullIso.symm

private theorem cohomologyDim_of_eq_axes_of_toGr (M : X.Rep R) (a j) : ((of X R).obj M).hl a j = (((polar X).axes.of R).obj (toGr M)).hl a j :=
  ((polar X).cohomologyDim_toLarge ..).symm.trans (Axes.Large.cohomologyLength_congr₂ (((polar X).toLargeOf R).app M) ..)

theorem cohomologyLength_of (M : X.Rep R) (a) (i : ℕ) : ((of X R).obj M).hl a i = moduleLength R ((M.H i).Part a) := by
  let e := (polar X).elements M
  let f : ((polar X).axes.ModuleCohomology R a i).obj (toGr M) →ₗ[R] (M.H i).Part a :=
    ⟨⟨fun x => ⟨e.compare a i x, (e.mem_deg_H a i).2 ⟨x, rfl⟩⟩, fun _ _ => Variety.Rep.Part.ext (map_add ..)⟩,
      fun c x => Variety.Rep.Part.ext (e.compare_smul a i c (u := M.act c) (fun _ _ => rfl) x).symm⟩
  exact (cohomologyDim_of_eq_axes_of_toGr ..).trans <| (Axes.Large.cohomologyLength_Qh_obj ..).trans <| moduleLength_congr <| .ofBijective f
    ⟨fun _ _ h => e.compare_injective a i (congrArg Variety.Rep.Part.val h), fun y => ((e.mem_deg_H a i).1 y.2).imp fun x h => Variety.Rep.Part.ext (x := f x) h⟩

theorem cohomologyDim_of_eq_zero_of_neg (M : X.Rep R) (a) (l : j < 0) : ((of X R).obj M).hl a j = 0 := (cohomologyDim_of_eq_axes_of_toGr ..).trans (Axes.Large.cohomologyLength_of_obj_eq_zero _ a (.inl l))

theorem cohomologyLength_of_good (h : M.Good a) (j) : ((of X R).obj M).hl a j = if j = 0 then moduleLength R (M.Part a) else 0 :=
  (cohomologyDim_of_eq_axes_of_toGr ..).trans (((polar X).elements M).cohomologyLength_of_good_degree a h j)

theorem _root_.GaussianCohomology.Cut.Polar.cohomologyLength_eq_zero_of_exactAt (S : Polar X r) (h : ∀ i, j - r ≤ i → i ≤ j → E.ExactAt i) (a) : E.hl a j = 0 :=
  (S.cohomologyDim_toLarge ..).symm.trans <| Axes.Large.cohomologyLength_Q_eq_zero_of_negligible (K := (partsC X R).obj E.cx) a fun i l m =>
    (S.axes.negligible R).prop_of_iso ((Serre.homologyIso (parts X R) i).app E.cx).symm (S.negligible_iff.2 (h i l m))

theorem exactAt_of_cohomologyLength_eq_zero (p : X.Polarises h) (z : ∃ᶠ n : ℕ in atTop, E.hl (a + n • h) j = 0) : E.ExactAt j := by
  refine exactAt_iff.2 (negligible_of_torsion (((H X R j).obj E).toMod.induction (fun b m d => mem_torsion_iff_forms.2 fun x => ?_) fun _ _ => add_mem))
  obtain ⟨n, z, s, e, o⟩ := (z.and_eventually (p.ample x (a - b))).exists
  exact ⟨⟨_, s, e⟩, o, congrArg Variety.Rep.Part.val ((cohomologyDim_eq_zero_iff.1 z).elim ⟨_, ((H X R j).obj E).smul_mem' e d⟩ 0)⟩

section
variable {Y : Variety k} [Y.Projective] (φ : Map Y X) [φ.Linear] [c : φ.Affine]

@[simp] theorem hrank_push {E F : Cx Y R} (f : E ⟶ F) (a j) : hrank ((push R φ).map f) a j = hrank f (φ.deg a) j := by
  obtain ⟨K, L, u, h, h', ⟨e⟩⟩ := exists_arrow f
  have g {M : Y.Rep R} (h : M.Good (φ.deg a)) : (M.push φ).Good a := (φ.tight_of_le (N := M) c.out).same_push.good.1 h
  have p : repPushforwardFunctor R φ ⋙ partF R a ≅ partF R (φ.deg a) := NatIso.ofComponents (fun M => (M.pushPart φ a).toModuleIso) fun u =>
    ModuleCat.hom_ext <| LinearMap.ext fun m => Variety.Rep.Part.ext (φ.fromPush_pushMap u.mod m.1)
  rw [hrank_congr e, hrank_Q u (h _) (h' _)]
  exact (hrank_congr ((push R φ).mapArrow.mapIso e ≪≫ Arrow.isoOfNatIso (pushLocalizationIso R φ) (.mk u)) a j).trans <|
    (hrank_Q (((repPushforwardFunctor R φ).mapHomologicalComplex _).map u) (fun n => g (h _ n)) (fun n => g (h' _ n)) j).trans <| Axes.Large.imageLength_natIso
      (Functor.isoWhiskerRight (Serre.homologyIso (repPushforwardFunctor R φ) j) (partF R a) ≪≫ Functor.isoWhiskerLeft (HomologicalComplex.homologyFunctor _ _ j) p) u

@[simp] theorem cohomologyLength_push (E : Cx Y R) (a j) : ((push R φ).obj E).hl a j = E.hl (φ.deg a) j := by simpa using hrank_push φ (𝟙 E) a j

end
end Cx

namespace Cut.Polar
variable (S : Polar X r)

def row (E : Cx X R) (j : ℤ) : ℝ≥0∞ := ∑ n ∈ .range (r + 1), E.hl (n • S.deg) j

theorem esize_toLarge (E : Cx X R) : esize ((S.toLarge R).obj E) = Axes.finiteSupportSum (S.row E) := by
  rw [Axes.Large.esize_eq_esum_first]; congr 1; funext j; simp [Axes.Large.first, row]

theorem exists_cohomologyLength_le_sum_twists : ∃ N : ℕ, ∀ a b : X.G, ∃ C : ℕ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R) (j : ℤ),
    E.hl a j ≤ C * ∑ n ∈ .range (r + 1), ∑ i ∈ .Icc (-N : ℤ) N, E.hl (b + n • S.deg) (j + i) := by
  refine ⟨4 * (r + 1), fun a b => (exists_cohomologyLength_le_near S.axes (a - b)).imp fun C h R _ _ _ _ E j =>
    le_trans (by simp) (h R ((S.toLarge R).obj ((Cx.twist X R b).obj E)) j _ fun i l m n => ?_)⟩
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (a := m) (by simp; omega))
  exact le_trans (by simp [add_comm]) (Finset.single_le_sum (fun _ _ => zero_le) (a := i - j) (by simpa [abs_le] using l))

theorem exists_esum_cohomologyDim_le_esize {ι : Type} (s : Finset ι) (a : ι → X.G) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R),
    Axes.finiteSupportSum (fun j => ∑ i ∈ s, E.hl (a i) j) ≤ C * esize ((S.toLarge R).obj E) :=
  (Axes.Controlled.sum s fun i => S.axes.controlled (a i)).esum_le_mul_esize.imp fun C h R _ _ _ _ E => by simpa using h R ((S.toLarge R).obj E)

theorem exists_esize_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R),
    esize ((S.toLarge R).obj E) ≤ C * esize E ∧ esize E ≤ C * esize ((S.toLarge R).obj E) := by
  obtain ⟨C, h⟩ := (polar X).exists_esum_cohomologyDim_le_esize (.range (r + 1)) (· • S.deg)
  obtain ⟨D, h'⟩ := S.exists_esum_cohomologyDim_le_esize (.range (X.width + 1 + 1)) (· • X.pol)
  exact ⟨C + D, fun R _ _ _ _ E => ⟨(S.esize_toLarge E).trans_le ((h R E).trans (mul_le_mul' (by simp) le_rfl)),
    ((polar X).esize_toLarge E).trans_le ((h' R E).trans (mul_le_mul' (by simp) le_rfl))⟩⟩

instance : KeepsFin (S.toLarge R) := ⟨fun h => (S.exists_esize_le.choose_spec R _).1.trans_lt (ENNReal.mul_lt_top (by simp) h)⟩

omit S in
theorem exists_of_polarises {h : X.G} (p : X.Polarises h) : ∃ (n r : ℕ) (S : Polar X r), S.deg = n • h := by
  obtain ⟨n, g, l⟩ := ((p.ample.eventually_generated 0).and (eventually_gt_atTop 0)).exists
  obtain ⟨r, s, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (X.fg_deg (n • h))
  rw [zero_add, generated_iff] at g
  refine ⟨n, r, ⟨⟨n • h, Fin.cons 0 s, Fin.cases (zero_mem _) fun i => e.le (Submodule.subset_span ⟨i, rfl⟩), g.trans (Ideal.radical_mono ?_)⟩, p.nsmul l.ne'⟩, rfl⟩
  rw [Fin.range_cons, Ideal.span_insert_zero, Ideal.span_le, ← e]; exact Submodule.span_subset_span ..

end Cut.Polar

namespace Cx
variable {E : Cx X R} {h : X.G}

theorem isFin_of_eq {Y : Variety k} [Y.Projective] {F : Cx Y R} (h : isFin _ F) (d : X.G → Y.G) (e : ∀ a j, E.hl a j = F.hl (d a) j) : isFin _ E :=
  have ⟨C, l⟩ := (polar Y).exists_esum_cohomologyDim_le_esize (.range (X.width + 1 + 1)) fun n => d (n • X.pol)
  (((polar X).esize_toLarge E).trans_le ((Axes.finiteSupportSum_mono fun j => (Finset.sum_congr rfl fun _ _ => e _ j).le).trans (l R F))).trans_lt (ENNReal.mul_lt_top (by simp) h)

instance {Y : Variety k} [Y.Projective] (φ : Map Y X) [φ.Linear] [φ.Affine] : KeepsFin (push R φ) := ⟨fun h => isFin_of_eq h _ (cohomologyLength_push φ _)⟩

instance (g : X.G) : KeepsFin (twist X R g) := ⟨fun h => isFin_of_eq h _ (cohomologyLength_twist _ g)⟩

theorem cohomologyLength_ne_top (h : isFin _ E) (a j) : E.hl a j ≠ ∞ := (polar X).cohomologyDim_toLarge E a j ▸ Axes.Large.cohomologyLength_ne_top₂ h a j

theorem exists_degrees (h : isFin _ E) : ∃ N : ℕ, ∀ j : ℤ, N < |j| → E.ExactAt j ∧ ∀ a, E.hl a j = 0 := by
  choose N z using fun n : ℕ => Axes.Large.exists_degrees (E := ((polar X).toLarge R).obj E) h (n • X.pol)
  refine ⟨(Finset.Iic (X.width + 1)).sup N + 4 * (X.width + 2), fun j l => ?_⟩
  have e a : E.hl a j = 0 := by
    obtain ⟨C, b⟩ := exists_cohomologyLength_le_near (polar X).axes a
    simpa using b R (((polar X).toLarge R).obj E) j 0 fun i d m n => (z m i (by have := Finset.le_sup (f := N) (Finset.mem_Iic.2 n); grind)).le
  exact ⟨exactAt_iff.2 (negligible_of_null e), e⟩

theorem isFin_of_cohomologyLength (p : X.Polarises h) (a : X.G) (N : ℕ) (z : ∀ᶠ n : ℕ in atTop, ∀ j, E.hl (a + n • h) j ≠ ∞ ∧ (N < |j| → E.hl (a + n • h) j = 0)) :
    isFin _ E := by
  obtain ⟨m, r, S, e⟩ := Polar.exists_of_polarises p
  obtain ⟨n, z⟩ := eventually_atTop.1 z
  refine isFin_of_eq (F := (twist X R (a + n • h)).obj E) ?_ (· - (a + n • h)) (by simp)
  have w (i : ℕ) j : ((twist X R (a + n • h)).obj E).hl (i • S.deg) j = E.hl (a + (n + i * m) • h) j := by rw [cohomologyLength_twist, e]; congr 1; module
  refine (S.exists_esize_le.choose_spec R _).2.trans_lt (ENNReal.mul_lt_top (by simp) ?_)
  rw [Axes.Large.esize_eq N fun j l i _ => (S.cohomologyDim_toLarge ..).trans ((w i j).trans ((z _ (by omega) j).2 l))]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  simp only [Polar.cohomologyDim_toLarge, System.axes_h, w]
  rw [tsum_eq_sum (s := .Icc (-N : ℤ) N) fun j l => (z _ (by omega) j).2 (by grind)]
  exact ENNReal.sum_lt_top.2 fun j _ => (z _ (by omega) j).1.lt_top

end Cx
end GaussianCohomology
