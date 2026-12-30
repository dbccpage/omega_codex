import Gln.GaussianModel.Cohomology.GenericFibre.Approximation
import Gln.GaussianModel.Cohomology.GenericFibre.SizeBound
import Gln.GaussianModel.Cohomology.GenericFibre.Restriction

noncomputable section
namespace GaussianCohomology.Extend
open RamanujanBound Variety GaussianFoundations.Laurent CategoryTheory Limits Function Filter Topology Cut CochainComplex
open scoped ENNReal

def TendsToZeroENNReal (f : ℕ → ℝ≥0∞) : Prop := Tendsto f atTop (𝓝 0)

namespace TendsToZeroENNReal
variable {f g : ℕ → ℝ≥0∞}
theorem zero (h : ∀ s, f s = 0) : TendsToZeroENNReal f := tendsto_const_nhds.congr fun s => (h s).symm
theorem le (h : TendsToZeroENNReal g) (l : ∀ s, f s ≤ g s) : TendsToZeroENNReal f := tendsto_zero_of_le h l
theorem add (h : TendsToZeroENNReal f) (h' : TendsToZeroENNReal g) : TendsToZeroENNReal fun s => f s + g s := by simpa [TendsToZeroENNReal] using Tendsto.add h h'
theorem mul (h : TendsToZeroENNReal f) (C : ℕ) : TendsToZeroENNReal fun s => C * f s := by simpa [TendsToZeroENNReal] using ENNReal.Tendsto.const_mul (a := C) h (by simp)
theorem sum {ι : Type} {T : Finset ι} {f : ι → ℕ → ℝ≥0∞} (h : ∀ a ∈ T, TendsToZeroENNReal (f a)) : TendsToZeroENNReal fun s => ∑ a ∈ T, f a s := by simpa [TendsToZeroENNReal] using tendsto_finsetSum T h
end TendsToZeroENNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {R R' : Type} [OpField R] [OpField R'] [Algebra k R] [Algebra k R']
  [Algebra K R'] [IsScalarTower k K R'] {L L' : CochainComplex (X.Rep R) ℤ} {m : ℕ} {n : ℤ → ℕ} {g : ℤ → X.G} {a : X.G} {j : ℤ}

theorem moduleDim_image_part_eq_erank {M N : X.Rep R} (u : M ⟶ N) (a : X.G) : moduleLength R ((Variety.Rep.image u).Part a) = erank ((partF R a).map u) :=
  have := (epi_rep (Variety.Rep.toImage u)).2 u.hom.surjective_rangeRestrict
  have := (mono_rep (Variety.Rep.fromImage u)).2 Subtype.val_injective
  (erank_eq_objectLength ((partF R a).map (Variety.Rep.toImage u)) ((partF R a).map (Variety.Rep.fromImage u)) rfl).symm

variable [X.Projective] [Y.Projective]

theorem cohomologyDim_add_images (h : ∀ p, (L.X p).Good a) (j : ℤ) : moduleLength R ((Variety.Rep.image (L.sc j).f).Part a) + ((Cx.Q X R).obj L).hl a j +
    moduleLength R ((Variety.Rep.image (L.sc j).g).Part a) = moduleLength R ((L.X j).Part a) := by
  rw [moduleDim_image_part_eq_erank, moduleDim_image_part_eq_erank, (Cx.cohomologyLength_eq_length_homology h j).trans (objectLength_congr ((L.sc j).mapHomologyIso (partF R a)).symm)]
  exact imageLength_add_elen_homology ((L.sc j).map (partF R a))

theorem Based.moduleDim_part_eq_mul_euler {M : X.Rep R} {n g} (B : Based M n g) (h : n ≠ 0 → X.O.Good (a - g)) : moduleLength R (M.Part a) = .ofReal (n * X.O.euler (a - g)) := by
  have := B.finite a
  rw [moduleDim_eq_realDim, B.realModuleDim_part]
  obtain rfl | z := eq_or_ne n 0
  exacts [by simp, by simp [(h z).euler]]

namespace IsFreeComplex
variable (h : IsFreeComplex L m n g)
include h

omit [X.Projective] in
theorem good (o : ∀ p, n p ≠ 0 → X.O.Good (a - g p)) (p) : (L.X p).Good a := by
  by_cases z : n p = 0
  exacts [Mod.good_of_chart (zero_mem _) (@bijective_of_subsingleton _ (isZero_rep.1 ((h.based p).some.isZero z)) _), (h.based p).some.good (o p z)]

theorem fin : isFin _ ((Cx.Q X R).obj L) := OfSheaves.isFin ⟨fun p => (h.based p).some.isSheaf, m, fun p _ => (h.based p).some.isZero (h.zero (by grind))⟩

theorem exactAt (l : 0 < j) : ((Cx.Q X R).obj L).ExactAt j :=
  (negligible X R).prop_of_isZero ((L.sc j).isZero_homology_of_isZero_X₂ ((h.based j).some.isZero (h.zero (.inr l))))

end IsFreeComplex

theorem exactAt_twist {E : Cx X R} (h : E.ExactAt j) (a : X.G) : ((Cx.twist X R a).obj E).ExactAt j :=
  (negligible X R).prop_of_iso ((Serre.homologyIso (twistF R a) j).app E.cx).symm fun b => negligible.part h (Variety.Rep.twistPart _ a b).toLinearMap fun _ => id

theorem fades_cone {L L' : ℕ → CochainComplex (X.Rep R) ℤ} (f : ∀ s, L s ⟶ L' s) (h : ∀ p, NearIso fun s => (f s).f p) (g : ∀ s p, ((L s).X p).Good a)
    (g' : ∀ s p, ((L' s).X p).Good a) (j : ℤ) : TendsToZeroENNReal fun s => ((Cx.Q X R).obj (mappingCone (f s))).hl a j :=
  (tiny_cone f h j a).congr fun s => (Cx.cohomologyLength_eq_length_homology (fun p => good_of_split (mappingCone.id_X (f s) p _ rfl) (g ..) (g' ..)) j).symm

namespace Setting
variable (S : Setting X Y R R')

omit [X.Projective] [Y.Projective] in
theorem isFreeComplex_genericFibre (h : IsFreeComplex L m n g) {b : ℤ → Y.G} (e : ∀ p, S.j.deg (g p) = b p) : IsFreeComplex ((S.gen.mapHomologicalComplex _).obj L) m n b :=
  ⟨fun p => (S.exists_based (h.based p).some (e p)).nonempty, h.zero⟩

theorem eventually_cohomologyLength_le_mul_pow (h : IsFreeComplex L m n g) (nice : ∀ p, n p ≠ 0 → S.Nice (S.j.deg a - S.j.deg (g p))) {c : ℝ≥0∞}
    (l : (S.cx.obj ((Cx.Q X R).obj L)).hl (S.j.deg a) j < c) :
    ∀ᶠ u : ℕ in atTop, ((Cx.Q X R).obj L).hl (a + u • S.x.deg) j ≤ c * u ^ Fintype.card S.σ := by
  have h' := S.isFreeComplex_genericFibre h fun _ => rfl
  have good : ∀ᶠ u : ℕ in atTop, ∀ p, n p ≠ 0 → X.O.Good (a + u • S.x.deg - g p) :=
    ((Set.finite_Icc (-m : ℤ) 0).subset (t := {p | n p ≠ 0}) fun p z => by simpa using mt h.zero z).eventually_all.2 fun p z => by
      simpa only [add_sub_right_comm] using (nice p z).2 _ (map_sub ..)
  obtain ⟨c, pos, l, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  have low {M N : X.Rep R} (d : M ⟶ N) {ε} (pos : 0 < ε) : ∀ᶠ u : ℕ in atTop,
      .ofReal ((rdim R' ((Variety.Rep.image (S.gen.map d)).Part (S.j.deg a)) - ε) * vol (Fintype.card S.σ) u) ≤ moduleLength R ((Variety.Rep.image d).Part (a + u • S.x.deg)) := by
    obtain l | l := le_or_gt (rdim R' ((Variety.Rep.image (S.gen.map d)).Part (S.j.deg a))) ε
    · exact .of_forall fun u => (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) (vol_nonneg ..))).trans_le bot_le
    exact (S.exists_dense_image d).choose_spec.eventually_le
      (((ENNReal.ofReal_lt_ofReal_iff (pos.trans l)).2 (sub_lt_self _ pos)).trans_le ENNReal.ofReal_toReal_le)
  have gap := div_pos (sub_pos.2 (ENNReal.toReal_lt_of_lt_ofReal l)) three_pos
  have real {x y z : ℝ≥0∞} {r} (e : x + y + z = .ofReal r) : x ≠ ⊤ ∧ y ≠ ⊤ ∧ z ≠ ⊤ ∧ x.toReal + y.toReal + z.toReal = max r 0 := by
    obtain ⟨⟨a, b⟩, c⟩ : (x ≠ ⊤ ∧ y ≠ ⊤) ∧ z ≠ ⊤ := by simpa using e.trans_ne ENNReal.ofReal_ne_top
    exact ⟨a, b, c, by rw [← ENNReal.toReal_ofReal', ← e, ENNReal.toReal_add (by finiteness) c, ENNReal.toReal_add a b]⟩
  have e : rdim R' ((Variety.Rep.image (S.gen.map (L.sc j).f)).Part _) + ((S.cx.obj ((Cx.Q X R).obj L)).hl _ j).toReal +
      rdim R' ((Variety.Rep.image (S.gen.map (L.sc j).g)).Part _) = _ :=
    (real ((cohomologyDim_add_images (h'.good fun p z => (nice p z).1) j).trans ((h'.based j).some.moduleDim_part_eq_mul_euler fun z => (nice j z).1))).2.2.2
  filter_upwards [good, low (L.sc j).f gap, low (L.sc j).g gap, eventually_gt_atTop 0,
    (((S.fibre.tendsto_euler S.i.alg (a - g j)).const_mul (n j : ℝ)).max (tendsto_const_nhds (x := 0))).eventually_le_const (lt_add_of_pos_right _ gap)] with u good l₁ l₂ p up
  obtain ⟨f₁, f, f₂, q⟩ := real ((cohomologyDim_add_images (h.good good) j).trans ((h.based j).some.moduleDim_part_eq_mul_euler (good j)))
  have v : 0 < vol (Fintype.card S.σ) u := by unfold vol; positivity
  rw [ENNReal.ofReal_le_iff_le_toReal ‹_›] at l₁ l₂
  nth_rw 1 [← zero_div (vol (Fintype.card S.σ) u), ← mul_div_assoc, max_div_div_right v.le, div_le_iff₀ v, map_sub, ← e, ← add_sub_right_comm, ← q] at up
  refine ((ENNReal.le_ofReal_iff_toReal_le f (mul_nonneg pos v.le)).2 (by linarith)).trans ?_
  rw [ENNReal.ofReal_mul pos]
  exact mul_le_mul' lt.le (ENNReal.ofReal_le_of_le_toReal ((div_le_self (by positivity) (mod_cast Nat.factorial_pos _)).trans (by simp)))

structure Approach (G : Cx Y R') (m : ℕ) {r : ℕ} (T : ℕ → Polar X r) where
  L : ℕ → Cx X R
  (C D D' : ℕ → Cx Y R')
  n : ℕ → ℕ
  fin (s) : isFin _ (L s) ∧ isFin _ (C s)
  exactAt (s) {j : ℤ} : 0 < j → (L s).ExactAt j ∧ (C s).ExactAt j
  left (s) : IsExt (C s) G (D s)
  right (s) : IsExt (C s) (S.cx.obj (L s)) (D' s)
  fades {j : ℤ} : -m ≤ j → TendsToZeroENNReal fun s => (polar Y).row (D s) j
  fades' (j : ℤ) : TendsToZeroENNReal fun s => (polar Y).row (D' s) j
  small {j : ℤ} : -m < j → j < 0 → TendsToZeroENNReal fun s => (T (n s + 1)).row (L s) j / (n s + 1) ^ Fintype.card S.σ

theorem exists_approach (free : X.torsion X.A = ⊥) {M : Y.Rep R'} (sheaf : M.IsSheaf) (m : ℕ) {r : ℕ} {T : ℕ → Polar X r}
    (deg : ∀ n, (T n).deg = X.pol + n • S.x.deg) : ∃ b, Nonempty (S.Approach ((Cx.twist Y R' b).obj ((Cx.of Y R').obj M)) m T) := by
  obtain ⟨C, n, b, F, hC, ⟨_, π, tri⟩, hF⟩ := exists_isFreeComplex sheaf (m + Y.width)
  obtain ⟨L, C', e, ψ, hL, hC', ne, nψ⟩ := S.exists_roof_of_nearIso hC
  choose g hg hL using hL
  have (a : Y.G) : ∀ᶠ t : ℕ in atTop, ∀ p, n p ≠ 0 → S.Nice (a + S.j.deg (t • X.pol) - b p) :=
    ((Set.finite_Icc (-(m + Y.width + 1 : ℕ) : ℤ) 0).subset (t := {p | n p ≠ 0}) fun p z => by grind [hC.zero]).eventually_all.2 fun p _ => by
      simpa only [add_sub_right_comm, map_nsmul] using S.eventually_nice free (a - b p)
  obtain ⟨t, nice, nice'⟩ := (((Finset.range (Y.width + 1 + 1)).eventually_all.2 fun a _ => this (a • (polar Y).deg)).and
    ((Finset.range (r + 1)).eventually_all.2 fun a _ => this (S.j.deg (a • X.pol)))).exists
  generalize t • X.pol = c at nice nice'
  choose D _ tD using fun s => IsTri.cone ((Cx.Q Y R').map (e s) ≫ π)
  have left {a} (h : ∀ p, n p ≠ 0 → S.Nice (a - b p)) {j : ℤ} (l : -m ≤ j) : TendsToZeroENNReal fun s => (D s).hl a j :=
    (fades_cone e ne (fun s => (hC' s).good fun p z => (h p z).1) (fun _ => hC.good fun p z => (h p z).1) j).le fun s => by
      obtain ⟨_, _, o, -⟩ := (Derived.isTri_cone _ (e s)).exists_octahedron tri.rot.choose_spec (tD s)
      grw [Cx.cohomologyLength_middle_le_add o.isExt, Cx.cohomologyLength_shift, (polar Y).cohomologyLength_eq_zero_of_exactAt (E := F) fun i _ _ => hF i (by omega), add_zero]
  have right {a} (h : ∀ p, n p ≠ 0 → S.Nice (a - b p)) :=
    fades_cone ψ nψ (fun s => (hC' s).good fun p z => (h p z).1) fun s => (S.isFreeComplex_genericFibre (hL s) (hg s)).good fun p z => (h p z).1
  let ε (a : ℕ) j (s : ℕ) := (S.cx.obj ((Cx.Q X R).obj (L s))).hl (S.j.deg (a • X.pol + c)) j + (s : ℝ≥0∞)⁻¹
  choose u le using fun s => eventually_atTop.1 <| (Finset.range (r + 1)).eventually_all.2 fun a h => (Set.finite_Ioo (-m : ℤ) 0).eventually_all.2 fun j _ =>
    S.eventually_cohomologyLength_le_mul_pow (a := a • X.pol + c) (j := j) (c := ε a j s) (hL s) (by simpa only [hg, map_add] using nice' a h)
      (ENNReal.lt_add_right (Cx.cohomologyLength_ne_top (S.isFreeComplex_genericFibre (hL s) (hg s)).fin _ _) (by simp))
  let W := Cx.twist Y R' (S.j.deg c)
  refine ⟨S.j.deg c, fun s => (Cx.twist X R (c + (u s + 1) • S.x.deg)).obj ((Cx.Q X R).obj (L s)), fun s => W.obj ((Cx.Q Y R').obj (C' s)), fun s => W.obj (D s),
    fun s => W.obj ((Cx.Q Y R').obj (mappingCone (ψ s))), u, fun s => ⟨KeepsFin.fin (hL s).fin, KeepsFin.fin (hC' s).fin⟩,
    fun s _ l => ⟨exactAt_twist ((hL s).exactAt l) _, exactAt_twist ((hC' s).exactAt l) _⟩, fun s => (tD s).isExt.map W,
    fun s => ((Derived.isTri_cone _ (ψ s)).isExt.map W).iso₂ (eqToIso (by simp [W]; rfl) ≪≫ (S.nonempty_twist ..).some.symm),
    fun l => .sum fun a h => by simpa [W] using left (nice a h) l, fun j => .sum fun a h => by simpa [W] using right (nice a h) j, fun {j} l z => ?_⟩
  simp only [Polar.row, div_eq_mul_inv, Finset.sum_mul]
  refine .sum fun a h => .le (.mul (f := ε a j) (.add ?_ ENNReal.tendsto_inv_nat_nhds_zero) ((a + 1) ^ Fintype.card S.σ)) fun s => ENNReal.div_le_of_le_mul ?_
  · refine ((left (nice' a h) (j := j - 1) (by omega)).add (right (nice' a h) j)).le fun s => ?_
    grw [map_add, Derived.derive_obj, Cx.cohomologyLength_middle_le_add (Derived.isTri_cone _ (ψ s)).isExt, Cx.cohomologyLength_left_le_add (tD s).isExt, Cx.cohomologyDim_of_eq_zero_of_neg _ _ z, add_zero]
  · convert le s ((a + 1) * (u s + 1)) (by nlinarith) a h j ⟨l, z⟩ using 1
    · rw [Cx.cohomologyLength_twist, deg]; congr 1; module
    · push_cast [mul_pow]; ring

end Setting
end GaussianCohomology.Extend
