import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Copies
import Gln.ForMathlib.CatZeroCone.Ultralimit

open Function Filter Topology Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] {α β γ : Type} {I J : Finset Site}

def DependsOnVar (y : X) (Z : SampleSpace → α) : Prop := ∀ g : LocalPerm, g • Z = Z → g • y = y

def IsFinitelySupported (y : X) : Prop := ∃ I, DependsOnVar y (pattern I)

section Fixed

omit [CatZeroCone X]

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {y : X} {g : LocalPerm}

theorem DependsOnVar.mono (h : DependsOnVar y Z) (hZ : Z.FactorsThrough Z') : DependsOnVar y Z' :=
  fun g hg => h g (smul_eq_self_of_factorsThrough hZ hg)

theorem DependsOnVar.pair_left (h : DependsOnVar y Z) (Z' : SampleSpace → β) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_left Z Z')

theorem DependsOnVar.pair_right (h : DependsOnVar y Z') (Z : SampleSpace → α) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_right Z Z')

theorem DependsOnVar.smul (h : DependsOnVar y Z) (g : LocalPerm) :
    DependsOnVar (g • y) (g • Z) := fun k hk => by
  have fixes : (g⁻¹ * k * g) • Z = Z := by rw [mul_smul, mul_smul, hk, inv_smul_smul]
  simpa only [mul_smul, inv_smul_eq_iff] using h _ fixes

theorem DependsOnVar.smul_eq_smul (h : DependsOnVar y Z) {g' : LocalPerm}
    (hg : g • Z = g' • Z) : g • y = g' • y := by
  have fixes : (g'⁻¹ * g) • Z = Z := by rw [mul_smul, hg, inv_smul_smul]
  rw [← inv_smul_eq_iff, ← mul_smul, h _ fixes]

theorem DependsOnVar.isFinitelySupported (h : DependsOnVar y Z) (hZ : IsLocal Z) :
    IsFinitelySupported y := by
  obtain ⟨I, hI⟩ := hZ
  exact ⟨I, h.mono (Discrete.dependsOn_iff_factorsThrough.1 hI)⟩

end Fixed

variable [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X]
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x y u : X} {g : LocalPerm}

theorem isSubcone_dependsOnVar (Z : SampleSpace → α) : IsSubcone {y : X | DependsOnVar y Z} where
  zero_mem g _ := group_smul_zero g
  smul_mem a x hx g hg := by rw [smul_comm, hx g hg]
  coneAdd_mem x hx y hy g hg := by rw [group_smul_coneAdd, hx g hg, hy g hg]

omit [SMulCommClass LocalPerm ℝ≥0 X] in
theorem isClosed_dependsOnVar (Z : SampleSpace → α) : IsClosed {y : X | DependsOnVar y Z} := by
  simp only [DependsOnVar, Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (isometry_smul X g).continuous continuous_id

theorem DependsOnVar.zero (Z : SampleSpace → α) : DependsOnVar (0 : X) Z :=
  (isSubcone_dependsOnVar _).zero_mem

theorem DependsOnVar.nnreal_smul (h : DependsOnVar x Z) (c : ℝ≥0) : DependsOnVar (c • x) Z :=
  (isSubcone_dependsOnVar _).smul_mem c x h

theorem DependsOnVar.coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    DependsOnVar (x ∔ y) Z :=
  (isSubcone_dependsOnVar _).coneAdd_mem x hx y hy

variable (Z u)

instance : CatZeroCone {y : X // DependsOnVar y Z} :=
  (isSubcone_dependsOnVar Z).catZeroCone (isClosed_dependsOnVar Z)

theorem isConeEmbedding_val : IsConeEmbedding (Subtype.val : {y // DependsOnVar y Z} → X) :=
  ⟨fun _ _ => rfl⟩

noncomputable def condProj : X := (isConeEmbedding_val Z).nearest u

theorem dependsOnVar_condProj : DependsOnVar (condProj Z u) Z :=
  ((isConeEmbedding_val Z).nearest u).2

theorem inner_condProj_self : ⟪u, condProj Z u⟫ = ‖condProj Z u‖ ^ 2 :=
  (isConeEmbedding_val Z).inner_apply_nearest u

theorem lipschitzWith_condProj : LipschitzWith 1 (condProj Z : X → X) :=
  .mk_one (isConeEmbedding_val Z).dist_nearest_le

variable {Z u}

namespace DependsOnVar

variable (h : DependsOnVar y Z)
include h

theorem condProj_eq_self : condProj Z y = y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_apply ⟨y, h⟩)

theorem inner_le_inner_condProj (u : X) : ⟪u, y⟫ ≤ ⟪condProj Z u, y⟫ :=
  (isConeEmbedding_val Z).inner_le_inner_nearest u ⟨y, h⟩

theorem dist_condProj_le (u : X) : dist u (condProj Z u) ≤ dist u y :=
  (isConeEmbedding_val Z).dist_apply_nearest_le u ⟨y, h⟩

theorem eq_condProj_of_dist_le (near : dist u y ≤ dist u (condProj Z u)) : y = condProj Z u :=
  congrArg Subtype.val ((isConeEmbedding_val Z).eq_nearest_of_dist_le (y := ⟨y, h⟩) near)

theorem condProj_coneAdd (le : ⟪y, condProj Z u⟫ ≤ ⟪y, u⟫) :
    condProj Z (u ∔ y) = condProj Z u ∔ y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_coneAdd (y := ⟨y, h⟩) le)

end DependsOnVar

attribute [irreducible] condProj

theorem condProj_eq_of_isGradientOn
    (h : IsGradientOn {w | DependsOnVar w Z} (⟪u, ·⟫) y) : condProj Z u = y :=
  h.unique ⟨dependsOnVar_condProj Z u, fun _ hw => DependsOnVar.inner_le_inner_condProj hw u,
    (inner_condProj_self Z u).ge⟩

theorem smul_condProj (g : LocalPerm) (Z : SampleSpace → α) (u : X) :
    g • condProj Z u = condProj (g • Z) (g • u) := by
  refine ((dependsOnVar_condProj Z u).smul g).eq_condProj_of_dist_le ?_
  set q := condProj (g • Z) (g • u)
  have back : DependsOnVar (g⁻¹ • q) Z := by
    simpa only [inv_smul_smul] using (dependsOnVar_condProj (g • Z) _).smul g⁻¹
  calc dist (g • u) (g • condProj Z u) ≤ dist u (g⁻¹ • q) := by
        grw [dist_smul, back.dist_condProj_le]
    _ = dist (g • u) q := by rw [← dist_smul g, smul_inv_smul]

theorem condProj_smul (hg : g • Z = Z) (u : X) : condProj Z (g • u) = condProj Z u := by
  rw [← dependsOnVar_condProj Z u g hg, smul_condProj, hg]

theorem condProj_mem {K : Set X} (convex : IsConvex K) (closed : IsClosed K)
    (stable : ∀ g : LocalPerm, g • Z = Z → ∀ w ∈ K, g • w ∈ K) (hy : y ∈ K) :
    condProj Z y ∈ K := by
  set p := condProj Z y
  obtain ⟨q, mem, nearest⟩ := convex.exists_nearest closed ⟨y, hy⟩ p
  have on_Z : DependsOnVar q Z := fun g hg => by
    have same : dist p (g • q) = dist p q := by
      rw [← dist_smul g p q, dependsOnVar_condProj Z y g hg]
    simpa [same, eq_comm] using nearest _ (stable g hg q mem)
  have nearer : dist q y ≤ dist p y :=
    le_of_sq_le_sq (by linarith [nearest y hy, sq_nonneg (dist p q)]) dist_nonneg
  have same : q = p := on_Z.eq_condProj_of_dist_le (by simpa only [dist_comm y] using nearer)
  rwa [← same]

theorem map_condProj {X' : Type*} [CatZeroCone X']
    [MulAction LocalPerm X'] [IsIsometricSMul LocalPerm X'] [SMulCommClass LocalPerm ℝ≥0 X']
    {f : X → X'} (hf : IsConeEmbedding f) (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x)
    (Z : SampleSpace → α) (y : X) : f (condProj Z y) = condProj Z (f y) := by
  obtain ⟨q, eq⟩ : condProj Z (f y) ∈ Set.range f :=
    condProj_mem hf.isSubcone_range.isConvex hf.isometry.isClosedEmbedding.isClosed_range
      (fun g _ => Set.forall_mem_range.2 fun w => ⟨g • w, hsmul g w⟩) ⟨y, rfl⟩
  have depends {w} : DependsOnVar (f w) Z ↔ DependsOnVar w Z := by
    simp [DependsOnVar, ← hsmul, hf.isometry.injective.eq_iff]
  have on_Z : DependsOnVar q Z := depends.1 (eq ▸ dependsOnVar_condProj Z _)
  refine (depends.2 (dependsOnVar_condProj Z y)).eq_condProj_of_dist_le ?_
  calc dist (f y) (f (condProj Z y)) ≤ dist y q :=
        (hf.isometry.dist_eq ..).trans_le (on_Z.dist_condProj_le y)
    _ = dist (f y) (condProj Z (f y)) := by rw [← eq, hf.isometry.dist_eq]

section Independent

variable {E : SampleSpace → γ} (h : Independent Z' Z) (hEZ : E.FactorsThrough Z)
include h hEZ

open Ultralimit in
theorem DependsOnVar.le_inner_condProj (hu : DependsOnVar u (pair E Z')) {c : ℝ} (I : Finset Site)
    (bound : ∀ σ : LocalPerm, σ • Z = Z → ∀ J : Finset Site, Disjoint I J →
      DependsOn (σ • Z') ↑J → c ≤ ⟪σ • u, y⟫) : c ≤ ⟪condProj E u, y⟫ := by
  choose σ fixes J apart off using h.symm.exists_fixing_dependsOn
  have keeps (A) : σ A • E = E := smul_eq_self_of_factorsThrough hEZ (fixes A)
  have late {g : LocalPerm} (hg : g • E = E) : ∀ᶠ A in atTop, g • σ A • u = σ A • u := by
    obtain ⟨B, hB⟩ := g.exists_mem_localPermsOn
    filter_upwards [eventually_ge_atTop B] with A le
    have moved : DependsOnVar (σ A • u) (pair E (σ A • Z')) := by
      simpa only [LocalPerm.smul_pair, keeps A] using hu.smul (σ A)
    exact moved g
      (congrArg₂ pair hg (smul_eq_self_of_disjoint (off A) ((apart A).mono_left le) hB))
  let 𝒰 : Ultrafilter (Finset Site) := .of atTop
  let v := ofFamily 𝒰 (σ · • u)
  have limit : Represents (σ · • u) v := ⟨⟨‖u‖, by simp [norm_group_smul]⟩, rfl⟩
  have same {w} (hw : DependsOnVar w E) : ⟪u, w⟫ = ⟪v, ofConst 𝒰 w⟫ := by
    have stages (A) : ⟪σ A • u, w⟫ = ⟪u, w⟫ := by
      rw [← inner_group_smul (σ A) u, hw _ (keeps A)]
    simpa [stages] using limit.tendsto_inner (.const w)
  have j := isConeEmbedding_ofConst (𝒰 := 𝒰) (Z := X)
  let q := j.nearest v
  have on_E : DependsOnVar q E := fun g hg => calc
    g • q = j.nearest (g • v) :=
      (j.nearest_map v j (isometry_smul _ g) (MulAction.surjective g)
        (ofConst_group_smul · g)).symm
    _ = q := by rw [← ofFamily_group_smul, ofFamily_congr (Ultrafilter.of_le _ (late hg))]
  have projection : condProj E u = q := condProj_eq_of_isGradientOn
    ⟨on_E, fun w hw => (same hw).trans_le (j.inner_le_inner_nearest v w),
      ((same on_E).trans (j.inner_apply_nearest v)).ge⟩
  have far : ∀ᶠ A in atTop, c ≤ ⟪σ A • u, y⟫ := (eventually_ge_atTop I).mono fun A le =>
    bound _ (fixes A) _ ((apart A).mono_left le) (off A)
  calc c ≤ ⟪v, ofConst 𝒰 y⟫ :=
        ge_of_tendsto (limit.tendsto_inner (.const y)) (Ultrafilter.of_le _ far)
    _ ≤ _ := projection ▸ j.inner_le_inner_nearest v y

theorem DependsOnVar.inner_le_of_independent (hu : DependsOnVar u (pair E Z'))
    (hy : DependsOnVar y Z) :
    ⟪u, y⟫ ≤ ⟪condProj E u, y⟫ :=
  hu.le_inner_condProj h hEZ ∅ fun σ fixes _ _ _ => by rw [← inner_group_smul σ, hy σ fixes]

theorem condProj_eq_of_independent (hu : DependsOnVar u (pair E Z')) :
    condProj Z u = condProj E u :=
  condProj_eq_of_isGradientOn
    ⟨(dependsOnVar_condProj E u).mono hEZ, fun _ => hu.inner_le_of_independent h hEZ,
      (inner_condProj_self ..).ge⟩

theorem condProj_pair_eq_of_independent (hy : DependsOnVar y Z) :
    condProj (pair Z' E) y = condProj E y := by
  set u := condProj (pair Z' E) y
  have on_pair : DependsOnVar u (pair E Z') :=
    (dependsOnVar_condProj _ y).mono fun _ _ => congrArg Prod.swap
  refine (((dependsOnVar_condProj E y).pair_right Z').eq_condProj_of_dist_le ?_).symm
  calc dist y (condProj E y) ≤ dist y (condProj E u) :=
        (dependsOnVar_condProj E u).dist_condProj_le y
    _ = dist (condProj Z y) (condProj Z u) := by
        rw [hy.condProj_eq_self, condProj_eq_of_independent h hEZ on_pair]
    _ ≤ dist y u := by simpa using (lipschitzWith_condProj Z).dist_le_mul y u

end Independent

theorem DependsOnVar.dist_condProj_sq_le {p : X} (hp : DependsOnVar p Z) (y q : X) :
    dist y (condProj Z q) ^ 2 ≤ dist y p ^ 2 + dist y q ^ 2 := by
  set r := condProj Z q
  have four_point : ⟪y, q⟫ - ⟪p, q⟫ - ⟪y, r⟫ + ⟪p, r⟫ ≤ (dist y p ^ 2 + dist q r ^ 2) / 2 := by
    linarith [inner_sub_sub_add_le_dist_mul_dist y p q r, two_mul_le_add_sq (dist y p) (dist q r)]
  have project : ⟪q, p⟫ ≤ ⟪r, p⟫ := hp.inner_le_inner_condProj q
  rw [dist_sq_eq q, inner_condProj_self] at four_point
  linarith [dist_sq_eq y r, dist_sq_eq y q, inner_comm p q, inner_comm p r]

theorem dist_condProj_sq_le_sum {ι : Type} [Fintype ι] {β : ι → Type} {E : SampleSpace → γ}
    {R : ∀ i, SampleSpace → β i} (h : Uniform (pair E (tuple R))) {y : X} {p : ι → X}
    (hy : DependsOnVar y (pair E (tuple R)))
    (hp : ∀ i, DependsOnVar (p i) (pair E (tuple fun j : {j // j ≠ i} => R j))) :
    dist y (condProj E y) ^ 2 ≤ ∑ i, dist y (p i) ^ 2 := by
  classical
  let W (s : Finset ι) := pair E (tuple fun j : {j // j ∉ s} => R j)
  have forget (s : Finset ι) :
      ∃ r, DependsOnVar r (W s) ∧ dist y r ^ 2 ≤ ∑ i ∈ s, dist y (p i) ^ 2 := by
    induction s using Finset.induction with
    | empty => exact ⟨y, hy.mono (by simp +contextual [FactorsThrough, funext_iff, W]), by simp⟩
    | insert i s hi ih =>
      obtain ⟨q, hq, le⟩ := ih
      let others := tuple fun j : {j // j ≠ i} => R j
      have apart : Independent (R i) (pair E others) :=
        (h.snd.splitAt i).independent_pair (h.independent.symm.comp_left (Equiv.piSplitAt i β))
      have on_pair : DependsOnVar q (pair (W (insert i s)) (R i)) := hq.mono fun _ _ => by
        simp only [W, tuple, Prod.mk.injEq, funext_iff, Subtype.forall]
        grind
      have same : condProj (pair E others) q = condProj (W (insert i s)) q :=
        condProj_eq_of_independent apart
          (by simp +contextual [FactorsThrough, funext_iff, W, others, tuple]) on_pair
      refine ⟨_, dependsOnVar_condProj (W (insert i s)) q, ?_⟩
      grw [← same, (hp i).dist_condProj_sq_le, le, Finset.sum_insert hi]
  obtain ⟨r, hr, le⟩ := forget .univ
  have on_E : DependsOnVar r E := hr.mono (by simp +contextual [FactorsThrough, funext_iff, W])
  grw [on_E.dist_condProj_le y, le]

end ModP
