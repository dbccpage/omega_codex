import Gln.ForMathlib.CatZeroCone.Embedding
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.OppositeInformationPoint

open Function Filter Topology Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

variable {X : Type*} {Γ Δ Θ : Type} [Finite Γ] [Finite Δ] [Finite Θ] {α : Type}

section

variable (Γ) [Nonempty Γ]

def uniformVariable : SampleSpace → Γ := ((IsLocal.const ()).exists_uniform_independent Γ).choose

theorem uniform_uniformVariable : Uniform (uniformVariable Γ) :=
  ((IsLocal.const ()).exists_uniform_independent Γ).choose_spec.1

attribute [irreducible] uniformVariable

variable (Δ) in
theorem exists_uniform_pair [Nonempty Δ] :
    ∃ (E : SampleSpace → Γ) (D : SampleSpace → Δ), Uniform (pair E D) :=
  ⟨_, _, uniform_uniformVariable (Γ × Δ)⟩

end

variable [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X]
  [Nonempty Γ] [Nonempty Δ] [Nonempty Θ]

variable (X Γ) in
def CenteredFamily := {z : X // DependsOnVar z (uniformVariable Γ) ∧ z ∈ EntropyCone.centered X}

namespace CenteredFamily

variable {x y : CenteredFamily X Γ} {E : SampleSpace → Γ}

@[coe] def toFun (x : CenteredFamily X Γ) (E : SampleSpace → Γ) : X :=
  invFun (fun g : LocalPerm => g • uniformVariable Γ) E • x.1

instance : CoeFun (CenteredFamily X Γ) fun _ => (SampleSpace → Γ) → X := ⟨toFun⟩

theorem apply_smul_uniformVariable (x : CenteredFamily X Γ) (g : LocalPerm) :
    x (g • uniformVariable Γ) = g • x.1 :=
  x.2.1.smul_eq_smul
    (invFun_eq (f := fun g : LocalPerm => g • uniformVariable Γ) ⟨g, rfl⟩)

theorem smul_apply_eq_apply_smul (x : CenteredFamily X Γ) (g : LocalPerm) (hE : Uniform E) :
    g • x E = x (g • E) := by
  obtain ⟨k, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  rw [← mul_smul, apply_smul_uniformVariable, apply_smul_uniformVariable, mul_smul]

theorem dependsOnVar (x : CenteredFamily X Γ) (hE : Uniform E) : DependsOnVar (x E) E :=
  fun g hg => (x.smul_apply_eq_apply_smul g hE).trans (congrArg x hg)

instance : IsCentered (x E) := ⟨EntropyCone.smul_mem_centered _ _ x.2.2⟩

theorem isFinitelySupported (x : CenteredFamily X Γ) (hE : Uniform E) : IsFinitelySupported (x E) :=
  (x.dependsOnVar hE).isFinitelySupported hE.isLocal

theorem eq_of_apply_eq (E : SampleSpace → Γ) (h : x E = y E) : x = y :=
  Subtype.ext (MulAction.injective _ h)

@[ext] theorem ext (h : ∀ E, Uniform E → x E = y E) :
    x = y := eq_of_apply_eq _ (h _ (uniform_uniformVariable Γ))

def mk (f : (SampleSpace → Γ) → X) (hf : ∀ (g : LocalPerm) {E}, Uniform E → g • f E = f (g • E))
    [∀ E, IsCentered (f E)] : CenteredFamily X Γ :=
  ⟨f (uniformVariable Γ), fun g hg => (hf g (uniform_uniformVariable Γ)).trans
    (congrArg f hg), IsCentered.mem⟩

theorem mk_apply {f : (SampleSpace → Γ) → X} {hf} [∀ E, IsCentered (f E)] (hE : Uniform E) :
    mk f hf E = f E := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact (apply_smul_uniformVariable _ g).trans (hf g (uniform_uniformVariable Γ))

theorem exists_apply_eq_of_dependsOnVar (hE : Uniform E) {z : X} [IsCentered z]
    (hz : DependsOnVar z E) : ∃ x : CenteredFamily X Γ, x E = z := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact ⟨⟨g⁻¹ • z, by simpa only [inv_smul_smul] using hz.smul g⁻¹, IsCentered.mem⟩,
    (apply_smul_uniformVariable _ g).trans (smul_inv_smul g z)⟩

def comap (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f) : CenteredFamily X Γ :=
  mk (fun E => x (f ∘ E)) fun g _ hE => x.smul_apply_eq_apply_smul g (hE.comp hf)

@[simp] theorem comap_apply (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)
    (hE : Uniform E) :
    x.comap f hf E = x (f ∘ E) :=
  mk_apply hE

theorem comap_comap (x : CenteredFamily X Θ) {f : Γ → Δ} {g : Δ → Θ} (hf : IsBalanced f)
    (hg : IsBalanced g) : (x.comap g hg).comap f hf = x.comap (g ∘ f) (hg.comp hf) :=
  ext fun E hE => by simp only [comap_apply, hE, hE.comp hf, comp_assoc]

@[simp] theorem comap_id (x : CenteredFamily X Γ) (h : IsBalanced (id : Γ → Γ)) :
    x.comap id h = x :=
  ext fun _ => comap_apply _ _ _

instance : CatZeroCone (CenteredFamily X Γ) :=
  have cone := EntropyCone.isSubcone_centered (X := X)
  IsSubcone.catZeroCone (K := {z | DependsOnVar z (uniformVariable Γ)} ∩ EntropyCone.centered X)
    { zero_mem := ⟨.zero _, cone.zero_mem⟩
      smul_mem c _ h := ⟨h.1.nnreal_smul c, cone.smul_mem c _ h.2⟩
      coneAdd_mem _ h _ h' := ⟨h.1.coneAdd h'.1, cone.coneAdd_mem _ h.2 _ h'.2⟩ }
    ((isClosed_dependsOnVar _).inter EntropyCone.isClosed_centered)

variable (X) in
def _root_.ModP.infoComp (ψ : Γ → α) : CenteredFamily X Γ :=
  mk (fun E => info X (ψ ∘ E)) fun g _ hE => smul_info g (hE.isLocal.comp ψ)

theorem _root_.ModP.infoComp_apply (ψ : Γ → α) (hE : Uniform E) : infoComp X ψ E = info X (ψ ∘ E) :=
  mk_apply hE

instance instOne : One (CenteredFamily X Γ) := ⟨infoComp X id⟩

@[simp] theorem one_apply (hE : Uniform E) :
    (1 : CenteredFamily X Γ) E = info X E := infoComp_apply id hE

variable (x y E)

theorem isConeEmbedding_apply :
    IsConeEmbedding fun x : CenteredFamily X Γ => x E := ⟨fun _ _ => inner_group_smul ..⟩

@[simp] theorem zero_apply : (0 : CenteredFamily X Γ) E = 0 := group_smul_zero _

@[simp] theorem nnreal_smul_apply (c : ℝ≥0) (x : CenteredFamily X Γ) (E : SampleSpace → Γ) :
    (c • x) E = c • x E :=
  smul_comm ..

@[simp] theorem dist_apply : dist (x E) (y E) = dist x y :=
  (isConeEmbedding_apply E).isometry.dist_eq x y

@[simp] theorem add_apply : (x ∔ y) E = x E ∔ y E := group_smul_coneAdd ..

@[simp] theorem inner_apply : ⟪x E, y E⟫ = ⟪x, y⟫ := inner_group_smul ..

@[simp] theorem norm_apply : ‖x E‖ = ‖x‖ := norm_group_smul ..

section Comap

variable (x y : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)

@[simp] theorem comap_zero : (0 : CenteredFamily X Δ).comap f hf = 0 := ext (by simp +contextual)

@[simp] theorem comap_smul (c : ℝ≥0) : (c • x).comap f hf = c • x.comap f hf :=
  ext (by simp +contextual)

@[simp] theorem comap_add : (x ∔ y).comap f hf = x.comap f hf ∔ y.comap f hf :=
  ext (by simp +contextual)

@[simp] theorem inner_comap : ⟪x.comap f hf, y.comap f hf⟫ = ⟪x, y⟫ := by
  rw [← inner_apply _ _ (uniformVariable Γ), comap_apply _ _ _ (uniform_uniformVariable Γ),
    comap_apply _ _ _ (uniform_uniformVariable Γ),
    inner_apply]

theorem isConeEmbedding_comap : IsConeEmbedding fun z :
    CenteredFamily X Δ => z.comap f hf := ⟨fun _ _ => inner_comap ..⟩

@[simp] theorem norm_comap : ‖x.comap f hf‖ = ‖x‖ := (isConeEmbedding_comap f hf).norm_map x

@[simp] theorem dist_comap : dist (x.comap f hf) (y.comap f hf) = dist x y :=
  (isConeEmbedding_comap f hf).isometry.dist_eq x y

@[fun_prop] theorem continuous_comap : Continuous fun z : CenteredFamily X Δ => z.comap f hf :=
  (isConeEmbedding_comap f hf).isometry.continuous

theorem comap_surjective {f : Γ → Δ} (hf : Bijective f) :
    Surjective fun z : CenteredFamily X Δ => z.comap f (.of_bijective hf) := fun x => by
  obtain ⟨e, rfl⟩ : ∃ e : Γ ≃ Δ, e = f := ⟨.ofBijective f hf, rfl⟩
  exact ⟨x.comap e.symm (.of_bijective e.symm.bijective), by simp [comap_comap]⟩

theorem _root_.ModP.infoComp_comap {f : Γ → Δ} {ψ : Δ → α} (hf : IsBalanced f) :
    (infoComp X ψ).comap f hf = infoComp X (ψ ∘ f) :=
  ext fun E hE => by simp [hE, hE.comp hf, infoComp_apply, comp_assoc]

theorem comap_one (bijective : Bijective f) :
    (1 : CenteredFamily X Δ).comap f (.of_bijective bijective) = 1 :=
  ext fun E hE => by
    simp [hE, hE.comp (.of_bijective bijective), info_comp_of_injective bijective.injective]

end Comap

variable {x y E}

theorem inner_one_add (x y : CenteredFamily X Γ) : ⟪1, x ∔ y⟫ = ⟪1, x⟫ + ⟪1, y⟫ := by
  have hE := uniform_uniformVariable Γ
  obtain ⟨o, ho⟩ := hE.exists_isOppositeInfo X
  simpa only [← one_apply hE, ← add_apply, inner_apply] using
    (ho.splits (x.dependsOnVar hE)).inner_left_coneAdd ho.isOpposite (ho.splits (y.dependsOnVar hE))

theorem inner_apply_eq_neg (x : CenteredFamily X Γ) (hE : Uniform E) {o : X}
    (ho : IsOppositeInfo E o) :
    ⟪x E, o⟫ = -⟪x, 1⟫ := by
  rw [(ho.splits (x.dependsOnVar hE)).inner_eq_neg, ← one_apply hE, inner_apply]

theorem _root_.ModP.inner_one_eq_sum {ι : Type} {s : Finset ι} {x : ι → CenteredFamily X Γ}
    (above : ∀ D, Uniform D → ∀ u, ∑ i ∈ s, ⟪x i D, u⟫ ≤ ⟪y D, u⟫) :
    ⟪y, 1⟫ = ∑ i ∈ s, ⟪x i, 1⟫ := by
  have hD := uniform_uniformVariable Γ
  obtain ⟨o, reads⟩ := hD.exists_isOppositeInfo X
  have negated : ∑ i ∈ s, -⟪x i, 1⟫ ≤ -⟪y, 1⟫ := by
    simpa only [inner_apply_eq_neg _ hD reads] using above _ hD o
  exact le_antisymm (by simpa using negated)
    (by simpa using above _ hD ((1 : CenteredFamily X Γ) (uniformVariable Γ)))

theorem inner_smul_one_add (θ : ℝ≥0) (x y : CenteredFamily X Γ) :
    ⟪θ • 1, x ∔ y⟫ = ⟪θ • 1, x⟫ + ⟪θ • 1, y⟫ := by
  simp only [EuclideanCone.inner_smul_left, inner_one_add, mul_add]

theorem inner_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    ⟪x, y ∔ θ • 1⟫ = ⟪x, y⟫ + θ * ⟪x, 1⟫ := by
  rw [inner_coneAdd_rotate (inner_smul_one_add θ x y), EuclideanCone.inner_smul_right]

theorem dist_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    dist (x ∔ θ • 1) (y ∔ θ • 1) = dist x y :=
  dist_coneAdd_coneAdd_of_inner_eq (inner_smul_one_add θ x y)

theorem add_smul_one_right_comm (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    x ∔ θ • 1 ∔ y = x ∔ y ∔ θ • 1 := by
  rw [coneAdd_comm x y, coneAdd_assoc_of_additive (inner_smul_one_add θ y x).le, coneAdd_comm]

section Map

variable (x y) (f : Γ → Δ) (hf : IsBalanced f)

def map : CenteredFamily X Δ := (isConeEmbedding_comap f hf).nearest x

theorem map_apply (hE : Uniform E) : x.map f hf (f ∘ E) = condProj (f ∘ E) (x E) := by
  obtain ⟨z, eq⟩ :=
    exists_apply_eq_of_dependsOnVar (hE.comp hf) (dependsOnVar_condProj (f ∘ E) (x E))
  have near (z' : CenteredFamily X Δ) : dist x (z.comap f hf) ≤ dist x (z'.comap f hf) := by
    simp only [← dist_apply x _ E, comap_apply _ _ _ hE, eq]
    exact (z'.dependsOnVar (hE.comp hf)).dist_condProj_le _
  rw [← eq, map, ← (isConeEmbedding_comap f hf).eq_nearest_of_dist_le (near _)]

theorem one_map {f : Γ → Δ} (hf : IsBalanced f) : (1 : CenteredFamily X Γ).map f hf = 1 := by
  have hE := uniform_uniformVariable Γ
  refine eq_of_apply_eq (f ∘ uniformVariable Γ) ?_
  rw [map_apply _ f hf hE, one_apply hE, one_apply (hE.comp hf)]
  exact hE.condProj_info (.comp_left .rfl f)

theorem map_smul (c : ℝ≥0) : (c • x).map f hf = c • x.map f hf :=
  (isConeEmbedding_comap f hf).nearest_smul c x

theorem dist_map_le : dist (x.map f hf) (y.map f hf) ≤ dist x y :=
  (isConeEmbedding_comap f hf).dist_nearest_le x y

theorem inner_comap_le_inner_map (z : CenteredFamily X Δ) : ⟪x, z.comap f hf⟫ ≤ ⟪x.map f hf, z⟫ :=
  (isConeEmbedding_comap f hf).inner_le_inner_nearest x z

variable {x f}

theorem map_comap_comm_of_bijective {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {u : Θ → Γ} {u' : Θ' → Δ}
    {f' : Θ → Θ'} {hf' : IsBalanced f'} (hu : IsBalanced u) (hu' : Bijective u')
    (cover : f ∘ u = u' ∘ f') : (x.comap u hu).map f' hf' =
      (x.map f hf).comap u' (.of_bijective hu') :=
  (isConeEmbedding_comap f hf).nearest_map x (isConeEmbedding_comap f' hf')
    (isConeEmbedding_comap u hu).isometry (comap_surjective hu')
    fun _ => by simp only [comap_comap, cover]

theorem map_comp_comap {u : Θ → Γ} (hu : IsBalanced u) :
    (x.comap u hu).map (f ∘ u) (hf.comp hu) = x.map f hf :=
  (map_comap_comm_of_bijective hf hu bijective_id rfl).trans (comap_id ..)

end Map

section Forget

variable {π : Θ → Δ} {π' : Θ → Γ} (both : Bijective fun d => (π d, π' d)) (hπ : IsBalanced π)
  (hπ' : IsBalanced π') (z : CenteredFamily X Θ)

theorem inner_comap_one_mem_Icc : ⟪z, .comap 1 π hπ⟫ ∈ Set.Icc 0 ⟪z, 1⟫ := by
  have hT := uniform_uniformVariable Θ
  simp only [← inner_apply z _ (uniformVariable Θ), comap_apply, one_apply, hT, hT.comp hπ]
  exact ⟨(inner_info_nonneg (hT.comp hπ) (z.isFinitelySupported hT)).trans_eq (inner_comm ..),
    inner_info_le_inner_info hT (z.isFinitelySupported hT) (hT.comp hπ) (.comp_left .rfl π)⟩

@[simp] theorem inner_one_comap (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f) :
    ⟪1, x.comap f hf⟫ = ⟪1, x⟫ :=
  le_antisymm (by grw [inner_comap_le_inner_map, one_map])
    (by simpa [inner_comm] using (inner_comap_one_mem_Icc hf (x.comap f hf)).2)

theorem inner_add_comap_one_le (x : CenteredFamily X Γ) :
    ⟪z ∔ x.comap π' hπ', 1⟫ ≤ ⟪z, 1⟫ + ⟪z ∔ x.comap π' hπ', .comap 1 π' hπ'⟫ :=
  calc _ = ⟪z, 1⟫ + (0 + ⟪.comap 1 π' hπ', x.comap π' hπ'⟫) := by
        rw [inner_comm, inner_one_add, inner_one_comap, inner_comap, zero_add, inner_comm]
    _ ≤ _ := by
        grw [(inner_comap_one_mem_Icc hπ' z).1, inner_comm z (comap ..), inner_add_inner_le,
          inner_comm (comap ..)]

include both

theorem inner_sub_le_inner_map {Z : SampleSpace → α} {o : X} (ho : IsOppositeInfo Z o) {T}
    (hT : Uniform T) : ⟪z, .comap 1 π' hπ'⟫ - ⟪z, 1⟫ ≤ ⟪z.map π hπ (π ∘ T), o⟫ := by
  obtain ⟨g, I, -, rfl⟩ := ho
  have far {T} (hT : Uniform T) {J} (off : Disjoint I J) (on_J : DependsOn (π' ∘ T) J) := calc
    ⟪z, .comap 1 π' hπ'⟫ - ⟪z, 1⟫ = ⟪z T, info X (π' ∘ T)⟫ - ⟪z T, info X T⟫ := by
      simp [← inner_apply z _ T, hT, hT.comp hπ']
    _ ≤ ⟪z T, oppositeInfo I⟫ :=
      (z.dependsOnVar hT).inner_info_sub_le_inner_oppositeInfo hT.isLocal (hT.comp hπ') off on_J
  let T' := g⁻¹ • T
  have hT' : Uniform T' := hT.smul g⁻¹
  have joint : Uniform (pair (π ∘ T') (π' ∘ T')) := hT'.comp (.of_bijective both)
  have depends : DependsOnVar (z T') (pair (π ∘ T') (π' ∘ T')) :=
    (z.dependsOnVar hT').mono fun _ _ eq => both.1 eq
  calc _ ≤ ⟪condProj (π ∘ T') (z T'), oppositeInfo I⟫ :=
        depends.le_inner_condProj joint.independent.symm .rfl I fun σ _ J off on_J => by
          rw [z.smul_apply_eq_apply_smul σ hT']
          exact far (hT'.smul σ) off on_J
    _ = ⟪g⁻¹ • z.map π hπ (π ∘ T), oppositeInfo I⟫ := by
        rw [← z.map_apply π hπ hT', smul_apply_eq_apply_smul _ _ (hT.comp hπ)]
        rfl
    _ = _ := by rw [← inner_group_smul g, smul_inv_smul]

theorem inner_map_one_add_le : ⟪z.map π hπ, 1⟫ + ⟪z, .comap 1 π' hπ'⟫ ≤ ⟪z, 1⟫ := by
  have hT := uniform_uniformVariable Θ
  obtain ⟨o, ho⟩ := (hT.comp hπ).exists_isOppositeInfo X
  have forget := calc ⟪z, .comap 1 π' hπ'⟫ - ⟪z, 1⟫
    _ ≤ ⟪z.map π hπ (π ∘ uniformVariable Θ), o⟫ := inner_sub_le_inner_map both hπ hπ' z ho hT
    _ = -⟪z.map π hπ, 1⟫ := inner_apply_eq_neg _ (hT.comp hπ) ho
  linarith

theorem inner_map_add_comap_one_le (x : CenteredFamily X Γ) :
    ⟪(z ∔ x.comap π' hπ').map π hπ, 1⟫ ≤ ⟪z, 1⟫ := by
  linarith [inner_map_one_add_le both hπ hπ' (z ∔ x.comap π' hπ'), inner_add_comap_one_le hπ' z x]

end Forget

section

variable (x y) {Z : SampleSpace → α} {w w' : X} [IsCentered w] [IsCentered w'] (hE : Uniform E)
  (h : Independent E Z) (hw : DependsOnVar w Z) (hw' : DependsOnVar w' Z)
include hE h hw hw'

theorem coneAdd_coneAdd : x E ∔ w ∔ (y E ∔ w') = (x ∔ y) E ∔ (w ∔ w') :=
  add_apply x y E ▸ h.coneAdd_coneAdd_coneAdd_comm (x.dependsOnVar hE) hw (y.dependsOnVar hE) hw'

theorem inner_coneAdd_coneAdd : ⟪x E ∔ w, y E ∔ w'⟫ = ⟪x, y⟫ + ⟪w, w'⟫ :=
  inner_apply x y E ▸ h.inner_coneAdd_coneAdd (x.dependsOnVar hE) hw (y.dependsOnVar hE) hw'

theorem inner_le_of_coneAdd_smul_one_eq {u : X} {c : ℝ≥0}
    (agree : u ∔ (c • 1 : CenteredFamily X Γ) E = (y ∔ c • 1) E ∔ w') :
    ⟪x E ∔ w, u⟫ ≤ ⟪x, y⟫ + ⟪w, w'⟫ := by
  have paired := calc ⟪x E ∔ w, u⟫ + c * ⟪x, 1⟫
    _ = ⟪x E ∔ w, u⟫ + ⟪x E ∔ w, (c • 1 : CenteredFamily X Γ) E ∔ 0⟫ := by
      simp [x.inner_coneAdd_coneAdd _ hE h hw (.zero Z), EuclideanCone.inner_smul_right,
        -coneAdd_zero, -nnreal_smul_apply]
    _ ≤ ⟪x E ∔ w, (y ∔ c • 1) E ∔ w'⟫ := by grw [inner_add_inner_le, coneAdd_zero, agree]
    _ = ⟪x, y⟫ + c * ⟪x, 1⟫ + ⟪w, w'⟫ := by
      rw [x.inner_coneAdd_coneAdd _ hE h hw hw', inner_add_smul_one]
  linarith

end

def prod (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) : CenteredFamily X (Γ × Δ) :=
  x.comap Prod.fst isBalanced_fst ∔ y.comap Prod.snd isBalanced_snd

variable {x' y' : CenteredFamily X Δ} {D : SampleSpace → Δ} {L : SampleSpace → Γ × Δ}

theorem prod_pair (h : Uniform (pair E D)) : x.prod x' (pair E D) = x E ∔ x' D := by
  simp only [prod, add_apply, comap_apply, h]
  rfl

theorem smul_prod (c : ℝ≥0) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) :
    c • x.prod y = (c • x).prod (c • y) := by
  simp [prod, smul_coneAdd]

theorem _root_.ModP.prod_infoComp {β : Type} (κ : Γ → α) (κ' : Δ → β) :
    (infoComp X κ).prod (infoComp X κ') = infoComp X (Prod.map κ κ') := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  refine eq_of_apply_eq (pair E D) ?_
  simp only [prod_pair, infoComp_apply, h, h.fst, h.snd]
  exact (info_pair (h.independent.comp κ κ')).symm

theorem prod_smul_one (c : ℝ≥0) :
    (c • 1 : CenteredFamily X Γ).prod (c • 1 : CenteredFamily X Δ) = c • 1 :=
  (smul_prod ..).symm.trans (congrArg (c • ·) (prod_infoComp id id))

@[simp] theorem comap_swap_prod (h : IsBalanced Prod.swap) :
    (x.prod x').comap Prod.swap h = x'.prod x := by
  rw [prod, comap_add, comap_comap, comap_comap, coneAdd_comm]
  rfl

theorem inner_eq_zero (x : CenteredFamily X Γ) (x' : CenteredFamily X Δ) (h : Uniform (pair E D)) :
    ⟪x E, x' D⟫ = 0 :=
  h.independent.inner_eq_zero (x.dependsOnVar h.fst) (x'.dependsOnVar h.snd)

theorem condProj_eq_zero {Z : SampleSpace → α} (x : CenteredFamily X Γ) (hE : Uniform E)
    (h : Independent E Z) : condProj Z (x E) = 0 := h.condProj_eq_zero (x.dependsOnVar hE)

theorem prod_add_prod : x.prod x' ∔ y.prod y' = (x ∔ y).prod (x' ∔ y') := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  refine eq_of_apply_eq (pair E D) ?_
  simpa only [add_apply, prod_pair h] using
    x.coneAdd_coneAdd y h.fst h.independent (x'.dependsOnVar h.snd) (y'.dependsOnVar h.snd)

@[simp] theorem inner_prod : ⟪x.prod x', y.prod y'⟫ = ⟪x, y⟫ + ⟪x', y'⟫ := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  simpa only [← prod_pair h, inner_apply] using
    x.inner_coneAdd_coneAdd y h.fst h.independent (x'.dependsOnVar h.snd) (y'.dependsOnVar h.snd)

@[simp] theorem inner_one_prod : ⟪1, x.prod x'⟫ = ⟪1, x⟫ + ⟪1, x'⟫ := by
  simp [prod, inner_one_add]

theorem norm_prod_sq : ‖x.prod x'‖ ^ 2 = ‖x‖ ^ 2 + ‖x'‖ ^ 2 := by
    simp only [← inner_self, inner_prod]

theorem dist_prod_sq : dist (x.prod x') (y.prod y') ^ 2 = dist x y ^ 2 + dist x' y' ^ 2 := by
  simp only [dist_sq_eq, norm_prod_sq, inner_prod]
  ring

@[simp] theorem dist_prod_left : dist (x.prod x') (y.prod x') = dist x y := by
  simp [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_prod_sq]

@[simp] theorem dist_prod_right : dist (x.prod x') (x.prod y') = dist x' y' := by
  simp [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_prod_sq]

theorem dist_prod_le : dist (x.prod x') (y.prod y') ≤ dist x y + dist x' y' := by
  grw [prod, prod, dist_coneAdd_coneAdd_le, dist_comap, dist_comap]

variable {Θ' : Type} [Finite Θ'] [Nonempty Θ']

section Map

variable {f : Γ → Δ} {hf : IsBalanced f} {w : CenteredFamily X Θ}

theorem prod_map : (w.prod x).map _ (isBalanced_id.prodMap hf) = w.prod (x.map f hf) := by
  obtain ⟨C, E, h⟩ := exists_uniform_pair Θ Γ
  have h' : Uniform (pair C (f ∘ E)) := h.comp (isBalanced_id.prodMap hf)
  refine eq_of_apply_eq (pair C (f ∘ E)) ((map_apply _ _ _ h).trans ?_)
  rw [prod_pair h, prod_pair h', map_apply _ _ _ h.snd]
  exact h.independent.condProj_pair_coneAdd_of_dependsOnVar (w.dependsOnVar h.fst)
    (x.dependsOnVar h.snd) (.comp_left .rfl f)

theorem map_snd_comap (z : CenteredFamily X (Θ × Δ)) :
    (z.comap _ (isBalanced_id.prodMap hf)).map _ isBalanced_snd =
      (z.map _ isBalanced_snd).comap f hf := by
  obtain ⟨C, E, h⟩ := exists_uniform_pair Θ Γ
  have h' : Uniform (pair C (f ∘ E)) := h.comp (isBalanced_id.prodMap hf)
  refine eq_of_apply_eq E ((map_apply _ _ _ h).trans ?_)
  rw [comap_apply _ _ _ h, comap_apply _ _ _ h.snd]
  exact (condProj_eq_of_independent h.independent (.comp_left .rfl f)
    ((z.dependsOnVar h').mono fun _ _ => congrArg Prod.swap)).trans (z.map_apply Prod.snd _ h').symm

theorem map_prod : (x.prod w).map _ (hf.prodMap isBalanced_id) = (x.map f hf).prod w := by
  rw [← comap_swap_prod isBalanced_swap,
    map_comap_comm_of_bijective (isBalanced_id.prodMap hf) _ Prod.swap_bijective rfl, prod_map,
      comap_swap_prod]

end Map

abbrev mapFst (z : CenteredFamily X (Γ × Δ)) : CenteredFamily X Γ := z.map Prod.fst isBalanced_fst

theorem mapFst_apply (z : CenteredFamily X (Γ × Δ)) (hL : Uniform L) :
    z.mapFst (Prod.fst ∘ L) = condProj (Prod.fst ∘ L) (z L) :=
  z.map_apply _ _ hL

@[simp] theorem mapFst_prod : (x.prod x').mapFst = x := by
  have pull (z : CenteredFamily X Γ) :
      z.comap _ isBalanced_fst = z.prod (0 : CenteredFamily X Δ) := by
    simp [prod]
  refine ((isConeEmbedding_comap _ _).eq_nearest_of_dist_le (le_of_sq_le_sq ?_ dist_nonneg)).symm
  simp only [pull, dist_prod_sq]
  simp

theorem map_snd_prod : (x.prod x').map Prod.snd isBalanced_snd = x' := by
  rw [← comap_swap_prod isBalanced_swap]
  exact (map_comp_comap isBalanced_fst isBalanced_swap).trans mapFst_prod

attribute [irreducible] toFun mk comap

end CenteredFamily

end ModP
