import Gln.GaussianModel.AllRanks.TestFunctions.AdelicVectors

noncomputable section

namespace Grand.𝔸

open MeasureTheory Filter Topology Set Matrix

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def inorm : 𝔸ˣ →* ℝ := GaussianFoundations.Ideles.inorm.comp (Units.map toAdele.toMonoidHom)

def absDet : GL ι 𝔸 →* ℝ := inorm.comp GeneralLinearGroup.det

def realGL : GL ι 𝔸 →* GL ι ℝ := GeneralLinearGroup.map (RingHom.fst ℝ 𝔸f)
def finiteGL : GL ι 𝔸 →* GL ι 𝔸f := GeneralLinearGroup.map (RingHom.snd ℝ 𝔸f)
def ratGL : GL ι ℚ →* GL ι 𝔸 := GeneralLinearGroup.map (algebraMap ℚ 𝔸)

theorem join_mul_eq_one {g g' : Matrix ι ι ℝ} {k k' : Matrix ι ι 𝔸f} (a : g * g' = 1) (b : k * k' = 1) :
    (of fun i j => (g i j, k i j)) * (of fun i j => (g' i j, k' i j)) = 1 := Matrix.ext fun i j => Prod.ext
  (Prod.fst_sum.trans (congr($a i j).trans (apply_ite Prod.fst _ (1 : 𝔸) 0).symm)) (Prod.snd_sum.trans (congr($b i j).trans (apply_ite Prod.snd _ (1 : 𝔸) 0).symm))

def joinGL (g : GL ι ℝ) (k : GL ι 𝔸f) : GL ι 𝔸 := ⟨.of fun i j => (g.1 i j, k.1 i j), .of fun i j => (g⁻¹.1 i j, k⁻¹.1 i j),
  join_mul_eq_one g.mul_inv k.mul_inv, join_mul_eq_one g.inv_mul k.inv_mul⟩

@[simp] theorem realGL_joinGL (g : GL ι ℝ) (k) : realGL (joinGL g k) = g := rfl
@[simp] theorem finiteGL_joinGL (g : GL ι ℝ) (k) : finiteGL (joinGL g k) = k := rfl
@[simp] theorem joinGL_parts (g : GL ι 𝔸) : joinGL (realGL g) (finiteGL g) = g := rfl
theorem eq_of_realGL_eq_of_finiteGL_eq {g h : GL ι 𝔸} (a : realGL g = realGL h) (b : finiteGL g = finiteGL h) : g = h := by rw [← joinGL_parts g, a, b]; rfl
@[simp] theorem joinGL_one : joinGL (1 : GL ι ℝ) 1 = 1 := eq_of_realGL_eq_of_finiteGL_eq (by simp) (by simp)
theorem joinGL_mul (g g' : GL ι ℝ) (k k') : joinGL g k * joinGL g' k' = joinGL (g * g') (k * k') := eq_of_realGL_eq_of_finiteGL_eq (by simp) (by simp)
theorem joinGL_inv (g : GL ι ℝ) (k) : (joinGL g k)⁻¹ = joinGL g⁻¹ k⁻¹ := rfl

@[fun_prop] theorem continuous_realGL : Continuous (realGL (ι := ι)) := Units.continuous_map (continuous_id.matrix_map continuous_fst)
@[fun_prop] theorem continuous_finiteGL : Continuous (finiteGL (ι := ι)) := Units.continuous_map (continuous_id.matrix_map continuous_snd)

@[fun_prop] theorem continuous_joinGL {X : Type*} [TopologicalSpace X] {g : X → GL ι ℝ} {k : X → GL ι 𝔸f} (a : Continuous g) (b : Continuous k) :
    Continuous fun t => joinGL (g t) (k t) := by
  have {g : X → GL ι ℝ} {k : X → GL ι 𝔸f} (a : Continuous g) (b : Continuous k) : Continuous fun t => (joinGL (g t) (k t)).1 :=
    continuous_matrix fun i j => ((Units.continuous_val.comp a).matrix_elem i j).prodMk ((Units.continuous_val.comp b).matrix_elem i j)
  exact Units.continuous_iff.2 ⟨this a b, this a.inv b.inv⟩

variable (ι) in
def integralGL : Subgroup (GL ι 𝔸f) := (GeneralLinearGroup.map Zhat.subtype).range

theorem mem_integralGL {k : GL ι 𝔸f} : k ∈ integralGL ι ↔ (∀ i j, k.1 i j ∈ Zhat) ∧ ∀ i j, k⁻¹.1 i j ∈ Zhat := by
  refine ⟨by rintro ⟨k, rfl⟩; exact ⟨fun i j => (k.1 i j).2, fun i j => (k⁻¹.1 i j).2⟩, fun ⟨a, b⟩ => ?_⟩
  have inj : Function.Injective (Zhat.subtype.mapMatrix (m := ι)) := Matrix.map_injective Subtype.val_injective
  exact ⟨⟨of fun i j => ⟨_, a i j⟩, of fun i j => ⟨_, b i j⟩, inj (by rw [_root_.map_mul, _root_.map_one]; exact k.mul_inv),
    inj (by rw [_root_.map_mul, _root_.map_one]; exact k.inv_mul)⟩, rfl⟩

theorem isOpen_integralGL : IsOpen (integralGL ι : Set (GL ι 𝔸f)) := by
  convert Submonoid.isOpen_units (U := (Zhat.matrix (n := ι)).toSubmonoid) isOpen_Zhat.matrix
  ext; exact mem_integralGL

theorem isCompact_integralGL : IsCompact (integralGL ι : Set (GL ι 𝔸f)) := by
  convert Submonoid.units_isCompact (S := (Zhat.matrix (n := ι)).toSubmonoid) isCompact_Zhat.matrix
  ext; exact mem_integralGL

section
omit [DecidableEq ι]
variable {κ : Type} {q r : ℚ} {y : ι → 𝔸f}

def realMap (A : Matrix κ ι 𝔸) : Euc ι →L[ℝ] Euc κ :=
  ⟨⟨⟨fun u => WithLp.toLp 2 (A.map Prod.fst *ᵥ u.ofLp), by simp [mulVec_add]⟩, by simp [mulVec_smul]⟩, by fun_prop⟩

theorem realMap_apply (A : Matrix κ ι 𝔸) (u) : realMap A u = WithLp.toLp 2 (A.map Prod.fst *ᵥ u.ofLp) := rfl
theorem real_mulVec (A : Matrix κ ι 𝔸) (x) : real (A *ᵥ x) = realMap A (real x) := PiLp.ext fun _ => Prod.fst_sum
theorem finite_mulVec (A : Matrix κ ι 𝔸) (x) : finite (A *ᵥ x) = A.map Prod.snd *ᵥ finite x := funext fun _ => Prod.snd_sum
theorem mulVec_vec (A : Matrix κ ι 𝔸) (u y) : A *ᵥ 𝔸.vec u y = 𝔸.vec (realMap A u) (A.map Prod.snd *ᵥ y) := ext_parts (real_mulVec ..) (finite_mulVec ..)

theorem mulVec_mem_lattice {A : Matrix κ ι 𝔸f} (a : ∀ i j, A i j ∈ multiples q) (b : y ∈ lattice ι r) : A *ᵥ y ∈ lattice κ (q * r) :=
  mem_lattice.2 fun i => dotProduct_mem (mem_lattice.2 (a i)) b

theorem mulVec_mem_of_integral {A : Matrix κ ι 𝔸f} (a : ∀ i j, A i j ∈ Zhat) (b : y ∈ lattice ι r) : A *ᵥ y ∈ lattice κ r := by
  simpa using mulVec_mem_lattice (A := A) (q := 1) (by simpa) b

end

theorem integralGL_mem_iff {k : GL ι 𝔸f} (h : k ∈ integralGL ι) {y q} : k.1 *ᵥ y ∈ lattice ι q ↔ y ∈ lattice ι q :=
  ⟨fun m => by simpa only [mulVec_mulVec, k.inv_mul, one_mulVec] using mulVec_mem_of_integral (mem_integralGL.1 h).2 m, mulVec_mem_of_integral (mem_integralGL.1 h).1⟩

theorem joinGL_mulVec (g : GL ι ℝ) (k x) : (joinGL g k).1 *ᵥ x = 𝔸.vec (WithLp.toLp 2 (g.1 *ᵥ (real x).ofLp)) (k.1 *ᵥ finite x) :=
  mulVec_vec _ (real x) (finite x)

theorem rationalGL_mulVec (γ : GL ι ℚ) (t) : (ratGL γ).1 *ᵥ rat t = rat (γ.1 *ᵥ t) := funext fun i => ((algebraMap ℚ 𝔸).map_mulVec γ.1 t i).symm

theorem exists_mul_mem_integralGL (k : GL ι 𝔸f) : ∃ γ, k * finiteGL (ratGL γ) ∈ integralGL ι := by
  let M : Submodule ℤ (ι → ℚ) := ((lattice ι 1).comap (k.1.mulVecLin.toAddMonoidHom.comp ratToFinite.toAddMonoidHom)).toIntSubmodule
  have mem {t} : t ∈ M ↔ k.1 *ᵥ ratToFinite t ∈ lattice ι 1 := Iff.rfl
  have : M.IsLattice ℚ := by
    refine ⟨?_, Submodule.eq_top_iff'.2 fun t => ?_⟩
    · obtain ⟨N, h⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem_multiples (k⁻¹.1 i j)).exists
      refine (Submodule.fg_range ((LinearMap.toSpanSingleton ℤ ℚ (N : ℚ)⁻¹).compLeft ι)).of_le fun t m => ?_
      have := mulVec_mem_lattice h (mem.1 m)
      rw [mulVec_mulVec, k.inv_mul, one_mulVec, ratToFinite_mem_lattice] at this
      choose a e using this
      exact ⟨a, funext fun i => by simp [← e, mul_comm]⟩
    · obtain ⟨N, n, h⟩ := (divisible_ne_zero.and (eventually_mem_lattice (k.1 *ᵥ ratToFinite t))).exists
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 n)).1 (Submodule.subset_span (mem.2 ?_))
      rwa [_root_.map_smul, mulVec_smul, smul_mem_lattice_iff (by simpa), mul_one]
  let b₀ := Module.Free.chooseBasis ℤ M
  let b := b₀.reindex ((b₀.extendOfIsLattice ℚ).indexEquiv (Pi.basisFun ℚ ι))
  obtain ⟨γ, e⟩ : ∃ γ : GL ι ℚ, ∀ t, γ.1 *ᵥ t = ∑ i, t i • (b i).1 :=
    ⟨⟨(Pi.basisFun ℚ ι).toMatrix (b.extendOfIsLattice ℚ), (b.extendOfIsLattice ℚ).toMatrix (Pi.basisFun ℚ ι),
      Module.Basis.toMatrix_mul_toMatrix_flip .., Module.Basis.toMatrix_mul_toMatrix_flip ..⟩,
      fun t => by ext; simp [mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm]⟩
  have key (t) : (k * finiteGL (ratGL γ)).1 *ᵥ ratToFinite t ∈ lattice ι 1 ↔ ratToFinite t ∈ lattice ι 1 := by
    rw [Units.val_mul, ← mulVec_mulVec, show (finiteGL (ratGL γ)).1 *ᵥ ratToFinite t = ratToFinite (γ.1 *ᵥ t) from
      funext fun i => ((algebraMap ℚ 𝔸f).map_mulVec γ.1 t i).symm, ← mem, b.mem_submodule_iff', ratToFinite_mem_lattice, Classical.skolem]
    refine exists_congr fun c => ?_
    simp only [← Int.cast_smul_eq_zsmul ℚ, ← e, (mulVec_injective_of_isUnit γ.isUnit).eq_iff, one_mul]
    exact eq_comm.trans funext_iff
  use γ
  generalize k * finiteGL (ratGL γ) = A at key
  have single (j : ι) : Pi.single j 1 ∈ lattice ι 1 := (AddSubgroup.single_mem_pi _ _).2 (by simp)
  have a (i j) : A.1 i j ∈ Zhat := by
    have := key (Pi.single j 1)
    rw [show ratToFinite (Pi.single j 1) = Pi.single j 1 by ext; simp [Pi.single_apply]] at this
    simpa using mem_lattice_one.1 (this.2 (single j)) i
  refine mem_integralGL.2 ⟨a, fun i j => ?_⟩
  obtain ⟨t, m⟩ := exists_sub_mem_lattice one_ne_zero (A⁻¹.1 *ᵥ Pi.single j 1)
  have := sub_mem (single j) (mulVec_mem_of_integral a m)
  rw [mulVec_sub, mulVec_mulVec, A.mul_inv, one_mulVec, sub_sub_cancel, key] at this
  simpa using mem_lattice_one.1 (add_mem m this) i

theorem exists_joinGL_mul (g : GL ι 𝔸) : ∃ h γ, ∃ k ∈ integralGL ι, g = joinGL h k * ratGL γ :=
  have ⟨γ, m⟩ := exists_mul_mem_integralGL (finiteGL g)
  ⟨realGL (g * ratGL γ), γ⁻¹, _, m, eq_of_realGL_eq_of_finiteGL_eq (by simp) (by simp)⟩

def idele (t : ℝˣ) (q : ℚˣ) : 𝔸ˣ := MulEquiv.prodUnits.symm (t, Units.map (algebraMap ℚ 𝔸f).toMonoidHom q)

@[simp] theorem val_idele (t q) : (idele t q).1 = (t.1, algebraMap ℚ 𝔸f q.1) := rfl
@[simp] theorem idele_inv (t q) : (idele t q)⁻¹ = idele t⁻¹ q⁻¹ := rfl

theorem idele_smul (t q) {ι : Type} (x : ι → 𝔸) : (idele t q).1 • x = 𝔸.vec (t.1 • real x) (q.1 • finite x) :=
  ext_parts rfl (funext fun _ => (Algebra.smul_def ..).symm)

theorem inorm_pos (a : 𝔸ˣ) : 0 < inorm a := GaussianFoundations.Ideles.inorm_pos _

@[fun_prop] theorem continuous_inorm : Continuous inorm := GaussianFoundations.Ideles.continuous_inorm.comp (Units.continuous_map continuous_toAdele)

theorem inorm_of_rat {a : 𝔸ˣ} (q : ℚˣ) (h : a.1 = algebraMap ℚ 𝔸 q) : inorm a = 1 :=
  (congrArg GaussianFoundations.Ideles.inorm (Units.ext ((congrArg toAdele h).trans (toAdele_algebraMap q)))).trans (GaussianFoundations.Ideles.inorm_diag q)

theorem inorm_of_unit {a : 𝔸ˣ} (p : a.1.2 ∈ Zhat) (q : a⁻¹.1.2 ∈ Zhat) : inorm a = |a.1.1| := by
  refine (GaussianFoundations.Ideles.inorm_eq _).trans ?_
  change NumberField.mixedEmbedding.norm (GaussianFoundations.Ideles.arch (toAdele a.1)) * ∏ᶠ v, ‖GaussianFoundations.Ideles.ev v (toAdele a.1)‖ = _
  rw [arch_toAdele, Algebra.algebraMap_eq_smul_one, NumberField.mixedEmbedding.norm_smul, finprod_eq_one_of_forall_eq_one fun v => ?_]
  · simp
  · have := congr(‖GaussianFoundations.Ideles.ev v (toAdele $a.mul_inv)‖)
    simp only [_root_.map_mul, _root_.map_one, norm_mul, norm_one] at this
    exact le_antisymm (toAdele_mem_integral.2 p v) (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (toAdele_mem_integral.2 q v)))

theorem inorm_idele (t q) : inorm (idele t q) = |t.1| / |(q.1 : ℝ)| := by
  let r := Units.map (algebraMap ℚ ℝ).toMonoidHom q
  rw [show idele t q = idele (t / r) 1 * idele r q by ext <;> simp, _root_.map_mul, inorm_of_rat (a := idele r q) q rfl, inorm_of_unit (by simp) (by simp)]
  simp [r, abs_div]

theorem absDet_pos (g : GL ι 𝔸) : 0 < absDet g := inorm_pos _
@[simp] theorem absDet_rationalGL (γ : GL ι ℚ) : absDet (ratGL γ) = 1 := inorm_of_rat (GeneralLinearGroup.det γ) ((algebraMap ℚ 𝔸).map_det γ.1).symm

theorem absDet_scalar (a : 𝔸ˣ) : absDet (GeneralLinearGroup.scalar ι a) = inorm a ^ Fintype.card ι := by
  rw [absDet, MonoidHom.comp_apply, GeneralLinearGroup.det_scalar, _root_.map_pow]

theorem absDet_joinGL (g : GL ι ℝ) {k} (h : k ∈ integralGL ι) : absDet (joinGL g k) = |g.1.det| := by
  have (g : GL ι ℝ) {k} (h : k ∈ integralGL ι) : (joinGL g k).1.det.2 ∈ Zhat := by
    obtain ⟨k, rfl⟩ := h
    convert k.1.det.2
    exact ((RingHom.snd ℝ 𝔸f).map_det _).trans (Zhat.subtype.map_det _).symm
  exact (inorm_of_unit (a := GeneralLinearGroup.det (joinGL g k)) (this g h) (this g⁻¹ (inv_mem h))).trans (congrArg abs ((RingHom.fst ℝ 𝔸f).map_det _))

@[fun_prop] theorem continuous_absDet : Continuous (absDet (ι := ι)) := continuous_inorm.comp GeneralLinearGroup.continuous_det

def mulEquiv (g : GL ι 𝔸) : (ι → 𝔸) ≃ₜ+ (ι → 𝔸) where
  toFun := (g.1 *ᵥ ·)
  invFun := (g⁻¹.1 *ᵥ ·)
  left_inv x := by simp only [mulVec_mulVec, g.inv_mul, one_mulVec]
  right_inv x := by simp only [mulVec_mulVec, g.mul_inv, one_mulVec]
  map_add' := mulVec_add _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem measurableEmbedding_mulVec (g : GL ι 𝔸) : MeasurableEmbedding (g.1 *ᵥ ·) := (mulEquiv g).toHomeomorph.measurableEmbedding

theorem map_mulVec_volume (g : GL ι 𝔸) : volume.map (g.1 *ᵥ ·) = ENNReal.ofReal (absDet g)⁻¹ • volume := by
  have key (g : GL ι 𝔸) : MeasurePreserving (g.1 *ᵥ ·) volume (volume ((g.1 *ᵥ ·) ⁻¹' tile ι) • volume) := by
    refine ⟨(measurableEmbedding_mulVec g).measurable, ?_⟩
    have e : volume.map (g.1 *ᵥ ·) = _ := Measure.isAddLeftInvariant_eq_smul (volume.map (mulEquiv g)) volume
    rw [← (measurableEmbedding_mulVec g).map_apply, e]; simp
  obtain ⟨h, γ, k, m, rfl⟩ := exists_joinGL_mul g
  have a := key (ratGL γ)
  rw [volume_eq_one (measurableSet_tile.preimage a.measurable) fun x => by
    simpa only [mem_preimage, mulVec_add, rationalGL_mulVec] using (Function.Bijective.existsUnique_iff
      ⟨mulVec_injective_of_isUnit γ.isUnit, mulVec_surjective_iff_isUnit.2 γ.isUnit⟩).1 (existsUnique_mem_tile ((ratGL γ).1 *ᵥ x)), one_smul] at a
  have b := ((key (joinGL h k)).comp a).map_eq
  simp only [Function.comp_def, mulVec_mulVec] at b
  rw [Units.val_mul, b, _root_.map_mul, absDet_rationalGL, absDet_joinGL h m, mul_one, show ((joinGL h k).1 *ᵥ ·) ⁻¹' tile ι =
      MeasurableEquiv.arrowProdEquivProdArrow ℝ 𝔸f ι ⁻¹' (toLin' h.1 ⁻¹' univ.pi fun _ => Ico 0 1) ×ˢ (lattice ι 1 : Set (ι → 𝔸f)) from Set.ext fun x => by
    rw [mem_preimage, joinGL_mulVec]
    exact forall₂_and.trans (and_congr_right' (Iff.trans (by simp [mem_lattice_one]) (integralGL_mem_iff m (y := finite x)))),
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ 𝔸f ι).measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_preimage_linearMap _ (by simpa using h.det_ne_zero), lattice, AddSubgroup.coe_pi, volume_pi_pi, volume_pi_pi, volume_multiples one_ne_zero]
  simp

theorem integral_mulVec (g : GL ι 𝔸) (f : (ι → 𝔸) → E) : ∫ x, f (g.1 *ᵥ x) = (absDet g)⁻¹ • ∫ x, f x := by
  rw [← (measurableEmbedding_mulVec g).integral_map, map_mulVec_volume, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 (absDet_pos g)).le]

theorem lintegral_mulVec (g : GL ι 𝔸) (f : (ι → 𝔸) → ENNReal) : ∫⁻ x, f (g.1 *ᵥ x) = .ofReal (absDet g)⁻¹ * ∫⁻ x, f x := by
  rw [← (measurableEmbedding_mulVec g).lintegral_map, map_mulVec_volume, lintegral_smul_measure]; rfl

theorem scalar_mulVec (a : 𝔸ˣ) (x : ι → 𝔸) : (GeneralLinearGroup.scalar ι a).1 *ᵥ x = a.1 • x := funext fun _ => mulVec_diagonal ..

omit [DecidableEq ι] in
theorem integral_idele_smul (a : 𝔸ˣ) (f : (ι → 𝔸) → E) : ∫ x, f (a.1 • x) = (inorm a ^ Fintype.card ι)⁻¹ • ∫ x, f x := by
  classical
  simpa only [scalar_mulVec, absDet_scalar] using integral_mulVec (GeneralLinearGroup.scalar ι a) f

omit [DecidableEq ι] in
theorem integral_rat_smul {q : ℚ} (n : q ≠ 0) (f : (ι → 𝔸) → E) : ∫ x, f (q • x) = ∫ x, f x := by
  have := integral_idele_smul (Units.map (algebraMap ℚ 𝔸).toMonoidHom (.mk0 q n)) f
  rw [inorm_of_rat (.mk0 q n) rfl, one_pow, _root_.inv_one, one_smul] at this
  simpa only [← algebraMap_smul 𝔸 q] using! this

end Grand.𝔸
