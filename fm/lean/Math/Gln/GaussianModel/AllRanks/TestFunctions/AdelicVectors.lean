import Gln.GaussianModel.AllRanks.TestFunctions.Adeles

noncomputable section

namespace Grand

open MeasureTheory Filter Topology Set
open scoped FourierTransform

abbrev Euc (ι : Type) := EuclideanSpace ℝ ι

namespace 𝔸

variable {ι : Type} {q r : ℚ} {N M : ℕ} {x x' : ι → 𝔸} {y z : ι → 𝔸f}

def real : (ι → 𝔸) →ₗ[ℚ] Euc ι := ⟨⟨fun x => WithLp.toLp 2 fun i => (x i).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def finite : (ι → 𝔸) →ₗ[ℚ] ι → 𝔸f := ⟨⟨fun x i => (x i).2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def vec (u : Euc ι) (y : ι → 𝔸f) : ι → 𝔸 := fun i => (u i, y i)

def rat : (ι → ℚ) →ₗ[ℚ] ι → 𝔸 := (Algebra.linearMap ℚ 𝔸).compLeft ι

def ratToFinite : (ι → ℚ) →ₗ[ℚ] ι → 𝔸f := (Algebra.linearMap ℚ 𝔸f).compLeft ι

@[simp] theorem real_apply (x : ι → 𝔸) (i) : real x i = (x i).1 := rfl
@[simp] theorem finite_apply (x : ι → 𝔸) (i) : finite x i = (x i).2 := rfl
@[simp] theorem vec_apply (u : Euc ι) (y i) : vec u y i = (u i, y i) := rfl
@[simp] theorem rat_apply (t : ι → ℚ) (i) : rat t i = algebraMap ℚ 𝔸 (t i) := rfl
@[simp] theorem ratToFinite_apply (t : ι → ℚ) (i) : ratToFinite t i = algebraMap ℚ 𝔸f (t i) := rfl
@[simp] theorem real_vec (u : Euc ι) (y) : real (vec u y) = u := rfl
@[simp] theorem finite_vec (u : Euc ι) (y) : finite (vec u y) = y := rfl
@[simp] theorem vec_real_finite (x : ι → 𝔸) : vec (real x) (finite x) = x := rfl
@[simp] theorem finite_rat (t : ι → ℚ) : finite (rat t) = ratToFinite t := rfl
@[simp] theorem vec_zero : vec (0 : Euc ι) 0 = 0 := rfl

theorem real_rat (t : ι → ℚ) : real (rat t) = WithLp.toLp 2 fun i => (t i : ℝ) := rfl
theorem vec_add (u v : Euc ι) (y z) : vec (u + v) (y + z) = vec u y + vec v z := rfl
theorem vec_sub (u v : Euc ι) (y z) : vec (u - v) (y - z) = vec u y - vec v z := rfl
theorem vec_neg (u : Euc ι) (y) : vec (-u) (-y) = -vec u y := rfl
theorem vec_smul (q : ℚ) (u : Euc ι) (y) : vec (q • u) (q • y) = q • vec u y := rfl
theorem real_smul (a : 𝔸) (x : ι → 𝔸) : real (a • x) = a.1 • real x := rfl
theorem finite_smul (a : 𝔸) (x : ι → 𝔸) : finite (a • x) = a.2 • finite x := rfl
theorem ext_parts (a : real x = real x') (b : finite x = finite x') : x = x' := by rw [← vec_real_finite x, a, b]; rfl
theorem ratToFinite_injective : Function.Injective (ratToFinite (ι := ι)) := (algebraMap ℚ 𝔸f).injective.comp_left
theorem rat_injective : Function.Injective (rat (ι := ι)) := (algebraMap ℚ 𝔸).injective.comp_left
theorem denseRange_ratToFinite : DenseRange (ratToFinite (ι := ι)) := .piMap fun _ => denseRange_algebraMap

@[fun_prop] theorem continuous_real : Continuous (real (ι := ι)) := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
@[fun_prop] theorem continuous_finite : Continuous (finite (ι := ι)) := continuous_pi fun i => (continuous_apply i).snd

@[fun_prop] theorem continuous_vec {X : Type*} [TopologicalSpace X] {f : X → Euc ι} {g : X → ι → 𝔸f} (a : Continuous f) (b : Continuous g) :
    Continuous fun t => vec (f t) (g t) := by unfold vec; fun_prop

variable (ι) in
def split : Euc ι × (ι → 𝔸f) ≃ₜ (ι → 𝔸) := ⟨⟨fun p => vec p.1 p.2, fun x => (real x, finite x), fun _ => rfl, fun _ => rfl⟩,
  continuous_vec continuous_fst continuous_snd, continuous_real.prodMk continuous_finite⟩

variable (ι) in
def lattice (q : ℚ) : AddSubgroup (ι → 𝔸f) := .pi univ fun _ => multiples q

theorem mem_lattice : y ∈ lattice ι q ↔ ∀ i, y i ∈ multiples q := mem_univ_pi
theorem mem_lattice_one : y ∈ lattice ι 1 ↔ ∀ i, y i ∈ Zhat := by simp [mem_lattice]
theorem lattice_le (m : ℤ) (h : q * m = r) : lattice ι r ≤ lattice ι q := fun _ a i b => multiples_le m h (a i b)
theorem lattice_le_of_dvd (h : N ∣ M) : lattice ι M ≤ lattice ι N := fun _ a i b => multiples_le_of_dvd h (a i b)
theorem lattice_inv_le (h : N ∣ M) (m : M ≠ 0) : lattice ι (N : ℚ)⁻¹ ≤ lattice ι (M : ℚ)⁻¹ := fun _ a i b => multiples_inv_le h m (a i b)
theorem lattice_le_one : lattice ι N ≤ lattice ι 1 := lattice_le N (by simp)
theorem one_le_lattice (n : N ≠ 0) : lattice ι 1 ≤ lattice ι (N : ℚ)⁻¹ := lattice_le N (by simp [n])
theorem smul_mem_lattice (q : ℚ) (h : y ∈ lattice ι r) : q • y ∈ lattice ι (q * r) := fun i b => smul_mem_multiples q (h i b)
theorem smul_mem_lattice_iff (h : q ≠ 0) : q • y ∈ lattice ι r ↔ y ∈ lattice ι (q⁻¹ * r) := forall₂_congr fun _ _ => smul_mem_multiples_iff h

theorem ratToFinite_mem_lattice {t : ι → ℚ} : ratToFinite t ∈ lattice ι q ↔ ∀ i, ∃ m : ℤ, q * m = t i :=
  mem_lattice.trans (forall_congr' fun _ => algebraMap_mem_multiples)

theorem exists_sub_mem_lattice (h : q ≠ 0) (y : ι → 𝔸f) : ∃ t, y - ratToFinite t ∈ lattice ι q := by
  choose t m using fun i => exists_sub_mem_multiples h (y i)
  exact ⟨t, mem_lattice.2 m⟩

theorem isCompact_lattice : IsCompact (lattice ι q : Set (ι → 𝔸f)) := isCompact_univ_pi fun _ => isCompact_multiples

def _root_.Grand.Test.cellPoint (d : ℚ) {M : ℕ} (t : ι → ZMod M) : ι → 𝔸f := ratToFinite fun i => d * (t i).val

open Test (cellPoint)

theorem cellPoint_mem (t : ι → ZMod M) : cellPoint q t ∈ lattice ι q := ratToFinite_mem_lattice.2 fun i => ⟨(t i).val, rfl⟩

theorem existsUnique_cellPoint (n : q ≠ 0) (h : y ∈ lattice ι q) (M : ℕ) [NeZero M] : ∃! t : ι → ZMod M, y - cellPoint q t ∈ lattice ι (q * M) := by
  choose t a b using fun i => existsUnique_residue n (mem_lattice.1 h i) M
  exact ⟨t, mem_lattice.2 a, fun s m => funext fun i => b i _ (mem_lattice.1 m i)⟩

theorem mem_of_cellPoint {t : ι → ZMod M} (h : y - cellPoint q t ∈ lattice ι (q * M)) : y ∈ lattice ι q := by
  simpa using add_mem (lattice_le (q := q) M (by simp) h) (cellPoint_mem t)

theorem cellPoint_sub_mem (n : q ≠ 0) [NeZero M] {s t : ι → ZMod M} : cellPoint q s - cellPoint q t ∈ lattice ι (q * M) ↔ s = t :=
  ⟨(existsUnique_cellPoint n (cellPoint_mem s) M).unique (by simp), by simp +contextual⟩

variable [Fintype ι]

theorem isOpen_lattice (h : q ≠ 0) : IsOpen (lattice ι q : Set (ι → 𝔸f)) := isOpen_set_pi finite_univ fun _ _ => isOpen_multiples h

theorem eventually_subset_lattice {K : Set (ι → 𝔸f)} (c : IsCompact K) : ∀ᶠ N : ℕ in divisible, ∀ y ∈ K, y ∈ lattice ι (N : ℚ)⁻¹ :=
  (eventually_all.2 fun i => eventually_subset_multiples (c.image (continuous_apply i))).mono fun _ h y m i _ => h i _ ⟨y, m, rfl⟩

theorem eventually_mem_lattice (y : ι → 𝔸f) : ∀ᶠ N : ℕ in divisible, y ∈ lattice ι (N : ℚ)⁻¹ := by
  simpa using eventually_subset_lattice (isCompact_singleton (x := y))

theorem eventually_lattice_subset {U : Set (ι → 𝔸f)} (h : U ∈ 𝓝 0) : ∀ᶠ N : ℕ in divisible, ∀ y ∈ lattice ι N, y ∈ U := by
  rw [nhds_pi] at h
  obtain ⟨I, -, V, m, s⟩ := Filter.mem_pi.1 h
  have (i : ι) : ∀ᶠ N : ℕ in divisible, ∀ y ∈ multiples N, y ∈ V i :=
    have ⟨N, n, h⟩ := hasBasis_multiples.mem_iff.1 (m i)
    ⟨N, n, fun _ _ d _ a => h (multiples_le_of_dvd d a)⟩
  exact (eventually_all.2 this).mono fun N h y a => s fun i _ => h i _ (mem_lattice.1 a i)

theorem dotProduct_eq (x x' : ι → 𝔸) : x ⬝ᵥ x' = (inner ℝ (real x) (real x'), finite x ⬝ᵥ finite x') := by
  ext <;> simp [dotProduct, Prod.fst_sum, Prod.snd_sum, PiLp.inner_apply, mul_comm]

theorem psi_dotProduct (x x' : ι → 𝔸) : psi (x ⬝ᵥ x') = 𝐞 (inner ℝ (real x) (real x')) * psi (0, finite x ⬝ᵥ finite x') := by
  rw [dotProduct_eq, psi_pair]

@[simp] theorem psi_rat (s t : ι → ℚ) : psi (rat s ⬝ᵥ rat t) = 1 := (congrArg psi ((algebraMap ℚ 𝔸).map_dotProduct s t)).symm.trans (psi_algebraMap _)

theorem dotProduct_mem (a : y ∈ lattice ι q) (b : z ∈ lattice ι r) : y ⬝ᵥ z ∈ multiples (q * r) :=
  sum_mem fun i _ => mul_mem_multiples (mem_lattice.1 a i) (mem_lattice.1 b i)

theorem mem_lattice_inv (n : q ≠ 0) : z ∈ lattice ι q⁻¹ ↔ ∀ y ∈ lattice ι q, psi (0, z ⬝ᵥ y) = 1 := by
  classical
  simp only [psi_finite_eq_one]
  refine ⟨fun a y b => by simpa [n] using dotProduct_mem a b, fun h => mem_lattice.2 fun i => ?_⟩
  have := h (Pi.single i (algebraMap ℚ _ q)) ((AddSubgroup.single_mem_pi _ _).2 fun _ => algebraMap_mem_multiples.2 ⟨1, by simp⟩)
  rwa [mem_multiples_iff (inv_ne_zero n), inv_inv, Algebra.smul_def, mul_comm, ← dotProduct_single]

instance : (volume : Measure (ι → 𝔸)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure 𝔸)
instance : (volume : Measure (ι → 𝔸f)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure 𝔸f)
instance borelSpace : BorelSpace (ι → 𝔸) := inferInstance
instance secondCountable : SecondCountableTopology (ι → 𝔸) := inferInstance
instance locallyCompact : LocallyCompactSpace (ι → 𝔸) := inferInstance
instance sigmaCompact : SigmaCompactSpace (ι → 𝔸) := inferInstance
instance metrizable : TopologicalSpace.MetrizableSpace (ι → 𝔸) := inferInstance
instance measurableAdd : MeasurableAdd₂ (ι → 𝔸) := inferInstance
instance sigmaFinite : SigmaFinite (volume : Measure (ι → 𝔸)) := inferInstance
instance regular : (volume : Measure (ι → 𝔸)).Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
instance isNegInvariant : (volume : Measure (ι → 𝔸)).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _

theorem measurePreserving_vec : MeasurePreserving fun p : Euc ι × (ι → 𝔸f) => vec p.1 p.2 :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℝ 𝔸f ι).symm.comp ((PiLp.volume_preserving_ofLp ι).prod (.id volume))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_vec (f : (ι → 𝔸) → E) : ∫ x, f x = ∫ p : Euc ι × (ι → 𝔸f), f (vec p.1 p.2) :=
  (measurePreserving_vec.integral_comp (split ι).measurableEmbedding f).symm

theorem integral_slices {f : (ι → 𝔸) → E} (i : Integrable f) : ∫ x, f x = ∫ y, ∫ u, f (vec u y) :=
  (integral_vec f).trans (integral_prod_symm _ (measurePreserving_vec.integrable_comp_of_integrable i))

theorem integral_parts {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (g : (ι → 𝔸f) → 𝕜) (f : Euc ι → E) :
    ∫ x, g (finite x) • f (real x) = (∫ y, g y) • ∫ u, f u := by
  rw [integral_vec, ← integral_prod_smul, ← integral_prod_swap]; rfl

theorem integrable_parts {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] {g : (ι → 𝔸f) → 𝕜} {f : Euc ι → E} (a : Integrable g) (b : Integrable f) :
    Integrable fun x => g (finite x) • f (real x) :=
  (measurePreserving_vec.integrable_comp_emb (split ι).measurableEmbedding).1 (a.smul_prod b).swap

theorem volume_lattice (h : q ≠ 0) : volume.real (lattice ι q : Set (ι → 𝔸f)) = (|(q : ℝ)| ^ Fintype.card ι)⁻¹ := by
  simp [Measure.real, lattice, AddSubgroup.coe_pi, volume_pi_pi, volume_multiples h]

open Classical in
theorem integral_lattice_psi (n : q ≠ 0) (z : ι → 𝔸f) :
    ∫ y in lattice ι q, (psi (0, z ⬝ᵥ y) : ℂ) = if z ∈ lattice ι q⁻¹ then ((|(q : ℝ)| ^ Fintype.card ι)⁻¹ : ℝ) else 0 := by
  split_ifs with h <;> rw [mem_lattice_inv n] at h
  · rw [setIntegral_congr_fun isCompact_lattice.measurableSet (g := fun _ => 1) fun y m => by simp [h y m], setIntegral_const, volume_lattice n]
    simp
  · obtain ⟨a, m, k⟩ := not_forall₂.1 h
    rw [← integral_indicator isCompact_lattice.measurableSet]
    refine eq_zero_of_mul_eq_self_left (b := (psi (0, z ⬝ᵥ a) : ℂ)) (fun e => k (Circle.ext e)) ?_
    rw [← integral_const_mul]
    refine .trans (integral_congr_ae (.of_forall fun y => ?_)) (integral_add_left_eq_self _ a)
    simp [indicator, add_mem_cancel_left m, ← coe_psi_add]

variable (ι) in
def tile : Set (ι → 𝔸) := univ.pi fun _ => Ico 0 1 ×ˢ (Zhat : Set 𝔸f)

theorem measurableSet_tile : MeasurableSet (tile ι) := .univ_pi fun _ => measurableSet_Ico.prod isOpen_Zhat.measurableSet
@[simp] theorem volume_tile : volume (tile ι) = 1 := by rw [tile, volume_pi_pi]; simp [Measure.volume_eq_prod]

omit [Fintype ι] in
theorem existsUnique_mem_tile (x : ι → 𝔸) : ∃! t, rat t + x ∈ tile ι := by
  have (a : 𝔸) : ∃! t, algebraMap ℚ 𝔸 t + a ∈ Ico 0 1 ×ˢ (Zhat : Set 𝔸f) := by
    obtain ⟨q, m⟩ := exists_sub_mem_Zhat a.2
    refine ⟨-q - ⌊a.1 - q⌋, ⟨?_, ?_⟩, fun t ⟨b, c⟩ => ?_⟩
    · constructor <;> simp <;> linarith [Int.floor_le (a.1 - q), Int.lt_floor_add_one (a.1 - q)]
    · convert! sub_mem m (intCast_mem Zhat ⌊a.1 - q⌋) using 1; simp; ring
    · obtain ⟨k, e⟩ := (algebraMap_mem_Zhat (q := -q - t)).1 (by convert sub_mem m c using 1; simp; ring)
      obtain rfl : t = -q - k := by linarith
      rw [(Int.floor_eq_iff (z := k)).2 (by simp at b; constructor <;> linarith [b.1, b.2])]
  choose t a b using this
  exact ⟨fun i => t (x i), fun i _ => a _, fun s m => funext fun i => b _ _ (m i trivial)⟩

instance : Countable (rat (ι := ι)).toAddMonoidHom.range := (rat (ι := ι)).toAddMonoidHom.rangeRestrict_surjective.countable

theorem isAddFundamentalDomain {s : Set (ι → 𝔸)} (m : MeasurableSet s) (h : ∀ x, ∃! t, rat t + x ∈ s) :
    IsAddFundamentalDomain (rat (ι := ι)).toAddMonoidHom.range s := .mk' m.nullMeasurableSet fun x =>
  have ⟨t, a, b⟩ := h x
  ⟨⟨_, t, rfl⟩, a, by rintro ⟨_, t', rfl⟩ c; obtain rfl := b t' c; rfl⟩

theorem volume_eq_one {s : Set (ι → 𝔸)} (m : MeasurableSet s) (h : ∀ x, ∃! t, rat t + x ∈ s) : volume s = 1 :=
  ((isAddFundamentalDomain m h).measure_eq (isAddFundamentalDomain measurableSet_tile existsUnique_mem_tile)).trans volume_tile

end 𝔸

end Grand
