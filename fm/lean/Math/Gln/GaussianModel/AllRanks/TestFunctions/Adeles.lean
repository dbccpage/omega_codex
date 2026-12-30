import Gln.GaussianModel.Foundations.Ideles.Volume

noncomputable section

namespace Grand

open NumberField IsDedekindDomain MeasureTheory Filter Topology Set ComplexConjugate
open scoped FourierTransform

structure 𝔸.Model where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra ℚ carrier]
  [top : TopologicalSpace carrier]
  topRing : IsTopologicalRing carrier
  equiv : carrier ≃+* FiniteAdeleRing (𝓞 ℚ) ℚ
  continuous : Continuous equiv
  continuous_symm : Continuous equiv.symm

def 𝔸.model : 𝔸.Model := Classical.choice ⟨⟨FiniteAdeleRing (𝓞 ℚ) ℚ, inferInstance, .refl _, continuous_id, continuous_id⟩⟩

def 𝔸f : Type := 𝔸.model.carrier

instance : CommRing 𝔸f := 𝔸.model.ring
instance : Algebra ℚ 𝔸f := 𝔸.model.algebra
instance : TopologicalSpace 𝔸f := 𝔸.model.top
instance : IsTopologicalRing 𝔸f := 𝔸.model.topRing
instance : MeasurableSpace 𝔸f := borel _
instance : BorelSpace 𝔸f := ⟨rfl⟩

abbrev 𝔸 := ℝ × 𝔸f

namespace 𝔸

def divisible : Filter ℕ where
  sets := {s | ∃ N ≠ 0, ∀ M ≠ 0, N ∣ M → M ∈ s}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨N, n, h⟩ l => ⟨N, n, fun M m d => l (h M m d)⟩
  inter_sets := fun ⟨N, n, h⟩ ⟨N', n', h'⟩ => ⟨N * N', mul_ne_zero n n', fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), h' M m (dvd_of_mul_left_dvd d)⟩⟩

theorem eventually_divisible {P : ℕ → Prop} : (∀ᶠ M in divisible, P M) ↔ ∃ N ≠ 0, ∀ M ≠ 0, N ∣ M → P M := Iff.rfl
theorem divisible_ne_zero : ∀ᶠ M in divisible, M ≠ 0 := ⟨1, one_ne_zero, fun _ m _ => m⟩
theorem divisible_dvd {N : ℕ} (n : N ≠ 0) : ∀ᶠ M in divisible, N ∣ M := ⟨N, n, fun _ _ d => d⟩
instance : divisible.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨N, n, h⟩ => ⟨N, h N n dvd_rfl⟩

def toFinite : 𝔸f ≃+* FiniteAdeleRing (𝓞 ℚ) ℚ := model.equiv

theorem continuous_toFinite : Continuous toFinite := model.continuous
theorem continuous_toFinite_symm : Continuous toFinite.symm := model.continuous_symm

def toMixed : ℝ ≃+* mixedEmbedding.mixedSpace ℚ := .ofBijective (algebraMap ℝ _) <|
  Algebra.finrank_eq_one_iff_bijective_algebraMap.1 ((mixedEmbedding.finrank ℚ).trans (Module.finrank_self ℚ))

def toAdele : 𝔸 ≃+* GaussianFoundations.Ideles.Adele ℚ := (toMixed.trans (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm).prodCongr toFinite

@[simp] theorem arch_toAdele (x : 𝔸) : GaussianFoundations.Ideles.arch (toAdele x) = algebraMap ℝ _ x.1 :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).apply_symm_apply _

open Classical in
theorem norm_arch_toAdele (x : 𝔸) : ‖GaussianFoundations.Ideles.arch (toAdele x)‖ = |x.1| := by
  refine eq_of_forall_ge_iff fun r => GaussianFoundations.Ideles.norm_le_iff_normAtPlace.trans ?_
  rw [arch_toAdele, Algebra.algebraMap_eq_smul_one]
  simp only [mixedEmbedding.normAtPlace_smul, map_one, mul_one, forall_const]

@[fun_prop] theorem continuous_toAdele : Continuous toAdele :=
  ((GaussianFoundations.Ideles.continuous_mixed_symm (K := ℚ)).comp (continuous_algebraMap ℝ _)).prodMap model.continuous

@[fun_prop] theorem continuous_toAdele_symm : Continuous toAdele.symm := by
  refine .prodMk (f := fun z => (toAdele.symm z).1) ?_ (continuous_toFinite_symm.comp continuous_snd)
  refine Continuous.congr (f := fun z => (GaussianFoundations.Ideles.arch z).1 ⟨_, Rat.isReal_infinitePlace⟩) (by fun_prop) fun z => ?_
  obtain ⟨x, rfl⟩ := toAdele.surjective z
  rw [arch_toAdele, toAdele.symm_apply_apply]; rfl

@[simp] theorem toAdele_algebraMap (q : ℚ) : toAdele (algebraMap ℚ 𝔸 q) = algebraMap ℚ _ q := toAdele.toRingHom.map_rat_algebraMap q

instance : T2Space 𝔸f := .of_injective_continuous (f := fun y => toAdele (0, y)) (toAdele.injective.comp (Prod.mk_right_injective _)) (by fun_prop)

def Zhat : Subring 𝔸f where
  carrier := {y | toAdele (0, y) ∈ GaussianFoundations.Ideles.integral ℚ}
  zero_mem' := ((GaussianFoundations.Ideles.integral ℚ).comap toAdele.toRingHom).zero_mem
  one_mem' := ((GaussianFoundations.Ideles.integral ℚ).comap toAdele.toRingHom).one_mem
  neg_mem' {y} := ((GaussianFoundations.Ideles.integral ℚ).comap toAdele.toRingHom).neg_mem (x := (0, y))
  add_mem' {y z} := ((GaussianFoundations.Ideles.integral ℚ).comap toAdele.toRingHom).add_mem (x := (0, y)) (y := (0, z))
  mul_mem' {y z} := ((GaussianFoundations.Ideles.integral ℚ).comap toAdele.toRingHom).mul_mem (x := (0, y)) (y := (0, z))

variable {q r : ℚ} {y z : 𝔸f} {x : 𝔸} {N M : ℕ}

@[simp] theorem toAdele_mem_integral : toAdele x ∈ GaussianFoundations.Ideles.integral ℚ ↔ x.2 ∈ Zhat := Iff.rfl

theorem isOpen_Zhat : IsOpen (Zhat : Set 𝔸f) := (GaussianFoundations.Ideles.isOpen_integral (K := ℚ)).preimage (f := fun y => toAdele (0, y)) (by fun_prop)

theorem isCompact_Zhat : IsCompact (Zhat : Set 𝔸f) :=
  ((GaussianFoundations.Ideles.isCompact_cube (K := ℚ) (r := 0)).image continuous_toAdele_symm.snd).of_isClosed_subset
    (Zhat.toAddSubgroup.isClosed_of_isOpen isOpen_Zhat) fun y h => ⟨toAdele (0, y), ⟨(norm_arch_toAdele _).trans_le (by simp), h⟩, by simp⟩

theorem algebraMap_mem_Zhat : algebraMap ℚ 𝔸f q ∈ Zhat ↔ ∃ m : ℤ, m = q := by
  refine ⟨fun h => ?_, by rintro ⟨m, rfl⟩; simp⟩
  have := (toAdele_mem_integral (x := algebraMap ℚ 𝔸 q)).2 h
  rw [toAdele_algebraMap] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 (GaussianFoundations.Ideles.isIntegral_iff.2 this)

theorem exists_sub_mem_Zhat (y : 𝔸f) : ∃ q : ℚ, y - algebraMap ℚ 𝔸f q ∈ Zhat := by
  obtain ⟨q, h⟩ := GaussianFoundations.Ideles.exists_add_integral (toAdele (0, y))
  rw [← toAdele_algebraMap, ← map_add, toAdele_mem_integral] at h
  exact ⟨-q, by simpa using h⟩

theorem exists_denominator (y : 𝔸f) : ∃ N : ℕ, N ≠ 0 ∧ N * y ∈ Zhat := by
  obtain ⟨N, n, h⟩ := GaussianFoundations.Ideles.exists_nat_mul_integral (toAdele (0, y))
  rw [← map_natCast toAdele, ← map_mul, toAdele_mem_integral] at h
  exact ⟨N, n, h⟩

instance : LocallyCompactSpace 𝔸f := isCompact_Zhat.locallyCompactSpace_of_mem_nhds_of_addGroup (isOpen_Zhat.mem_nhds (zero_mem Zhat))

instance : SecondCountableTopology 𝔸f :=
  have : SecondCountableTopology 𝔸 := (Homeomorph.mk toAdele.toEquiv continuous_toAdele continuous_toAdele_symm).secondCountableTopology
  (isEmbedding_prodMkRight (0 : ℝ)).secondCountableTopology

instance : CharZero 𝔸f := by
  have : Nontrivial 𝔸f := ⟨algebraMap ℚ _ 2⁻¹, 0, fun h => by
    obtain ⟨m, e⟩ := algebraMap_mem_Zhat.1 (h ▸ zero_mem Zhat)
    simpa using congrArg Rat.den e⟩
  exact algebraRat.charZero _

instance : ContinuousConstSMul ℚ 𝔸f := ⟨fun q => by simp only [Algebra.smul_def]; fun_prop⟩

def multiples (q : ℚ) : AddSubgroup 𝔸f := Zhat.toAddSubgroup.map (DistribSMul.toAddMonoidHom 𝔸f q)

theorem mem_multiples : y ∈ multiples q ↔ ∃ z ∈ Zhat, q • z = y := Iff.rfl
theorem mem_multiples_iff (h : q ≠ 0) : y ∈ multiples q ↔ q⁻¹ • y ∈ Zhat := by simp [mem_multiples, ← eq_inv_smul_iff₀ h]
@[simp] theorem mem_multiples_one : y ∈ multiples 1 ↔ y ∈ Zhat := by simp [mem_multiples]
theorem mem_multiples_inv (n : N ≠ 0) : y ∈ multiples (N : ℚ)⁻¹ ↔ N * y ∈ Zhat := by simp [mem_multiples_iff, n, Algebra.smul_def]

theorem algebraMap_mem_multiples : algebraMap ℚ 𝔸f r ∈ multiples q ↔ ∃ m : ℤ, q * m = r := by
  obtain rfl | h := eq_or_ne q 0
  · simp [mem_multiples, eq_comm (a := (0 : 𝔸f)), eq_comm (a := (0 : ℚ)), show ∃ z, z ∈ Zhat from ⟨0, zero_mem _⟩]
  · simp only [mem_multiples_iff h, Algebra.smul_def, ← map_mul, algebraMap_mem_Zhat, eq_inv_mul_iff_mul_eq₀ h]

theorem mul_mem_multiples (a : y ∈ multiples q) (b : z ∈ multiples r) : y * z ∈ multiples (q * r) := by
  obtain ⟨y, c, rfl⟩ := mem_multiples.1 a
  obtain ⟨z, d, rfl⟩ := mem_multiples.1 b
  exact mem_multiples.2 ⟨y * z, mul_mem c d, (smul_mul_smul_comm ..).symm⟩

theorem smul_mem_multiples (q : ℚ) (h : y ∈ multiples r) : q • y ∈ multiples (q * r) := by
  rw [Algebra.smul_def]; exact mul_mem_multiples (algebraMap_mem_multiples.2 ⟨1, by simp⟩) h

theorem smul_mem_multiples_iff (h : q ≠ 0) : q • y ∈ multiples r ↔ y ∈ multiples (q⁻¹ * r) :=
  ⟨fun m => by simpa [h] using smul_mem_multiples q⁻¹ m, fun m => by simpa [h] using smul_mem_multiples q m⟩

theorem multiples_le (m : ℤ) (h : q * m = r) : multiples r ≤ multiples q := fun y a => by
  obtain ⟨y, b, rfl⟩ := mem_multiples.1 a
  exact mem_multiples.2 ⟨m • y, zsmul_mem b m, by rw [← h, mul_smul, Int.cast_smul_eq_zsmul]⟩

theorem multiples_le_of_dvd (h : N ∣ M) : multiples M ≤ multiples N := h.elim fun c e => multiples_le c (by simp [e])

theorem multiples_inv_le (h : N ∣ M) (m : M ≠ 0) : multiples (N : ℚ)⁻¹ ≤ multiples (M : ℚ)⁻¹ := by
  obtain ⟨c, rfl⟩ := h
  have : (c : ℚ) ≠ 0 := mod_cast right_ne_zero_of_mul m
  exact multiples_le c (by push_cast; field_simp)

theorem mem_Zhat_of_multiples (h : y ∈ multiples N) : y ∈ Zhat := mem_multiples_one.1 (multiples_le N (by simp) h)

theorem isOpen_multiples (h : q ≠ 0) : IsOpen (multiples q : Set 𝔸f) := by
  convert isOpen_Zhat.preimage (continuous_const_smul q⁻¹); ext; exact mem_multiples_iff h

theorem isCompact_multiples : IsCompact (multiples q : Set 𝔸f) := isCompact_Zhat.image (continuous_const_smul q)

theorem eventually_mem_multiples (y : 𝔸f) : ∀ᶠ N : ℕ in divisible, y ∈ multiples (N : ℚ)⁻¹ :=
  have ⟨N, n, h⟩ := exists_denominator y
  ⟨N, n, fun _ m d => multiples_inv_le d m ((mem_multiples_inv n).2 h)⟩

theorem eventually_subset_multiples {K : Set 𝔸f} (c : IsCompact K) : ∀ᶠ N : ℕ in divisible, ∀ y ∈ K, y ∈ multiples (N : ℚ)⁻¹ := by
  refine c.induction_on (by simp) (fun s t l h => h.mono fun N h y m => h y (l m))
    (fun s t a b => (a.and b).mono fun N h y m => m.elim (h.1 y) (h.2 y)) fun y _ => ?_
  obtain ⟨N, n, h⟩ := eventually_mem_multiples y
  exact ⟨_, nhdsWithin_le_nhds ((isOpen_multiples (by simpa)).mem_nhds (h N n dvd_rfl)), N, n, fun M m d => multiples_inv_le d m⟩

theorem toAdele_mem_multiples (n : N ≠ 0) : toAdele x ∈ GaussianFoundations.Ideles.multiples ℚ N ↔ x.2 ∈ multiples N := by
  obtain ⟨x, rfl⟩ : ∃ x', (N : ℚ) • x' = x := ⟨(N : ℚ)⁻¹ • x, by simp [n]⟩
  rw [mem_multiples_iff (by simpa), Prod.smul_snd, inv_smul_smul₀ (by simpa), ← toAdele_mem_integral, Nat.cast_smul_eq_nsmul]
  refine forall_congr' fun v => ?_
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, norm_mul, mul_le_iff_le_one_right (norm_pos_iff.2 (mod_cast n))]

theorem hasBasis_multiples : (𝓝 (0 : 𝔸f)).HasBasis (· ≠ 0) fun N : ℕ => (multiples N : Set 𝔸f) := by
  refine ⟨fun U => ⟨fun h => ?_, fun ⟨N, n, h⟩ => mem_of_superset ((isOpen_multiples (by simpa)).mem_nhds (zero_mem _)) h⟩⟩
  obtain ⟨N, n, s⟩ := GaussianFoundations.Ideles.exists_small_subset (continuous_toAdele_symm.snd.tendsto' 0 0 (by simp) h)
  exact ⟨N, n, fun y m => by simpa using @s (toAdele (0, y)) ⟨(norm_arch_toAdele _).trans_le (by simp), (toAdele_mem_multiples n).2 m⟩⟩

theorem eq_zero_of_multiples (h : ∀ N : ℕ, N ≠ 0 → y ∈ multiples N) : y = 0 :=
  (pure_le_nhds_iff (a := y)).1 (hasBasis_multiples.ge_iff.2 h)

theorem exists_sub_mem_multiples (h : q ≠ 0) (y : 𝔸f) : ∃ r : ℚ, y - algebraMap ℚ 𝔸f r ∈ multiples q := by
  obtain ⟨r, m⟩ := exists_sub_mem_Zhat (q⁻¹ • y)
  exact ⟨q * r, mem_multiples.2 ⟨_, m, by rw [smul_sub, smul_inv_smul₀ h, map_mul, Algebra.smul_def]⟩⟩

theorem denseRange_algebraMap : DenseRange (algebraMap ℚ 𝔸f) := fun y => mem_closure_iff_nhds.2 fun U u => by
  obtain ⟨N, n, s⟩ := hasBasis_multiples.mem_iff.1 ((continuous_sub_left y).tendsto' 0 y (by simp) u)
  obtain ⟨r, m⟩ := exists_sub_mem_multiples (q := N) (by simpa) y
  exact ⟨_, s m, r, by simp⟩

theorem exists_int_sub_mem (h : y ∈ multiples q) (n : N ≠ 0) : ∃ m : ℤ, y - algebraMap ℚ 𝔸f (q * m) ∈ multiples (q * N) := by
  obtain ⟨y, a, rfl⟩ := mem_multiples.1 h
  obtain ⟨r, b⟩ := exists_sub_mem_multiples (q := N) (by simpa) y
  obtain ⟨m, rfl⟩ := (algebraMap_mem_Zhat (q := r)).1 (by simpa using sub_mem a (mem_Zhat_of_multiples b))
  exact ⟨m, by simpa [Algebra.smul_def, mul_sub] using smul_mem_multiples q b⟩

theorem int_sub_mem_iff (h : q ≠ 0) {a b : ℤ} : algebraMap ℚ 𝔸f (q * a) - algebraMap ℚ 𝔸f (q * b) ∈ multiples (q * N) ↔ (b : ZMod N) = a := by
  rw [← map_sub, algebraMap_mem_multiples, ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub]
  exact exists_congr fun m => by rw [mul_assoc, mul_right_inj' h, eq_comm]; norm_cast

theorem existsUnique_residue (n : q ≠ 0) (h : y ∈ multiples q) (N : ℕ) [NeZero N] :
    ∃! t : ZMod N, y - algebraMap ℚ 𝔸f (q * t.val) ∈ multiples (q * N) := by
  obtain ⟨m, a⟩ := exists_int_sub_mem h (NeZero.ne N)
  have (t : ZMod N) : y - algebraMap ℚ 𝔸f (q * t.val) ∈ multiples (q * N) ↔ t = m := by
    rw [← sub_add_sub_cancel y (algebraMap ℚ 𝔸f (q * m)), add_mem_cancel_left a, ← Int.cast_natCast t.val, int_sub_mem_iff n]; simp
  simp only [this, existsUnique_eq]

instance : MeasureSpace 𝔸f := ⟨Measure.addHaarMeasure ⟨⟨Zhat, isCompact_Zhat⟩, 0, by simp [isOpen_Zhat.interior_eq]⟩⟩
instance : (volume : Measure 𝔸f).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _
instance instIsAddHaarMeasureVolume : (volume : Measure 𝔸).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

@[simp] theorem volume_Zhat : volume (Zhat : Set 𝔸f) = 1 := Measure.addHaarMeasure_self

theorem volume_multiples_mul (h : q ≠ 0) (N : ℕ) [NeZero N] : volume (multiples q : Set 𝔸f) = N * volume (multiples (q * N) : Set 𝔸f) := by
  let S (t : ZMod N) : Set 𝔸f := (· - algebraMap ℚ 𝔸f (q * t.val)) ⁻¹' multiples (q * N)
  have sub {t y} (m : y ∈ S t) : y ∈ multiples q := by
    simpa only [Int.cast_natCast, sub_add_cancel] using add_mem (multiples_le (q := q) N (by simp) m) (algebraMap_mem_multiples.2 ⟨t.val, rfl⟩)
  rw [show (multiples q : Set 𝔸f) = ⋃ t, S t from
    Subset.antisymm (fun y m => mem_iUnion.2 (existsUnique_residue h m N).exists) (iUnion_subset fun _ _ => sub),
    measure_iUnion (fun s t n => disjoint_left.2 fun y a b => n ((existsUnique_residue h (sub a) N).unique a b))
      fun t => isCompact_multiples.measurableSet.preimage (by fun_prop)]
  simp only [S, sub_eq_add_neg, measure_preimage_add_right]; simp

theorem volume_multiples (h : q ≠ 0) : volume (multiples q : Set 𝔸f) = .ofReal |(q : ℝ)|⁻¹ := by
  have : NeZero q.num.natAbs := ⟨by simpa⟩
  have : NeZero q.den := ⟨q.den_nz⟩
  have e : multiples (q * q.den) = multiples (1 * q.num.natAbs) := by
    rw [Rat.mul_den_eq_num, one_mul]
    exact le_antisymm (multiples_le q.num.sign (by rw [mul_comm, ← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs])) (multiples_le q.num.sign (by norm_cast; simp))
  have a := congrArg ENNReal.toReal (volume_multiples_mul one_ne_zero q.num.natAbs)
  rw [show (multiples 1 : Set 𝔸f) = Zhat by ext; simp, volume_Zhat, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at a
  rw [← ENNReal.ofReal_toReal (isCompact_multiples (q := q)).measure_ne_top, volume_multiples_mul h q.den, e, ENNReal.toReal_mul,
    eq_inv_of_mul_eq_one_right a.symm, Rat.cast_def q]
  simp [div_eq_mul_inv]

theorem exists_psi : ∃ ψ : AddChar 𝔸 Circle, ∀ (x : 𝔸) (q : ℚ), x.2 - algebraMap ℚ 𝔸f q ∈ Zhat → ψ x = 𝐞 (x.1 - q) := by
  choose f h using exists_sub_mem_Zhat
  have k (x : 𝔸) (q : ℚ) (m : x.2 - algebraMap ℚ 𝔸f q ∈ Zhat) : 𝐞 (x.1 - f x.2) = 𝐞 (x.1 - q) := by
    obtain ⟨a, e⟩ := (algebraMap_mem_Zhat (q := q - f x.2)).1 (by simpa using sub_mem (h x.2) m)
    have e : (a : ℝ) = q - f x.2 := mod_cast congrArg ((↑) : ℚ → ℝ) e
    exact Circle.exp_eq_exp.2 ⟨a, by rw [e]; ring⟩
  refine ⟨⟨fun x => 𝐞 (x.1 - f x.2), (k 0 0 (by simp)).trans (by simp), fun a b => ?_⟩, k⟩
  rw [k (a + b) (f a.2 + f b.2) (by simpa [add_sub_add_comm] using add_mem (h a.2) (h b.2)), ← AddChar.map_add_eq_mul]
  simp only [Prod.fst_add, Rat.cast_add, add_sub_add_comm]

def psi : AddChar 𝔸 Circle := exists_psi.choose

theorem psi_eq (h : x.2 - algebraMap ℚ 𝔸f q ∈ Zhat) : psi x = 𝐞 (x.1 - q) := exists_psi.choose_spec x q h
theorem psi_of_mem (h : x.2 ∈ Zhat) : psi x = 𝐞 x.1 := by simpa using psi_eq (x := x) (q := 0) (by simpa)
theorem psi_algebraMap (q : ℚ) : psi (algebraMap ℚ 𝔸 q) = 1 := (psi_eq (q := q) (by simp)).trans (by simp)
theorem psi_pair (a : ℝ) (y : 𝔸f) : psi (a, y) = 𝐞 a * psi (0, y) := by
  rw [← psi_of_mem (x := (a, 0)) (zero_mem _), ← AddChar.map_add_eq_mul]; simp
theorem coe_psi_add (x y : 𝔸) : (psi (x + y) : ℂ) = psi x * psi y := by rw [AddChar.map_add_eq_mul, Circle.coe_mul]
theorem conj_psi (x : 𝔸) : conj (psi x : ℂ) = psi (-x) := by rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem fourierChar_eq_one {a : ℝ} : 𝐞 a = 1 ↔ ∃ m : ℤ, m = a :=
  Circle.exp_eq_one.trans <| exists_congr fun m => by rw [mul_comm, mul_left_inj' (by positivity), eq_comm]

theorem psi_finite_eq_one : psi (0, y) = 1 ↔ y ∈ Zhat := by
  refine ⟨fun h => ?_, fun h => by simpa using psi_of_mem (x := (0, y)) h⟩
  obtain ⟨q, m⟩ := exists_sub_mem_Zhat y
  obtain ⟨a, e⟩ := fourierChar_eq_one.1 ((psi_eq (x := (0, y)) m).symm.trans h)
  obtain rfl : q = -a := Rat.cast_injective (α := ℝ) (by simp [e])
  simpa using sub_mem m (intCast_mem Zhat a)

@[fun_prop] theorem continuous_psi : Continuous psi := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨q, m⟩ := exists_sub_mem_Zhat x.2
  refine (Real.continuous_fourierChar.comp (continuous_fst.sub (continuous_const (y := (q : ℝ))))).continuousAt.congr ?_
  filter_upwards [(isOpen_Zhat.preimage (continuous_snd.sub continuous_const)).mem_nhds m] with z h using (psi_eq h).symm

@[fun_prop] theorem continuous_coe_psi : Continuous fun x => (psi x : ℂ) := continuous_subtype_val.comp continuous_psi

end 𝔸

end Grand
