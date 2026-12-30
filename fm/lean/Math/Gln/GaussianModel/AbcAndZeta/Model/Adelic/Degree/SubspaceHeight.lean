import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Lattices.SubspaceHeightInequalities

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice Filter
  Topology

noncomputable section

variable {K G : Type} [Field K] [NumberField K] [Monoid G] {M : RankModule K} {action : M.Action G}
  {L : GlobalLattices action} {ι κ : Type} [Fintype ι] [Fintype κ] {q : ℕ}
  {s : Finset (HeightOneSpectrum (𝓞 K))}

variable (L) in
structure SubspaceHeight (𝒟 : M.toValuedModule.SubspaceFamily) where
  isClosedUnderMatrices : 𝒟.IsClosedUnderMatrices
  top_mem : ⊤ ∈ 𝒟 Unit
  η : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ
  nonneg : ∀ {ι : Type} [Fintype ι], ∀ A ∈ 𝒟 ι, 0 ≤ η A
  directSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ A ∈ 𝒟 ι, ∀ B ∈ 𝒟 κ,
    η (A.directSum B) = η A + η B
  infKer_add_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ A ∈ 𝒟 κ, ∀ (p : Matrix ι κ (𝓞 K)) s n,
    η (A.infKer (p.mapAlgebraMap K)) + L.index s n p A ≤ η A + p.hadamardSize
  top_le : ∀ (ι : Type) [Fintype ι], η (⊤ : M.Sub ι) ≤ Fintype.card ι * Real.log 2

namespace SubspaceHeight

variable {𝒟 : M.toValuedModule.SubspaceFamily} (d : SubspaceHeight L 𝒟)

structure Presentation (_ : SubspaceHeight L 𝒟) (ι : Type) where
  {κ : Type}
  [fintype : Fintype κ]
  A : M.Sub κ
  p : Matrix ι κ (𝓞 K)
  mem : A ∈ 𝒟 κ

attribute [instance] Presentation.fintype

namespace Presentation

variable {d} (P : d.Presentation ι) (t : Matrix κ ι (𝓞 K)) (Q : d.Presentation κ)

def image : M.Sub ι := P.A.map (P.p.mapAlgebraMap K)

def kernel : M.Sub P.κ := P.A.infKer (P.p.mapAlgebraMap K)

def index : ℝ := ∑' 𝔮, 𝔮.normalizedLogNorm * (L 𝔮).index P.p P.A

def deg : ℝ := d.η P.kernel + P.index - d.η P.A

theorem kernel_mem : P.kernel ∈ 𝒟 _ := d.isClosedUnderMatrices.infKer _ _ P.mem

theorem bddAbove_truncatedIndex (𝔮) : BddAbove (Set.range ((L 𝔮).truncatedIndex P.p P.A)) :=
  ⟨_, Set.forall_mem_range.2 fun n => (le_div_iff₀' 𝔮.normalizedLogNorm_pos).2 <|
    (Finset.sum_singleton ..).ge.trans (le_sub_iff_add_le'.2 (d.infKer_add_le _ P.mem _ {𝔮} n))⟩

theorem mul_index_nonneg (𝔮) : 0 ≤ 𝔮.normalizedLogNorm * (L 𝔮).index P.p P.A :=
  mul_nonneg 𝔮.normalizedLogNorm_pos.le (Real.iSup_nonneg ((L 𝔮).truncatedIndex_nonneg _ _))

theorem sum_mul_index_le (s : Finset _) : ∑ 𝔮 ∈ s, 𝔮.normalizedLogNorm * (L 𝔮).index P.p P.A ≤
    d.η P.A + P.p.hadamardSize - d.η P.kernel :=
  le_of_tendsto' (tendsto_finsetSum s fun 𝔮 _ => (tendsto_atTop_ciSup
    ((L 𝔮).truncatedIndex_mono ..) (P.bddAbove_truncatedIndex 𝔮)).const_mul _) fun n =>
      le_sub_iff_add_le'.2 (d.infKer_add_le _ P.mem _ s n)

theorem hasSum_index : HasSum (fun 𝔮 => 𝔮.normalizedLogNorm * (L 𝔮).index P.p P.A) P.index :=
  (summable_of_sum_le P.mul_index_nonneg P.sum_mul_index_le).hasSum

theorem deg_le : P.deg ≤ P.p.hadamardSize := sub_le_iff_le_add'.2 <|
  le_sub_iff_add_le'.1 (hasSum_le_of_sum_le P.hasSum_index P.sum_mul_index_le)

theorem neg_le_deg : -d.η P.A ≤ P.deg := neg_le_sub_iff_le_add.2 <| by
  simpa using! add_nonneg (d.nonneg _ P.kernel_mem) (tsum_nonneg P.mul_index_nonneg)

abbrev mapSup : d.Presentation κ :=
  ⟨P.A.directSum Q.A, (t * P.p).fromCols Q.p, d.isClosedUnderMatrices.directSum P.mem Q.mem⟩

abbrev infComap : d.Presentation ι := ⟨(P.mapSup t Q).kernel, P.p.fromCols 0, kernel_mem _⟩

theorem image_mapSup : (P.mapSup t Q).image = P.image.mapSup (t.mapAlgebraMap K) Q.image := by
  simpa [image, fromCols_map] using! Sub.map_directSum_mul_fromCols ..

theorem image_infComap : (P.infComap t Q).image = P.image.infComap (t.mapAlgebraMap K) Q.image := by
  simpa [image, kernel, fromCols_map] using! Sub.map_infKer_directSum ..

variable {t}

theorem degreeChange_add_sub_le {𝔮 g x z} (maps : (L 𝔮).MapsReesLattice g P.image x z) {a : 𝓞 K}
    (congr : (t - a • g).mapAlgebraMap K ∈ P.image.hom ⊥) :
    letI vol {ι} [Fintype ι] (y) (R : d.Presentation ι) := (L 𝔮).pairing.degreeChange y R.image
    letI i {ι} [Fintype ι] (R : d.Presentation ι) := (L 𝔮).index R.p R.A
    letI Z := P.infComap t Q
    letI V := P.mapSup t Q
    vol x P + vol z Q - (vol x Z + vol z V) ≤
      i Z + i V - (i P + i Q) - 𝔮.nnord a * (dim V.image - dim Q.image) := by
  let z' := z.translate (-𝔮.nnord a)
  let j {ι} [Fintype ι] (y) (R : d.Presentation ι) :=
    (L 𝔮).pairing.degreeChange y R.image + (L 𝔮).index R.p R.A
  have law : j x P + j z' Q ≤ j x (P.infComap t Q) + j z' (P.mapSup t Q) :=
    (L 𝔮).degreeChange_add_index_le (maps.smul congr) (P.bddAbove_truncatedIndex 𝔮)
      (Q.bddAbove_truncatedIndex 𝔮) ((P.infComap t Q).bddAbove_truncatedIndex 𝔮)
      ((P.mapSup t Q).bddAbove_truncatedIndex 𝔮)
  have shift (T : M.Sub κ) : (L 𝔮).pairing.degreeChange z' T =
      (L 𝔮).pairing.degreeChange z T - 𝔮.nnord a * dim T := by
    simp [z', FiltrationPairing.degreeChange, FiltrationPairing.translate_right,
      RealFiltration.mean_indicator, val_eq_dim, sub_eq_add_neg]
  simp only [j, shift] at law
  linarith

theorem sum_degreeChange_add_sub_le {a : 𝓞 K} {x z}
    (maps : L.MapsLattices s t a P.image x z) :
    letI Z := P.infComap t Q
    letI V := P.mapSup t Q
    L.degreeChange s x P.image + L.degreeChange s z Q.image -
        (L.degreeChange s x Z.image + L.degreeChange s z V.image) ≤
      Z.index + V.index - (P.index + Q.index) -
        meanLogAbs (a : K) * (dim V.image - dim Q.image) := by
  set Z := P.infComap t Q
  set V := P.mapSup t Q
  set r := dim V.image - dim Q.image
  let w (𝔮 : HeightOneSpectrum (𝓞 K)) := 𝔮.normalizedLogNorm
  let i {ι : Type} [Fintype ι] (R : d.Presentation ι) (𝔮) := (L 𝔮).index R.p R.A
  let F (𝔮) := i Z 𝔮 + i V 𝔮 - (i P 𝔮 + i Q 𝔮) - 𝔮.nnord a * r
  have orders : HasSum (fun 𝔮 => w 𝔮 * 𝔮.nnord a) (meanLogAbs (a : K)) :=
    meanLogAbs_eq_sum a ▸ hasSum_sum_of_ne_finset_zero fun _ notMem =>
      mul_eq_zero_of_right _ (Int.cast_eq_zero.2 (mem_primeSupport.not_left.1 notMem))
  have total : HasSum (fun 𝔮 => w 𝔮 * F 𝔮)
      (Z.index + V.index - (P.index + Q.index) - meanLogAbs (a : K) * r) := by
    simpa only [F, mul_sub, mul_add, mul_assoc] using ((Z.hasSum_index.add V.hasSum_index).sub
      (P.hasSum_index.add Q.hasSum_index)).sub (orders.mul_right r)
  obtain ⟨g, multiple, lattices⟩ := maps
  have nonneg (𝔮) : 0 ≤ F 𝔮 := by
    have law := P.degreeChange_add_sub_le Q ((L 𝔮).mapsReesLattice_zero g _) multiple
    simpa only [FiltrationPairing.degreeChange, EuclideanCone.BusemannPairing.zero_right, add_zero,
      sub_zero] using! law
  calc _ ≤ ∑ 𝔮 ∈ s, w 𝔮 * F 𝔮 := by
        simp only [GlobalLattices.degreeChange, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← mul_add, ← mul_sub]
        exact Finset.sum_le_sum fun 𝔮 mem => mul_le_mul_of_nonneg_left
          (P.degreeChange_add_sub_le Q (lattices 𝔮 mem) multiple) 𝔮.normalizedLogNorm_pos.le
    _ ≤ _ := sum_le_hasSum _ (fun 𝔮 _ => mul_nonneg 𝔮.normalizedLogNorm_pos.le (nonneg 𝔮)) total

variable (t) in
theorem deg_add_deg_sub_eq : (P.infComap t Q).deg + (P.mapSup t Q).deg - (P.deg + Q.deg) =
    (P.infComap t Q).index + (P.mapSup t Q).index - (P.index + Q.index) := by
  have kernel_eq : (P.infComap t Q).kernel = P.kernel.directSum Q.kernel := Sub.ext fun x => by
    by_cases zero : (P.p.mapAlgebraMap K).onTuples _ (x ∘ .inl) = 0 <;>
      simp [kernel, fromCols_map, onTuples_fromCols, onTuples_mul, zero, and_assoc]
  simp only [deg, kernel_eq, d.directSum _ P.mem _ Q.mem, d.directSum _ P.kernel_mem _ Q.kernel_mem]
  ring

theorem deg_add_deg_add_log_mul_le [DecidableEq ι] (Q : d.Presentation ι) (hq : q ≠ 0) :
    letI t : Matrix ι ι (𝓞 K) := (q : 𝓞 K) • 1
    P.deg + Q.deg + Real.log q * (dim (P.image ⊔ Q.image) - dim Q.image) ≤
      (P.infComap t Q).deg + (P.mapSup t Q).deg := by
  set t : Matrix ι ι (𝓞 K) := (q : 𝓞 K) • 1
  have sum_eq : (P.mapSup t Q).image = P.image ⊔ Q.image := by
    rw [image_mapSup]
    simp [t, mapAlgebraMap_smul_one, Sub.mapSup_smul_of_isUnit, hq]
  have maps : L.MapsLattices ∅ t q P.image 0 0 := ⟨1, by simp [t], nofun⟩
  have law := P.sum_degreeChange_add_sub_le Q maps
  simp only [GlobalLattices.degreeChange, Finset.sum_empty, sum_eq, map_natCast,
    meanLogAbs_natCast] at law
  linarith [P.deg_add_deg_sub_eq t Q]

theorem deg_eq_zero (eq : P.image = ⊥) : P.deg = 0 := by
  have kernel_eq : P.kernel = P.A := Sub.ext fun x => by
    simpa [kernel] using (Sub.map_le_iff_forall_onTuples_mem.1 eq.le x ·)
  have index_eq : P.index = 0 := by
    simp [index, IntegralStructure.index, IntegralStructure.truncatedIndex_eq_relVal,
      show P.A.map _ = ⊥ from eq, IntegralStructure.lattice_bot,
      relVal_eq_zero_iff.2 (Sub.right_le_mapSup ..)]
  simp [deg, kernel_eq, index_eq]

variable (q) in
open Classical in
abbrev smul : d.Presentation ι :=
  P.mapSup ((q : 𝓞 K) • 1) ⟨⊥, 0, d.isClosedUnderMatrices.bot ι⟩

theorem image_smul (hq : q ≠ 0) : (P.smul q).image = P.image := by
  rw [image_mapSup]
  simp [image, mapAlgebraMap_smul_one, Sub.mapSup_smul_of_isUnit, hq]

theorem deg_add_le_deg_smul (hq : q ≠ 0) : P.deg + Real.log q * dim P.image ≤ (P.smul q).deg := by
  classical
  let Q : d.Presentation ι := ⟨⊥, 0, d.isClosedUnderMatrices.bot ι⟩
  have zero : Q.image = ⊥ := Sub.map_bot _
  have preimage : (P.infComap ((q : 𝓞 K) • 1) Q).image = ⊥ := by
    simp [image_infComap, zero, mapAlgebraMap_smul_one, Sub.infComap_smul_of_isUnit, hq]
  have law := P.deg_add_deg_add_log_mul_le Q hq
  rwa [Q.deg_eq_zero zero, deg_eq_zero _ preimage, zero, sup_bot_eq, dim_bot, sub_zero, add_zero,
    zero_add] at law

theorem rowNorm_smul (j) : (P.smul q).p.rowNorm j = q * P.p.rowNorm j := by
  simp [rowNorm, house_nat_mul, Finset.mul_sum, show house (0 : K) = 0 by simp [house]]

structure FitsIn (x : ℝ) (ϱ : ι → ℝ) : Prop where
  pos : 0 < x
  le (j) : P.p.rowNorm j ≤ x * ϱ j

variable {P} in
theorem FitsIn.eventually_exists {ϱ : ι → ℝ} {x c : ℝ} (fits : P.FitsIn x ϱ)
    (lt : c < P.deg - Real.log x * dim P.image) : ∀ᶠ y in atTop, ∃ Q : d.Presentation ι,
      Q.image = P.image ∧ Q.FitsIn y ϱ ∧ c < Q.deg - Real.log y * dim P.image := by
  have hx := fits.pos
  have ratio : Tendsto (fun y => Real.log (⌊x⁻¹ * y⌋₊ / y)) atTop (𝓝 (-Real.log x)) := by
    simpa using (tendsto_nat_floor_mul_div_atTop (inv_pos.2 hx).le).log (by positivity)
  have close : ∀ᶠ y in atTop, c < P.deg + Real.log (⌊x⁻¹ * y⌋₊ / y) * dim P.image :=
    ((ratio.mul_const _).const_add _).eventually_const_lt (by linarith)
  filter_upwards [close, eventually_ge_atTop x] with y close large
  set m := ⌊x⁻¹ * y⌋₊
  have hy : 0 < y := hx.trans_le large
  have hm : 0 < m := Nat.floor_pos.2 ((one_le_inv_mul₀ hx).2 large)
  refine ⟨P.smul m, P.image_smul hm.ne', ⟨hy, fun j => ?_⟩, ?_⟩
  · calc _ = m * P.p.rowNorm j := P.rowNorm_smul j
      _ ≤ x⁻¹ * y * (x * ϱ j) := by
          have nonneg := P.p.rowNorm_nonneg j
          grw [Nat.floor_le (a := x⁻¹ * y) (by positivity), fits.le j]
      _ = y * ϱ j := by field
  · rw [Real.log_div (by positivity) hy.ne'] at close
    linarith [P.deg_add_le_deg_smul hm.ne']

variable (d) [DecidableEq ι] {A : M.Sub ι} (hA : A ∈ 𝒟 ι)

abbrev self : d.Presentation ι := ⟨A, 1, hA⟩

@[simp] theorem image_self : (self d hA).image = A := by simp [image]

end Presentation

open Presentation

variable {ϱ : ι → ℝ} {S : M.Sub ι} {x c : ℝ}

variable (ϱ S) in
def boxDeg : ℝ :=
  sSup {c | ∃ (P : d.Presentation ι) (x : ℝ),
    P.image = S ∧ P.FitsIn x ϱ ∧ P.deg - Real.log x * dim S = c}

def deg (S : M.Sub Unit) : ℝ := min 0 (d.boxDeg 1 S + Real.log 2)

variable {d} {P : d.Presentation ι}

theorem Presentation.FitsIn.deg_sub_le (fits : P.FitsIn x ϱ) :
    P.deg - Real.log x * dim P.image ≤ ∑ j, (2 * Real.log 2 + Real.log (2 + ϱ j)) := by
  classical
  refine le_of_forall_lt_imp_le_of_dense fun c lt => ?_
  obtain ⟨q, P, eq, fits, lt⟩ := (fits.eventually_exists lt).natCast_atTop.exists
  rw [← eq] at lt
  have pos : 0 < q := mod_cast fits.pos
  have one_le : (1 : ℝ) ≤ q := mod_cast pos
  let t : Matrix ι ι (𝓞 K) := (q : 𝓞 K) • 1
  let T := self d (d.isClosedUnderMatrices.top d.top_mem ι)
  have whole : -(Fintype.card ι * Real.log 2) ≤ T.deg :=
    (neg_le_neg (d.top_le ι)).trans T.neg_le_deg
  have gain : T.deg + P.deg + Real.log q * (Fintype.card ι - dim P.image) ≤
      (T.infComap t P).deg + (T.mapSup t P).deg := by
    simpa only [T, image_self, top_sup_eq, dim_top] using T.deg_add_deg_add_log_mul_le P pos.ne'
  have preimage : (T.infComap t P).deg ≤ Fintype.card ι * Real.log 2 := by
    simpa [T, hadamardSize, one_add_one_eq_two] using (T.infComap t P).deg_le
  have sum : (T.mapSup t P).deg ≤ ∑ j, (Real.log q + Real.log (2 + ϱ j)) := by
    refine (T.mapSup t P).deg_le.trans (Finset.sum_le_sum fun j _ => ?_)
    have norm_eq : (T.mapSup t P).p.rowNorm j = q + P.p.rowNorm j := by
      simpa [T, t] using T.rowNorm_smul j
    have nonneg := P.p.rowNorm_nonneg j
    have radius : 0 ≤ ϱ j := by nlinarith [fits.le j]
    rw [norm_eq, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by linarith) (by linarith [fits.le j])
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum ⊢
  linarith

theorem Presentation.FitsIn.le_boxDeg (fits : P.FitsIn x ϱ) (eq : P.image = S) :
    P.deg - Real.log x * dim S ≤ d.boxDeg ϱ S :=
  le_csSup ⟨_, fun | _, ⟨_, _, eq, fits, rfl⟩ => eq ▸ fits.deg_sub_le⟩ ⟨P, x, eq, fits, rfl⟩

theorem eventually_exists_of_lt_boxDeg (hS : S ∈ 𝒟 ι) (pos : ∀ j, 0 < ϱ j)
    (lt : c < d.boxDeg ϱ S) : ∀ᶠ y in atTop, ∃ P : d.Presentation ι,
      P.image = S ∧ P.FitsIn y ϱ ∧ c < P.deg - Real.log y * dim S := by
  classical
  obtain ⟨x, large⟩ := Finite.exists_le fun j => (ϱ j)⁻¹
  have fits : (self d hS).FitsIn (max x 1) ϱ := ⟨by positivity, fun j => by
    grw [rowNorm_one, ← inv_le_iff_one_le_mul₀ (pos j), large j, ← le_max_left]⟩
  obtain ⟨_, ⟨P, x, rfl, fits, rfl⟩, lt⟩ :=
    exists_lt_of_lt_csSup (by exact ⟨_, _, _, image_self d hS, fits, rfl⟩) lt
  exact fits.eventually_exists lt

theorem boxDeg_le_sum (hS : S ∈ 𝒟 ι) (pos : ∀ j, 0 < ϱ j) :
    d.boxDeg ϱ S ≤ ∑ j, (2 * Real.log 2 + Real.log (2 + ϱ j)) := by
  refine le_of_forall_lt_imp_le_of_dense fun c lt => ?_
  obtain ⟨y, P, rfl, fits, lt⟩ := (eventually_exists_of_lt_boxDeg hS pos lt).exists
  exact lt.le.trans fits.deg_sub_le

theorem neg_le_boxDeg (hS : S ∈ 𝒟 ι) : -d.η S ≤ d.boxDeg 1 S := by
  classical
  have fits : (self d hS).FitsIn 1 1 := ⟨one_pos, by simp⟩
  simpa using (sub_le_sub_right (neg_le_deg _) _).trans (fits.le_boxDeg (image_self ..))

theorem boxDeg_smul (hS : S ∈ 𝒟 ι) (pos : ∀ j, 0 < ϱ j) (hx : 0 < x) :
    d.boxDeg (x • ϱ) S = d.boxDeg ϱ S + Real.log x * dim S := by
  suffices le : ∀ {ϱ : ι → ℝ}, (∀ j, 0 < ϱ j) → ∀ x > 0,
      d.boxDeg ϱ S ≤ d.boxDeg (x • ϱ) S - Real.log x * dim S by
    have back := le (ϱ := x • ϱ) (mul_pos hx <| pos ·) x⁻¹ (inv_pos.2 hx)
    rw [inv_smul_smul₀ hx.ne', Real.log_inv] at back
    linarith [le pos x hx]
  refine fun {ϱ} pos x hx => le_of_forall_lt_imp_le_of_dense fun c lt => ?_
  obtain ⟨y, P, rfl, ⟨hy, le⟩, lt⟩ := (eventually_exists_of_lt_boxDeg hS pos lt).exists
  have fits : P.FitsIn (y / x) (x • ϱ) := ⟨div_pos hy hx, by simpa [← mul_assoc, hx.ne'] using le⟩
  grw [← fits.le_boxDeg rfl, Real.log_div hy.ne' hx.ne']
  linarith

variable (d)

@[simp] theorem boxDeg_bot : d.boxDeg ϱ ⊥ = 0 := by
  refine (Real.sSup_le ?_ le_rfl).antisymm (Real.sSup_nonneg ?_) <;>
    simp +contextual [deg_eq_zero, dim_bot, @eq_comm ℝ 0]

theorem deg_top : d.deg ⊤ = 0 :=
  min_eq_left (by grw [← neg_le_boxDeg d.top_mem, d.top_le]; simp)

theorem deg_bot : d.deg ⊥ = 0 := by simp [deg, Real.log_nonneg]

theorem boxDeg_sub_deg_mem {S} (hS : S ∈ 𝒟 Unit) :
    d.boxDeg 1 S - d.deg S ∈ Set.Icc (-Real.log 2) (5 / 2) := by
  have le : d.boxDeg 1 S ≤ 5 / 2 := by
    have bound := boxDeg_le_sum (d := d) (ϱ := 1) hS (by simp)
    norm_num at bound
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  grind [deg, Real.log_pos one_lt_two]

def height (y : M.Filtration) : ℝ := -RealFiltration.lovasz d.deg y

theorem slope_inequality {U} (hS : S ∈ 𝒟 ι) (hU : U ∈ 𝒟 κ)
    {υ τ : κ → ℝ} (hϱ : ∀ i, 0 < ϱ i) (hυ : ∀ j, 0 < υ j) {t : Matrix κ ι (𝓞 K)}
    (radii : ∀ j, ∑ i, house (t j i : K) * ϱ i + υ j ≤ τ j) {c x z}
    (maps : L.MapsLattices s t c S x z) : letI V := S.mapSup (t.mapAlgebraMap K) U
    letI Z := S.infComap (t.mapAlgebraMap K) U
    d.boxDeg ϱ S + L.degreeChange s x S + (d.boxDeg υ U + L.degreeChange s z U) +
      meanLogAbs (c : K) * (dim V - dim U) ≤
        d.boxDeg ϱ Z + L.degreeChange s x Z + (d.boxDeg τ V + L.degreeChange s z V) := by
  rw [add_add_add_comm, add_assoc, ← le_sub_iff_add_le]
  refine add_le_of_forall_lt fun b hb b' hb' => ?_
  obtain ⟨y, ⟨P, rfl, ⟨hy, left⟩, leftTranslationProdRep⟩, Q, rfl, right, ltQ⟩ :=
    ((eventually_exists_of_lt_boxDeg hS hϱ hb).and
      (eventually_exists_of_lt_boxDeg hU hυ hb')).exists
  set Z := P.image.infComap (t.mapAlgebraMap K) Q.image
  set V := P.image.mapSup (t.mapAlgebraMap K) Q.image
  have fits : (P.mapSup t Q).FitsIn y τ := ⟨hy, fun j => by
    grw [rowNorm_fromCols, t.rowNorm_mul_le left, right.le, ← radii j]
    simp [mul_add, Finset.mul_sum, mul_left_comm]⟩
  have leZ : (P.infComap t Q).deg - Real.log y * dim Z ≤ d.boxDeg ϱ Z :=
    FitsIn.le_boxDeg ⟨hy, by simpa using left⟩ (image_infComap ..)
  have leV : (P.mapSup t Q).deg - Real.log y * dim V ≤ d.boxDeg τ V :=
    fits.le_boxDeg (image_mapSup ..)
  have law := P.sum_degreeChange_add_sub_le Q maps
  rw [← deg_add_deg_sub_eq, image_infComap, image_mapSup] at law
  have dims : dim V + dim Z = dim P.image + dim Q.image := val_mapSup_add_val_infComap ..
  linear_combination law + leftTranslationProdRep.le + ltQ.le + leZ + leV + Real.log y * dims

end SubspaceHeight
