import Gln.ForMathlib.NumberField.House.Bounds
import Gln.ForMathlib.PowerSeries.Majorant
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Defs
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Pencil.Evaluation
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.SlopeInequalityForBoxes
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.RiemannRoch

open PowerSeries Finset NumberField IsDedekindDomain ParabolicBundle Matrix ValuedModule RankModule
  RealFiltration
open scoped NNReal House

noncomputable section

variable {K G ι κ : Type} [Field K] [NumberField K] [Monoid G] [Fintype ι] [Fintype κ]
  {M : RankModule K} {action : M.Action G} {L : GlobalLattices action}
  {𝒟 : M.toValuedModule.SubspaceFamily} {D : ParabolicStructure M ι} {x : K} {e E n : ℕ}

local notation "row[" g ", " n "]" => Matrix.of fun (_ : Unit) k => coeff n (g k)

namespace ParabolicBundle

variable (D x) in
def ParabolicStructure.sectionMultiples (E e : ℕ) : M.Sub (Fin E) :=
  (D.sections e).map (mulMatrix (localParameter (.some x) ^ (E - e)) e E)

omit [NumberField K] [Fintype ι] in
@[simp] theorem ParabolicStructure.sectionMultiples_zero : D.sectionMultiples x E 0 = ⊥ := by
  simp [sectionMultiples, Subsingleton.elim (D.sections 0) ⊥]

omit [NumberField K] [Fintype ι] in
@[simp] theorem ParabolicStructure.sectionMultiples_self :
    D.sectionMultiples x E E = D.sections E := by
  simp [sectionMultiples, mulMatrix_one]

theorem ParabolicStructure.jetRow_sectionMultiples (off : ↑x ∉ Set.range D.markedPoint)
    (he : e + 1 + n = E) : let S := D.sectionMultiples x E
    (∀ j < n, jetRow (.some x) E j ∈ (S (e + 1)).hom ⊥) ∧
      (S (e + 1)).mapSup (jetRow (.some x) E n) ⊥ =
        (D.harderNarasimhanAt x).step (D.totalJumpBound - e) ∧
      (S (e + 1)).infComap (jetRow (.some x) E n) ⊥ = S e := by
  intro S
  let Γ := D.sections (e + 1)
  let i := mulMatrix (localParameter (.some x) ^ n) (e + 1) E
  have S_eq : S (e + 1) = Γ.map i := by simp [S, sectionMultiples, Γ, i, ← he]
  have value : jetRow (.some x) E n * i = evalMatrix (.some x) (e + 1) := by
    simp [i, jetRow_mul_mulMatrix _ he, evalMatrix]
  rw [S_eq]
  refine ⟨fun j lt => Sub.map_le_iff_forall_onTuples_mem.1 ?_, ?_, ?_⟩
  · simp [i, Sub.map_map, jetRow_mul_mulMatrix _ he, lt.not_ge]
  · rw [Sub.mapSup_bot, Sub.map_map, value, D.step_harderNarasimhanAt_of_notMem off]
  calc _ = (Γ.infKer (evalMatrix (.some x) (e + 1))).map i :=
        value ▸ Sub.mapSup_infComap (by simp [Sub.mem_hom]) ..
    _ = (D.sections e).map (i * mulMatrix (localParameter (.some x)) e (e + 1)) := by
        rw [infKer_evalMatrix_eq_map_comap, Sub.map_map]
        exact congrArg _ (isSaturatedAt_parabolicSections off _)
    _ = S e := by
        simp [S, sectionMultiples, i, mulMatrix_mul_mulMatrix (isHomogeneous_localParameter _),
          ← pow_succ, show E - e = n + 1 by omega]

structure IsSmallOnDisc (b : κ → (𝓞 K)[X,Y]) (ϱ : κ → ℝ) (p : OnePoint K) (r : ℝ≥0) (a : ℝ)
    (g : κ → (𝓞 K)⟦X⟧) : Prop where
  pos : 0 < r
  exists_disc : ∃ (x : Fin 2 → K⟦X⟧) (t V : K⟦X⟧), (localParameter p).aeval x = X * t ∧
    constantCoeff (V * t * (localUnit p).aeval x) ≠ 0 ∧
      ∀ k, (b k).aeval x = V * (g k).map (algebraMap _ K)
  sizeLE k : SizeLE r (g k) (a / ϱ k)

theorem IsSmallOnDisc.exists_sub_smul_jetRow_mem {b : κ → (𝓞 K)[X,Y]} {ϱ p r a g}
    (small : IsSmallOnDisc b ϱ p r a g) (hb : ∀ k, IsSection E (b k)) {A : Matrix κ (Fin E) K}
    (right : (coeffMatrix E b).mapAlgebraMap K * A = 1) (lt : n < E)
    {H : Submodule K (Matrix Unit (Fin E) K)} (lower : ∀ i < n, jetRow p E i ∈ H) :
    ∃ τ ≠ (0 : K), row[g, n].mapAlgebraMap K * A - τ • jetRow p E n ∈ H := by
  obtain ⟨x, t, V, param, ne, eq⟩ := small.exists_disc
  set m := (localUnit p).aeval x
  simp only [map_mul, mul_ne_zero_iff] at ne
  let φ (_ : Unit) := coeff n ∘ₗ LinearMap.mulLeft K V⁻¹ ∘ₗ (MvPolynomial.aeval x).toLinearMap
  have row : row[g, n].mapAlgebraMap K = formRows φ E * (coeffMatrix E b).mapAlgebraMap K := by
    ext _ k
    calc _ = (V⁻¹ * (b k).aeval x).coeff n := by
          simp [eq, ← mul_assoc, PowerSeries.inv_mul_cancel, ne]
      _ = _ := by
          conv_lhs => rw [(hb k).eq_sum_monomials]
          simp [φ, formRows, coeffMatrix, jetAt, monomials, Matrix.mul_apply, mul_sum, mul_comm,
            MvPolynomial.smul_eq_C_mul, IsScalarTower.algebraMap_apply (𝓞 K) K K⟦X⟧, ← mul_assoc]
  let τ (j : ℕ) := (X ^ j * (V⁻¹ * t ^ j * m ^ (E - 1 - j))).coeff n
  have taylor : formRows φ E = ∑ j : Fin E, τ j • jetRow p E j := by
    ext _ i
    simpa [φ, τ, param, mul_pow, mul_left_comm, mul_assoc, onTuples_apply, Pi.single_apply,
      Matrix.sum_apply, -aeval_localParameter] using
        onTuples_formRows_eq_sum p φ (Pi.single i (1 : K)) ()
  have above {j} (gt : n < j) : τ j = 0 := by simp [τ, coeff_X_pow_mul', gt.not_ge]
  refine ⟨τ n, by simp [τ, coeff_X_pow_mul', ne], ?_⟩
  rw [row, Matrix.mul_assoc, right, Matrix.mul_one, taylor,
    ← sum_erase_add _ _ (mem_univ ⟨n, lt⟩), add_sub_cancel_right]
  refine sum_mem fun j hj => ?_
  obtain lt | gt := (Fin.val_ne_of_ne (ne_of_mem_erase hj)).lt_or_gt
  · exact H.smul_mem _ (lower j lt)
  · simp [above gt]

end ParabolicBundle

theorem Finset.add_sum_le_of_insert [DecidableEq κ] (level : κ → ℕ)
    {f : Finset κ → ℝ} {x : κ → ℝ}
    (step : ∀ I c, c ∉ I → (∀ c', level c' < level c → c' ∈ I) → f I + x c ≤ f (insert c I)) :
    f ∅ + ∑ c, x c ≤ f univ := by
  suffices ∀ I : Finset κ, (∀ c ∈ I, ∀ c', level c' < level c → c' ∈ I) →
      f ∅ + ∑ c ∈ I, x c ≤ f I from
    this _ (by simp)
  intro I lower
  induction I using induction_on_max_value level with
  | empty => simp
  | insert c I hc maximal ih =>
    have below (c') (lt : level c' < level c) : c' ∈ I :=
      mem_of_mem_insert_of_ne (lower c (by simp) c' lt) (by grind)
    rw [sum_insert hc]
    linarith [step I c hc below, ih fun k hk c' lt => below c' (lt.trans_le (maximal k hk))]

namespace SubspaceHeight

variable (d : SubspaceHeight L 𝒟)

theorem sum_log_le_boxDeg_top {ϱ : κ → ℝ} (pos : ∀ k, 0 < ϱ k) :
    ∑ k, (Real.log (ϱ k / 2) - Real.log 2) ≤ d.boxDeg ϱ ⊤ := by
  classical
  let S (I : Finset κ) : M.Sub κ := .box fun k => if k ∈ I then ⊤ else ⊥
  let σ (I : Finset κ) (k) := if k ∈ I then ϱ k else ϱ k / 2
  have mem_S {I x} : x ∈ S I ↔ ∀ k ∉ I, x k = 0 :=
    Sub.mem_box.trans <| forall_congr' fun k => by split_ifs <;> simp [*]
  let f (I) := d.boxDeg (σ I) (S I)
  have step (I k) (hk : k ∉ I) : f I + (Real.log (ϱ k / 2) - Real.log 2) ≤ f (insert k I) := by
    let t : Matrix κ Unit (𝓞 K) := .single k () 1
    have value (y) : (t.mapAlgebraMap K).onTuples M.Carrier y = Pi.single k (y ()) := by
      ext j
      obtain rfl | ne := eq_or_ne k j <;> simp [t, onTuples_apply, *]
    have image : (⊤ : M.Sub Unit).mapSup (t.mapAlgebraMap K) (S I) = S (insert k I) :=
      Sub.ext fun x => by
      simp only [Sub.mem_mapSup, value, mem_S]
      constructor
      · rintro ⟨y, -, z, hz, rfl⟩
        simp +contextual [hz]
      · refine fun _ => ⟨fun _ => x k, by simp, x - Pi.single k (x k), ?_, by simp⟩
        grind [Pi.sub_apply]
    have preimage : (⊤ : M.Sub Unit).infComap (t.mapAlgebraMap K) (S I) = ⊥ := Sub.ext fun y => by
      simpa [value, mem_S, funext_iff, Unique.forall_iff] using
        ⟨(by simpa using · k hk), by simp +contextual⟩
    have line : Real.log (ϱ k / 2) - Real.log 2 ≤ d.boxDeg ((ϱ k / 2) • 1) (⊤ : M.Sub Unit) := by
      grw [boxDeg_smul d.top_mem (by simp) (half_pos (pos k)), ← neg_le_boxDeg d.top_mem, d.top_le]
      simp [dim_top]
    have mem : S I ∈ 𝒟 κ := d.isClosedUnderMatrices.box_mem fun k =>
      ite_mem.2 ⟨fun _ => d.top_mem, fun _ => d.isClosedUnderMatrices.bot _⟩
    have radii (j) : ∑ i, house (t j i : K) * (ϱ k / 2 * 1) + σ I j ≤ σ (insert k I) j := by
      obtain rfl | ne := eq_or_ne k j <;> simp [t, σ, house, *, eq_comm (b := k)]
    have maps : L.MapsLattices ∅ t 1 ⊤ 0 0 := ⟨t, by simp, nofun⟩
    have slope : d.boxDeg ((ϱ k / 2) • 1) (⊤ : M.Sub Unit) + f I ≤ f (insert k I) :=
      calc d.boxDeg ((ϱ k / 2) • 1) (⊤ : M.Sub Unit) + d.boxDeg (σ I) (S I)
        _ ≤ d.boxDeg ((ϱ k / 2) • 1) ((⊤ : M.Sub Unit).infComap (t.mapAlgebraMap K) (S I)) +
            d.boxDeg (σ (insert k I)) ((⊤ : M.Sub Unit).mapSup (t.mapAlgebraMap K) (S I)) := by
          simpa [GlobalLattices.degreeChange] using! d.slope_inequality d.top_mem mem
            (ϱ := (ϱ k / 2) • 1) (by simp [pos]) (by simp [σ, apply_ite, pos]) radii maps
        _ = f (insert k I) := by simp [f, image, preimage]
    linarith
  have ends : S ∅ = ⊥ ∧ S univ = ⊤ := by simp [Sub.ext_iff, mem_S, funext_iff]
  have total : f ∅ + ∑ k, (Real.log (ϱ k / 2) - Real.log 2) ≤ f univ :=
    add_sum_le_of_insert 0 fun I k hk _ => step I k hk
  simpa [f, ends, σ] using total

variable {b : κ → (𝓞 K)[X,Y]} (hb : ∀ k, IsSection E (b k)) {A : Matrix κ (Fin E) K}
  (right : (coeffMatrix E b).mapAlgebraMap K * A = 1) {ϱ : κ → ℝ} (pos : ∀ k, 0 < ϱ k) {N : ℝ}
  {s : Finset (HeightOneSpectrum (𝓞 K))} {η u : HeightOneSpectrum (𝓞 K) → M.Filtration}

theorem sum_deg_add_degreeChange_add_mul_dim {w : M.Filtration} {R a : ℕ} (hw : w.HasIntegerJumps R)
    (le : R ≤ a) (r : ℝ) : letI V (j : ℕ) := w.step (a - j)
    ∑ j ∈ range (a + R),
    (d.deg (V j) + L.degreeChange s u (V j) + (a - j - 1 / 2) * r * dim (V j)) =
      L.pair s (w.translate R) u - d.height w + r / 2 * (‖w‖ ^ 2 - R ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  have high (j) (lt : j < k) : w.step (k + R - j) = ⊥ :=
    hw.isBounded.bot _ (by simpa [lt_sub_iff_add_lt'] using lt)
  let V (j : ℕ) := w.step (R - j)
  have degrees : d.height w = -∑ j ∈ range (2 * R), d.deg (V j) := by
    rw [height, hw.lovasz_eq_sum d.deg_bot, d.deg_top, mul_zero, sub_zero]
  have volumes : L.pair s (w.translate R) u = ∑ j ∈ range (2 * R), L.degreeChange s u (V j) :=
    L.pair_translate hw u
  have dimensions : r / 2 * (‖w‖ ^ 2 - R ^ 2) =
      ∑ j ∈ range (2 * R), (R - j - 1 / 2) * r * dim (V j) := by
    simpa [hw.norm_sq_eq_sum, mul_sum] using! sum_congr rfl fun j _ => by ring!
  calc _ = ∑ j ∈ range (2 * R),
        (d.deg (V j) + L.degreeChange s u (V j) + (R - j - 1 / 2) * r * dim (V j)) := by
        rw [add_assoc, ← two_mul, sum_range_add,
          sum_eq_zero (by simp +contextual [high, d.deg_bot, L.degreeChange_bot, dim_bot])]
        simp [V]
    _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, degrees, volumes, dimensions]
        ring

include hb right pos

local notation "deg'" S:max => SubspaceHeight.boxDeg d ϱ (Sub.map A S) +
  GlobalLattices.degreeChange L s (fun i => Filtration.pow (η i) κ) (Sub.map A S)

local notation "ε₀" => 4 + Real.log (1 + Fintype.card κ * N)

theorem slope_inequality_jetRow {p r a g} (small : IsSmallOnDisc b ϱ p r (N * Real.exp a) g)
    (lt : n < E) {S U} (hS : S ∈ 𝒟 _) (hU : U ∈ 𝒟 _) (lower : ∀ i < n, jetRow p E i ∈ S.hom U) {c}
    (maps : L.MapsLattices s row[g, n] c (S.map A) (η · |>.pow κ) u) :
    letI V := S.mapSup (jetRow p E n) U
    deg' S + (d.deg U + L.degreeChange s u U) ≤
      deg' (S.infComap (jetRow p E n) U) + (d.deg V + L.degreeChange s u V) +
        (a - n * Real.log r - meanLogAbs (c : K)) * (dim V - dim U) + ε₀ := by
  let ℓ := row[g, n].mapAlgebraMap K
  obtain ⟨τ, ne, multiple⟩ := small.exists_sub_smul_jetRow_mem hb right lt lower
  have image : (S.map A).mapSup ℓ U = S.mapSup (jetRow p E n) U := by
    rw [Sub.mapSup_eq, Sub.map_map, ← Sub.mapSup_eq, Sub.mapSup_eq_of_sub_mem_hom multiple,
      Sub.mapSup_smul_of_isUnit ne.isUnit]
  have preimage : (S.map A).infComap ℓ U = (S.infComap (jetRow p E n) U).map A := by
    rw [← Sub.infComap_smul_of_isUnit ne.isUnit (A := S), ← Sub.infComap_eq_of_sub_mem_hom multiple]
    exact Sub.mapSup_infComap (by simp [Sub.mem_hom]) ..
  have r_pos := small.pos
  have entry (k) : house ((g k).coeff n : K) * ϱ k ≤ N * Real.exp (a - n * Real.log r) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (mod_cast r_pos), ← mul_div_assoc,
      le_div_iff₀ (by positivity), mul_right_comm, ← le_div_iff₀ (pos k)]
    exact (small.sizeLE k).coeff_le n
  simpa only [ℓ, ← image, ← preimage] using d.slope_inequality_row
    (d.isClosedUnderMatrices.map _ _ hS) hU pos
    (by simpa [mul_assoc] using sum_le_card_nsmul univ _ _ fun k _ => entry k) maps

variable (stepsIn : ∀ v, (D.weightedFlag v).StepsIn (𝒟 Unit)) {a : ι → ℕ}
  (le : ∀ v, D.jumpBound v ≤ a v) (hE : E = ∑ v, a v + D.totalJumpBound)
  {r : ι → ℝ≥0} (nodes : ∀ v, ∃ g,
    IsSmallOnDisc b ϱ (D.markedPoint v) (r v) (N * Real.exp ((a v - 1 / 2) * Real.log (r v))) g)
include stepsIn hE nodes

local notation "D'" => D.withBounds le

theorem boxDeg_top_sub_sections_le :
    deg' ⊤ - deg' ((D').sections E) ≤ ∑ v, (d.height (D.weightedFlag v) -
      L.pair s ((D.weightedFlag v).translate (D.jumpBound v)) η -
        Real.log (r v) / 2 * (‖D.weightedFlag v‖ ^ 2 - a v ^ 2)) +
          E * (ε₀ + L.degreeChange s η ⊤) := by
  classical
  let f (S : M.Sub (Fin E)) := deg' S
  let ε := ε₀ + L.degreeChange s η ⊤
  let m (v) := a v + D.jumpBound v
  have range_eq : ∑ v, m v = E := sum_add_distrib.trans hE.symm
  let C := Σ v, Fin (m v)
  let g := jointJetMatrix D.markedPoint m E
  let U (c : C) := (D.weightedFlag c.1).step (a c.1 - c.2)
  have hU (c) : U c ∈ 𝒟 Unit := stepsIn ..
  let S (I : Finset C) : M.Sub (Fin E) :=
    I.inf fun c => (U c).comap (jetRow (D.markedPoint c.1) E c.2)
  have mem_S {I x} : x ∈ S I ↔ ∀ c ∈ I, g.onTuples M.Carrier x c ∈ (U c).toSubmodule := by
    simp only [S, Sub.mem_finset_inf, Sub.mem_comap]
    rfl
  obtain ⟨g', inverse⟩ := exists_jointJetMatrix_mul_eq_one D.markedPoint range_eq.le
  let l (v) := Real.log (r v)
  let rate (c : C) := (a c.1 - c.2.1 - 1 / 2) * l c.1
  let cost (c : C) := rate c - (d.deg (U c) + L.degreeChange s η (U c) + rate c * dim (U c))
  have step (I c) (hc : c ∉ I) (lower : ∀ c', c'.2.1 < c.2.1 → c' ∈ I) :
      f (S I) + -(cost c + ε) ≤ f (S (insert c I)) := by
    have image : (S I).mapSup (jetRow (D.markedPoint c.1) E c.2) (U c) = ⊤ :=
      top_unique fun y _ => by
      let x := g'.onTuples _ (Pi.single c (y ()))
      have value : g.onTuples _ x = Pi.single c (y ()) := by
        rw [← onTuples_mul, inverse, onTuples_one]
      refine Sub.mem_mapSup.2 ⟨x, mem_S.2 fun l hl => ?_, 0, zero_mem _, funext fun _ => ?_⟩
      · simp [value, ne_of_mem_of_not_mem hl hc]
      · simpa using! congrFun value c
    have preimage : (S I).infComap (jetRow (D.markedPoint c.1) E c.2) (U c) = S (insert c I) := by
      simp only [S, inf_insert, Sub.infComap_eq_inf_comap]
      exact inf_comm ..
    have below (j) (lt : j < c.2.1) : jetRow (D.markedPoint c.1) E j ∈ (S I).hom (U c) :=
      fun x hx =>
      (D.weightedFlag c.1).antitone_step (sub_le_sub_left (mod_cast lt.le) _)
        (mem_S.1 hx ⟨c.1, j, lt.trans c.2.2⟩ (lower _ lt))
    have mem : S I ∈ 𝒟 _ := d.isClosedUnderMatrices.finset_inf d.top_mem I fun c _ =>
      d.isClosedUnderMatrices.comap_mem d.top_mem _ (hU c)
    have few : m c.1 ≤ E := range_eq ▸ single_le_sum_of_canonicallyOrdered (mem_univ _)
    obtain ⟨g, small⟩ := nodes c.1
    have slope : f (S I) + (d.deg (U c) + L.degreeChange s η (U c)) ≤
        f (S (insert c I)) + (0 + L.degreeChange s η ⊤) +
          ((a c.1 - 1 / 2) * l c.1 - c.2 * l c.1 - 0) * (1 - dim (U c)) + ε₀ := by
      simpa only [image, preimage, d.deg_top, dim_top, map_one, meanLogAbs_one, Fintype.card_unit,
        Nat.cast_one] using d.slope_inequality_jetRow hb right pos small (by omega) mem
          (hU c) below (L.mapsLattices_pow ..)
    linear_combination slope
  have void (v) : (D.weightedFlag v).step (a v - m v) = ⊤ :=
    (D.hasIntegerJumps v).isBounded.top _ (by simp [m])
  have last : S univ = (D').sections E := by
    simp [Sub.ext_iff, mem_S, U, g, C, (D').sections_eq_comap void]
  have node (v) : ∑ j, cost ⟨v, j⟩ = d.height (D.weightedFlag v) -
      L.pair s ((D.weightedFlag v).translate (D.jumpBound v)) η -
        Real.log (r v) / 2 * (‖D.weightedFlag v‖ ^ 2 - a v ^ 2) := by
    have rates (n : ℕ) : ∑ j : Fin n, (a v - j - 1 / 2 : ℝ) = n * (a v - n / 2) := by
      induction n <;> simp_all [Fin.sum_univ_castSucc, -sum_sub_distrib]
      ring
    simp only [cost, rate, U]
    rw [sum_sub_distrib, ← sum_mul, rates, (sum_range _).symm.trans
      (d.sum_deg_add_degreeChange_add_mul_dim (D.hasIntegerJumps v) (le v) (l v)), Nat.cast_add]
    ring
  calc f ⊤ - f ((D').sections E)
    _ ≤ f ⊤ - (f (S ∅) + ∑ c, -(cost c + ε)) := by grw [add_sum_le_of_insert _ step, last]
    _ = ∑ v, ∑ j, cost ⟨v, j⟩ + E * ε := by
        simp [S, C, range_eq, sum_add_distrib, ← Fintype.sum_sigma]
    _ = _ := by simp only [node, ε]

local notation "y" => D.harderNarasimhanAt x
local notation "ρ" => (D.totalJumpBound : ℝ)

theorem height_harderNarasimhanAt_le (card : Fintype.card κ = E)
    (off : ↑x ∉ Set.range D.markedPoint)
    {r₀ : ℝ≥0} {c : 𝓞 K} {γ g} (capacity : γ = Real.log r₀ + meanLogAbs (c : K))
    (small : IsSmallOnDisc b ϱ x r₀ (N * Real.exp ((ρ - 1 / 2) * γ)) g)
    (maps : ∀ e n : ℕ, e + 1 + n = E → L.MapsLattices s row[g, n] (c ^ n)
      (((D').sectionMultiples x E (e + 1)).map A) (η · |>.pow κ) u) :
    d.height y + ∑ k, Real.log (ϱ k) - L.pair s ((y).translate ρ) u ≤
      ∑ v, (d.height (D.weightedFlag v) -
        L.pair s ((D.weightedFlag v).translate (D.jumpBound v)) η -
          Real.log (r v) / 2 * (‖D.weightedFlag v‖ ^ 2 - a v ^ 2)) -
            γ / 2 * (‖y‖ ^ 2 - ρ ^ 2) + 2 * E * (1 + ε₀) := by
  let S := (D').sectionMultiples x E
  let δ (e) := deg' (S e)
  let V (e : ℕ) := (y).step ((∑ v, a v :) - e)
  let rate (e : ℕ) := ((∑ v, a v :) - e - 1 / 2) * -γ
  let ε := ε₀
  have step (e) (he : e ∈ range E) :
      δ (e + 1) - δ e ≤ d.deg (V e) + L.degreeChange s u (V e) + rate e * dim (V e) + ε := by
    obtain ⟨n, he⟩ : ∃ n, e + 1 + n = E := Nat.le.dest (mem_range.1 he)
    obtain ⟨lower, image, kernel⟩ := (D').jetRow_sectionMultiples off he
    rw [D.harderNarasimhanAt_withBounds] at image
    have rate_eq : (ρ - 1 / 2) * γ - n * Real.log r₀ - n * meanLogAbs (c : K) = rate e := by
      linear_combination n * capacity -
        γ * (mod_cast he.trans hE : (e + 1 + n : ℝ) = (∑ v, a v :) + ρ)
    have mem : S (e + 1) ∈ 𝒟 _ := d.isClosedUnderMatrices.map _ _
      ((D').sections_mem d.isClosedUnderMatrices d.top_mem stepsIn _)
    have slope : δ (e + 1) ≤
        δ e + (d.deg (V e) + L.degreeChange s u (V e)) + rate e * dim (V e) + ε := by
      simpa only [S, image, kernel, map_pow, meanLogAbs_pow, rate_eq, d.deg_bot, dim_bot,
        L.degreeChange_bot, add_zero, sub_zero] using!
          d.slope_inequality_jetRow hb right pos small (by omega) mem
            (d.isClosedUnderMatrices.bot _) lower (maps e n he)
    linear_combination slope
  have at_point := calc deg' ((D').sections E)
    _ = ∑ e ∈ range E, (δ (e + 1) - δ e) := by simp [sum_range_sub δ, δ, S, L.degreeChange_bot]
    _ ≤ L.pair s ((y).translate ρ) u - d.height y + -γ / 2 * (‖y‖ ^ 2 - ρ ^ 2) + E * ε := by
        grw [sum_le_sum step, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          ← d.sum_deg_add_degreeChange_add_mul_dim (D.hasIntegerJumps_harderNarasimhanAt x)
            (sum_le_sum fun v _ => le v), ← hE]
  have onto : Sub.map A (⊤ : M.Sub _) = ⊤ := by
    classical exact Sub.map_top_of_mul_eq_one <|
      (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp [card])).1 right
  have whole : ∑ k, Real.log (ϱ k) - E * Real.log 2 - E * Real.log 2 + E * L.degreeChange s η ⊤ ≤
      deg' ⊤ := by
    grw [onto, ← d.sum_log_le_boxDeg_top pos]
    simp [Real.log_div, (pos _).ne', card, GlobalLattices.degreeChange, Filtration.pow_eq_box,
      Filtration.mean_pi, mul_sum, mul_left_comm]
  have log_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linear_combination at_point + whole + 2 * E * log_le +
    d.boxDeg_top_sub_sections_le (η := η) hb right pos stepsIn le hE nodes

end SubspaceHeight

