import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Points
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.TangentImage
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section
namespace ArthurParameters.Cut.Carrier.Model
open RamanujanBound Variety Function Filter Jet
variable {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {X : Variety k} [X.Projective] [IsDomain X.A] [X.Integral] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T}
set_option linter.unusedSectionVars false
variable {i : Bool} (c : 𝒦.Site i) {R : 𝒦.Model} {d : 𝒦.Deg} {a : R.M.A} {y : (T i).B.Point} {s m : (T i).B.A}

variable (R) in
def jet : R.M.A →+* Jet (T i).core 2 := (tr _ 2).comp ((𝒦.chart c).pull.comp R.val).toRingHom

theorem jet_sum {ι : Type} [Fintype ι] {a : ι → R.M.A} {m : ι → (T i).B.A} (h : ∀ j, of _ 2 s * R.jet c (a j) = of _ 2 (m j)) (ξ : ι → k) :
    of _ 2 s * R.jet c (∑ j, ξ j • a j) = of _ 2 (∑ j, ξ j • m j) := by
  have (r : k) : R.jet c (algebraMap k _ r) = of _ 2 (algebraMap k _ r) := by
    rw [← tr_algebraMap, ← IsScalarTower.algebraMap_apply]; exact congrArg (tr _ 2) (AlgHom.commutes _ r)
  simp only [map_sum, Finset.mul_sum, Algebra.smul_def, map_mul, this, ← h, mul_left_comm]

theorem eventually_family {ι : Type} [Finite ι] {g : X.G} (F : ι → (T i).Formal) (h : ∀ j, F j ∈ (T i).formalDegree ((𝒦.chart c).deg g)) :
    ∀ᶠ R in 𝒦.large, ∃ (p : ℕ) (a : ι → R.M.A), ∀ j, a j ∈ R.part (𝒦.least (g + p • 𝒦.L i)) ∧ R.jet c (a j) = tr _ 2 (F j) := by
  obtain ⟨p, H⟩ := (𝒦.eventually_jet c g 2).exists
  choose f hf e using fun j => H _ (h j)
  filter_upwards [eventually_all.2 fun j => eventually_has (mem_least (hf j))] with R h
  choose a ha v using fun j => R.mem_has.1 (h j)
  exact ⟨p, a, fun j => ⟨ha j, (v j ▸ e j :)⟩⟩

theorem eventually_forms {ι : Type} [Finite ι] {q : ℕ} (F : ι → (T i).B.A) (h : ∀ j, F j ∈ (T i).B.deg (𝒦.a i • q • (T i).lam)) :
    ∀ᶠ R in 𝒦.large, ∃ (b : Bool → ℕ) (n : 𝒦.Sites → ℤ) (a : ι → R.M.A), b (!i) = q ∧
      ∀ j, a j ∈ R.part (∑ i, b i • 𝒦.L i, n) ∧ of _ 2 1 * R.jet c (a j) = of _ 2 (F j) :=
  (eventually_family c (g := q • 𝒦.L !i) (fun j => algebraMap _ _ (F j)) fun j => algebraMap_mem (mem_deg_of_eq (h j) (by rw [map_nsmul, 𝒦.far, smul_comm]))).mono
    fun _ ⟨p, a, H⟩ => ⟨fun j => if j = i then p else q, _, a, by simp, fun j => ⟨mem_deg_of_eq (H j).1 (Prod.ext (by cases i <;> simp [add_comm]) rfl), by simpa using (H j).2⟩⟩

variable {c} (hy : y ∈ (T i).B.zeros (T i).core) (h : a ∈ R.part d) (n : s ∉ y.ideal) (e : of _ 2 s * R.jet c a = of _ 2 m)
include hy h n e

theorem mem_out_pt : a ∈ (R.out ((𝒦.chart c).pt y)).ideal ↔ m ∈ y.ideal :=
  (mem_out h).trans ((Chart.mem_van _ hy (val_sec h)).trans (Cone.value_eq_zero hy n e))

theorem sq_of_critical (mem : m ∈ y.ideal) (cr : Smoothness.Critical k (R.out ((𝒦.chart c).pt y)).ideal a) : ∃ b ∉ y.ideal, b * m ∈ y.ideal ^ 2 := by
  obtain ⟨b, nb, sq⟩ := Cut.near_of_mem (X := R.M) h (Cut.sq_of_critical ((mem_out_pt hy h n e).2 mem) cr)
  obtain ⟨Λ, _, β, unit, ker⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (β : (T i).B.A →+* Λ), (∀ {s}, s ∉ y.ideal → IsUnit (β s)) ∧ ∀ m, β m = 0 ↔ ∃ b ∉ y.ideal, b * m ∈ y.ideal ^ 2 :=
    ⟨_, _, (Ideal.Quotient.mk ((y.ideal ^ 2).map (algebraMap _ y.Ring))).comp (algebraMap ..), fun h => (y.isUnit_ring_iff.2 h).map (Ideal.Quotient.mk _),
      fun _ => Ideal.Quotient.eq_zero_iff_mem.trans (IsLocalization.algebraMap_mem_map_algebraMap_iff y.ideal.primeCompl _ _ _)⟩
  have zero : y.ideal ^ 2 ≤ RingHom.ker β := fun a h => (ker a).2 ⟨1, y.ideal.one_notMem, by simpa⟩
  obtain ⟨φ, hφ⟩ := exists_eval (I := (T i).core) (n := 2) β y (fun _ => unit) fun _ h => zero (Ideal.pow_right_mono hy 2 h)
  have eq {s m u} (h : of (T i).core 2 s * u = of _ 2 m) : β s * φ u = β m := by rw [← hφ, ← hφ, ← h, map_mul]
  have le : (R.out ((𝒦.chart c).pt y)).ideal ≤ (y.ideal.map β).comap (φ.comp (R.jet c)) := le_of_forms fun f mf =>
    let ⟨_, hs, _, q⟩ := exists_den (R.jet c f.val) y
    (Ideal.unit_mul_mem_iff_mem (y.ideal.map β) (unit hs)).1 (Set.mem_of_eq_of_mem (eq q) (Ideal.mem_map_of_mem β ((mem_out_pt hy f.mem hs q).1 mf)))
  have := Ideal.le_comap_pow _ 2 (Ideal.pow_right_mono le 2 sq)
  rw [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker β).2 zero] at this
  obtain ⟨t, ht, u, q⟩ := exists_den (R.jet c b.val) y
  refine (ker m).1 ((unit (mt (mem_out_pt hy b.mem ht q).2 nb)).mul_right_eq_zero.1 ?_)
  rw [← eq q, ← eq e, mul_mul_mul_comm, show φ _ * φ _ = 0 by simpa using this, mul_zero]

omit hy h n e

theorem eventually_detects (c : 𝒦.Site false) (z : (T false).Detector) : ∀ᶠ R in 𝒦.large, R.rees.Detects ((𝒦.chart c).pt ((T false).point z.z)) := by
  classical
  have := Fintype.ofFinite z.σ
  have hz : (T false).point z.z ∈ (T false).B.zeros (T false).core := Cone.mem_core.2 ((T false).memIdealOfMemInvariantSubvarieties z.mem)
  obtain ⟨b, pos, deg⟩ := z.η_deg
  let ε := (Fintype.equivFin (T false).ι).symm
  choose n hn S hS free using fun p : (space k z.σ).Point => ((ordinary_space k z.σ).polarises.ample.dim_lt_iff (isClosed_Ici (a := p)) (d := p.dim + 1)).1
    fun _ l => Nat.lt_succ_of_le (Point.dim_anti l)
  filter_upwards [eventually_family c (g := 0) (fun l => (T false).germ ((T false).coord (ε l))) fun l => map_zero (𝒦.chart c).deg ▸ Cone.germ_mem (Cone.coord_mem _),
    eventually_forms c (q := b) (fun j : z.σ × z.σ => z.η.val j.1 * z.η.val j.2 ^ (𝒦.a false - 1)) fun j =>
      (T false).B.mul_mem (z.η.mem _) ((T false).B.pow_mem (z.η.mem _) _) (by rw [← succ_nsmul', Nat.sub_add_cancel (𝒦.a_pos _), deg]),
    (eventually_all_finset z.strata).2 fun p _ => eventually_forms c (q := n p * b) (fun j => z.η.map.ring (S p j) ^ 𝒦.a false) fun j =>
      (T false).B.pow_mem (mem_deg_of_eq (z.η.map.map_mem (hS p j)) (by rw [map_nsmul, mul_smul, ← deg]; exact congrArg _ (one_zsmul _))) _]
    with R ⟨r, π, hπ⟩ ⟨b', n', η, _, hη⟩ strata
  replace hπ (l) : π l ∈ R.part (𝒦.least (r • 𝒦.L false)) ∧ of _ 2 (T false).unitForm.val * R.jet c (π l) = of _ 2 ((T false).π (ε l)) :=
    ⟨zero_add (r • 𝒦.L false) ▸ (hπ l).1, by simpa [(hπ l).2] using congrArg (fun u => tr _ 2 ((T false).germ u)) ((T false).mul_coord (ε l))⟩
  have lies {p x y} (h : (T false).point z.z ≤ p) (l : (𝒦.chart c).pt p ≤ x) (o : R.rees.Over y x) :
      ∃ q, p ≤ q ∧ q ∈ (T false).B.zeros (T false).core ∧ (𝒦.chart c).pt q = x ∧ R.out ((𝒦.chart c).pt q) = y :=
    let ⟨q, e⟩ := Chart.exists_ge _ (mem_zeros_of_le hz h) l; ⟨q, e.1, mem_zeros_of_le hz (h.trans e.1), e.2, e.2 ▸ over_iff.1 o⟩
  have system := (irr_le_radical_span z.η.form).1 z.η.irr_le
  refine ⟨Chart.smooth_image _ hz z.smooth, _, r, _, n', π, _, inferInstance, b', η, fun l => ⟨(hπ l).1, fun y o => ?_⟩, fun j => (hη j).1, fun x y l o => ?_, fun x l => ?_⟩
  · exact over_iff.1 o ▸ (mem_out_pt hz (hπ l).1 (Cone.unitForm_notMem hz) (hπ l).2).2 (Cone.mem_core.1 hz _)
  · obtain ⟨q, -, hq, -, rfl⟩ := lies le_rfl l o
    obtain ⟨j, h⟩ := system q
    exact ⟨(j, j), (mem_out_pt hq (hη _).1 q.ideal.one_notMem (hη _).2).not.2 (q.isPrime.mul_notMem h (mt (q.isPrime.mem_of_pow_mem _) h))⟩
  obtain ⟨p, le, rfl⟩ := Chart.exists_ge _ hz l
  obtain ⟨q, le', max, gen⟩ := Point.exists_isMax_mem (x := p) (((z.strata.filter (¬ · ≤ z.η.map.pt p)).finite_toSet.isClosed_biUnion
    fun a _ => isClosed_Ici (a := a)).preimage z.η.map.continuous_pt).isOpen_compl (by simp)
  obtain ⟨a, ha, la, U, dim, H⟩ := z.cover q (le.trans le') max
  replace la : a ≤ z.η.map.pt p := by_contra fun n => gen (Set.mem_biUnion (Finset.mem_filter.2 ⟨ha, n⟩) la)
  obtain ⟨u, v, s, e, hs⟩ := strata a ha
  have hq := mem_zeros_of_le hz (le.trans le')
  refine ⟨a.dim, U.map (LinearEquiv.funCongrLeft k k ε).toLinearMap, by rwa [LinearEquiv.finrank_map_eq],
    ⟨u, v, s, (Nat.mul_pos (Nat.pos_of_ne_zero (hn a)) pos).trans_eq e.symm, fun j => (hs j).1, fun w y l o => ?_⟩,
    _, Chart.pt_mono _ (mem_zeros_of_le hz le) le', Chart.isMax_pt _ hq max, fun y' w y o' l max' o iff ξ cr => ?_⟩
  · obtain ⟨w, l, hw, -, rfl⟩ := lies le l o
    exact (free a _ (la.trans (z.η.map.pt_mono l))).imp fun j h => (mem_out_pt hw (hs j).1 w.ideal.one_notMem (hs j).2).not.2
      (mt (w.isPrime.mem_of_pow_mem _) (mt (z.η.map.mem_pt (hS a j)).2 h))
  obtain ⟨w, lw, hw, rfl, rfl⟩ := lies le_rfl l o
  obtain rfl := over_iff.1 o'
  replace max' := Chart.isMax_of_pt _ hw max'
  have lin {y} (hy : y ∈ (T false).B.zeros (T false).core) (ξ : _ → k) :=
    mem_out_pt hy (sum_mem fun j _ => Submodule.smul_mem _ (ξ j) (hη j).1) y.ideal.one_notMem (jet_sum c (fun j => (hη j).2) ξ)
  replace iff (ξ) := (lin hw ξ).symm.trans ((iff ξ).trans (lin hq ξ))
  obtain ⟨j, (nq : z.η.val j ∉ _)⟩ := system q
  have nw : z.η.val j ∉ w.ideal := fun m => q.isPrime.mul_notMem nq (mt (q.isPrime.mem_of_pow_mem (𝒦.a false - 1)) nq)
    (by simpa [Pi.single_apply, w.ideal.mul_mem_right _ m] using iff (Pi.single (j, j) 1))
  refine ⟨ξ ∘ ε.symm, H w lw max' (pt_eq_of_linear _ max' max nw nq fun l t m => ?_) _ ?_, by ext; simp⟩
  · refine (w.isPrime.mem_or_mem ?_).resolve_right (mt (w.isPrime.mem_of_pow_mem (𝒦.a false - 1)) nw)
    have := iff fun x => (if x = (l, j) then 1 else 0) - if x = (j, j) then t else 0
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    rw [← smul_mul_assoc, ← sub_mul] at this
    exact this.2 (q.ideal.mul_mem_right _ m)
  · simpa [← ε.sum_comp] using sq_of_critical hw (sum_mem fun j _ => Submodule.smul_mem _ (ξ j) (hπ j).1) (Cone.unitForm_notMem hw) (jet_sum c (fun j => (hπ j).2) ξ)
      (sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (Cone.mem_core.1 hw _)) cr

end ArthurParameters.Cut.Carrier.Model
