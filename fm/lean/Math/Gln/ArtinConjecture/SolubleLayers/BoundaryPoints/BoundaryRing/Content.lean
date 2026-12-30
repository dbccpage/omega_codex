import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Points
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.GaussNorms

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P P.Disc IsUltrametricDist IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {C T σ ι : Type} [NormedField C]

theorem norm_le_iff [IsUltrametricDist C] {a b : C} {r : ℝ} (h : ‖a - b‖ ≤ r) : ‖a‖ ≤ r ↔ ‖b‖ ≤ r :=
  ⟨fun k => by simpa using (norm_add_le_max a (b - a)).trans (max_le k (norm_sub_rev a b ▸ h)),
    fun k => by simpa using (norm_add_le_max b (a - b)).trans (max_le k h)⟩

variable [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C)

theorem exists_basis : ∃ (α : Type) (_ : Nonempty α) (v : α → WittVector p B.T),
    (∀ w, ∃ (s : Finset α) (c : α → WittVector p B.k) (w' : _), w = ∑ i ∈ s, WittVector.map B.jT (c i) * v i + p * w') ∧
    ∀ (s : Finset α) (c : α → C), ∀ i ∈ s, ‖c i‖ ≤ ‖∑ i ∈ s, c i • B.wit (v i)‖ := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  let _ := B.jT.toAlgebra
  obtain ⟨α, b⟩ := Module.Free.exists_basis (R := B.k) (M := B.T)
  have key (s : Finset α) (c : α → WittVector p B.k) : WittVector.constantCoeff
      (∑ i ∈ s, WittVector.map B.jT (c i) * WittVector.teichmuller p (b i)) = ∑ i ∈ s, (c i).coeff 0 • b i := by
    simp only [map_sum, map_mul]; rfl
  refine ⟨α, b.index_nonempty, fun i => WittVector.teichmuller p (b i), fun w => ?_, fun s c i hi => ?_⟩
  · refine ⟨(b.repr (w.coeff 0)).support, fun i => WittVector.teichmuller p (b.repr (w.coeff 0) i), ?_⟩
    simp only [← sub_eq_iff_eq_add']
    refine (p_dvd_iff _).2 ?_
    rw [map_sub, key, sub_eq_zero]
    exact (b.linearCombination_repr _).symm
  obtain ⟨o, ho, mx⟩ := s.exists_max_image (‖c ·‖) ⟨i, hi⟩
  refine (mx i hi).trans ?_
  by_cases c0 : c o = 0
  · simp [c0]
  choose! w hw using fun i hi => exists_residue B (c := c i / c o) (by rw [norm_div]; exact div_le_one_of_le₀ (mx i hi) (norm_nonneg _))
  have h1 : ‖∑ i ∈ s, B.j (w i) • B.wit (WittVector.teichmuller p (b i))‖ = 1 := by
    simp only [Algebra.smul_def, ← B.witt_map_eq_algebraMap, ← map_mul, ← map_sum]
    obtain ⟨u, hu⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ fun e => by
      obtain ⟨z, hz⟩ := (p_dvd_iff _).2 (linearIndependent_iff'.1 b.linearIndependent s _ ((key s w).symm.trans e) o ho)
      have := hw o ho
      rw [div_self c0, sub_eq_add_neg, norm_add_of_lt, norm_one] at this
      · exact this.false
      simpa [hz] using (mul_le_of_le_one_right (norm_nonneg _) (B.norm_j z)).trans_lt (norm_p_lt' p C)).exists_right_inv
    refine (B.norm_witt_le_one _).antisymm (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (B.norm_witt_le_one u)))
    rw [← norm_mul, ← map_mul, hu]; simp
  have h2 : ‖∑ i ∈ s, (c i / c o - B.j (w i)) • B.wit (WittVector.teichmuller p (b i))‖ < 1 :=
    Finset.sum_induction _ (‖·‖ < 1) (fun a b ha hb => (norm_add_le_max a b).trans_lt (max_lt ha hb)) (by simp) fun i hi => by
      rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) (B.norm_witt_le_one _)).trans_lt (hw i hi)
  have := congrArg (‖c o‖ * ·) ((norm_add_of_lt (h2.trans_eq h1.symm)).trans h1)
  simp only [← Finset.sum_add_distrib, ← add_smul, add_sub_cancel, ← norm_smul, Finset.smul_sum, smul_smul,
    mul_div_cancel₀ _ c0, mul_one] at this
  exact this.ge

variable [CommRing T] {B} {O : Over T B}

def Over.Pt.app (x : O.Pt) : O.tens →+* B.F := (Pi.evalRingHom _ x).comp O.tens.val.toRingHom

@[simp] theorem Over.Pt.app_algebraMap (x : O.Pt) (a : T) : x.app (algebraMap _ _ a) = algebraMap C _ (x a) := rfl

@[simp] theorem Over.Pt.app_smul (x : O.Pt) (a : T) (u) : x.app (a • u) = x a • x.app u := (Algebra.smul_def _ _).symm

variable (O) in
def Over.wit : WittVector p B.T →+* O.tens :=
  ((Pi.constRingHom O.Pt B.F).comp B.wit).codRestrict O.tens fun w => Algebra.subset_adjoin ⟨w, rfl⟩

@[simp] theorem Over.Pt.app_wit_eq_wit (x : O.Pt) (w) : x.app (O.wit w) = B.wit w := rfl

theorem mem_span_range_wit (u : O.tens) : u ∈ Submodule.span T (Set.range O.wit) := by
  have := (Algebra.adjoin_eq_span T (MonoidHom.mrange ((Pi.constRingHom O.Pt B.F).comp B.wit) : Set (O.Pt → B.F))).le u.2
  rw [Submonoid.closure_eq] at this
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := O.tens.val.toLinearMap) Subtype.val_injective, ← Set.range_comp]
  exact this

theorem exists_const {b : B.F} (h : b ∈ B.O O.W) : ∃ u : O.tens, ∀ x : O.Pt, x.app u = b := by
  refine ⟨⟨fun _ => b, (Subring.closure_le (t := O.tens.toSubring.comap (Pi.constRingHom O.Pt B.F))).2 ?_ h⟩, fun _ => rfl⟩
  rintro _ (⟨w, rfl⟩ | ⟨w, hw, rfl⟩)
  · exact (O.wit w).2
  have e : algebraMap T (O.Pt → B.F) (O.str (.C ⟨w, hw⟩)) = fun _ => algebraMap C _ w :=
    funext fun x => congrArg (algebraMap C B.F) (x.lin _)
  have := O.tens.algebraMap_mem (O.str (.C ⟨w, hw⟩))
  rwa [e] at this

variable [CA.IsCNL T]

variable (O) in
def Over.coeffs : Subring (O.Pt → B.F) where
  carrier := {g | O.IsCoeff g}
  zero_mem' := ⟨fun _ => 0, by simp, fun _ => tendsto_const_nhds⟩
  one_mem' := ⟨fun _ => 1, by simp, fun _ => tendsto_const_nhds⟩
  neg_mem' := fun ⟨u, h, k⟩ => ⟨fun n => -u n, fun n => by convert neg_mem (h n) using 1; ring, fun x => (k x).neg⟩
  add_mem' := fun ⟨u, h, k⟩ ⟨v, h', k'⟩ =>
    ⟨fun n => u n + v n, fun n => by convert add_mem (h n) (h' n) using 1; ring, fun x => (k x).add (k' x)⟩
  mul_mem' := fun ⟨u, h, k⟩ ⟨v, h', k'⟩ => ⟨fun n => u n * v n, fun n => by
    simp only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h h' ⊢
    exact Ideal.mul_sub_mul_mem _ (h n) (h' n), fun x => (k x).mul (k' x)⟩

theorem lift_cauchy {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] (I : Ideal T) (L : M →ₗ[T] N)
    (hL : I • ⊤ ⊔ LinearMap.range L = ⊤) (u : ℕ → N) (hu : ∀ n, u (n + 1) - u n ∈ I ^ n • (⊤ : Submodule T N)) :
    ∃ h : AdicCompletion.AdicCauchySequence I M, ∀ n, L (h n) - u n ∈ I ^ n • (⊤ : Submodule T N) := by
  obtain ⟨h, e⟩ := AdicCompletion.map_surjective_of_mkQ_comp_surjective (I := I) (f := L)
    (by rwa [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top])
    (AdicCompletion.mk I N (.mk I N u fun n => (SModEq.sub_mem.2 (hu n)).symm))
  obtain ⟨h, rfl⟩ := AdicCompletion.mk_surjective I M h
  exact ⟨h, fun n => (Submodule.Quotient.eq _).1 (congrArg (·.val n) e)⟩

variable (O) in
def Over.HasContent (N : O.Pt → ℝ) : Prop :=
  ∃ (α : Type) (_ : Nonempty α) (a : α → T), ∀ x : O.Pt, IsGreatest (Set.range fun i => ‖x (a i)‖) (N x)

theorem Over.IsCoeff.content {g : O.Pt → B.F} (hg : O.IsCoeff g) : O.HasContent (‖g ·‖) := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨u, hu, lim⟩ := hg
  obtain ⟨α, _, v, v1, v2⟩ := exists_basis B
  let L := Finsupp.linearCombination T fun i => O.wit (v i)
  obtain ⟨h, hh⟩ := lift_cauchy (maximalIdeal T) L (eq_top_iff.2 fun z _ => Submodule.span_le.2 (Set.range_subset_iff.2 fun w => by
    obtain ⟨s, c, w', rfl⟩ := v1 w
    rw [map_add, map_sum, map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul T, add_comm]
    refine Submodule.add_mem_sup (Submodule.smul_mem_smul O.p_mem trivial) (sum_mem fun i _ =>
      ⟨.single i (O.str (.C ⟨_, O.j_mem (c i)⟩)), Subtype.ext (funext fun x => ?_)⟩)
    change x.app (L _) = x.app (O.wit _)
    simp [L, x.lin, B.witt_map_eq_algebraMap, Algebra.smul_def]) (mem_span_range_wit z)) u hu
  choose a ha using fun i => IsPrecomplete.prec' (I := maximalIdeal T) (fun n => h n i)
    (AdicCompletion.AdicCauchySequence.map _ (Finsupp.lapply i) h).2
  refine ⟨α, ‹_›, a, fun x => ?_⟩
  have le1 (z : O.tens) : ‖x.app z‖ ≤ 1 := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_range_wit z)
    rw [map_finsuppSum]
    exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun w _ => by
      simpa [norm_smul] using mul_le_one₀ (x.norm_le _) (norm_nonneg _) (B.norm_witt_le_one w)
  have key {r : ℝ} (r0 : 0 < r) : ‖g x‖ ≤ r ↔ ∀ i, ‖x (a i)‖ ≤ r := by
    obtain ⟨n, h1, h2⟩ := ((x.eventually r0).and ((tendsto_iff_norm_sub_tendsto_zero.1 (lim x)).eventually_le_const r0)).exists
    have h3 : ‖x.app (L (h n) - u n)‖ ≤ r := Submodule.smul_induction_on (hh n)
      (fun b hb z _ => by simpa [norm_smul] using (mul_le_of_le_one_right (norm_nonneg _) (le1 z)).trans (h1 b hb))
      fun _ _ a b => by rw [map_add]; exact (norm_add_le_max _ _).trans (max_le a b)
    have h4 (i) : ‖x (h n i) - x (a i)‖ ≤ r := by rw [← map_sub]; exact h1 _ (by simpa [SModEq.sub_mem] using ha i n)
    rw [map_sub] at h3
    refine ((norm_le_iff h3).trans (norm_le_iff h2)).symm.trans (Iff.trans ?_ (forall_congr' fun i => norm_le_iff (h4 i)))
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, x.app_smul, x.app_wit_eq_wit]
    refine ⟨fun k i => ?_, fun k => norm_sum_le_of_forall_le_of_nonneg r0.le fun i _ => ?_⟩
    · by_cases e : h n i = 0
      exacts [by simp [e, r0.le], (v2 _ (fun i => x (h n i)) i (Finsupp.mem_support_iff.2 e)).trans k]
    · rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) (B.norm_witt_le_one _)).trans (k i)
  obtain ⟨o, ho⟩ := exists_max x.hom x.norm_le a
  have ub (i) : ‖x (a i)‖ ≤ ‖g x‖ := le_of_forall_gt_imp_ge_of_dense fun r hr => (key ((norm_nonneg _).trans_lt hr)).1 hr.le i
  exact ⟨⟨o, (ub o).antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr =>
    (key ((norm_nonneg _).trans_lt hr)).2 fun i => (ho i).trans hr.le)⟩, Set.forall_mem_range.2 ub⟩

theorem Over.HasContent.exists_eq {N} (h : O.HasContent N) (x : O.Pt) : ∃ a, ‖x a‖ = N x :=
  let ⟨_, _, _, h⟩ := h; let ⟨_, h⟩ := (h x).1; ⟨_, h⟩

theorem Over.HasContent.le_one {N} (h : O.HasContent N) (x : O.Pt) : N x ≤ 1 := let ⟨a, h⟩ := h.exists_eq x; h ▸ x.norm_le a

theorem tendsto_limitNorm (x : ℕ → O.Pt) (a : T) : Tendsto (fun j => ‖x j a‖) (hyperfilter ℕ) (𝓝 (limitNorm x a)) :=
  let ⟨r, _, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds ((hyperfilter ℕ).map fun j => ‖x j a‖)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun j => ⟨norm_nonneg _, (x j).norm_le a⟩)))
  tendsto_nhds_limUnder ⟨r, h⟩

theorem limitNorm_nonneg (x : ℕ → O.Pt) (a : T) : 0 ≤ limitNorm x a := ge_of_tendsto' (tendsto_limitNorm x a) fun _ => norm_nonneg _
theorem limitNorm_le_one (x : ℕ → O.Pt) (a : T) : limitNorm x a ≤ 1 := le_of_tendsto' (tendsto_limitNorm x a) fun j => (x j).norm_le a
theorem limitNorm_one (x : ℕ → O.Pt) : limitNorm x 1 = 1 := tendsto_nhds_unique (tendsto_limitNorm x 1) (by simp)

theorem limitNorm_mul (x : ℕ → O.Pt) (a b : T) : limitNorm x (a * b) = limitNorm x a * limitNorm x b :=
  tendsto_nhds_unique (tendsto_limitNorm x _) (by simpa using (tendsto_limitNorm x a).mul (tendsto_limitNorm x b))

variable {f g : O.Pt → Chars p σ → B.F}

theorem val_spec [Nonempty ι] {a : ι → T} (h : ∀ x : O.Pt, IsGreatest (Set.range fun i => ‖x (a i)‖) (gauss (f x))) (x : ℕ → O.Pt) :
    Tendsto (fun j => gauss (f (x j))) (hyperfilter ℕ) (𝓝 (val x f)) ∧ IsGreatest (Set.range fun i => limitNorm x (a i)) (val x f) := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨s, hs⟩ := exists_finset C a
  obtain ⟨i, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) s.finite_toSet).1
    (.of_forall fun j => hs (x j).hom (x j).norm_le)
  have lim : Tendsto (fun j => gauss (f (x j))) (hyperfilter ℕ) (𝓝 (limitNorm x (a i))) := (tendsto_limitNorm x _).congr'
    (hi.mono fun j hj => ((h (x j)).unique ⟨⟨i, rfl⟩, Set.forall_mem_range.2 hj⟩).symm)
  rw [val, lim.limUnder_eq]
  exact ⟨lim, ⟨i, rfl⟩, Set.forall_mem_range.2 fun k =>
    le_of_tendsto_of_tendsto (tendsto_limitNorm _ _) (tendsto_limitNorm _ _) (hi.mono fun _ h => h k)⟩

variable [Fintype σ] {ξ : ℕ → Chars p σ}

theorem mem_ring : f ∈ O.ring σ ↔
    ∃ a : O.Pt → MvPowerSeries σ B.F, (∀ m, O.IsCoeff fun x => (a x).coeff m) ∧ f = fun x => ev (a x) := by
  refine ⟨fun h => ?_, fun h => Subring.subset_closure h⟩
  let j (x : O.Pt) : O.coeffs →+* B.F := (Pi.evalRingHom _ x).comp O.coeffs.subtype
  let E : MvPowerSeries σ O.coeffs →+* O.Pt → Chars p σ → B.F :=
    RingHom.pi fun x => RingHom.pi (evHom (j x) fun a => (Over.IsCoeff.content a.2).le_one x)
  obtain ⟨a, rfl⟩ := (Subring.closure_le (t := E.range)).2 (by rintro _ ⟨a, h, rfl⟩; exact ⟨fun m => ⟨_, h m⟩, rfl⟩) h
  exact ⟨fun x => a.map (j x), fun m => (a.coeff m).2, rfl⟩

theorem norm_le_one (hf : f ∈ O.ring σ) (x χ) : ‖f x χ‖ ≤ 1 := by
  obtain ⟨a, h, rfl⟩ := mem_ring.1 hf
  exact norm_ev_le (fun m => (h m).content.le_one x) χ

theorem norm_le_gauss (hf : f ∈ O.ring σ) (x χ) : ‖f x χ‖ ≤ gauss (f x) :=
  le_ciSup (f := (‖f x ·‖)) ⟨1, Set.forall_mem_range.2 (norm_le_one hf x)⟩ χ

theorem tendsto_gauss (hf : f ∈ O.ring σ) (x) (h : IsSteep ξ) : Tendsto (fun i => ‖f x (ξ i)‖) atTop (𝓝 (gauss (f x))) := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨a, ha, rfl⟩ := mem_ring.1 hf
  obtain ⟨m, h1, h2⟩ := h.tendsto_ev x.hom x.norm_le (a := a x) fun m => (ha m).content.exists_eq x
  rwa [← gauss_ev (p := p) h1] at h2

theorem content (hf : f ∈ O.ring σ) : O.HasContent fun x => gauss (f x) := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨a, ha, rfl⟩ := mem_ring.1 hf
  choose α ne b hb using fun m => (ha m).content
  have ne : Nonempty (Sigma α) := (ne 0).map (⟨0, ·⟩)
  refine ⟨_, ne, fun i => b i.1 i.2, fun x => ?_⟩
  obtain ⟨o, ho⟩ := exists_max x.hom x.norm_le fun i : Sigma α => b i.1 i.2
  have h1 (m) : ‖(a x).coeff m‖ ≤ ‖x (b o.1 o.2)‖ := let ⟨i, e⟩ := (hb m x).1; e.ge.trans (ho ⟨m, i⟩)
  have e := (h1 o.1).antisymm ((hb o.1 x).2 ⟨o.2, rfl⟩)
  dsimp only
  rw [gauss_ev fun m => (h1 m).trans e.ge, e]
  exact ⟨⟨o, rfl⟩, Set.forall_mem_range.2 ho⟩

theorem tendsto_val (hf : f ∈ O.ring σ) (x : ℕ → O.Pt) : Tendsto (fun j => gauss (f (x j))) (hyperfilter ℕ) (𝓝 (val x f)) :=
  let ⟨_, _, _, h⟩ := content hf; (val_spec h x).1

theorem val_le_one (hf : f ∈ O.ring σ) (x : ℕ → O.Pt) : val x f ≤ 1 :=
  le_of_tendsto' (tendsto_val hf x) fun _ => (content hf).le_one _

theorem gauss_mul (hf : f ∈ O.ring σ) (hg : g ∈ O.ring σ) (x) : gauss ((f * g) x) = gauss (f x) * gauss (g x) :=
  have h := isSteep_xi B.toRoots (exists_injective_nat σ).choose_spec
  tendsto_nhds_unique (tendsto_gauss (mul_mem hf hg) x h) (by simpa using (tendsto_gauss hf x h).mul (tendsto_gauss hg x h))

theorem val_mul (hf : f ∈ O.ring σ) (hg : g ∈ O.ring σ) (x : ℕ → O.Pt) : val x (f * g) = val x f * val x g :=
  (((tendsto_val hf x).mul (tendsto_val hg x)).congr fun _ => (gauss_mul hf hg _).symm).limUnder_eq

theorem Over.Pt.summable (x : O.Pt) {e : ℕ → T} (he : ∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ maximalIdeal T ^ n) {b : ℕ → B.F} {M : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ M) : Summable fun i => x (e i) • b i := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Tendsto.zero_smul_isBoundedUnder_le ?_ (isBoundedUnder_of ⟨M, hb⟩))
  rw [Nat.cofinite_eq_atTop, Metric.nhds_basis_closedBall.tendsto_right_iff]
  exact fun r hr => let ⟨n, h⟩ := x.cont hr; (he n).mono fun _ k => mem_closedBall_zero_iff.2 (h _ k)

theorem measure_mem {e : ℕ → T} (he : ∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ maximalIdeal T ^ n)
    {μ : ℕ → (Multiplicative (σ → ℤ_[p]) → PadicAlgCl p) →ₗ[PadicAlgCl p] B.F} (h : ∀ i, IsMeasure (μ i))
    (hO : ∀ i m, μ i (mahler m) ∈ B.O O.W) : (fun x χ => ∑' i, x (e i) • μ i fun g => χ g) ∈ O.ring σ := by
  obtain ⟨a, ha⟩ : ∃ a : O.Pt → MvPowerSeries σ B.F, ∀ x m, HasSum (fun i => x.hom (e i) • μ i (mahler m)) ((a x).coeff m) :=
    ⟨fun x m => ∑' i, x (e i) • μ i (mahler m), fun x m => (x.summable he fun i => (h i).norm_coeff m).hasSum⟩
  refine mem_ring.2 ⟨a, fun m => ?_, funext₂ fun x χ => HasSum.tsum_eq ?_⟩
  · choose u hu using fun i => exists_const (hO i m)
    obtain ⟨N, mono, hN⟩ := extraction_forall_of_eventually fun n => eventually_forall_ge_atTop.2 (he n)
    refine ⟨fun n => ∑ i ∈ .range (N n), e i • u i, fun n => ?_, fun x =>
      ((ha x m).tendsto_sum_nat.comp mono.tendsto_atTop).congr fun n => ?_⟩
    · rw [← Finset.sum_Ico_eq_sub _ (mono n.lt_succ_self).le]
      exact sum_mem fun i hi => Submodule.smul_mem_smul (hN n i (Finset.mem_Ico.1 hi).1) trivial
    · change _ = x.app _
      simp [hu]
  refine (hasSum_ev_of_coeff (a := fun i => algebraMap C B.F (x (e i)) • series (μ i)) (M := 1 * 1) (by simp)
    (fun i m => norm_mul_le_of_le (by simpa using x.norm_le _) ((h i).norm_coeff m))
    (fun m => (ha x m).congr_fun fun _ => (Algebra.smul_def _ _).symm) χ).congr_fun fun i => ?_
  rw [ev_smul, (h i).ev_series, Algebra.smul_def]

end ArtinSoluble.D.BoundaryPointRing
