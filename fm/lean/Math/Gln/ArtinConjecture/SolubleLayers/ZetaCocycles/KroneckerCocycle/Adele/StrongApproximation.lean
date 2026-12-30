import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerDefs

noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real
namespace ArtinSoluble.Z.K.Ad
variable {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] {w : Pl k} {P : Set (Pl k)}

theorem of_dense {α β : Type} [TopologicalSpace β] {f : α → β} (d : DenseRange f) {U C : Set β} (o : IsOpen U) (c : IsClosed C)
    (h : ∀ a, f a ∈ U → f a ∈ C) : U ⊆ C :=
  (d.subset_closure_image_preimage_of_isOpen o).trans (c.closure_subset_iff.2 (image_subset_iff.2 h))

theorem v_alg (x : k) : Valued.v (algebraMap k (w.adicCompletion k) x) = w.valuation k x := w.valuedAdicCompletion_eq_valuation' x

theorem v_le {z : w.adicCompletion k} {m : k} : Valued.v z ≤ w.valuation k m ↔ ‖z‖ ≤ ‖algebraMap k (w.adicCompletion k) m‖ := by
  rw [← v_alg]; exact Valued.toNormedField.norm_le_iff.symm

theorem isClopen_v (w : Pl k) {m : k} (h : m ≠ 0) : IsClopen {z : w.adicCompletion k | Valued.v z ≤ w.valuation k m} := by
  simp only [v_le, ← mem_closedBall_zero_iff]
  exact IsUltrametricDist.isClopen_closedBall _ (norm_ne_zero_iff.2 ((map_ne_zero _).2 h))

theorem tendsto_pow {a : 𝓞 k} (h : a ∈ w.asIdeal) : Tendsto (fun j : ℕ => algebraMap k (w.adicCompletion k) (a ^ j : 𝓞 k)) atTop (𝓝 0) := by
  simp only [RingOfIntegers.val, map_pow]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Valued.toNormedField.norm_lt_one_iff.2
    ((v_alg _).trans_lt ((w.valuation_lt_one_iff_mem a).2 h)))

theorem exists_nat {a : 𝓞 k} (h : a ≠ 0) : ∃ m : ℕ, m ≠ 0 ∧ a ∣ m :=
  ⟨_, by rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot], Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩

theorem v_dvd {a b : 𝓞 k} (h : a ∣ b) : w.valuation k b ≤ w.valuation k a := by
  obtain ⟨c, rfl⟩ := h
  exact ((w.valuation k).map_mul a c).trans_le (mul_le_of_le_one_right' (w.valuation_le_one c))

theorem exists_small (w : Pl k) {r : ℝ} (h : 0 < r) : ∃ a : 𝓞 k, a ≠ 0 ∧ ‖algebraMap k (w.adicCompletion k) a‖ < r := by
  obtain ⟨a, ha, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  exact ((tendsto_pow ha).norm.eventually_lt_const (norm_zero.trans_lt h)).exists.elim fun j h => ⟨_, pow_ne_zero j ne, h⟩

theorem approx_loc (z : w.adicCompletion k) {m : k} (h : m ≠ 0) : ∃ a : k, Valued.v (z - algebraMap _ _ a) ≤ w.valuation k m :=
  (w.denseRange_algebraMap k).exists_mem_open ((isClopen_v w h).2.preimage (continuous_sub_left z)) ⟨z, by simp⟩

instance instCompactSpaceElemAdicCompletionRingOfIntegersCoeValuationSubringAdicCompletionIntegers : CompactSpace (w.adicCompletionIntegers k : Set (w.adicCompletion k)) := by
  refine isCompact_iff_compactSpace.1 ((Metric.totallyBounded_iff.2 fun r hr => ?_).isCompact_of_isClosed (Valued.isClosed_valuationSubring _))
  obtain ⟨m, ne, lt⟩ := exists_small w hr
  have ne' : (m : k) ≠ 0 := by simpa
  have : Finite (𝓞 k ⧸ Ideal.span {m}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa)
  refine ⟨_, finite_range fun q : 𝓞 k ⧸ Ideal.span {m} => algebraMap k _ (q.out : 𝓞 k), fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := approx_loc z ne'
  obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer (x := a)
    (by simpa only [sub_sub_cancel, v_alg] using Valuation.map_sub_le Valued.v hz (ha.trans (w.valuation_le_one m)))
    (.mk0 (w.valuation k m) ((map_ne_zero _).2 ne'))
  have c := v_dvd (w := w) (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (.span {m}) b))))
  refine mem_biUnion (mem_range_self (Ideal.Quotient.mk _ b)) (mem_ball_iff_norm.2 ((v_le.1 ?_).trans_lt lt))
  refine le_of_eq_of_le (congrArg _ ?_) (Valuation.map_sub_le _ ha ((v_alg _).trans_le (Valuation.map_add_le _ c hb.le)))
  simp only [RingOfIntegers.val, map_sub, map_add]; ring

def ev (w : Pl k) : Af k →+* w.adicCompletion k := ⟨⟨⟨(· w), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem continuous_ev (w : Pl k) : Continuous (ev w) := RestrictedProduct.continuous_eval w

theorem ev_ext {x y : Af k} (h : ∀ w, ev w x = ev w y) : x = y := DFunLike.ext _ _ h

instance : T2Space (Af k) := .of_injective_continuous (fun _ _ e => ev_ext (congrFun e)) (continuous_pi (continuous_ev (k := k)))

def val (w : Pl k) : Valuation (Af k) (WithZero (Multiplicative ℤ)) := Valued.v.comap (ev w)

theorem val_eq (x : Af k) : val w x = Valued.v (ev w x) := rfl

@[simp] theorem val_alg (x : k) : val w (algebraMap k _ x) = w.valuation k x := v_alg x

theorem val_nat (m : ℕ) : val w m = w.valuation k m := by rw [← val_alg, map_natCast (algebraMap k _)]

open Classical in
theorem ev_idem : ev w (idem P) = if w ∈ P then 1 else 0 := rfl

theorem mem_box {x y : n → Af k} {m : k} : y ∈ box P x m ↔ ∀ i, ∀ w ∈ P, val w (y i - x i) ≤ w.valuation k m := .rfl

variable (k) in
def integralFiniteAdeles₈ : Subring (Af k) := (⨅ w, (val w).integer).copy {x | ∀ w, val w x ≤ 1} (Set.ext fun _ => (Subring.mem_iInf (S := fun w : Pl k => (val w).integer)).symm)

theorem alg_mem (a : 𝓞 k) : algebraMap k _ a ∈ integralFiniteAdeles₈ k := fun w => (val_alg _).trans_le (w.valuation_le_one a)

theorem of_alg_mem {x : k} (h : algebraMap k _ x ∈ integralFiniteAdeles₈ k) : ∃ a : 𝓞 k, a = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one k x fun w => (val_alg _).symm.trans_le (h w)

theorem isOpen_integral_finiteAdeles₂ : IsOpen (integralFiniteAdeles₈ k : Set (Af k)) :=
  RestrictedProduct.isOpen_forall_mem fun w : Pl k => Valued.isOpen_valuationSubring (w.adicCompletion k)

def str : (∀ w : Pl k, (w.adicCompletionIntegers k : Set (w.adicCompletion k))) → Af k := RestrictedProduct.structureMap _ _ _

theorem continuous_str : Continuous (str (k := k)) := RestrictedProduct.isEmbedding_structureMap.continuous

theorem isCompact_integral_finiteAdeles : IsCompact (integralFiniteAdeles₈ k : Set (Af k)) := by
  convert isCompact_range (continuous_str (k := k))
  exact subset_antisymm (fun x h => ⟨fun w => ⟨x w, h w⟩, rfl⟩) (range_subset_iff.2 fun y w => (y w).2)

theorem tendsto_factorial : Tendsto (fun j : ℕ => (j.factorial : Af k)) atTop (𝓝 0) := by
  simp only [← map_natCast (algebraMap k (Af k))]
  refine ((continuous_str (k := k)).tendsto fun _ => ⟨0, zero_mem _⟩).comp (f := fun (j : ℕ) w => ⟨_, alg_mem (k := k) j.factorial w⟩)
    (tendsto_pi_nhds.2 fun w => tendsto_subtype_rng.2 (NormedAddGroup.tendsto_nhds_zero.2 fun r hr => ?_))
  obtain ⟨a, ne, lt⟩ := exists_small w hr
  obtain ⟨m, m0, d⟩ := exists_nat ne
  exact (eventually_ge_atTop m).mono fun j hj => (v_le.1 ((v_alg _).trans_le
    (v_dvd (d.trans (Nat.cast_dvd_cast (Nat.dvd_factorial m0.bot_lt hj)))))).trans_lt lt

theorem absorb {S U : Set (n → Af k)} (c : IsCompact S) (h : U ∈ 𝓝 0) : ∃ m : ℕ, m ≠ 0 ∧ ∀ s ∈ S, m • s ∈ U := by
  have : ∀ᶠ a in 𝓝 (0 : Af k), ∀ s ∈ S, a • s ∈ U := c.eventually_forall_of_forall_eventually fun s _ =>
    continuous_smul.tendsto' ((0 : Af k), s) 0 (zero_smul _ _) h
  exact (tendsto_factorial.eventually this).exists.elim fun j h => ⟨_, j.factorial_ne_zero, by simpa only [Nat.cast_smul_eq_nsmul] using h⟩

theorem away {x : n → Af k} (h : ∀ i, val w (x i) ≤ 1) : ∃ r : 𝓞 k, r ∉ w.asIdeal ∧ ∀ i, algebraMap k _ r * x i ∈ integralFiniteAdeles₈ k := by
  have : ∀ v : Pl k, ∃ r ∈ w.asIdeal.primeCompl, ∀ i, v.valuation k (r : 𝓞 k) * val v (x i) ≤ 1 := fun v => by
    rcases eq_or_ne v w with rfl | ne
    · exact ⟨1, one_mem _, by simpa⟩
    obtain ⟨a, ha, nm⟩ := SetLike.not_le_iff_exists.1 fun le => ne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top le))
    obtain ⟨j, h⟩ := (eventually_all.2 fun i => ((tendsto_pow ha).mul_const (ev v (x i))).eventually_mem
      ((isClopen_v v one_ne_zero).2.mem_nhds (by simp))).exists
    exact ⟨a ^ j, pow_mem (S := w.asIdeal.primeCompl) nm j, by simpa only [mem_setOf, map_mul, v_alg, map_one, val_eq] using h⟩
  choose r hr le using this
  have fin : {v | ¬ ∀ i, val v (x i) ≤ 1}.Finite := eventually_cofinite.1 (eventually_all.2 fun i => (x i).2)
  refine ⟨∏ v ∈ fin.toFinset, r v, w.asIdeal.primeCompl.prod_mem fun v _ => hr v, fun i v => ?_⟩
  rw [map_mul, val_alg]
  by_cases m : ∀ i, val v (x i) ≤ 1
  · exact mul_le_one' (v.valuation_le_one _) (m i)
  · exact (mul_le_mul' (v_dvd (Finset.dvd_prod_of_mem r (fin.mem_toFinset.2 m))) le_rfl).trans (le v i)

theorem of_local {M : Type} [AddCommGroup M] [Module (𝓞 k) M] (S : Submodule (𝓞 k) M) {x : M}
    (h : ∀ w : Pl k, ∃ a ∉ w.asIdeal, a • x ∈ S) : x ∈ S := by
  by_contra c
  obtain ⟨I, m, le⟩ := Ideal.exists_le_maximal (S.comap (LinearMap.toSpanSingleton (𝓞 k) M x)) ((Ideal.ne_top_iff_one _).2 (by simpa))
  obtain ⟨a, ha, e⟩ := h ⟨I, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField k)⟩
  exact ha (le e)

theorem smul_eq (a : 𝓞 k) (x : Af k) : a • x = algebraMap k _ a * x := rfl

theorem approx (x : Af k) : ∃ a : k, x - algebraMap _ _ a ∈ integralFiniteAdeles₈ k := by
  refine of_local (k := k) (x := x)
    { carrier := {x | ∃ a : k, x - algebraMap _ _ a ∈ integralFiniteAdeles₈ k}, zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, h⟩ ⟨b, l⟩ => ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem h l⟩
      smul_mem' := fun r _ ⟨a, h⟩ => ⟨r * a, by rw [smul_eq, map_mul, ← mul_sub]; exact mul_mem (alg_mem r) h⟩ } fun w => ?_
  obtain ⟨a, h⟩ := approx_loc (x w) (one_ne_zero' k)
  exact (away (w := w) (x := fun _ : Unit => x - algebraMap _ _ a) fun _ => h.trans_eq (map_one _)).imp fun r h =>
    ⟨h.1, r * a, by rw [smul_eq, map_mul, ← mul_sub]; exact h.2 ()⟩

theorem mem_box_univ {x y : n → Af k} {m : k} (h : m ≠ 0) : y ∈ box univ x m ↔ ∀ i, algebraMap k _ m⁻¹ * (y i - x i) ∈ integralFiniteAdeles₈ k :=
  mem_box.trans <| forall₂_congr fun i w => by
    rw [map_mul, val_alg, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]; simp

theorem mem_box_one {y : n → Af k} : y ∈ box univ 0 1 ↔ ∀ i, y i ∈ integralFiniteAdeles₈ k := by simp [mem_box_univ]

theorem mem_box_self (x : n → Af k) (m : k) : x ∈ box P x m := by simp [mem_box]

theorem sub_mem_box {x y : n → Af k} {m : k} : y - x ∈ box P 0 m ↔ y ∈ box P x m := by simp [mem_box]

variable (n P) in
def boxGrp (m : k) : AddSubgroup (n → Af k) := .ofSub (box P 0 m) ⟨0, mem_box_self 0 m⟩ fun x a y b => mem_box.2 fun i w h => by
  simpa [← sub_eq_add_neg] using (val w).map_sub_le (mem_box.1 a i w h) (mem_box.1 b i w h)

theorem isClopen_box (S : Set (Pl k)) (x : n → Af k) {m : k} (hm : m ≠ 0) : IsClopen (box S x m) := by
  have : ∀ᶠ y in 𝓝 (0 : n → Af k), y ∈ box univ 0 m := by
    simp only [mem_box_univ hm, eventually_all]
    exact fun i => (Continuous.continuousAt (by fun_prop)).eventually_mem (isOpen_integral_finiteAdeles₂.mem_nhds (by simp))
  have o := (boxGrp n S m).isOpen_of_mem_nhds (this.mono fun y h i w _ => h i w trivial)
  convert IsClopen.preimage ⟨AddSubgroup.isClosed_of_isOpen _ o, o⟩ (continuous_sub_right x)
  exact Set.ext fun _ => sub_mem_box.symm

theorem box_subset (x : n → Af k) {m : k} (hm : m ≠ 0) : box univ x m ⊆ (x + algebraMap k (Af k) m • ·) '' {u : n → Af k | ∀ i, u i ∈ integralFiniteAdeles₈ k} :=
  fun y h => ⟨_, (mem_box_univ hm).1 h, funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hm, map_one]; ring⟩

theorem isCompact_pi : IsCompact {u : n → Af k | ∀ i, u i ∈ integralFiniteAdeles₈ k} := isCompact_pi_infinite fun _ => isCompact_integral_finiteAdeles

theorem isCompact_box (x : n → Af k) (m : k) : IsCompact (box univ x m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ((finite_singleton x).subset fun y h => funext fun i => DFunLike.ext _ _ fun w =>
      sub_eq_zero.1 (by simpa using h i w trivial)).isCompact
  · exact (isCompact_pi.image (by fun_prop)).of_isClosed_subset (isClopen_box _ x hm).1 (box_subset x hm)

theorem hasBasis_box (x : n → Af k) : (𝓝 x).HasBasis (fun m : ℕ => m ≠ 0) fun m => box univ x (m : k) := by
  refine ⟨fun U => ⟨fun h => ?_, fun ⟨m, h, s⟩ => mem_nhds_iff.2 ⟨_, s, (isClopen_box _ x (Nat.cast_ne_zero.2 h)).2, mem_box_self _ _⟩⟩⟩
  refine (absorb isCompact_pi (mem_map.1 ((continuous_const_add x).tendsto' 0 x (add_zero x) h))).imp fun m h =>
    ⟨h.1, (box_subset x (Nat.cast_ne_zero.2 h.1)).trans ?_⟩
  simp only [map_natCast, Nat.cast_smul_eq_nsmul]
  exact image_subset_iff.2 h.2

theorem exists_subset_box {S : Set (n → Af k)} (h : IsCompact S) : ∃ m : ℕ, m ≠ 0 ∧ S ⊆ box univ 0 (m : k)⁻¹ :=
  (absorb h ((hasBasis_box 0).mem_of_mem one_ne_zero)).imp fun m h => ⟨h.1, fun s hs => by simpa [mem_box_univ, h.1] using h.2 s hs⟩

def diag : (n → k) →+ n → Af k := (algebraMap k (Af k)).toAddMonoidHom.compLeft n

@[simp] theorem diag_apply (x : n → k) (i) : diag x i = algebraMap k _ (x i) := rfl

theorem approx_box (x : n → Af k) {m : k} (h : m ≠ 0) : ∃ a, diag a ∈ box univ x m := by
  choose a ha using fun i => approx (algebraMap k _ m⁻¹ * x i)
  refine ⟨(m * a ·), (mem_box_univ h).2 fun i => ?_⟩
  rw [diag_apply, mul_sub, ← map_mul, inv_mul_cancel_left₀ h, ← neg_sub]; exact neg_mem (ha i)

theorem dense_diag : DenseRange (diag (k := k) (n := n)) := fun x => (mem_closure_iff_nhds_basis (hasBasis_box x)).2 fun _ h =>
  exists_range_iff.2 (approx_box x (Nat.cast_ne_zero.2 h))

theorem denseRange_algebraMap : DenseRange (algebraMap k (Af k)) :=
  .of_comp (g := fun x : Unit → k => x ()) ((Function.surjective_eval ()).denseRange.comp (dense_diag (k := k)) (continuous_apply ()) :)

end ArtinSoluble.Z.K.Ad
