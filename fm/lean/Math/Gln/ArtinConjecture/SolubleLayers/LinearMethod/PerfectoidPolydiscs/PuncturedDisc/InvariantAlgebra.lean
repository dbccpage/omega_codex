import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.LaurentSeriesValues
noncomputable section
open Filter Topology
open PadicHodge (Cfl Qp)
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open C.Rec hiding deg Emb
open Blk Blk.Tilt Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F) {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [NormedAlgebra ℂ_[p] S] [IsScalarTower (PadicAlgCl p) ℂ_[p] S]
set_option linter.unusedSectionVars false

variable (R) in
def toFn : Inv K R →ₐ[R] Fn Λ R := .ofLinearMap
  { toFun x := .mk (val · x.1) fun U h => .of_approx 1 fun ε e0 => by
      obtain ⟨J, hJ⟩ := h.exists
      obtain ⟨z, a, b⟩ := exists_laurentPolynomial_approx Λ (res_fixed x.2 J) e0
      refine ⟨(val · z), ?_, fun y hy => ?_⟩
      · obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 a
        simp only [Finsupp.sum, map_sum]
        refine .sum _ fun q _ => (UnifLim.of_comb (.single (m := (ym · q)) ?_ (c q))).congr (by simp [Algebra.smul_def (R := ℂ_[p]), mul_comm])
        obtain ⟨a, b, rfl⟩ := exists_df q
        obtain ⟨n, hn⟩ := exists_nat_ge b.1
        obtain ⟨d, e⟩ := Ser.exponent_exists_add_of_le (a := b) (b := n) hn
        refine ⟨_, Disc.T_mem 0 (a + d), n, fun y => ?_⟩
        simp only [ym_df_eq_div, ← AddChar.map_nsmul_eq_pow, nsmul_one, e, AddChar.map_add_eq_mul, mul_div_mul_right _ _ (character_apply_ne_zero₂ (rd_point_pos y) (norm_addChar _) d)]
      · rw [norm_sub_rev, ← map_sub] at b
        rw [← map_sub, one_mul]; exact (norm_val_le (sub_mem x.2 (mem_invariants_of_mem_laurent a)) (hJ y hy)).trans b.le
    map_add' a b := Fn.ext fun y => (val y).map_add a.1 b.1
    map_smul' r a := Fn.ext fun y => (val y).map_smul r a.1 }
  (Fn.ext fun y => show val y (1 : Blk.Per p R) = 1 by rw [← (io Λ R).map_one, val_periodEval, map_one, map_one]) fun a b => Fn.ext fun _ => val_mul a.2 b.2

@[simp] theorem ev_toFn (x y) : Fn.ev y (toFn Λ R x) = val y x.1 := rfl

variable (R) in
theorem isEmbedding_toFn : IsEmbedding (toFn Λ R) := by
  refine IsInducing.isEmbedding (isInducing_iff_nhds.2 fun x => eq_of_forall_le_iff fun l => ?_)
  rw [← tendsto_iff_comap, Fn.tendsto_iff, nhds_induced, ← tendsto_iff_comap, tendsto_per]
  simp only [Metric.tendsto_nhds, dist_eq_norm, ev_toFn, ← map_sub]
  refine ⟨fun h U hU ε e0 => ?_, fun h J ε e0 => ?_⟩
  · obtain ⟨J, hJ⟩ := hU.exists
    exact (h J ε e0).mono fun z k y hy => (norm_val_le (sub_mem z.2 x.2) (hJ y hy)).trans_lt k
  · obtain ⟨I, hI⟩ := exists_max Λ R J
    exact (h _ (isAnn Λ I) _ (half_pos e0)).mono fun z k => (hI _ (sub_mem z.2 x.2) _ (half_pos e0) fun y hy => (k y hy).le).trans_lt (half_lt_self e0)

variable {Λ} in
@[fun_prop] theorem Fn.continuous_ev {R : Type} [NormedCommRing R] [NormedAlgebra ℂ_[p] R] (y : Pts Λ) : Continuous (Fn.ev (R := R) y) :=
  Metric.continuous_iff'.2 fun _ ε e0 => (Fn.tendsto_iff.1 tendsto_id _ (isAnn Λ (.pure (lr y))) ε e0).mono fun _ h =>
    (dist_eq_norm _ _).trans_lt (h y ⟨le_rfl, le_rfl⟩)

variable (R) in
theorem toFn_surjective : Function.Surjective (toFn Λ R) := fun f => by
  have comb {g : Pts Λ → R} (h : IsComb (fracs Λ) g) : ∃ x : Inv K R, ∀ y, val y x.1 = g y := by
    induction h with
    | single h r =>
      obtain ⟨f, h, n, e⟩ := h
      refine ⟨r • ⟨_, mul_mem (periodEval_mem_invariants (Hol.mk Λ.B1.D f)) (periodMonomial_mem_invariants (Λ := Λ) (df 0 (n • 1)))⟩, fun y => ?_⟩
      rw [Subalgebra.coe_smul, map_smul, val_mul (periodEval_mem_invariants _) (periodMonomial_mem_invariants _), val_periodEval, val_periodMonomial, ym_df_eq_div, Hol.ev_mk h, AddChar.map_nsmul_eq_pow]
      simp only [e, AddChar.map_zero_eq_one, ← map_mul, mul_one_div, smul_eq_mul, Algebra.smul_def (R := ℂ_[p]), mul_comm r]
    | add _ _ a b => obtain ⟨x, a⟩ := a; obtain ⟨z, b⟩ := b; exact ⟨x + z, by simp [a, b]⟩
  obtain ⟨E, e, -, e0, H⟩ := exists_interval_exhaustion
  choose g g1 g2 using fun n => f.lim (isAnn Λ (E n)) _ (e0 n)
  choose x hx using fun n => comb (g1 n)
  have t : Tendsto (fun n => toFn Λ R (x n)) atTop (𝓝 f) := Fn.tendsto_iff.2 fun U h ε e0 => h.exists.elim fun J hJ => (H J ε e0).mono fun n k y hy => by
    rw [ev_toFn, hx, norm_sub_rev]; exact (g2 n y ⟨k.1.1.trans (hJ y hy).1, (hJ y hy).2.trans k.1.2⟩).trans_lt k.2
  let i : Fn Λ R →+ _ := .mk' (fun f => UniformOnFun.ofFun {U | IsAnn Λ U} (Fn.ev · f)) fun _ _ => rfl
  have hi : IsInducing i := ⟨rfl⟩
  have : IsUniformAddGroup (Inv K R) := (Inv K R).toSubring.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace (Inv K R) := isClosed_inv.completeSpace_coe
  have u := AddMonoidHom.isUniformInducing_of_isInducing (f := i.comp (toFn Λ R).toAddMonoidHom) (hi.comp (isEmbedding_toFn Λ R).1)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (u := x) (u.cauchy_map_iff.1 (hi.tendsto_nhds_iff.1 t).cauchySeq)
  exact ⟨z, Fn.ext fun y => ((tendsto_nhds_unique (((Fn.continuous_ev y).tendsto _).comp ((isEmbedding_toFn Λ R).tendsto_nhds_iff.1 hz))
    (((Fn.continuous_ev y).tendsto _).comp t)))⟩

variable (R) in
theorem exists_toPer : ∃ j : Fn Λ R →ₐ[R] Blk.Per p R, IsEmbedding j ∧ (∀ x, x ∈ Inv K R ↔ ∃ f, j f = x) ∧ ∀ f y, val y (j f) = Fn.ev y f := by
  obtain ⟨e, h⟩ : ∃ e : Fn Λ R ≃ₐ[R] Inv K R, toFn Λ R ∘ e = id :=
    ⟨_, funext (AlgEquiv.ofBijective _ ⟨(isEmbedding_toFn Λ R).2, toFn_surjective Λ R⟩).apply_symm_apply⟩
  exact ⟨(Inv K R).val.comp e, IsEmbedding.subtypeVal.comp (f := e) ((isEmbedding_toFn Λ R).of_comp_iff.1 (h ▸ .id)),
    fun x => ⟨fun k => ⟨e.symm ⟨x, k⟩, by simp⟩, fun ⟨f, k⟩ => k ▸ (e f).2⟩, fun f y => congrArg (Fn.ev y) (congrFun h f)⟩

variable {Λ}
def toPer : Fn Λ R →ₐ[R] Blk.Per p R := (exists_toPer Λ R).choose
variable (Λ R) in
theorem isEmbedding_toPer : IsEmbedding (toPer (Λ := Λ) (R := R)) := (exists_toPer Λ R).choose_spec.1
@[fun_prop] theorem continuous_toPer : Continuous (toPer (Λ := Λ) (R := R)) := (isEmbedding_toPer Λ R).continuous
theorem toPer_inj {f g : Fn Λ R} (h : toPer f = toPer g) : f = g := (isEmbedding_toPer Λ R).2 h
variable (Λ) in
theorem mem_inv_iff {x} : x ∈ Inv K R ↔ ∃ f : Fn Λ R, toPer f = x := (exists_toPer Λ R).choose_spec.2.1 x
theorem toPer_mem (f : Fn Λ R) : toPer f ∈ Inv K R := (mem_inv_iff Λ).2 ⟨f, rfl⟩
@[simp] theorem val_toPer (f : Fn Λ R) (y) : val y (toPer f) = Fn.ev y f := (exists_toPer Λ R).choose_spec.2.2 f y
theorem toPer_eq {f : Fn Λ R} {x} (h : x ∈ Inv K R) (e : ∀ y, Fn.ev y f = val y x) : toPer f = x := by
  obtain ⟨g, rfl⟩ := (mem_inv_iff Λ).1 h
  exact congrArg _ (Fn.ext (by simpa using e))

variable (K) in
theorem quot_recip : IsOpenQuotientMap (recip (K := K)) := ⟨recip_surjective, recip.continuous, isOpenMap_recip⟩

variable (Λ R) in
theorem laws' : IsTopologicalRing (Fn Λ R) ∧ T2Space (Fn Λ R) ∧ ContinuousSMul R (Fn Λ R) ∧
    ∃ a : Kˣ × Fn Λ R → Fn Λ R, Continuous a ∧ ∀ u f y, Fn.ev y (a (u, f)) = Fn.ev (u • y) f := by
  have h := isEmbedding_toPer Λ R
  have := h.1.topologicalAddGroup
  have := h.1.continuousMul
  refine ⟨{}, h.t2Space, h.1.continuousSMul continuous_id (map_smul _ _ _), ?_⟩
  have (u : Kˣ) (f : Fn Λ R) : ∃ g : Fn Λ R, ∀ y, Fn.ev y g = Fn.ev (u • y) f := by
    obtain ⟨w, rfl⟩ := recip_surjective u
    exact ((mem_inv_iff Λ).1 (smul_mem w (toPer_mem f))).imp fun g e y => by rw [← val_toPer, e, val_smul w (toPer_mem f), val_toPer]
  choose a e using this
  refine ⟨fun x => a x.1 x.2, ((quot_recip K).prodMap .id).continuous_comp_iff.1 (h.continuous_iff.2 ?_), e⟩
  exact (continuous_fst.subtype_val.smul h.continuous.snd').congr fun x =>
    (toPer_eq (smul_mem x.1 (toPer_mem x.2)) fun y => by rw [val_smul _ (toPer_mem _), val_toPer]; exact e _ _ _).symm

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
