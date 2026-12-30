import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.AlgebraicDivisor
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.GenericOrders
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.GaloisLatticeLengths
import Gln.GaussianModel.LanglandsGroup.Group.ExtensionInvariance
import Gln.GaussianModel.LanglandsGroup.Lattice.Cover

namespace FiniteCoverTheory.Shadows.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Integers MeasureTheory Set Filter
variable {L L₁ L₂ : Lin} [World L] [World L₁] [World L₂] {Z : Flow} {Θ : Integers.Theta L}

theorem closure_of [Integers.Large L] (N : Cover Θ Z) (h : IsClosure Θ.field N.field) : Closure N.field := by
  obtain ⟨A, a, fin, -, gen⟩ := N.exists_generator
  let F : SubField L := ⟨(N.field.toClass ⊓ Bdl).closure, fun _ _ => isClosed_closure, fun g _ m =>
    map_mem_closure (perm g).continuous m fun _ k => ⟨N.field.perm_mem g k.1, Invariant.bdl_perm g k.2⟩⟩
  refine ⟨N.act.constants_le, h.self (Integers.rich le_sup_left), LanglandsGroupTheory.stepsIn_cover N, fun m p => ?_⟩
  exact (Metric.mem_closure_iff.1 ((fieldOf_le (F := F)).2 ⟨fun _ _ _ n => subset_closure ⟨N.act.constants_le n, n.1⟩,
    fun z => subset_closure ⟨N.act.mem z a, (fin.choose_spec z).1⟩⟩ (gen.ge m)) _ p).imp fun _ => and_assoc.1

theorem exists_curve [Integers.Large L] (N : Cover Θ Z) {A : L.Sub Unit} (a : N.field A) (fin : FiniteHeight (N.act · A)) (inj : Function.Injective (N.act · A)) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (j : Ext L L') (c : Curve L' Z),
      (∀ z, c.A z = j (N.act z A)) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → c.C (j X) := by
  obtain ⟨L₁, _, φ, -, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨⟨L₂, χ, _, _⟩, curves⟩ := GaussianFoundations.Probe.exists_fixed (s HasCopies.swaps)
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin (eq_univ_of_forall fun u =>
    ⟨(N.act u).restrict (fieldOf_le.2 ⟨N.act.constants_le, fun z => N.act.mem z a⟩), fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  obtain ⟨c, e, const⟩ := curves rich (fun u u' e => inj (by simpa using e)) sym
  exact ⟨L₂, _, _, _, χ.comp φ, c, congrFun e, fun n => const (φ.neutral_iff.2 n)⟩

theorem exists_subsequences {ξ : ℕ → ℝ} (far : Tendsto ξ atTop atTop) (R : ℝ) :
    ∃ φ : ℝ → ℕ → ℕ, (∀ t, StrictMono (φ t)) ∧ ∀ s t, s < t → ∀ᶠ n in atTop, ξ (φ s n) + R ≤ ξ (φ t n) := by
  obtain ⟨ψ, -, h⟩ := exists_seq_of_forall_finset_exists (fun _ => True) (fun m n => m < n ∧ ξ m + R ≤ ξ n) fun s _ => by
    simpa using (s.eventually_all.2 fun m _ => (eventually_gt_atTop m).and (far.eventually_ge_atTop (ξ m + R))).exists
  refine ⟨fun t n => ψ (n + ⌊Real.exp t * n⌋₊), fun t m n l => (h _ _ (add_lt_add_of_lt_of_le l (by gcongr))).1, fun s t l => ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 (Real.exp_lt_exp.2 l))).eventually_ge_atTop 1] with n k
  refine (h _ _ (Nat.add_lt_add_left (Nat.le_floor ?_) n)).2
  grw [Nat.cast_succ, Nat.floor_le (by positivity)]; linarith

variable [Sheaves L] [Places L] [Sheaves L₂] [Places L₂] {S : Stage L Z} {𝒰 : Ultrafilter ℕ} {Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁} {B : ℝ}

theorem Follows.divDeg_inf {ξ ξ' : ℕ → ℝ} {Q Q' : Parts L₁ Z B} (h : Follows S Λ ξ Q) (h' : Follows S Λ ξ' Q') (e : ∀ᶠ n in atTop, ξ n + 2 * B ≤ ξ' n) :
    ddeg (Q.J ⊓ Q'.J) = 0 := by
  refine tendsto_nhds_unique (tendsto_divisorDegree Λ _) (tendsto_nhds_of_eventually_eq ((e.filter_mono Λ.le_atTop).mono fun n l => ?_))
  have a := h.window .univ n; have b := h'.window .univ n
  rw [Λ.term_inf, divDeg_inf_eq a.nonneg b.nonneg]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [a.ae_eq, b.ae_eq, ae_exists_prime S.Θ.primes] with v a b ⟨p, k⟩
  refine le_antisymm (not_lt.1 fun z => ?_) (le_min (order_nonneg ..) (order_nonneg ..))
  rw [a p k, b p k, lt_min_iff] at z
  linarith [(log_mem (mem_of_indicator_ne_zero (left_ne_zero_of_mul z.1.ne'))).2, (log_mem (mem_of_indicator_ne_zero (left_ne_zero_of_mul z.2.ne'))).1]

theorem exists_subseq_probe_isLimit [Integers.Large L₂] {δ : Ext L L₁} (d : Diagonal Λ δ) (e : Ext L₁ L₂) {M} (big : LanglandsGroupTheory.Enlarges S.E.toCover (e.comp δ) M) {ξ : ℕ → ℝ}
    (B : ℝ) (far : Tendsto ξ atTop atTop) : ∃ (φ : ℕ → ℕ) (P : Probe L₂ Z), StrictMono φ ∧ P.Over M.field ∧ IsLimit S Λ e (ξ ∘ φ) B P := by
  have := S.ground.large
  have old (X : L.Sub Unit) (m : S.E.field X) : M.field (e (δ X)) := big.field_eq.ge (le_sup_right (a := constants L₂) ⟨X, m, rfl⟩)
  obtain ⟨A, a, ⟨C, fin⟩, inj, gen⟩ := S.E.exists_generator
  have act z : M.act z (e (δ A)) = e (δ (S.E.act z A)) := big.act z a
  obtain ⟨L₃, _, _, _, j, c, code, const⟩ := exists_curve M (old A a) ⟨C, fun z => by simpa [act, Ext.bdl_iff, Ext.ht_eq, (fin z).1] using (fin z).2⟩
    fun _ _ h => inj (by simpa [act] using h)
  let Ω : SubField L₃ := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩
  have alg : M.field ≤ Ω.preimage j.toFieldEmbedding := big.field_eq.trans_le <| sup_le (fun _ _ _ n => c.alg_of_const (const n)) <| by
    rintro _ _ _ ⟨X, m, rfl⟩
    exact (fieldOf_le (F := Ω.preimage (j.comp (e.comp δ)).toFieldEmbedding)).2
      ⟨fun _ _ _ n => c.alg_of_const (const ((e.comp δ).neutral_iff.2 n)), fun z => by have := c.alg_code z; rwa [code, act] at this⟩ (gen.ge m)
  obtain ⟨φ, mono, apart⟩ := exists_subsequences far (2 * B)
  choose Q h using fun t => exists_follows S Λ B ((far.comp (mono t).tendsto_atTop).mono_left Λ.le_atTop)
  obtain ⟨t, y, normal, pure⟩ := exists_normal c (V := fun t => ((Q t).map (j.comp e)).J) (σ := fun t v => (((Q t).map (j.comp e)).ζ v)⁻¹)
    ⟨fun _ => Parts.nonneg _ _, fun s t n => by
      simp only [Parts.map_part, ← Ext.div_inf, Ext.divisorDegree_div]
      obtain l | l := n.lt_or_gt
      exacts [(h s).divDeg_inf (h t) (apart s t l), inf_comm (Q t).J _ ▸ (h t).divDeg_inf (h s) (apart t s l)]⟩
    (fun t z => const (e.neutral_iff.2 ((h t).to_low (S.E.act.mem z a)).2)) fun t => by simpa only [code, act] using! (h t).pure d (j.comp e) a
  refine ⟨φ t, ((Q t).map e).probe, mono t, over_of ((h t).regular d e (fun _ n => M.act.constants_le (e.neutral_iff.2 n)) old) fun {ι _ G x} m p => ?_,
    ((Q t).map e).preserving.map_eq, fun m n l => ⟨_, (Q t).nonneg _, by simpa only [inter_eq_left.2 l] using (h t).window m,
      ((Q t).map e).order_part m (Measure.absolutelyContinuous_restrict n)⟩⟩
  obtain ⟨_, _, X, f, o, b, rfl⟩ := images_iff.1 m
  refine ((Probe.Galois.const x).mul (((Q t).map e).galois_of_map j p (galois_filled (Ω := Ω) (P := ((Q t).map (j.comp e)).probe) normal pure le_rfl
    ((h t).regular d (j.comp e) (fun _ n => c.alg_of_const (const (e.neutral_iff.2 n))) (fun X m => alg (old X m)) (Probe.isDiv_self _)) x f (alg o)))).congr ?_
  filter_upwards [Probe.ae_good _] with v g
  have q : 0 < order ((Q t).map e).J v := g.pos
  rw [filled, intervalIntegral.integral_comp_mul_right (Nat.card ι - tailOf f X v ·) (mul_pos p q).ne', zero_mul, one_mul,
    intervalIntegral.integral_of_le (mul_pos p q).le, tailOf_eq f b, Probe.len, lenTo, Parts.probe_J, smul_eq_mul]
  field_simp

end FiniteCoverTheory.Shadows.Low
