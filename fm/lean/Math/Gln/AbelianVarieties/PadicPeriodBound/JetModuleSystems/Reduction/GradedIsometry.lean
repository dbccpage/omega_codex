import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Reduction.ShortMaps
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.GradedWords

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP PeriodBoundGradedLattices PeriodBoundConeSystems.GB Scale PeriodBoundConeSystems.Sight Ct
namespace ReductionNearSupport
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b PeriodBoundConeSystems.Rat} {S : PeriodBoundConeSystems.Sight b F} (V : LV W W₀ S) {ι κ : ExponentialSizeIndexSets b}
theorem exists_short {t : S.Mat ι ι} (tt : Sight.Tame t) : ∃ n : ∀ j, Matrix (ι.ι j × S.P j × Bool) (ι.ι j × S.P j × Bool) ℝ,
    (∀ᶠ j in (b.U : Filter ℕ), ∃ u, IsShortWithPartialInverse (S.r j) (n j) u) ∧ ∀ X, Adm X → (V.ac t tt).f ((V.Λ ι).cls X) = (V.Λ ι).cls fun j => (X j).map (n j) := by
  obtain ⟨D, hD⟩ := tt.2
  choose s u s₁ s₂ s₃ s₄ s₅ s₆ using fun j p => exists_mp (t j p) (D * S.et j)
  have M := morLaws formLaws A
  have K := chartLaws ℚ
  have bd : ∀ {j} {t : S.P j → Matrix (ι.ι j) (ι.ι j) ℂ} {c}, (∀ p, Up 0 c (t p)) → ∀ z, HeightLimitLattices.Bd (c + z) (Real.exp z • realMatrixOfComplexFamily t) := fun k z v => by
    rw [smul_mulVec, QuadraticMap.map_smul, ← Real.exp_add, ← two_mul, exp_two_add, mul_comm (Real.exp _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (K.real_bd _ _ (fun p v => (Ga.all_rel (k p) v).trans_eq (by rw [one_mulVec]; rfl)) v) (Real.exp_pos _).le
  have ac : ∀ X, Adm X → (V.ac t tt).f ((V.Λ ι).cls X) = (V.Λ ι).cls fun j => (X j).map (Real.exp (-(D * S.et j)) • realMatrixOfComplexFamily (s j)) := fun X x => by
    have sm : ∀ (t : AmbientOperator (amb V.fit ι) (amb V.fit ι)) (E : ℝ), ((V.Λ ι).cls fun j => (X j).map (Real.exp (E * S.et j) • t j)) ≤ (V.Λ ι).cls fun j => (X j).map (t j) :=
      fun t E => big_le _ (Lt.add ⟨fun j => mul_nonneg (abs_nonneg E) (Ga.et_pos j).le, by simpa [mul_div_assoc] using S.small.const_mul |E|⟩ zero_le_one)
        (x.map M _) (x.map M _) (x.1.mono fun j o => (mapLaws formLaws A).smul _ _ _ o (mul_nonneg (abs_nonneg E) (Ga.et_pos j).le)
          ((abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self E) (Ga.et_pos j).le))))
    refine (V.ac_cls t s tt ⟨D, .of_forall s₁⟩ ⟨0, fun ε p => (hD _ (half_pos p)).mono fun j k q =>
      Ga.rel_mono (by linarith) le_rfl (s₆ j q _ (k q).1 (k q).2 _)⟩ X x).2.trans (le_antisymm ?_ ?_)
    · simpa [smul_smul, ← Real.exp_add] using sm (fun j => Real.exp (-(D * S.et j)) • realMatrixOfComplexFamily (s j)) D
    · simpa using sm (fun j => realMatrixOfComplexFamily (s j)) (-D)
  exact ⟨_, ((Ga.deep (S := S) (2 * D)).mono fun j l =>
    ⟨Real.exp (D * S.et j) • realMatrixOfComplexFamily (u j), by simpa using bd (s₁ j) (-(D * S.et j)), fun v => (bd (s₂ j) _ v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (euclideanForm_nonneg _)),
      by simpa [smul_smul, ← Real.exp_add, K.real_mul] using bd (s₃ j) 0, by simpa [smul_smul, ← Real.exp_add, K.real_mul] using bd (s₄ j) 0,
      by simp [smul_smul, ← Real.exp_add, ← K.real_mul, s₅]⟩), ac⟩
open Classical in
theorem gr_sq (ι : ExponentialSizeIndexSets b) (c : Chain) (hF : ∀ j, (c.n j + b.H₀ j) * (b.H₀ j + Real.log (S.r j)) ≤ S.et j) {t : S.Mat ι ι} (tt : Sight.Tame t) {x x' y y'}
    (hx : x ∈ W.K S.et ι) (hx' : x' ∈ W.K S.et ι) (hy : y ∈ W.K S.et ι) (hy' : y' ∈ W.K S.et ι) (e : V.act t (V.red x) = V.red y)
    (e' : V.act t (V.red x') = V.red y') : dist ((W.L.g c ι).fil y) ((W.L.g c ι).fil y') = dist ((W.L.g c ι).fil x) ((W.L.g c ι).fil x') := by
  obtain ⟨Ta, ⟨C, H, -⟩, -⟩ := head.2.2.2 A dg
  let c₀ : ∀ j, ℕ → W₀.L.T ι j := fun j i => (W₀.L.dsV ι j).f fun _ => chn (A.F (c.x j)) (c.n j) i
  have ch : ∀ j, Chn (c₀ j) (2 * c.n j) := fun j =>
    Ov.valuedMap_isChain ((W₀.L.dsV ι j).comp (diag (fun _ => ι.ι j) (fun _ => A.M.Sub Unit) 0)) (grdLaws.chn _ _ (c.pos j))
  have ce : ∀ j i, un0 (W₀.L.e (c₀ j i)) = HarderNarasimhan.directSumSub fun _ => chn (A.F (c.x j)) (c.n j) i := fun j i => Sub.ext fun v => by
    rw [mem_restrict_rational_basis_iff, show W₀.L.e (c₀ j i) = _ from W₀.L.e_directSum _]
    exact ⟨fun h => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 h (a, default), fun h => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 h a.1⟩
  have ut : ∀ j, un0 (⊤ : A.M.Sub (ι.ι j × B ℚ)) = ⊤ := fun j => top_unique fun _ _ => mem_restrict_rational_basis_iff.2 trivial
  obtain ⟨G, _, g, g₁, g₂⟩ := ReductionNearSupport.place (S := sg V ι) (V.Λ ι) (fun j => W.L.e) (fun _ => W.L.val_e)
    (fun j => (W.L.range_e ι j).trans (Set.ext fun U => forall_congr' fun α => by rw [FieldMatrixRepresentation.nf_m])) b.H₀ c.n
    (fun j i => un0 (W₀.L.e (c₀ j i))) 1
    ⟨fun j => ⟨b.ge j, S.bud j⟩, (exists_eventually_size_bound W.small ι).imp fun _ h => h.mono fun _ a => ⟨a.small, a.log⟩⟩ hF fun j =>
    ⟨⟨fun _ _ l => Sub.map_mono _ (OrderHomClass.mono _ ((ch j).1 l)), by beta_reduce; rw [(ch j).2.1, TopHomClass.map_top]; exact ut j,
      by beta_reduce; rw [(ch j).2.2, BotHomClass.map_bot]; exact Sub.map_bot _⟩, fun i => by
      have s := Ov.chain_mem_steps (A := A) (c.plus j) (c.n j) i
      beta_reduce; rw [ce]
      refine ⟨Arith.word_tensorDirectSum fun _ => Arith.word_step s, ?_⟩
      rw [Ta.deg_dsum _ fun _ => Arith.word_step s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [Ta.deg_step _ s, Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (card (ι.ι j))]⟩
  have mx : ∀ {a a' u t : ℝ}, 0 ≤ t → (u ≤ a * t → u ≤ max a a' * t) ∧ (u ≤ a' * t → u ≤ max a a' * t) := fun t =>
    ⟨fun h => h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t), fun h => h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) t)⟩
  have nn : ∀ j (m : ℕ), 0 ≤ S.et j * m := fun j m => mul_nonneg (zero_le_one.trans (S.one_le_placeWeight j)) m.cast_nonneg
  have d₀ : ∀ u ∈ (W.g S.et ι).K (W.L.U ι), ∀ u' ∈ (W.g S.et ι).K (W.L.U ι),
      val ((W.L.g c ι).f u ⊔ (W.L.g c ι).f u') = val ((g.comp (V.rd ι)).f u ⊔ (g.comp (V.rd ι)).f u') := by
    rintro _ ⟨u, a, rfl, hu⟩ _ ⟨u', a', rfl, hu'⟩
    refine tendsto_nhds_unique (W.L.tendsto_pair_law c ι u u') ?_
    change Tendsto _ _ (𝓝 (val (g.f ((V.rd ι).f _) ⊔ g.f ((V.rd ι).f _))))
    rw [(V.reduction_class₂ ι u (hu.mono fun _ h => (mem_K W h).1)).2, (V.reduction_class₂ ι u' (hu'.mono fun _ h => (mem_K W h).1)).2]
    refine g₁ (deep V ι) _ u u' (max a a') (fun j i => ?_) ?_
    · beta_reduce; rw [ce]
      refine (W.L.e_directSum _).trans (Sub.ext fun v => ?_)
      exact ⟨fun h => Sub.mem_pi.2 fun q => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 h (a, q),
        fun h => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 (Sub.mem_pi.1 h a.2) a.1⟩
    · filter_upwards [hu, hu'] with j h h'
      rintro _ (rfl | rfl)
      exacts [(mem_K W h).imp_right (mx (nn _ _)).1, (mem_K W h').imp_right (mx (nn _ _)).2]
  have d₁ : ∀ {x x'}, x ∈ W.K S.et ι → x' ∈ W.K S.et ι → dist ((W.L.g c ι).fil x) ((W.L.g c ι).fil x') = dist (g.fil (V.red x)) (g.fil (V.red x')) :=
    fun h h' => le_antisymm (Ov.dist_le joinProperty_holds _ (g.comp (V.rd ι)) (fun _ a _ c => (d₀ _ a _ c).le) h h')
      (Ov.dist_le joinProperty_holds (g.comp (V.rd ι)) _ (fun _ a _ c => (d₀ _ a _ c).ge) h h')
  rw [d₁ hx hx', d₁ hy hy', ← e, ← e', Ga.act_eq tt]
  obtain ⟨n, mp, ac⟩ := exists_short V tt
  have k := g₂ (fun j i φ => ?_) n mp fun X x => (congrArg val (ac X x)).symm.trans (LengthPreservingMonotoneMap.hv _ _)
  · have q : ∀ z z', val ((g.comp (V.ac t tt)).f z ⊔ (g.comp (V.ac t tt)).f z') = val (g.f z ⊔ g.f z') := cls_ind _ fun X x => cls_ind _ fun Y y =>
      (congrArg₂ (fun z z' => val (g.f z ⊔ g.f z')) (ac X x) (ac Y y)).trans (k X Y x y)
    have v := fun z => ((g.comp (V.ac t tt)).hv z).trans (g.hv z).symm
    exact le_antisymm (joinProperty_holds _ _ _ _ rfl (fun _ => v _) (fun _ => v _) fun _ _ => (q _ _).le)
      (joinProperty_holds _ _ _ _ rfl (fun _ => (v _).symm) (fun _ => (v _).symm) fun _ _ => (q _ _).ge)
  · have : (fam fun _ : S.P j => un0 (W₀.L.e (c₀ j i))) = HarderNarasimhan.directSumSub fun _ => chn (A.F (c.x j)) (c.n j) i := by
      rw [ce]
      exact Sub.ext fun v => ⟨fun h => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 (Sub.mem_pi.1 h a.2) a.1,
        fun h => Sub.mem_pi.2 fun q => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 h (a, q)⟩
    exact (congrArg (fun z => Sub.map φ z ≤ z) this).mpr (directSum_map_le (W := A.toLeveledPartitionPartyModel) fun _ _ _ => le_rfl)
end ReductionNearSupport

end JetModuleSystems
