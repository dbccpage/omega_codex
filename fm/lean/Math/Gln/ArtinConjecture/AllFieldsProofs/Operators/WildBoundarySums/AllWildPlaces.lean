import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.Contraction
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.WildPlaceContraction
open ArtinAllFields.EF.Op
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model Z2)
set_option linter.unusedSectionVars false

theorem tendsto_prod_pi {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {ι : P → Type} {g : ∀ v, ι v → ℂ_[p]}
    (hb : ∀ v i, ‖g v i‖ ≤ 1) (ht : ∀ v, Tendsto (g v) cofinite (𝓝 0)) :
    Tendsto (fun x : ∀ v, ι v => ∏ v, g v (x v)) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have fin : ∀ v, {i | ε ≤ ‖g v i‖}.Finite := fun v => by
    have := Metric.tendsto_nhds.1 (ht v) ε hε
    rw [eventually_cofinite] at this
    simpa [dist_zero_right, not_lt] using this
  rw [eventually_cofinite]
  refine (Set.Finite.pi fin).subset fun x hx v _ => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hx ⊢
  refine hx.trans ?_
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w _ => hb w _)

theorem tendsto_prod_pi' {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {ι : P → Type} {g : ∀ v, ι v → ℂ_[p]} {C : ℝ}
    (hC : 1 ≤ C) (hb : ∀ v i, ‖g v i‖ ≤ C) (ht : ∀ v, Tendsto (g v) cofinite (𝓝 0)) :
    Tendsto (fun x : ∀ v, ι v => ∏ v, g v (x v)) cofinite (𝓝 0) := by
  have C0 : 0 < C ^ Fintype.card P := pow_pos (zero_lt_one.trans_le hC) _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have fin : ∀ v, {i | ε / C ^ Fintype.card P ≤ ‖g v i‖}.Finite := fun v => by
    have := Metric.tendsto_nhds.1 (ht v) _ (div_pos hε C0)
    rw [eventually_cofinite] at this
    simpa [dist_zero_right, not_lt] using this
  rw [eventually_cofinite]
  refine (Set.Finite.pi fin).subset fun x hx v _ => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hx ⊢
  rw [div_le_iff₀ C0]
  refine hx.trans ?_
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ w ∈ Finset.univ.erase v, ‖g w (x w)‖ ≤ ∏ _w ∈ Finset.univ.erase v, C :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => hb w _
    _ = C ^ (Fintype.card P - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    _ ≤ C ^ Fintype.card P := pow_le_pow_right₀ hC (Nat.sub_le _ _)

theorem exists_bound {p : ℕ} [Fact p.Prime] {ι : Type} {g : ι → ℂ_[p]} (h : Tendsto g cofinite (𝓝 0)) :
    ∃ C, 1 ≤ C ∧ ∀ i, ‖g i‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((tendsto_norm_zero (E := ℂ_[p])).comp h).bddAbove_range_of_cofinite
  exact ⟨max C 1, le_max_right _ _, fun i => (hC ⟨i, rfl⟩).trans (le_max_left _ _)⟩

theorem hasSum_pi_prod {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P] {ι : P → Type} {f : ∀ v, ι v → ℂ_[p]}
    {a : P → ℂ_[p]} (h : ∀ v, HasSum (f v) (a v)) : HasSum (fun x : ∀ v, ι v => ∏ v, f v (x v)) (∏ v, a v) := by
  have tn : ∀ v, Tendsto (f v) cofinite (𝓝 0) := fun v => (h v).summable.tendsto_cofinite_zero
  choose C hC1 hCb using fun v => exists_bound (tn v)
  have hb : ∀ v i, ‖f v i‖ ≤ 1 + ∑ w, C w := fun v i => (hCb v i).trans (by
    have := Finset.single_le_sum (f := C) (fun w _ => zero_le_one.trans (hC1 w)) (Finset.mem_univ v)
    linarith)
  have hs : Summable fun x : ∀ v, ι v => ∏ v, f v (x v) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_prod_pi' (le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => zero_le_one.trans (hC1 w))) hb tn)
  obtain ⟨σ, hσ⟩ := hs
  have box : Tendsto (fun t : ∀ v, Finset (ι v) => Fintype.piFinset t) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ l) fun S =>
      ⟨fun v => S.image fun x => x v, fun x m => Fintype.mem_piFinset.2 fun v => Finset.mem_image_of_mem _ m⟩
  have h1 := hσ.comp box
  have ev : ∀ v, Tendsto (fun t : ∀ v, Finset (ι v) => t v) atTop atTop := fun v =>
    tendsto_atTop_atTop_of_monotone (fun _ _ l => l v) fun s => ⟨Function.update (fun _ => ∅) v s, by simp⟩
  have h2 : Tendsto (fun t : ∀ v, Finset (ι v) => ∏ v, ∑ i ∈ t v, f v i) atTop (𝓝 (∏ v, a v)) :=
    tendsto_finsetProd _ fun v _ => (h v).comp (ev v)
  simp only [Function.comp_def, ← Finset.prod_univ_sum] at h1
  rwa [tendsto_nhds_unique h1 h2] at hσ

theorem formalSum_algebraMap_witt_of_hasSum {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] {ι : Type} {w : ι → Witt p} {y : Witt p}
    (h : HasSum (fun i => (w i : ℂ_[p])) (y : ℂ_[p])) : FSum Λ (fun i => algebraMap (Witt p) Λ (w i)) (algebraMap (Witt p) Λ y) := by
  have t : Tendsto (fun s : Finset ι => ((y - ∑ i ∈ s, w i : Witt p) : ℂ_[p])) atTop (𝓝 0) := by
    have := Tendsto.const_sub (y : ℂ_[p]) h
    simpa using this
  obtain ⟨B, hB, k⟩ := TestVectors₂.PartialKernel.nul_algebraMap_witt_of_tendsto_zero Λ t
  exact ⟨B, hB, fun n => (k n).mono fun s m => by simpa [map_sub, map_sum] using m⟩

section all
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (F : ∀ v, Model 𝔈 (𝒦 v)) (s : Bool) {a b : ℕ} [NeZero a] [NeZero b]
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
  [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A]
  (𝔟 : ∀ v, Bd Λ A (𝒦 v)) {χ : ∀ v, (𝒦 v)ˣ →* Aˣ} (hχ : ∀ v (u : (𝒦 v)ˣ), ‖u.val‖ = 1 → χ v u = (𝔟 v).char u)
  {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p)
include hχ Q root

theorem formalSum_rows_all_wild_places (γ : ∀ v, Pole p ((F v).Idx a) × Pole p ((F v).Idx b) → Pole p ((F v).Idx (a + b)) → Witt p)
    (hγ : ∀ v β, IsRow (F v) s β (γ v β)) (tγ : ∀ v α, Tendsto (fun β => γ v β α) cofinite (𝓝 0))
    (D' : Pole p (ArtinSoluble.L.Op.Idx F a) × Pole p (ArtinSoluble.L.Op.Idx F b) → Witt p)
    {f : ∀ v, GL (Fin (a + b)) (𝒦 v) → A} (hf : ∀ v, ArtinSoluble.L.Loc.IsCc (f v)) (inv : ∀ v, RadInv (f v)) :
    ∃ (D'' : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) → Witt p) (y : A),
      (∀ α, HasSum (fun β => ((D' β * ∏ v, γ v (poleAt v β.1, poleAt v β.2) (poleAt v α) : Witt p) : ℂ_[p])) (D'' α : ℂ_[p])) ∧
      FSum Λ (fun α => algebraMap _ Λ (D'' α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α)) y ∧
      FSum Λ (fun β => algebraMap _ Λ (D' β) • ∏ v, ArtinAllFields.Cx.integ ((𝔟 v).φ ∘ kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀) fun z =>
        (𝔟 v).mu (F v) s (χ v) (fun l₁ => (𝔟 v).mu (F v) s (χ v) (fun l₂ =>
          let l := (ArtinSoluble.L.Vec.cen a (F v) z.1 * l₁, ArtinSoluble.L.Vec.cen b (F v) z.2 * l₂)
          cyc l.2.val.det ^ a • cosetSum (radInt (𝒦 v) a b) fun m => f v (rad m * levi l)) (poleAt v β.2)) (poleAt v β.1)) y := by
  set W : Pole p (ArtinSoluble.L.Op.Idx F a) × Pole p (ArtinSoluble.L.Op.Idx F b) → Pole p (ArtinSoluble.L.Op.Idx F (a + b)) → Witt p :=
    fun β α => D' β * ∏ v, γ v (poleAt v β.1, poleAt v β.2) (poleAt v α) with hW
  set m : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) → A := fun α => ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α) with hm
  have inj : Injective fun β : Pole p (ArtinSoluble.L.Op.Idx F a) × Pole p (ArtinSoluble.L.Op.Idx F b) => fun v => (poleAt v β.1, poleAt v β.2) :=
    fun β β' e => Prod.ext ((TestVectors₂.PartialKernel.poles F a).injective (funext fun v => congrArg Prod.fst (congrFun e v)))
      ((TestVectors₂.PartialKernel.poles F b).injective (funext fun v => congrArg Prod.snd (congrFun e v)))
  have tW : ∀ α, Tendsto (fun β => (W β α : ℂ_[p])) cofinite (𝓝 0) := fun α => by
    have t := (tendsto_prod_pi (g := fun v (x : Pole p ((F v).Idx a) × Pole p ((F v).Idx b)) => (γ v x (poleAt v α) : ℂ_[p]))
      (fun v i => WittRing.norm_le _) fun v => (continuous_subtype_val.tendsto (0 : Witt p)).comp (tγ v (poleAt v α))).comp inj.tendsto_cofinite
    refine squeeze_zero_norm (fun β => ?_) ((tendsto_norm_zero (E := ℂ_[p])).comp t)
    have e : ((W β α : Witt p) : ℂ_[p]) = (D' β : ℂ_[p]) * ∏ v, (γ v (poleAt v β.1, poleAt v β.2) (poleAt v α) : ℂ_[p]) := by
      simp only [hW]; push_cast; rfl
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (WittRing.norm_le _)
  have sumW : ∀ α, Summable fun β => W β α := fun α =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ((Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff).2 (tW α))
  choose D'' hD'' using sumW
  have hs : ∀ α, HasSum (fun β => (W β α : ℂ_[p])) (D'' α : ℂ_[p]) := fun α => (hD'' α).map (Witt p).subtype continuous_subtype_val
  refine ⟨D'', ?_⟩
  have hw : ∀ v, TestVectors₂.PartialKernel.TendsToZeroInFinite Λ cofinite ((𝔟 v).mu (F v) s (χ v) (f v)) := fun v =>
    ArtinAllFieldsProofs.FiniteSubmoduleSum.tends0_mu (𝔟 v) (F v) s (hχ v) (hf v)
  obtain ⟨B, hB, mB, tB⟩ := (TestVectors₂.PartialKernel.nul_cofinite_prod_poleAt hw).both
  have row : ∀ α, FSum Λ (fun β => algebraMap (Witt p) Λ (W β α) • m α) (algebraMap (Witt p) Λ (D'' α) • m α) := fun α =>
    ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_map_linear (formalSum_algebraMap_witt_of_hasSum (hs α)) (LinearMap.toSpanSingleton Λ A (m α))
  have col : ∀ β, FSum Λ (fun α => algebraMap (Witt p) Λ (W β α) • m α) (algebraMap _ Λ (D' β) • ∏ v, ArtinAllFields.Cx.integ ((𝔟 v).φ ∘ kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀) fun z =>
        (𝔟 v).mu (F v) s (χ v) (fun l₁ => (𝔟 v).mu (F v) s (χ v) (fun l₂ =>
          let l := (ArtinSoluble.L.Vec.cen a (F v) z.1 * l₁, ArtinSoluble.L.Vec.cen b (F v) z.2 * l₂)
          cyc l.2.val.det ^ a • cosetSum (radInt (𝒦 v) a b) fun m => f v (rad m * levi l)) (poleAt v β.2)) (poleAt v β.1)) := by
    intro β
    have pv := fun v => formalSum_constantTerm_row (F v) s (𝔟 v) (hχ v) Q (root v) (hγ v (poleAt v β.1, poleAt v β.2)) (hf v) (inv v)
    have pe := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_comp_equiv (ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_pi_prod pv) (TestVectors₂.PartialKernel.poles F (a + b))
    have := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_smul pe (algebraMap (Witt p) Λ (D' β))
    refine ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ this fun α => ?_
    simp only [hW, hm, map_mul, map_prod, Algebra.smul_def, Finset.prod_mul_distrib, mul_assoc]
    rfl
  let X : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) × (Pole p (ArtinSoluble.L.Op.Idx F a) × Pole p (ArtinSoluble.L.Op.Idx F b)) → A :=
    fun q => algebraMap (Witt p) Λ (W q.2 q.1) • m q.1
  have tX : ArtinAllFieldsProofs.FiniteSubmoduleSum.Tends0 B X := fun n => by
    have fS := eventually_cofinite.1 (tB n)
    have fT : ∀ α, {β | ¬ algebraMap (Witt p) Λ (W β α) ∈ maximalIdeal Λ ^ n}.Finite := fun α =>
      eventually_cofinite.1 ((TestVectors₂.PartialKernel.nul_algebraMap_witt_of_tendsto_zero Λ (tW α)).mem n)
    rw [eventually_cofinite]
    refine (fS.biUnion fun α _ => (Set.finite_singleton α).prod (fT α)).subset fun q hq => ?_
    refine Set.mem_biUnion (x := q.1) (fun h1 => hq (Submodule.smul_mem _ _ h1)) ⟨Set.mem_singleton _, fun h2 => hq ?_⟩
    exact Submodule.smul_mem_smul h2 (mB q.1)
  obtain ⟨zz, hzz⟩ := tX.exists_sumIn hB
  have J : FSum Λ X zz := ⟨B, hB, hzz⟩
  have R1 := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_fubini J row
  have R2 := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_fubini (ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_comp_equiv J (Equiv.prodComm _ _)) col
  exact ⟨zz, hs, R1, R2⟩

omit hχ Q root in
theorem killsAll_sub (γ : ∀ v, Pole p ((F v).Idx a) × Pole p ((F v).Idx b) → Pole p ((F v).Idx (a + b)) → Witt p)
    (hγ : ∀ v β, IsRow (F v) s β (γ v β)) {D : Dual F (a + b)} {D'} {D'' : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) → Witt p}
    (h : Const s D D')
    (hs : ∀ α, HasSum (fun β => ((D' β * ∏ v, γ v (poleAt v β.1, poleAt v β.2) (poleAt v α) : Witt p) : ℂ_[p])) (D'' α : ℂ_[p])) :
    KillsAll F s a b (D - D'') := by
  intro t t' ht
  have tn : ∀ v, Tendsto (t v) cofinite (𝓝 0) := fun v => by
    obtain ⟨T, -, -, -, -, -, e, -⟩ := ht v
    rw [e]; exact ArtinSoluble.C.Rec.M.tendsto _
  choose C hC1 hCb using fun v => exists_bound (tn v)
  have hC' : 1 ≤ 1 + ∑ w, C w := le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => zero_le_one.trans (hC1 w))
  have hb : ∀ v i, ‖t v i‖ ≤ 1 + ∑ w, C w := fun v i => (hCb v i).trans (by
    have := Finset.single_le_sum (f := C) (fun w _ => zero_le_one.trans (hC1 w)) (Finset.mem_univ v)
    linarith)
  set T : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) → ℂ_[p] := fun α => ∏ v, t v (poleAt v α) with hT
  have tT : Tendsto T cofinite (𝓝 0) := (tendsto_prod_pi' hC' hb tn).comp (TestVectors₂.PartialKernel.poles F (a + b)).injective.tendsto_cofinite
  obtain ⟨CT, hCT1, hCTb⟩ := exists_bound tT
  have sm : ∀ E : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) → Witt p, Summable fun α => (E α : ℂ_[p]) * T α := fun E =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun α => (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (WittRing.norm_le _))) ((tendsto_norm_zero (E := ℂ_[p])).comp tT))
  have rowv : ∀ v β, HasSum (fun αv => (γ v β αv : ℂ_[p]) * t v αv) (t' v β) := fun v β => by
    have := (summable_term (F v) s (γ v β) (ht v)).hasSum
    rwa [hγ v β (t v) (t' v) (ht v)] at this
  set W := fun (β : Pole p (ArtinSoluble.L.Op.Idx F a) × Pole p (ArtinSoluble.L.Op.Idx F b)) (α : Pole p (ArtinSoluble.L.Op.Idx F (a + b))) =>
    ((D' β * ∏ v, γ v (poleAt v β.1, poleAt v β.2) (poleAt v α) : Witt p) : ℂ_[p]) with hW
  have col : ∀ β, HasSum (fun α => W β α * T α) ((D' β : ℂ_[p]) * ∏ v, t' v (poleAt v β.1, poleAt v β.2)) := by
    intro β
    have pp := hasSum_pi_prod fun v => rowv v (poleAt v β.1, poleAt v β.2)
    have := ((TestVectors₂.PartialKernel.poles F (a + b)).hasSum_iff.2 pp).mul_left (D' β : ℂ_[p])
    have key : ∀ α, W β α * T α = ↑(D' β) * ((fun x : ∀ v, Pole p ((F v).Idx (a + b)) =>
        ∏ v, (γ v (poleAt v β.1, poleAt v β.2) (x v) : ℂ_[p]) * t v (x v)) ∘ ⇑(TestVectors₂.PartialKernel.poles F (a + b))) α := fun α => by
      simp only [hW, hT, Function.comp_apply]
      push_cast
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      rfl
    rw [funext key]
    exact this
  have row : ∀ α, HasSum (fun β => W β α * T α) ((D'' α : ℂ_[p]) * T α) := fun α => (hs α).mul_right (T α)
  have joint : Summable fun q : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) × (Pole p (ArtinSoluble.L.Op.Idx F a) × Pole p (ArtinSoluble.L.Op.Idx F b)) =>
      W q.2 q.1 * T q.1 := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Metric.tendsto_nhds.2 fun ε hε => ?_)
    have fS : {α | ε ≤ ‖T α‖}.Finite := by
      have := Metric.tendsto_nhds.1 tT ε hε
      rw [eventually_cofinite] at this
      simpa [dist_zero_right, not_lt] using this
    have fT : ∀ α, {β | ε / CT ≤ ‖W β α‖}.Finite := fun α => by
      have := Metric.tendsto_nhds.1 (hs α).summable.tendsto_cofinite_zero _ (div_pos hε (zero_lt_one.trans_le hCT1))
      rw [eventually_cofinite] at this
      refine this.subset fun β hβ => ?_
      simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hβ ⊢
      exact hβ
    rw [eventually_cofinite]
    refine (fS.biUnion fun α _ => (Set.finite_singleton α).prod (fT α)).subset fun q hq => ?_
    simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt, norm_mul] at hq
    have hWle : ‖W q.2 q.1‖ ≤ 1 := WittRing.norm_le _
    refine Set.mem_biUnion (x := q.1) ?_ ⟨Set.mem_singleton _, ?_⟩
    · exact hq.trans (mul_le_of_le_one_left (norm_nonneg _) hWle)
    · show ε / CT ≤ ‖W q.2 q.1‖
      rw [div_le_iff₀ (zero_lt_one.trans_le hCT1)]
      exact hq.trans (mul_le_mul_of_nonneg_left (hCTb _) (norm_nonneg _))
  obtain ⟨σ, hσ⟩ := joint
  have A1 := hσ.prod_fiberwise row
  have A2 := ((Equiv.prodComm _ _).hasSum_iff.2 hσ).prod_fiberwise col
  have e1 : ∑' α, (((D - D'') α : Witt p) : ℂ_[p]) * ∏ v, t v (poleAt v α) =
      ∑' α, (D α : ℂ_[p]) * T α - ∑' α, (D'' α : ℂ_[p]) * T α := by
    rw [← (sm D).tsum_sub (sm D'')]
    congr 1; funext α
    simp only [hT, Pi.sub_apply]
    push_cast
    ring
  rw [e1, A1.tsum_eq, h t t' ht, A2.tsum_eq, sub_self]

theorem constantTerm_formalSum_of_contraction (hc : Contracts F s a b Λ 𝔟 χ) {D : Dual F (a + b)} {D'} (h : Const s D D') {f : ∀ v, GL (Fin (a + b)) (𝒦 v) → A} (hf : ∀ v, ArtinSoluble.L.Loc.IsCc (f v))
    (inv : ∀ v, RadInv (f v)) : ∃ y : A, FSum Λ (fun α => algebraMap _ Λ (D α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α)) y ∧
      FSum Λ (fun β => algebraMap _ Λ (D' β) • ∏ v, ArtinAllFields.Cx.integ ((𝔟 v).φ ∘ kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀) fun z =>
        (𝔟 v).mu (F v) s (χ v) (fun l₁ => (𝔟 v).mu (F v) s (χ v) (fun l₂ =>
          let l := (ArtinSoluble.L.Vec.cen a (F v) z.1 * l₁, ArtinSoluble.L.Vec.cen b (F v) z.2 * l₂)
          cyc l.2.val.det ^ a • cosetSum (radInt (𝒦 v) a b) fun m => f v (rad m * levi l)) (poleAt v β.2)) (poleAt v β.1)) y := by
  choose γ hγ tγ using fun v => exists_gamma (F v) s a b Q
  obtain ⟨D'', y, hs, R1, R2⟩ := formalSum_rows_all_wild_places F s 𝔟 hχ Q root γ hγ tγ D' hf inv
  have Z := hc (D - D'') (killsAll_sub F s γ hγ h hs) f hf inv
  refine ⟨y, ?_, R2⟩
  have := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_add₃ Z R1
  rw [zero_add] at this
  refine ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ this fun α => ?_
  rw [← add_smul, ← map_add, Pi.sub_apply, sub_add_cancel]

end all

end ArtinAllFieldsProofs.WildPlaceContraction
