import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalIndicatorMeasure
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.HolderOverconvergence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.CosetApproximation
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}

theorem U_anti (𝔉 : Vec.Frame N F) {j j' : ℕ} (h : j ≤ j') : 𝔉.U j' ⊆ 𝔉.U j := fun k ⟨a, b, c⟩ =>
  ⟨a, b, (Vec.ThinOrderLinearAlgebra.mem_lattice 𝔉).2 fun l => ((Vec.ThinOrderLinearAlgebra.mem_lattice 𝔉).1 c l).trans (by
    rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by omega))⟩

theorem exists_reps (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ᶠ j' in atTop, ∃ R : Finset (GL (Fin N) K),
    (∀ r ∈ R, r ∈ Vec.cpt K N ∧ (r, 1) ∈ 𝔉.U j ∧ {k : GL (Fin N) K × GL (Fin N) K | (r⁻¹ * k.1, k.2) ∈ 𝔉.U j'} ⊆ 𝔉.U j) ∧
    ∀ k ∈ 𝔉.U j, ∃! r, r ∈ R ∧ (r⁻¹ * k.1, k.2) ∈ 𝔉.U j' := by
  classical
  filter_upwards [𝔉.eventually_subgroup] with j hj
  obtain ⟨H, hH, o, cU, le, -⟩ := hj
  filter_upwards [𝔉.eventually_subgroup, eventually_ge_atTop j] with j' hj' hjj
  obtain ⟨H', hH', o', -, -, -⟩ := hj'
  have mU (k : GL (Fin N) K × GL (Fin N) K) : k ∈ 𝔉.U j ↔ ((k.1, k.2⁻¹) : Vec.GG K N) ∈ H := by rw [hH]; simp
  have mU' (k : GL (Fin N) K × GL (Fin N) K) : k ∈ 𝔉.U j' ↔ ((k.1, k.2⁻¹) : Vec.GG K N) ∈ H' := by rw [hH']; simp
  have sub : H' ≤ H := fun k hk => (hH k).2 (U_anti 𝔉 hjj ((hH' k).1 hk))
  let Q : Subgroup (GL (Fin N) K) := H'.comap (MonoidHom.inl _ _)
  have hQ (x : GL (Fin N) K) : x ∈ Q ↔ (x, 1) ∈ 𝔉.U j' := by simp [Q, Subgroup.mem_comap, hH']
  have cP : IsCompact {r : GL (Fin N) K | (r, 1) ∈ 𝔉.U j} :=
    (cU.image continuous_fst).of_isClosed_subset ((Vec.ThinOrderLinearAlgebra.clopen 𝔉 j).1.preimage (by fun_prop)) fun r hr => ⟨(r, 1), hr, rfl⟩
  obtain ⟨t, ht⟩ := cP.elim_finite_subcover (fun r => {x : GL (Fin N) K | (r⁻¹ * x, 1) ∈ 𝔉.U j'})
    (fun r => o'.preimage (by fun_prop)) fun x hx => Set.mem_iUnion.2 ⟨x, by
      show ((x⁻¹ * x, 1) : GL (Fin N) K × GL (Fin N) K) ∈ 𝔉.U j'
      rw [mU', inv_mul_cancel, inv_one]; exact one_mem H'⟩
  let out : GL (Fin N) K → GL (Fin N) K := fun r => (QuotientGroup.mk r : GL (Fin N) K ⧸ Q).out
  have hout (r : GL (Fin N) K) : (QuotientGroup.mk (out r) : GL (Fin N) K ⧸ Q) = QuotientGroup.mk r := QuotientGroup.out_eq' _
  refine ⟨(t.image out).filter fun r => (r, 1) ∈ 𝔉.U j, fun r hr => ?_, fun k hk => ?_⟩
  · have h1 := (Finset.mem_filter.1 hr).2
    refine ⟨(le h1).1, h1, fun k hk => (mU k).2 ?_⟩
    have a : ((r, 1) : Vec.GG K N) ∈ H := (hH _).2 (by simpa using h1)
    simpa using mul_mem a (sub ((mU' _).1 hk))
  · have hk' : ((k.1, k.2⁻¹) : Vec.GG K N) ∈ H := (mU k).1 hk
    have dg : ((k.2⁻¹, k.2⁻¹) : Vec.GG K N) ∈ H' := by
      have hi : ((k.1⁻¹, k.2) : Vec.GG K N) ∈ H := by simpa using inv_mem hk'
      refine (hH' _).2 ⟨?_, ?_, ?_⟩
      · have := ((hH _).1 hi).2.1; simpa using this
      · have := ((hH _).1 hk').2.1; simpa using this
      · exact (Vec.ThinOrderLinearAlgebra.mem_lattice 𝔉).2 fun l => by simp; positivity
    have hx : (k.1 * k.2, 1) ∈ 𝔉.U j := by
      rw [mU]; simpa using mul_mem hk' (inv_mem (sub dg))
    obtain ⟨r₀, hr₀, hr₀k⟩ := Set.mem_iUnion₂.1 (ht hx)
    have key (r : GL (Fin N) K) : (r⁻¹ * k.1, k.2) ∈ 𝔉.U j' ↔ (QuotientGroup.mk r : GL (Fin N) K ⧸ Q) = QuotientGroup.mk (k.1 * k.2) := by
      rw [QuotientGroup.eq, hQ, mU', mU']
      constructor
      · intro h; simpa [mul_assoc] using mul_mem h (inv_mem dg)
      · intro h; simpa [mul_assoc] using mul_mem h dg
    have e0 : (QuotientGroup.mk r₀ : GL (Fin N) K ⧸ Q) = QuotientGroup.mk (k.1 * k.2) := by
      rw [QuotientGroup.eq, hQ]; exact hr₀k
    have e1 := (key (out r₀)).2 ((hout r₀).trans e0)
    have h1 : (out r₀, 1) ∈ 𝔉.U j := by
      rw [mU]; simpa using mul_mem hk' (inv_mem (sub ((mU' _).1 e1)))
    refine ⟨out r₀, ⟨Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hr₀, h1⟩, e1⟩, fun r ⟨hr, hrk⟩ => ?_⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hr).1
    have e := ((hout s).symm.trans ((key _).1 hrk)).trans e0.symm
    simp only [out, e]

theorem tr_injective (𝔉 : Vec.Frame N F) {κ : Vec.Mat K N} (h : ∀ l, 𝔉.tr (κ * 𝔉.B l) = 0) : κ = 0 := by
  have s := ((Vec.ThinOrderLinearAlgebra.indep 𝔉).span_eq_top_of_card_eq_finrank'
    (by rw [𝔉.co.finrank_eq, Module.finrank_pi_fintype]; simp [finrank_unramifiedQuadratic, mul_two])).ge (x := κ) trivial
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 s
  have e (l) := (Vec.ThinOrderLinearAlgebra.norm_comb 𝔉 (a := g (.inl l)) (b := g (.inr l)) (r := 0)).1 (by
    rw [← Vec.ThinOrderLinearAlgebra.tr_comb, h l, norm_zero])
  refine Finset.sum_eq_zero fun i _ => ?_
  have : g i = 0 := i.rec (fun l => norm_le_zero_iff.1 (e l).1) fun l => norm_le_zero_iff.1 (e l).2
  rw [this, zero_smul]

theorem uniform (𝔉 : Vec.Frame N F) {f : GL (Fin N) K → ℂ_[p]} (hf : Continuous f) {C : Set (GL (Fin N) K)}
    (hC : IsCompact C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j' in atTop, ∀ x ∈ C, ∀ h ∈ 𝔉.U j', ‖f (x * (h.1 * h.2)) - f x‖ < δ := by
  obtain ⟨j₁, H, -, -, c₁, -, -⟩ := 𝔉.eventually_subgroup.exists
  let φ : GL (Fin N) K × (GL (Fin N) K × GL (Fin N) K) → ℝ := fun q =>
    ‖fun l => 𝔉.tr (((q.2.1 : Vec.Mat K N) * (q.2.2 : Vec.Mat K N) - 1) * 𝔉.B l)‖
  let B := (C ×ˢ 𝔉.U j₁) ∩ {q | δ ≤ ‖f (q.1 * (q.2.1 * q.2.2)) - f q.1‖}
  have cB : IsCompact B := (hC.prod c₁).inter_right (isClosed_le continuous_const (by fun_prop))
  have cφ : Continuous φ := by
    have : Continuous 𝔉.tr := 𝔉.tr.continuous_of_finiteDimensional
    fun_prop
  obtain ⟨c, hc, hcB⟩ := cB.exists_forall_le' (a := (0 : ℝ)) cφ.continuousOn fun q hq => by
    refine norm_pos_iff.2 fun z => ?_
    have := tr_injective 𝔉 (congrFun z)
    rw [sub_eq_zero, ← Units.val_mul] at this
    have hd : δ ≤ _ := hq.2
    rw [Units.ext (this.trans Units.val_one.symm), mul_one, sub_self, norm_zero] at hd
    exact hd.not_gt hδ
  filter_upwards [eventually_ge_atTop j₁, (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).comp
    (tendsto_id.const_mul_atTop' two_pos)).norm).eventually (gt_mem_nhds (by simpa using hc))] with j' hj hsm x hx h hh
  by_contra hn
  refine ((hcB (x, h) ⟨⟨hx, U_anti 𝔉 hj hh⟩, not_lt.1 hn⟩).trans ?_).not_gt hsm
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ((Vec.ThinOrderLinearAlgebra.mem_lattice 𝔉).1 hh.2.2)

theorem continuous_monom (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) : Continuous (monom (N := N) m D) := by
  have e (σ : Emb p K) : Continuous (embIn ℂ_[p] σ) := (AddMonoidHomClass.isometry_of_norm _ (Vec.FarTwistSite.norm_embIn σ)).continuous
  have i (r c : Fin N) : Continuous fun x : GL (Fin N) K => (x⁻¹ : GL (Fin N) K).val r c :=
    Continuous.matrix_elem (Units.continuous_coe_inv) r c
  exact (Units.continuous_val.comp ((algHom D).continuous.comp Matrix.GeneralLinearGroup.continuous_det)).mul
    (continuous_finsetProd _ fun σ _ => continuous_finsetProd _ fun r _ => continuous_finsetProd _ fun c _ =>
      ((e σ).comp (i r c)).pow _)

section PairMeasure
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (IsCont)
variable [HasQuad K] [Fact (7 ≤ p)] [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem map_dvd_mem {x : NormalClosureIntegers K} {e : ℕ} (h : (p : NormalClosureIntegers K) ^ e ∣ x) : algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) x ∈ E.𝕀 (NormalClosureIntegers K) ^ e :=
  Ideal.mem_of_dvd _ (map_dvd (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K))) h) (by
    rw [map_pow, map_natCast]; exact Ideal.pow_mem_pow HolderOverconvergence.p_mem e)

theorem pairMeasure_sub_sum_mem_of_congr (S : Vec.Site K E) {ι : Type} {T : Finset ι} {Φ : GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)}
    {Ψ : ι → GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)} {b : ι → E.𝔸 (NormalClosureIntegers K)} (hΦ : IsCont (E.𝕀 (NormalClosureIntegers K)) Φ)
    (hΨ : ∀ i ∈ T, IsCont (E.𝕀 (NormalClosureIntegers K)) (Ψ i)) {e : ℕ} (h : ∀ k, Φ k - ∑ i ∈ T, b i * Ψ i k ∈ E.𝕀 (NormalClosureIntegers K) ^ e) (α β : Pole p (F.Idx N)) :
    PairMeasure F S true Φ α β - ∑ i ∈ T, b i * PairMeasure F S true (Ψ i) α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  have d (s : Bool) (γ : Pole p (F.Idx N)) := (ArtinAllFields.EF.Op.LocalMeasure.spec N F s S (NormalClosureIntegers K)).dist γ
  have c (i : ι) (hi : i ∈ T) := (hΨ i hi).const_mul (b i)
  have cs : IsCont (E.𝕀 (NormalClosureIntegers K)) fun k => ∑ i ∈ T, b i * Ψ i k := IsCont.sum c
  have cD : IsCont (E.𝕀 (NormalClosureIntegers K)) fun k => Φ k - ∑ i ∈ T, b i * Ψ i k := hΦ.sub cs
  have m := ArtinAllFields.EF.Op.adic_mem_pow (d true α) (ArtinAllFields.EF.Op.isCont_adic (d (!true) β) cD) fun k =>
    ArtinAllFields.EF.Op.adic_mem_pow (d (!true) β) (cD.right k) fun k' => h (k, k')
  have q (k : GL (Fin N) K) : (ArtinAllFields.EF.Op.adic (E.𝕀 (NormalClosureIntegers K)) (ArtinAllFields.EF.Op.meas F (!true) S (NormalClosureIntegers K) β) fun k' =>
      Φ (k, k') - ∑ i ∈ T, b i * Ψ i (k, k')) = ArtinAllFields.EF.Op.adic (E.𝕀 (NormalClosureIntegers K)) (ArtinAllFields.EF.Op.meas F (!true) S (NormalClosureIntegers K) β) (fun k' => Φ (k, k')) -
        ∑ i ∈ T, b i * ArtinAllFields.EF.Op.adic (E.𝕀 (NormalClosureIntegers K)) (ArtinAllFields.EF.Op.meas F (!true) S (NormalClosureIntegers K) β) (fun k' => Ψ i (k, k')) := by
    rw [ArtinAllFields.EF.Op.adic_sub (d _ β) (hΦ.right k) (cs.right k), ArtinAllFields.EF.Op.adic_sum (d _ β) fun i hi => (c i hi).right k]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => ArtinAllFields.EF.Op.adic_const_mul (d _ β) ((hΨ i hi).right k) _)
  have ci (i : ι) (hi : i ∈ T) := ArtinAllFields.EF.Op.isCont_adic (d (!true) β) (hΨ i hi)
  simp only [q] at m
  rw [ArtinAllFields.EF.Op.adic_sub (d true α) (ArtinAllFields.EF.Op.isCont_adic (d _ β) hΦ) (IsCont.sum fun i hi => (ci i hi).const_mul _),
    ArtinAllFields.EF.Op.adic_sum (d true α) fun i hi => (ci i hi).const_mul _] at m
  rw [Finset.sum_congr rfl fun i hi => ArtinAllFields.EF.Op.adic_const_mul (d true α) (ci i hi) (b i)] at m
  exact m

end PairMeasure

end ArtinAllFieldsProofs.AnalyticPairing.CosetApproximation
