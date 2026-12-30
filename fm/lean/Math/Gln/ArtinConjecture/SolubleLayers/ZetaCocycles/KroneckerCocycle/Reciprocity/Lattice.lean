import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.ExponentialMap
noncomputable section
open Matrix Filter Topology Asymptotics
namespace ArtinSoluble.Z.K.Recip
variable {J α : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H : Matrix J J ℂ} {θ θ₀ : (J → ℂ) → ℂ} {z v : J → ℂ}
  {s : ℂ ≃+* ℂ} {l : Filter α} {x y : α → J → ℂ}

variable (s L H l x z) in
def Lim : Prop := ∃ c : α → ℂ, ∀ θ ∈ theta L H, Tendsto (fun a => s (c a * θ (x a))) l (𝓝 (s (θ z)))

theorem Lim.pow (r : Lim L H z s l x) (h : IsVeryAmpleNormallyGenerated L H) (j : ℕ) : Lim L (j • H) z s l x :=
  let ⟨c, r⟩ := r
  ⟨(c · ^ j), h.induction (fun j θ => Tendsto (fun a => s (c a ^ j * θ (x a))) l (𝓝 (s (θ z))))
    (fun _ => by simpa using tendsto_const_nhds) (fun _ _ _ a b => by simpa [mul_add] using a.add b)
    (fun θ hθ _ _ a => by rw [Pi.mul_apply, map_mul]; exact ((r θ hθ).mul a).congr fun _ => by simp; ring) j⟩

theorem Lim.sub (r : Lim L H z s l x) (h : IsVeryAmpleNormallyGenerated L H) : Lim L H 0 s l (x · - z) := by
  obtain ⟨c, r⟩ := r.pow h 2
  obtain ⟨f, hf, e⟩ := exists_one h.pol (z + z)
  exact ⟨fun a => c a * f (x a + z), fun θ hθ => by simpa [e, mul_assoc] using r _ (pair_mem hf hθ z)⟩

theorem Lim.div (r : Lim L H z s l x) (hθ : θ ∈ theta L H) (h0 : θ₀ ∈ theta L H) (hz : θ₀ z ≠ 0) :
    (∀ᶠ a in l, θ₀ (x a) ≠ 0) ∧ Tendsto (fun a => s (θ (x a) / θ₀ (x a))) l (𝓝 (s (θ z / θ₀ z))) := by
  obtain ⟨c, r⟩ := r
  have n := (map_ne_zero s).2 hz
  have := (r _ h0).eventually_ne n
  simp only [map_ne_zero, mul_ne_zero_iff, eventually_and] at this
  rw [map_div₀]
  exact ⟨this.2, ((r _ hθ).div (r _ h0) n).congr' (this.1.mono fun a ha => by
    simp only [Pi.div_apply]; rw [← map_div₀, mul_div_mul_left _ _ ha])⟩

theorem exists_lim (s) (h : IsVeryAmpleNormallyGenerated L H) (u : Ultrafilter (J → ℂ)) : ∃ z, Lim L H z s u id := by
  obtain ⟨n, x, b, hb, -, e⟩ := h.pol.tensor
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ z in u, b i z ≠ 0 ∧ ∀ j, ‖s (b j z)‖ ≤ ‖s (b i z)‖ :=
    Ultrafilter.eventually_exists_iff.1 <| .of_forall fun z => by
      obtain ⟨θ, hθ, ne⟩ := h.pol.exists_ne_zero z
      obtain ⟨j, hj⟩ : ∃ j, b j z ≠ 0 := by contrapose! ne; rw [e θ hθ]; simp [ne]
      have : Nonempty (Fin n) := ⟨j⟩
      obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖s (b j z)‖
      exact ⟨i, fun e => hj (by simpa [e] using hi j), hi⟩
  have k : ∀ θ ∈ theta L H, ∃ w, Tendsto (fun z => s (θ z / b i z)) u (𝓝 w) := fun θ hθ => by
    choose w _ hw using fun j => (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' (u.map fun z => s (b j z / b i z))
      (show ∀ᶠ z in u, s (b j z / b i z) ∈ Metric.closedBall 0 1 from
        hi.mono fun z hz => by simpa using div_le_one_of_le₀ (hz.2 j) (norm_nonneg _))
    rw [e θ hθ]
    simp only [Finset.sum_apply, Finset.sum_div, Pi.smul_apply, smul_eq_mul, mul_div_assoc, map_sum, map_mul]
    exact ⟨_, tendsto_finset_sum _ fun j _ => Tendsto.const_mul _ (hw j)⟩
  choose! w hw using k
  choose! W hW using h.induction (fun j θ => ∃ w, Tendsto (fun z => s (θ z / b i z ^ j)) u (𝓝 w))
    (fun c => ⟨s c, by simp⟩) (fun _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (a.add b).congr fun _ => by simp [add_div]⟩)
    fun θ hθ _ _ ⟨_, a⟩ => ⟨_, ((hw θ hθ).mul a).congr fun _ => by simp; ring⟩
  obtain ⟨z, hz, e⟩ := exists_point h.pol (hb i).2 (s.symm ∘ w) fun m t g hg e => by
    have := (tendsto_finset_sum t fun θ _ => (hW m _ (hg θ)).mul ((hw θ θ.2).sub_const (w θ))).congr' (f₂ := fun _ => 1)
      (hi.mono fun z hz => by
        have n := (map_ne_zero s).2 hz.1
        have := congrArg s (congrFun e z)
        rw [Pi.pow_apply, map_pow, Finset.sum_apply, map_sum, eq_comm, ← div_eq_one_iff_eq (pow_ne_zero _ n), Finset.sum_div] at this
        exact .trans (Finset.sum_congr rfl fun θ _ => by simp; field_simp; ring) this)
    simp at this
  refine ⟨z, fun a => b i z / b i a, fun θ hθ => ?_⟩
  rw [e θ hθ, map_mul, Function.comp_apply, s.apply_symm_apply]
  exact ((hw θ hθ).mul_const _).congr fun _ => by simp; ring

theorem unramified {A : Type} [CommRing A] [Algebra ℂ A] (fg : Algebra.FiniteType ℂ A) (φ ψ : α → A →ₐ[ℂ] ℂ) (e : A →ₐ[ℂ] ℂ)
    (hφ : ∀ g, Tendsto (fun a => s (φ a g)) l (𝓝 (s (e g)))) (hψ : ∀ g, Tendsto (fun a => s (ψ a g)) l (𝓝 (s (e g))))
    (h : ∀ g, ∃ g' ∈ RingHom.ker e ^ 2, ∀ᶠ a in l, φ a g' - ψ a g' = φ a g - ψ a g) : ∀ᶠ a in l, φ a = ψ a := by
  obtain ⟨B, hB⟩ := fg.out
  let D := fun g a => s (φ a g - ψ a g)
  let δ := fun a => ∑ g ∈ B, ‖D g a‖
  have O : ∀ g, D g =O[l] δ := fun g => by
    have hg : g ∈ Algebra.adjoin ℂ (B : Set A) := hB ▸ trivial
    induction hg using Algebra.adjoin_induction with
    | mem g hg => exact .of_norm_le fun a => Finset.single_le_sum (f := (‖D · a‖)) (fun _ _ => norm_nonneg _) hg
    | algebraMap c => simpa [D] using isBigO_zero δ l
    | add f g _ _ a b => exact (a.add b).congr_left fun _ => by simp [D]; ring
    | mul f g _ _ a b =>
      exact ((((hφ g).isBigO_one ℝ).mul a).add (((hψ f).isBigO_one ℝ).mul b)).congr (fun _ => by simp [D]; ring) fun _ => one_mul _
  have o : ∀ g, D g =o[l] δ := fun g => by
    obtain ⟨g', m, eq⟩ := h g
    refine IsLittleO.congr' (f₁ := D g') ?_ (eq.mono fun _ => congrArg s) .rfl
    rw [sq] at m
    refine Submodule.mul_induction_on m (fun f (hf : e f = 0) g (hg : e g = 0) => ?_)
      fun f g a b => (a.add b).congr_left fun _ => by simp [D]; ring
    have a := hφ g; have b := hψ f
    simp only [hf, hg, map_zero, ← isLittleO_one_iff ℝ] at a b
    exact ((a.mul_isBigO (O f)).add (b.mul_isBigO (O g))).congr (fun _ => by simp [D]; ring) fun _ => one_mul _
  have : δ =o[l] δ := (IsLittleO.sum (s := B) fun g _ => (o g).norm_left).congr_left fun _ => by simp [δ]
  filter_upwards [not_frequently.1 fun n => isLittleO_irrefl n this] with a ha
  exact AlgHom.ext_of_adjoin_eq_top hB fun g hg => by
    simpa [D, sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 (not_not.1 ha) g hg

theorem strict_coords {t : J → (J → ℂ) → ℂ} (a : AnalyticAt ℂ θ₀ 0) (e : θ₀ 0 = 1) (ht : ∀ j, AnalyticAt ℂ (t j) 0)
    (t0 : ∀ j, t j 0 = 0) (t1 : ∀ j, fderiv ℂ (t j) 0 = ContinuousLinearMap.proj j) :
    HasStrictFDerivAt (fun z j => t j z / θ₀ z) (ContinuousLinearEquiv.refl ℂ (J → ℂ)).toContinuousLinearMap 0 :=
  hasStrictFDerivAt_pi'' fun j =>
    ((ht j).hasStrictFDerivAt.mul (a.inv (by simp [e])).hasStrictFDerivAt).congr_fderiv (by simp [e, t0, t1])

theorem local_inj (h : IsVeryAmpleNormallyGenerated L H) {t : J → (J → ℂ) → ℂ} (h0 : θ₀ ∈ theta L H) (e : θ₀ 0 = 1) (ht : ∀ j, t j ∈ theta L H)
    (t0 : ∀ j, t j 0 = 0) (t1 : ∀ j, fderiv ℂ (t j) 0 = ContinuousLinearMap.proj j) (hx : Lim L H 0 s l x) (hy : Lim L H 0 s l y)
    (eq : ∀ᶠ a in l, ∀ j, t j (x a) / θ₀ (x a) = t j (y a) / θ₀ (y a)) : ∀ᶠ a in l, x a - y a ∈ L := by
  classical
  let U := {z | θ₀ z ≠ 0}
  have hU : IsAff L U := ⟨H, h.pol, θ₀, h0, rfl⟩
  have n : θ₀ 0 ≠ 0 := by simp [e]
  have reg : ∀ θ ∈ theta L H, IsReg L U fun z => θ z / θ₀ z := fun θ hθ => ⟨H, h.pol, θ₀, h0, θ, hθ, fun z hz => ⟨hz, rfl⟩⟩
  have k : ∀ x, Lim L H 0 s l x → ∃ x' : α → U, (∀ᶠ a in l, (x' a).1 = x a) ∧
      ∀ g, Tendsto (fun a => s (Variety.ev L (x' a) g)) l (𝓝 (s (Variety.ev L (⟨0, n⟩ : U) g))) := fun x hx => by
    have : Nonempty U := ⟨⟨0, n⟩⟩
    obtain ⟨x', hx'⟩ := Filter.skolem.1 ((hx.div h0 h0 n).1.mono fun a ha => (⟨⟨x a, ha⟩, rfl⟩ : ∃ u : U, u.1 = x a))
    refine ⟨x', hx', fun g => ?_⟩
    obtain ⟨G, hG, rfl⟩ := Variety.exists_mk hU g
    obtain ⟨m, θ, hθ, e⟩ := (h.pol.isReg_iff h0).1 hG
    change Tendsto (fun a => s (G (x' a))) l (𝓝 (s (G 0)))
    rw [e 0 n]
    exact ((hx.pow h m).div hθ (pow_mem_theta h0 m) (pow_ne_zero m n)).2.congr' (hx'.mono fun a ha => by
      dsimp only; rw [e _ (x' a).2, ha]; rfl)
  obtain ⟨x', ex, hx⟩ := k x hx
  obtain ⟨y', ey, hy⟩ := k y hy
  have := unramified hU.finiteType _ _ _ hx hy fun g => by
    obtain ⟨G, hG, rfl⟩ := Variety.exists_mk hU g
    obtain ⟨d, hd⟩ := (hG.analyticAt (hU.isOpen.mem_nhds n)).differentiableAt
    have R : IsReg L U fun z => G z + -G 0 + (-d) fun j => t j z / θ₀ z :=
      (hG.add (hU.isReg_const _)).add ((reg (∑ j, (-d) (Pi.single j 1) • t j) (sum_mem fun j _ => Submodule.smul_mem _ _ (ht j))).congr
        fun z _ => by
          dsimp only
          rw [pi_eq_sum_univ' fun j => t j z / θ₀ z, map_sum, Finset.sum_apply, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by simp; ring)
    refine ⟨Variety.mk R, hU.mem_pow (G := fun z => G z + -G 0 + (-d) fun j => t j z / θ₀ z) _ 2 _ (Variety.mk_apply R) ?_, ?_⟩
    · obtain ⟨p, hp⟩ := R.analyticAt (hU.isOpen.mem_nhds n)
      have d0 := hp.hasFDerivAt.unique ((hd.add_const _).add
        ((-d).hasFDerivAt.comp 0 (strict_coords (h0.1 0) e (fun j => (ht j).1 0) t0 t1).hasFDerivAt))
      replace d0 : p 1 = 0 := by simpa using d0
      simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp.coeff_zero, d0, t0, ← Pi.zero_def] using
        hp.isBigO_sub_partialSum_pow 2
    · filter_upwards [ex, ey, eq] with a ex ey eq
      simp [Variety.ev_apply, ex, ey, eq]
  filter_upwards [ex, ey, this] with a ex ey eq
  rw [← ex, ← ey]; by_contra ne
  obtain ⟨θ, hθ, e, e'⟩ := h.separate ne
  exact (x' a).2 (by simpa [Variety.ev_apply, e, e'] using DFunLike.congr_fun eq (Variety.mk (reg θ hθ)))

theorem local_iso (s) (h : IsVeryAmpleNormallyGenerated L H) : (∀ᶠ v in 𝓝 0, Rel s L 0 (vs s v) → v = 0) ∧
    ∀ (l : Filter (J → ℂ)) x, Lim L H 0 s l x → ∀ᶠ a in l, ∃ v, ‖v‖ < 1 ∧ Rel s L (x a) (vs s v) := by
  obtain ⟨θ₀, h0, e⟩ := exists_one h.pol 0
  choose t ht t0 t1 using h.tangent
  have T := strict_coords ((h.nice s h0).conj 0) (by simp [conjugateFunction_apply_zero, e]) (fun j => (h.nice s (ht j)).conj 0)
    (by simp [conjugateFunction_apply_zero, t0]) fun j => ContinuousLinearMap.ext fun v => by simp [(h.nice s (ht j)).fderiv, t1]
  have k : ∀ {z v}, Rel s L z (vs s v) → ∀ j, cjs s (t j) v / cjs s θ₀ v = s (t j z / θ₀ z) := fun r j => by
    obtain ⟨c, hc, r⟩ := r _ h.pol
    rw [cjs, cjs, ← map_div₀, r _ h0, r _ (ht j), mul_div_mul_left _ _ hc]
  refine ⟨T.eventually_left_inverse.mono fun v hv r => ?_, fun l x hx => ?_⟩
  · exact hv.symm.trans (.trans (congrArg _ (by simp [k r, conjugateFunction_apply_zero])) T.localInverse_apply_image)
  have t2 : Tendsto (fun a j => s (t j (x a) / θ₀ (x a))) l (𝓝 fun j => cjs s (t j) 0 / cjs s θ₀ 0) :=
    tendsto_pi_nhds.2 fun j => by simpa [conjugateFunction_apply_zero] using (hx.div (ht j) h0 (by simp [e])).2
  obtain ⟨v, v0, hv⟩ : ∃ v : _ → J → ℂ, Tendsto v l (𝓝 0) ∧ ∀ᶠ a in l, ∀ j, cjs s (t j) (v a) / cjs s θ₀ (v a) = s (t j (x a) / θ₀ (x a)) :=
    ⟨_, T.localInverse_tendsto.comp t2, (t2.eventually T.eventually_right_inverse).mono fun _ => congrFun⟩
  choose y hy using fun a => exists_rel s h.pol (vs s (v a))
  choose c _ hc using fun a => hy a _ h.pol
  have := local_inj (y := y) h h0 e ht t0 t1 hx ⟨c, fun θ hθ => conjugateFunction_apply_zero s (f := θ) ▸
    (((h.nice s hθ).conj 0).continuousAt.tendsto.comp v0).congr fun a => congrArg s (hc a θ hθ)⟩
    (hv.mono fun a ha j => s.injective ((ha j).symm.trans (k (hy a) j)))
  filter_upwards [this, v0 (Metric.ball_mem_nhds _ one_pos)] with a ha hb
  exact ⟨v a, by simpa using hb, by simpa using (rel_of_mem ha).add (hy a)⟩

theorem finite_cover (s) (h : IsPol L H) : ∃ t : Finset (J → ℂ), ∀ z, ∃ a ∈ t, ∃ v, ‖v‖ < 1 ∧ Rel s L (z - a) (vs s v) := by
  obtain ⟨_, -, h⟩ := exists_isVeryAmpleNormallyGenerated_nsmul h
  have : ∅ ∈ ⨅ a, 𝓟 {z | ¬ ∃ v, ‖v‖ < 1 ∧ Rel s L (z - a) (vs s v)} := mem_iff_ultrafilter.2 fun u hu => by
    obtain ⟨a, ha⟩ := exists_lim s h u
    obtain ⟨z, p, q⟩ := (((local_iso s h).2 _ _ (ha.sub h)).and (le_principal_iff.1 (le_iInf_iff.1 hu a))).exists
    exact (q p).elim
  obtain ⟨t, ht⟩ := (mem_iInf_finite _).1 this
  rw [iInf_principal_finset] at ht
  exact ⟨t, fun z => by_contra fun n => ht (a := z) (by simpa using n)⟩

theorem exists_log (s) (h : IsPol L H) (z) : ∃ v, Rel s L z (vs s v) := by
  obtain ⟨t, ht⟩ := finite_cover s h
  let S := (rel s L).map (AddMonoidHom.fst _ _)
  have : Finite ((J → ℂ) ⧸ S) := .of_surjective (fun a : t => QuotientAddGroup.mk a.1) <| QuotientAddGroup.forall_mk.2 fun z => by
    obtain ⟨a, ha, v, -, r⟩ := ht z
    exact ⟨⟨a, ha⟩, (QuotientAddGroup.eq_iff_sub_mem.2 (show z - a ∈ S from ⟨(_, _), r, rfl⟩)).symm⟩
  obtain ⟨⟨_, v⟩, r, rfl⟩ : z ∈ S := by
    have := S.nsmul_index_mem ((S.index : ℂ)⁻¹ • z)
    rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 S.index_ne_zero_of_finite)] at this
  exact ⟨vs s.symm v, by rwa [vs_vs_symm]⟩

variable (s L) in
def lat : Submodule ℤ (J → ℂ) := ((rel s L).comap ((AddMonoidHom.inr _ _).comp (vs s).toAddMonoidHom)).toIntSubmodule

theorem mem_lat : v ∈ lat L s ↔ Rel s L 0 (vs s v) := .rfl

theorem Rel.mem_iff (r : Rel s L z (vs s v)) (h : IsPol L H) (m : ℕ) : m • z ∈ L ↔ m • v ∈ lat L s := by
  rw [mem_lat, map_nsmul]
  exact ⟨fun a => by simpa using (r.nsmul m).sub (rel_of_mem a), fun a => Rel.mem (s := s) (by simpa using (r.nsmul m).sub a) h⟩

theorem Rel.tors_iff (r : Rel s L z (vs s v)) (h : IsPol L H) : z ∈ tors L ↔ v ∈ tors (lat L s) :=
  exists_congr fun m => and_congr_right' (r.mem_iff h m)

theorem isLat (s) (h : IsPol L H) : IsLat (lat L s) where
  discrete := by
    obtain ⟨_, -, h⟩ := exists_isVeryAmpleNormallyGenerated_nsmul h
    refine discreteTopology_of_isOpen_singleton_zero (isOpen_iff_mem_nhds.2 ?_)
    rintro _ rfl
    filter_upwards [(continuous_subtype_val.tendsto (0 : lat L s)).eventually (local_iso s h).1] with v hv
    exact Subtype.ext (hv v.2)
  span := by
    by_contra n
    obtain ⟨φ, n, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨t, ht⟩ := finite_cover s h
    choose g hg using exists_log s h
    obtain ⟨C, hC⟩ := (t.finite_toSet.image fun a => φ (g a)).bddAbove
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero n (C + ‖φ.toContinuousLinearMap‖ + 1)
    obtain ⟨z, r⟩ := exists_rel s h (vs s v)
    obtain ⟨a, ha, w, hw, r'⟩ := ht z
    have h1 : φ (v - g a - w) = 0 := hφ (Submodule.subset_span (mem_lat.2 (by simpa using (r.sub (hg a)).sub r')))
    have h2 : φ w ≤ _ := (le_abs_self _).trans (φ.toContinuousLinearMap.unit_le_opNorm w hw.le)
    rw [map_sub, map_sub] at h1
    linarith [hC ⟨a, ha, rfl⟩]

end ArtinSoluble.Z.K.Recip
