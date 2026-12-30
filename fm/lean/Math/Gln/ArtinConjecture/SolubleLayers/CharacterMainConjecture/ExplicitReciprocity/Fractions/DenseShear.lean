import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.SimpleFractionDensity
open Disc Symb
variable {p : ℕ} [hp : Fact p.Prime] {ι X : Type} [Fintype ι] [DecidableEq ι]

theorem exists_max (α : M p ι) : ∃ a, ‖α a‖ = ‖α‖ := by
  rcases eq_or_ne α 0 with rfl | h
  · exact ⟨onePole, by simp⟩
  obtain ⟨b, hb⟩ : ∃ b, α b ≠ 0 := DFunLike.ne_iff.1 h
  obtain ⟨a, ha, H⟩ := Set.exists_max_image _ (‖α ·‖) (null_iff.1 (null α) _ (norm_pos_iff.2 hb)) ⟨b, le_refl ‖α b‖⟩
  exact ⟨a, (apply_le α a).antisymm (norm_le.2 fun c => (le_total ‖α b‖ ‖α c‖).elim (H c) (·.trans ha))⟩

def small (a : Pole p ι) (n : ℕ) : Pole p ι :=
  ⟨fun i => ppow p (-n) * a.e i, fun i => mul_pos (α := ℚ) (zpow_pos (Nat.cast_pos.2 hp.out.pos) _) (a.pos i)⟩

theorem small_e (a : Pole p ι) (n : ℕ) (i : ι) : ((small a n).e i : ℚ) = a.e i / p ^ n := by simp [small, ppow, inv_mul_eq_div]

theorem socle (D : Disc p ι X) {α : M p ι} (h : ‖α‖ = 1) :
    ∃ θ < 1, ∀ a, ∀ᶠ n in atTop, ∃ g ∈ D.int, ‖D.mul g α - .single (small a n)‖ ≤ θ := by
  have fin := null_iff.1 (null α)
  obtain ⟨θ, θ1, θ0, hθ⟩ : ∃ θ < (1 : ℝ), 1 / 2 ≤ θ ∧ ∀ a ∈ {a | 1 / 2 ≤ ‖α a‖}, ‖α a‖ < 1 → ‖α a‖ ≤ θ :=
    ((eventually_ge_nhds one_half_lt_one).and ((fin _ one_half_pos).eventually_all.2 fun a _ =>
      eventually_imp_distrib_left.2 eventually_ge_nhds)).exists_lt
  obtain ⟨c, c1, hc⟩ := (fin 1 one_pos).exists_maximalFor Pole.e _ ((exists_max α).imp fun _ e => (e.trans h).ge)
  have c2 : ‖α c‖ = 1 := ((apply_le α c).trans h.le).antisymm c1
  refine ⟨θ, θ1, fun a => ?_⟩
  have sm (i) {r : ℚ} (hr : 0 < r) : ∀ᶠ n in atTop, ((small a n).e i : ℚ) < r := by
    simp only [small_e]
    exact (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt))).eventually_lt_const hr
  filter_upwards [eventually_all.2 fun i => sm i (r := c.e i) (c.pos i), (fin 1 one_pos).eventually_all.2 fun b _ =>
    eventually_all.2 fun i => eventually_imp_distrib_left.2 (sm i (r := c.e i - b.e i))] with n h1 h2
  generalize small a n = d at h1 h2
  obtain ⟨b, rfl⟩ : ∃ b, c = d.add b := (pole_sub (a := c) (b := d.e) h1).elim fun b e => ⟨b.e, e.trans (Pole.ext (add_comm _ _))⟩
  have m : (fun _ => (α (d.add b))⁻¹) ∈ D.int := const_mem (by simp [c2])
  refine ⟨_, mul_mem m (mon_mem b), norm_le.2 fun e => ?_⟩
  rw [Symb.mul_mul m (mon_mem b), Symb.mul_const, Symb.mul_mon]
  rcases eq_or_ne e d with rfl | ne
  · simpa [single_apply, norm_ne_zero_iff.1 (c2.trans_ne one_ne_zero)] using one_half_pos.le.trans θ0
  suffices ‖α (e.add b)‖ ≤ θ by simpa [single_apply, ne, c2]
  refine (le_total ‖α (e.add b)‖ (1 / 2)).elim (·.trans θ0) fun l => hθ _ l (not_le.1 fun l => ne (add_inj b (Pole.ext ?_)))
  have le : (d.add b).e ≤ (e.add b).e := fun i => not_lt.1 fun k => by
    have h3 := h2 _ l i (sub_pos.2 k)
    have : (0 : ℚ) < e.e i := e.pos i
    simp only [add_e, Pi.add_apply, Subsemiring.coe_add] at h3; linarith
  exact (hc l le).antisymm le

theorem isometric (D : Disc p ι X) (U : M p ι →L[ℂ_[p]] M p ι) (hU : ∀ α, ‖U α‖ ≤ ‖α‖)
    (lin : ∀ g ∈ D.int, ∀ α, U (D.mul g α) = D.mul g (U α)) {δ : M p ι} (h1 : ‖δ‖ = 1) (hδ : U δ = δ) (α) : ‖α‖ ≤ ‖U α‖ := by
  by_contra! lt
  have pos := (norm_nonneg _).trans_lt lt
  obtain ⟨β, b1, b2⟩ : ∃ β, ‖β‖ = 1 ∧ ‖U β‖ < 1 := (exists_max α).elim fun a ha =>
    ⟨(α a)⁻¹ • α, by simp [norm_smul, ha, pos.ne', inv_mul_lt_one₀ pos, lt]⟩
  obtain ⟨θ, θ1, hθ⟩ := socle D b1
  obtain ⟨η, η1, hη⟩ := socle D h1
  obtain ⟨r, r1, l1, l2, l3⟩ := ((eventually_ge_nhds θ1).and ((eventually_ge_nhds η1).and (eventually_ge_nhds b2))).exists_lt
  obtain ⟨n, ⟨f, hf, e⟩, g, hg, e'⟩ := ((hθ onePole).and (hη onePole)).exists
  have k := ultra_sub (ultra ((hU _).trans (ultra_sub (e'.trans l2) (e.trans l1))) ((norm_mul_int hf _).trans l3)) (e'.trans l2)
  rw [sub_sub_sub_cancel_right, map_sub, lin g hg, lin f hf, hδ, sub_add_cancel, sub_sub_cancel] at k
  exact r1.not_ge (by simpa [single_apply] using norm_le.1 k (small onePole n))

theorem eq_top {N : Submodule ℂ_[p] (M p ι)} (c : IsClosed (N : Set (M p ι))) {θ : ℝ} (θ1 : θ < 1)
    (h : ∀ a, ∃ s ∈ N, ‖s - .single a‖ ≤ θ) (α) : α ∈ N := by
  by_contra hα
  obtain ⟨η, h1, h2⟩ := exists_between θ1
  obtain ⟨β, hβ, H⟩ := riesz_lemma c ⟨α, hα⟩ h2
  choose s hs e using h
  obtain ⟨L, l1, l2⟩ := exists_clm _ e
  have := H (β + L β) (c.mem_of_tendsto ((hasSum_single β).add (L.hasSum (hasSum_single β)))
    (.of_forall fun _ => N.sum_mem fun a _ => by simpa [l1, smul_sub] using N.smul_mem (β a) (hs a)))
  rw [sub_add_cancel_left, norm_neg] at this
  exact h1.not_ge (le_of_mul_le_mul_right (this.trans (l2 β)) (norm_pos_iff.2 fun e => hβ (e ▸ N.zero_mem)))

theorem uniform {D : Disc p ι X} {o : X} (ho : D.rad o = 0) {F} (hF : F ∈ (D.prod D).int) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ x z, D.rad x ≤ 1 / 2 → D.rad z ≤ ρ → ‖F (x, z) - F (x, o)‖ ≤ η := by
  have le {z ρ} (h : D.rad z ≤ ρ) : D.rad o ≤ ρ := ho ▸ (norm_nonneg _).trans h
  obtain ⟨g, hg, H⟩ := mem_holIn.1 hF _ one_half_lt_one η hη
  have := Ser.poly_ind (P := fun g : X × X → ℂ_[p] => ∀ᶠ ρ : ℝ in 𝓝 0, ∀ x z, D.rad z ≤ ρ → ‖g (x, z) - g (x, o)‖ ≤ η) ?_ ?_ hg
  · filter_upwards [this, eventually_le_nhds one_half_pos] with ρ h l x z hx hz
    have k {z} (hz : D.rad z ≤ ρ) := H (x, z) (ReciprocityFractions.rad_prod_le.2 ⟨hx, hz.trans l⟩)
    simpa using ultra_sub (ultra (k hz) (h x z hz)) (k (le hz))
  · intro r hr a
    have e (x z) : (r • (D.prod D).mon a) (x, z) = r * (D.mon (a ∘ .inl) x * D.mon (a ∘ .inr) z) :=
      congrArg (r * ·) (Fintype.prod_sum_type _)
    simp only [e, ← mul_sub]
    by_cases a0 : a ∘ .inr = 0
    · simp [a0, Ser.mon_zero, hη.le]
    filter_upwards [((Real.continuous_rpow_const (Ser.deg_pos a0).le).tendsto' 0 0
      (Real.zero_rpow (Ser.deg_pos a0).ne')).eventually_le_const hη] with ρ h x z hz
    have k {z} (hz : D.rad z ≤ ρ) : ‖D.mon (a ∘ .inr) z‖ ≤ η := le_trans (by simpa using Ser.norm_term_le hz 1 (a ∘ .inr)) h
    exact mul_le hr (mul_le (le_one (mon_mem _) _) (ultra_sub (k hz) (k (le hz))))
  · intro f g hf hg
    filter_upwards [hf, hg] with ρ hf hg x z hz
    simpa [add_sub_add_comm] using ultra (hf x z hz) (hg x z hz)

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (G : Cover p K ι)

theorem frob [Nonempty ι] : ∃ᶠ n in atTop, ∃ a : K, a ≠ 0 ∧ ∀ x i b, G.D.T (a • x) i b = G.D.T x i b ^ p ^ n := by
  obtain ⟨a, N, hN, H⟩ := G.frob
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨t, ht⟩ := Ser.exists_addChar (p := p) one_ne_zero p
    obtain ⟨x, hx⟩ := G.D.surj (fun _ => t) fun _ => ht ▸ Ser.norm_p_lt
    have := Ser.norm_T_le (D := G.D) ((0 : K) • x) i
    rw [H, zero_smul, G.rad_zero, norm_le_zero_iff] at this
    simp [hx, ht, hp.out.ne_zero] at this
  refine frequently_atTop.2 fun n => ⟨n * N, Nat.le_mul_of_pos_right _ hN, a ^ n, pow_ne_zero _ a0, fun x i b => ?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, H, ih]; ring

theorem mor_sub {κ : Type} [Fintype κ] {D : Disc p κ X} {f g : X → G.X} (hf : D.IsMor G.D (CompletedUnramifiedIntegers p K) f) (hg : D.IsMor G.D (CompletedUnramifiedIntegers p K) g) :
    D.IsMor G.D (CompletedUnramifiedIntegers p K) fun x => f x - g x := by
  simpa [Function.comp_def, sub_eq_add_neg] using G.add_mor.comp (hf.prod ((G.smul_mor (-1)).comp hg))

theorem isAdic_shear : (G.D.prod G.D).IsAdic (G.D.prod G.D) fun x => (x.1, x.1 + x.2) :=
  (isMor_fst.prod G.add_mor).isAdic (isMor_fst.prod (mor_sub G isMor_snd isMor_fst)) (by simp)

def shear : M p (ι ⊕ ι) →L[ℂ_[p]] M p (ι ⊕ ι) := (G.D.prod G.D).pull (G.D.prod G.D) fun x => (x.1, x.1 + x.2)

structure IsDelta (S : Submodule ℂ_[p] (M p ι)) (δ : M p ι) : Prop where
  self : shear G (δ.tmul δ) = δ.tmul δ
  span : S ≤ .span ℂ_[p] {α | α ∈ S ∧ ∃ β, shear G (α.tmul δ) = α.tmul β}

variable {G} {S : Submodule ℂ_[p] (M p ι)} {α δ : M p ι} {g : G.X → ℂ_[p]}

theorem IsDelta.near (h : IsDelta G S δ) (h1 : ‖δ‖ = 1) (hα : α ∈ S) (hg : g ∈ G.D.int) :
    ∃ s ∈ S, ‖s - G.D.mul g α‖ ≤ ‖(G.D.prod G.D).mul (fun x => g (x.1 - x.2) - g x.1) (α.tmul δ)‖ := by
  obtain ⟨a, ha⟩ := exists_max δ
  rw [h1] at ha
  obtain ⟨C, C1, C2⟩ : ∃ C : M p (ι ⊕ ι) →L[ℂ_[p]] M p ι, (∀ α β : M p ι, C (α.tmul β) = (β a / δ a) • α) ∧ ∀ γ, ‖C γ‖ ≤ ‖γ‖ := by
    obtain ⟨c, hc⟩ : ∃ c : M p (ι ⊕ ι) → M p ι, ∀ γ b, c γ b = γ (poleEquiv.symm (b, a)) / δ a :=
      ⟨fun γ => .ofFun fun b => γ (poleEquiv.symm (b, a)) / δ a, fun γ => congrFun (ofFun_apply (by
        simpa using ((null γ).comp (poleEquiv.symm.injective.comp (Prod.mk_left_injective a)).tendsto_cofinite).div_const (δ a)))⟩
    have le (γ) : ‖c γ‖ ≤ ‖γ‖ := norm_le.2 fun b => by simp [hc, ha, apply_le]
    exact ⟨LinearMap.mkContinuous ⟨⟨c, fun _ _ => by ext; simp [hc, add_div]⟩, fun _ _ => by ext; simp [hc, mul_div_assoc]⟩ 1
      (by simpa using le), fun α β => by ext; simp [hc, tmul_apply]; ring, le⟩
  have one (β) : G.D.mul 1 β = β := (Symb.mul_const 1 β).trans (one_smul _ _)
  have fst {g} (hg : g ∈ G.D.int) : g ∘ Prod.fst ∈ (G.D.prod G.D).int := isMor_fst.comp_mem hg
  have m1 {g} (hg : g ∈ G.D.int) (α β : M p ι) : (G.D.prod G.D).mul (g ∘ Prod.fst) (α.tmul β) = (G.D.mul g α).tmul β := by
    simpa [one] using mul_tmul hg G.D.int.one_mem α β
  let U := C ∘L shear G ∘L tmulRightFactor δ
  have hU (α) : U α = C (shear G (α.tmul δ)) := rfl
  have le (γ) : ‖C (shear G γ)‖ ≤ ‖γ‖ := (C2 _).trans ((isAdic_shear G).norm_pull_le γ)
  have iso := isometric G.D U (fun α => (le _).trans (by simpa [h1] using norm_tmul α δ)) (fun g hg α => by
    obtain ⟨L, hL⟩ := G.D.exists_mulHom
    obtain ⟨L', hL'⟩ := (G.D.prod G.D).exists_mulHom
    have := clm_ext (C ∘L L' ⟨_, fst hg⟩) (L ⟨g, hg⟩ ∘L C) (fun b => by
      obtain ⟨⟨b, c⟩, rfl⟩ := poleEquiv.symm.surjective b
      simp only [ContinuousLinearMap.comp_apply, ← single_tmul, hL', m1 hg, C1, map_smul]; rw [hL]) (shear G (α.tmul δ))
    simp only [ContinuousLinearMap.comp_apply, hL, hL'] at this
    rw [hU, ← m1 hg, shear, (isAdic_shear G).pull_mul (fst hg)]; exact this) h1
    (by rw [hU, h.self, C1, div_self (norm_ne_zero_iff.1 (ha.trans_ne one_ne_zero)), one_smul])
  have hF : (fun x => g (x.1 - x.2)) ∈ (G.D.prod G.D).int := (mor_sub G isMor_fst isMor_snd).int.comp_mem hg
  obtain ⟨L, hL⟩ := (G.D.prod G.D).exists_mulHom
  have : S ≤ (S.map U.toLinearMap).comap (C ∘L shear G ∘L L ⟨_, hF⟩ ∘L tmulRightFactor δ).toLinearMap := by
    refine h.span.trans (Submodule.span_le.2 fun α ⟨hα, β, e⟩ => ?_)
    have k : α ∈ S.map U.toLinearMap := by
      have e : U α = _ := (congrArg C e).trans (C1 _ _)
      by_cases z : β a / δ a = 0
      · rw [show α = 0 by simpa [e, z] using iso α]; exact zero_mem _
      · exact (Submodule.smul_mem_iff _ z).1 ⟨α, hα, e⟩
    show C (shear G (L _ (α.tmul δ))) ∈ S.map U.toLinearMap
    rw [hL, shear, (isAdic_shear G).pull_mul hF, ← shear, e,
      show ((fun x : G.X × G.X => g (x.1 - x.2)) ∘ fun x : G.X × G.X => (x.1, x.1 + x.2)) =
        (1 : G.X → ℂ_[p]) ∘ Prod.fst * (g ∘ ((-1 : K) • ·)) ∘ Prod.snd by ext; simp,
      mul_tmul G.D.int.one_mem ((G.smul_mor (-1)).int.comp_mem hg), one, C1]
    exact Submodule.smul_mem _ _ k
  obtain ⟨s, hs, e : U s = C (shear G (L _ (α.tmul δ)))⟩ := this hα
  refine ⟨s, hs, (iso _).trans ?_⟩
  rw [map_sub, e, hU, ← map_sub, ← map_sub, hL, ← m1 hg, ← sub_mul' hF (fst hg)]
  exact le _

theorem dense [Nonempty ι] (st : ∀ a ≠ 0, ∀ α ∈ S, G.act a α ∈ S) (hδ : δ ∈ S) (h1 : ‖δ‖ = 1) (h : ∀ a ≠ 0, IsDelta G S (G.act a δ)) :
    Dense (S : Set (M p ι)) := by
  have md {g} (hg : g ∈ G.D.int) : ∃ s ∈ S, ‖s - G.D.mul g δ‖ ≤ 1 / 2 := by
    obtain ⟨η, η0, hη⟩ := CoverLemmas.exists_mul_small (G.D.prod G.D) (δ.tmul δ) one_half_pos
    obtain ⟨n, ⟨a, a0, ha⟩, H⟩ := ((frob G).and_eventually (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).eventually
        (uniform G.rad_zero ((mor_sub G isMor_fst isMor_snd).int.comp_mem hg) η0))).exists
    have b0 := inv_ne_zero a0
    have hF : (fun x => g (x.1 - a • x.2) - g x.1) ∈ (G.D.prod G.D).int :=
      sub_mem ((mor_sub G isMor_fst ((G.smul_mor a).comp isMor_snd)).int.comp_mem hg) (isMor_fst.comp_mem hg)
    have ad := (G.isAdic one_ne_zero).prodMap (G.isAdic b0)
    have k := (ad.norm_pull_le _).trans <| hη _ hF fun x hx => by
      have hx := ReciprocityFractions.rad_prod_le.1 hx
      have : G.D.rad (a • x.2) ≤ (1 / 2) ^ p ^ n := ReciprocityFractions.rad_le.2 ⟨by positivity, fun i => by
        rw [ha, norm_pow]; gcongr; exact (ReciprocityFractions.le_rad _ _).trans hx.2⟩
      simpa using H x.1 _ hx.1 this
    rw [ad.pull_mul hF, (G.isAdic one_ne_zero).pull_tmul (G.isAdic b0), ← Cover.act, ← Cover.act, G.act_one] at k
    obtain ⟨s, hs, e⟩ := (h _ b0).near ((G.norm_act b0 _).trans h1) hδ hg
    exact ⟨s, hs, e.trans (by simpa [Function.comp_def, a0] using k)⟩
  obtain ⟨θ, θ1, hθ⟩ := socle G.D h1
  refine eq_top S.isClosed_topologicalClosure (max_lt one_half_lt_one θ1) fun b => ?_
  obtain ⟨n, ⟨a, a0, ha⟩, g, hg, e⟩ := ((frob G).and_eventually (hθ b)).exists
  obtain ⟨s, hs, e'⟩ := md hg
  have : G.act a (.single (small b n)) = .single b := by
    rw [← Disc.inv_pows (D := G.D), Cover.act, (G.isAdic a0).pull_inv (Disc.isSys_pows _), ← Disc.inv_pows (D := G.D)]
    congr 1; ext i x
    rw [Function.comp_apply, pows, ha, ← AddChar.map_nsmul_eq_pow]
    refine congrArg (G.D.T x i) (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_nsmul, small_e, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀]; simp [hp.out.ne_zero]
  refine ⟨_, S.le_topologicalClosure (st a a0 s hs), ?_⟩
  rw [← this, ← map_sub, G.norm_act a0, ← sub_add_sub_cancel _ (G.D.mul g δ)]
  exact ultra (le_max_of_le_left e') (le_max_of_le_right e)

end ArtinSoluble.C.Rec.SimpleFractionDensity
