import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SurjectivitySpectrum
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Admissibility
open Set Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
theorem nil_zero {V : Type} [AddCommGroup V] [Module ℂ V] (B : V → V → ℂ) (conj : ∀ x y, B x y = 0 → B y x = 0)
    (z : ∀ y, B 0 y = 0) (pos : ∀ x, B x x = 0 → x = 0) (S T : Module.End ℂ V) (adj : ∀ x y, B (S x) y = B x (T y))
    (h : IsNilpotent (S * T)) : T = 0 := by
  have k : ∀ x, (S * T) x = 0 → T x = 0 := fun x e => pos _ (by rw [← adj, ← Module.End.mul_apply, e, z])
  have k2 : ∀ x, (S * T) ((S * T) x) = 0 → (S * T) x = 0 := fun x e => pos _ (by
    have := k _ e
    rw [Module.End.mul_apply (f := S), adj, ← Module.End.mul_apply S, this]; exact conj _ _ (z _))
  obtain ⟨m, hm⟩ := h
  have : ∀ m x, ((S * T) ^ (m + 1)) x = 0 → (S * T) x = 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun x e => k2 x (ih _ (by rwa [pow_succ, Module.End.mul_apply] at e))
  exact LinearMap.ext fun x => k x (this m x (by rw [pow_succ', Module.End.mul_apply, hm]; simp))
theorem sep_abs (sm : ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s)
    {h : G → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h)
    (H : ∀ 𝒱 : Submodule ℂ (G → ℂ), IsRightInvariantSpace 𝒱 → 𝒱 ≠ ⊥ → (∀ f ∈ 𝒱, FSmooth f) →
      (∀ 𝒱' ≤ 𝒱, IsRightInvariantSpace 𝒱' → 𝒱' = ⊥ ∨ 𝒱' = 𝒱) → ∀ f ∈ 𝒱, aR μ h f = 0) : h = 0 := by
  classical
  obtain ⟨J, ho, cJ, sJ⟩ := sm _ (exists_biinv hl hc)
  let e : G → ℂ := (J : Set G).indicator 1
  have es : ∀ j ∈ J, rt j e = e := fun j hj => funext fun x => by
    simp [rt, e, indicator, J.mul_mem_cancel_right hj]
  have e1 := smooth_iff_exists_open_subgroup.2 ⟨J, ho, es⟩
  have e2 : HasCompactSupport e := HasCompactSupport.intro cJ fun x hx => indicator_of_notMem hx _
  let V := Submodule.span ℂ (range fun g => rt g e)
  have rV : IsRightInvariantSpace V := isRightInvariantSpace_span (by rintro g _ ⟨g', rfl⟩; exact Submodule.subset_span ⟨g * g', rightTranslate_mul₂ _ _ _⟩)
  have eV : e ∈ V := Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩
  have sV : ∀ f ∈ V, FSmooth f := fun f => smooth_of_mem_span (by rintro _ ⟨g, rfl⟩; exact e1.rt g)
  have cV : ∀ f ∈ V, HasCompactSupport f := fun f hf => Submodule.span_induction
    (by rintro _ ⟨g, rfl⟩; exact hasCompactSupport_translate e2 g) HasCompactSupport.zero (fun _ _ _ _ => HasCompactSupport.add)
    (fun _ _ _ h => h.smul_left) hf
  have ct : ∀ f : V, Continuous f.1 := fun f => (sV _ f.2).isLocallyConstant.continuous
  let hs : G → ℂ := fun y => starRingEnd ℂ (h y⁻¹)
  have hl' : IsLocallyConstant hs := (hl.comp_continuous continuous_inv).comp _
  have hc' : HasCompactSupport hs := (hc.comp_homeomorph (Homeomorph.inv G)).comp_left (map_zero _)
  have LR : ∀ k : G → ℂ, (∀ j ∈ J, ∀ x, k (x * j) = k x ∧ k (j * x) = k x) → ∀ x,
      aL μ k e x = k x⁻¹ * μ.real J ∧ aR μ k e x = k x⁻¹ * μ.real J := fun k hk x => by
    have i : ∫ y, k x⁻¹ * e y ∂μ = k x⁻¹ * μ.real J := by
      rw [integral_const_mul, show e = (J : Set G).indicator fun _ => 1 from rfl,
        integral_indicator_const _ ho.measurableSet]; simp
    rw [← i, aL, aR, ← integral_mul_right_eq_self _ x⁻¹, ← integral_mul_left_eq_self (fun y => k y * e (x * y)) x⁻¹]
    constructor <;> congr 1 <;> ext y <;> by_cases m : y ∈ J <;> simp [e, m, hk]
  have mkL : ∀ k : G → ℂ, IsLocallyConstant k → HasCompactSupport k →
      (∀ j ∈ J, ∀ x, k (x * j) = k x ∧ k (j * x) = k x) → ∃ L : Module.End ℂ V, ∀ f, (L f).1 = aL μ k f.1 := by
    intro k k1 k2 k3
    have ad : ∀ f f' : V, aL μ k (f + f').1 = aL μ k f.1 + aL μ k f'.1 := fun f f' => funext fun x => by
      simp only [aL, Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add (int_cs μ k1.continuous k2 ((ct f).comp (by fun_prop)))
        (int_cs μ k1.continuous k2 ((ct f').comp (by fun_prop)))
    have sm : ∀ (c : ℂ) f, aL μ k (c • f) = c • aL μ k f := fun c f => funext fun x => by
      simp [aL, ← integral_const_mul, mul_left_comm]
    have m : ∀ f ∈ V, aL μ k f ∈ V := fun f hf => by
      induction hf using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨g, rfl⟩ := h
        obtain ⟨u, a, b⟩ := exists_mem_span_translate_eq_integral μ k1 k2 e1
        have : aL μ k e = u := funext fun x => ((LR k k3 x).1.trans (LR k k3 x).2.symm).trans
          (b (LinearMap.proj x)).symm
        rw [show aL μ k (rt g e) = rt g (aL μ k e) from funext fun x => by simp [aL, rt, mul_assoc], this]
        exact rV g u a
      | zero => rw [show aL μ k 0 = 0 from funext fun x => by simp [aL]]; exact zero_mem _
      | add a b ha hb h h' => exact ad ⟨a, ha⟩ ⟨b, hb⟩ ▸ add_mem h h'
      | smul c a _ h => exact sm c a ▸ V.smul_mem c h
    exact ⟨⟨⟨fun f => ⟨_, m f.1 f.2⟩, fun f f' => Subtype.ext (ad f f')⟩, fun c f => Subtype.ext (sm c f.1)⟩,
      fun _ => rfl⟩
  have bi' : ∀ j ∈ J, ∀ x, hs (x * j) = hs x ∧ hs (j * x) = hs x := fun j hj x => by
    simp [hs, sJ (J.inv_mem hj) x⁻¹]
  obtain ⟨S, hS⟩ := mkL h hl hc sJ
  obtain ⟨T, hT⟩ := mkL hs hl' hc' bi'
  let ρ := rV.rep
  have ρv : ∀ g f, (ρ g f).1 = rt g f.1 := fun _ _ => rfl
  have cm : ∀ g, S * T * ρ g = ρ g * (S * T) := fun g => LinearMap.ext fun f => Subtype.ext (by
    change (S (T _)).1 = rt g (S (T f)).1
    rw [hS, hS, hT, hT]; ext x; simp [aL, rt, ρv, mul_assoc])
  have gen : ∀ N : Submodule ℂ V, (∀ g, ∀ f ∈ N, ρ g f ∈ N) → ⟨e, eV⟩ ∈ N → ∀ f, f ∈ N := fun N a b ⟨f, hf⟩ => by
    induction hf using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact a g _ b
    | zero => exact zero_mem N
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul c _ _ h => exact N.smul_mem c h
  have J0 : (μ.real J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
    ⟨ho.measure_ne_zero _ ⟨1, J.one_mem⟩, cJ.measure_lt_top.ne⟩)
  have : Nontrivial V := ⟨⟨e, eV⟩, 0, fun z => by simpa [e] using congrFun (congrArg Subtype.val z) 1⟩
  have T0 := nil_zero (fun x y : V => ∫ g, x.1 g * starRingEnd ℂ (y.1 g) ∂μ) (fun x y z => by
      rw [← map_eq_zero (starRingEnd ℂ), ← integral_conj, ← z]; simp [mul_comm]) (by simp) (fun x z => by
      simp only [Complex.mul_conj, integral_complex_ofReal, Complex.ofReal_eq_zero] at z
      have c := Complex.continuous_normSq.comp (ct x)
      rw [integral_eq_zero_iff_of_nonneg (fun _ => Complex.normSq_nonneg _) (c.integrable_of_hasCompactSupport
        ((cV _ x.2).comp_left (map_zero _)))] at z
      exact Subtype.ext (funext fun g => by simpa using congrFun ((c.ae_eq_iff_eq μ continuous_zero).1 z) g)) S T
    (fun x y => by rw [hS, hT]; exact integral_aL_adjoint μ hl.continuous hc (ct x) (ct y) (cV _ y.2))
    (spec_pt ?_ _ ⟨e, eV⟩ (fun p hp => LinearMap.ext fun f => gen (LinearMap.ker (aeval (S * T) p)) (fun g f hf => ?_) hp f)
      fun c c0 => ?_)
  · ext x
    have := (LR hs bi' x).1
    rw [← hT ⟨e, eV⟩, T0] at this
    simpa [hs, J0] using this.symm
  · refine (rank_span_le _).trans (Cardinal.le_aleph0_iff_set_countable.2 ?_)
    have : Countable (G ⧸ J) := by
      have := QuotientGroup.discreteTopology ho
      exact countable_of_Lindelof_of_discrete
    refine (countable_range fun q : G ⧸ J => rt q.out e).mono ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J g
    exact ⟨g, by simp only [hj, rightTranslate_mul₂, es j j.2]⟩
  · have : Commute (aeval (S * T) p) (ρ g) := by
      rw [aeval_eq_sum_range]
      exact Commute.sum_left _ _ _ fun i _ => (Commute.pow_left (cm g) i).smul_left _
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, this.eq, Module.End.mul_apply, hf, map_zero]
  by_contra ns
  obtain ⟨N, le, ⟨n1, n2⟩, mx⟩ := zorn_le_nonempty₀ {N : Submodule ℂ V | (∀ g, ∀ f ∈ N, ρ g f ∈ N) ∧ ⟨e, eV⟩ ∉ N}
    (fun C a b y hy => ⟨sSup C, ⟨fun g f hf => by
        obtain ⟨N, x, z⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ b.directedOn).1 hf
        exact le_sSup x ((a x).1 g f z), fun hf => by
        obtain ⟨N, x, z⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ b.directedOn).1 hf
        exact (a x).2 z⟩, fun _ => le_sSup⟩) (LinearMap.range (S * T - c • 1)) (by
      have inv : ∀ g, ∀ f ∈ LinearMap.range (S * T - c • 1), ρ g f ∈ LinearMap.range (S * T - c • 1) := by
        rintro g _ ⟨f, rfl⟩
        exact ⟨ρ g f, by simpa using LinearMap.congr_fun (cm g) f⟩
      exact ⟨inv, fun m => ns (gen _ inv m)⟩)
  obtain ⟨ℓ, l1, l2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n2 inferInstance
  have l2 : ∀ f ∈ N, ℓ f = 0 := fun f hf => (Submodule.mem_bot ℂ).1 (l2 ▸ Submodule.mem_map_of_mem hf)
  let Φ : V →ₗ[ℂ] G → ℂ := LinearMap.pi fun g => ℓ ∘ₗ ρ g
  have Φr : ∀ g f, Φ (ρ g f) = rt g (Φ f) := fun g f => funext fun x => by simp [Φ, rt]
  have z := H (LinearMap.range Φ) (by rintro g _ ⟨f, rfl⟩; exact ⟨_, Φr g f⟩)
    (fun z => l1 (by
      have : Φ ⟨e, eV⟩ = 0 := (Submodule.mem_bot ℂ).1 (z ▸ LinearMap.mem_range_self Φ ⟨e, eV⟩)
      simpa [Φ] using congrFun this 1))
    (by
      rintro _ ⟨f, rfl⟩
      exact smooth_iff_exists_open_subgroup.2 ⟨stab f.1, sV _ f.2, fun j hj => by rw [← Φr]; exact congrArg Φ (Subtype.ext hj)⟩)
    (fun W hW rW => by
      have inv : ∀ g, ∀ f ∈ W.comap Φ, ρ g f ∈ W.comap Φ := fun g f hf => by
        rw [Submodule.mem_comap, Φr]; exact rW g _ hf
      have k : ∀ f ∈ N, Φ f = 0 := fun f hf => funext fun g => l2 _ (n1 g f hf)
      by_cases m : ⟨e, eV⟩ ∈ W.comap Φ
      · exact .inr (le_antisymm hW (by rintro _ ⟨f, rfl⟩; exact gen _ inv m f))
      · refine .inl ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
        obtain ⟨f, rfl⟩ := hW hw
        exact k f (mx ⟨inv, m⟩ (fun f hf => by rw [Submodule.mem_comap, k f hf]; exact zero_mem _) hw))
    _ (LinearMap.mem_range_self Φ ⟨e, eV⟩)
  obtain ⟨ℓ', hℓ⟩ := LinearMap.exists_extend ℓ
  have hℓ : ∀ f : V, ℓ' f.1 = ℓ f := LinearMap.congr_fun hℓ
  obtain ⟨u, -, b⟩ := exists_mem_span_translate_eq_integral μ hl hc e1
  have ue : (S ⟨e, eV⟩).1 = u := funext fun x => (congrFun (hS _) x).trans (((LR h sJ x).1.trans
    (LR h sJ x).2.symm).trans (b (LinearMap.proj x)).symm)
  have z1 : ∀ g, ℓ (S (ρ g ⟨e, eV⟩)) = 0 := fun g => by
    rw [← hℓ, show (S (ρ g ⟨e, eV⟩)).1 = rt g (S ⟨e, eV⟩).1 by
      rw [hS, hS]; ext x; simp [aL, rt, ρv, mul_assoc], ue]
    refine (b (ℓ' ∘ₗ rtL g)).trans (Eq.trans ?_ (congrFun z g))
    exact congrArg _ (funext fun y => congrArg _ ((congrArg ℓ' (rightTranslate_rightTranslate g y e)).trans (hℓ (ρ (g * y) ⟨e, eV⟩))))
  have z2 : ∀ f : V, ℓ (S f) = 0 := fun ⟨f, hf⟩ => by
    induction hf using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact z1 g
    | zero => exact (congrArg ℓ (map_zero S)).trans (map_zero ℓ)
    | add x y hx hy h h' => rw [show (⟨x + y, _⟩ : V) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add, h, h', add_zero]
    | smul c x hx h => rw [show (⟨c • x, _⟩ : V) = c • ⟨x, hx⟩ from rfl, map_smul, map_smul, h, smul_zero]
  have := l2 _ (le ⟨⟨e, eV⟩, rfl⟩)
  rw [LinearMap.sub_apply, map_sub, Module.End.mul_apply, z2, LinearMap.smul_apply, map_smul] at this
  exact mul_ne_zero c0 l1 (neg_eq_zero.1 ((zero_sub _).symm.trans this))
end
theorem sepAdm : SepAdm := by
  intro F _ _ n v I
  refine ⟨fun h hl hc H => ?_, fun 𝔣 i => ⟨(𝔣.δ i).smooth, fun J ho => ?_⟩⟩
  · have : (localHaarGL n v).IsHaarMeasure := haarGL_haar
    exact sep_abs (localHaarGL n v) (fun s hs => let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hs; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩) hl hc
      fun 𝒱 a b c d => H 𝒱 ⟨a, b, c, d, I _ 𝒱 a c d⟩
  · generalize 𝔣.δ i = δ
    have := δ.irr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : δ.V)
    let Φ : δ.V →ₗ[ℂ] _ → ℂ := LinearMap.pi fun g => δ.ip x ∘ₗ δ.π g
    have Φr : ∀ g f, Φ (δ.π g f) = rt g (Φ f) := fun g f => funext fun x => by simp [Φ, rt]
    have inj : Function.Injective Φ := LinearMap.ker_eq_bot.1 ((δ.irr.2 _ fun g y hy => by
      rw [LinearMap.mem_ker, Φr, hy]; rfl).resolve_right fun e => by
        have : Φ x 1 = 0 := congrFun (LinearMap.mem_ker.1 (e ▸ Submodule.mem_top)) 1
        have h := δ.ip_pos x hx
        simp [Φ] at this; simp [this] at h)
    obtain ⟨W, fW, hW⟩ := I _ (LinearMap.range Φ) (by rintro g _ ⟨f, rfl⟩; exact ⟨_, Φr g f⟩) (by
      rintro _ ⟨f, rfl⟩
      exact smooth_of_eventually_rightTranslate_eq (mem_of_superset ((δ.smooth f).mem_nhds (by simp)) fun j hj =>
        (Φr j f).symm.trans (congrArg Φ hj))) (fun W hW rW => by
      rcases δ.irr.2 (W.comap Φ) fun g f hf => by rw [Submodule.mem_comap, Φr]; exact rW g _ hf with e | e
      · exact .inl (by rw [← Submodule.map_comap_eq_self hW, e, Submodule.map_bot])
      · exact .inr (by rw [← Submodule.map_comap_eq_self hW, e, Submodule.map_top])) J ho
    exact ⟨W.comap Φ, FiniteDimensional.of_injective (Φ.restrict fun _ h => h) fun a b e =>
      Subtype.ext (inj (congrArg Subtype.val e)), fun y hy => hW _ ⟨y, rfl⟩ fun j hj => by rw [← Φr, hy j hj]⟩
end WhittakerFunctionals
