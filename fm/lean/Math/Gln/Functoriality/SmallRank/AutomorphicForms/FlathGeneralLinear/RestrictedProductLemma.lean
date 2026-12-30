import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductFunctions
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
theorem exists_function_model_of_functional {G U : Type} [Group G] [TopologicalSpace G] [AddCommGroup U] [Module ℂ U] {υ : Representation ℂ G U}
    (ha : Admis υ) (hi : Irred υ) {lam : U →ₗ[ℂ] ℂ} (h0 : lam ≠ 0) : ∃ 𝒰 : Submodule ℂ (G → ℂ), IrrAdmFn 𝒰 ∧
    ∀ W, W ∈ 𝒰 ↔ ∃ u, W = fun g => lam (υ g u) := by
  let Φ : U →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun g => lam ∘ₗ υ g
  have eq : ∀ g u, Φ (υ g u) = rt g (Φ u) := fun g u => funext fun x => by simp [Φ, rt]
  have ne : Φ ≠ 0 := fun e => h0 (LinearMap.ext fun u => by simpa [Φ] using congrFun (LinearMap.congr_fun e u) 1)
  have inj : Function.Injective Φ := LinearMap.ker_eq_bot.1 ((hi.2 _ fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [eq, hx]; rfl).resolve_right fun t => ne (LinearMap.ker_eq_top.1 t))
  refine ⟨LinearMap.range Φ, ⟨?_, fun e => ne (LinearMap.range_eq_bot.1 e), ?_, fun 𝒲 le hW => ?_, fun J hJ => ?_⟩,
    fun W => ⟨fun ⟨u, e⟩ => ⟨u, e.symm⟩, fun ⟨u, e⟩ => ⟨u, e.symm⟩⟩⟩
  · rintro g _ ⟨u, rfl⟩; exact ⟨_, eq g u⟩
  · rintro _ ⟨u, rfl⟩
    simpa only [FSmooth, ← eq, inj.eq_iff] using ha.1 u
  · rcases hi.2 (𝒲.comap Φ) (fun g x hx => by rw [Submodule.mem_comap, eq]; exact hW g _ hx) with e | e
    · refine .inl (eq_bot_iff.2 fun f hf => ?_)
      obtain ⟨u, rfl⟩ := le hf
      have : u ∈ 𝒲.comap Φ := hf
      rw [e, Submodule.mem_bot] at this
      simp [this]
    · exact .inr (le_antisymm le (by rintro _ ⟨u, rfl⟩; exact (e ▸ Submodule.mem_top : u ∈ 𝒲.comap Φ)))
  · obtain ⟨W, w1, w2⟩ := ha.2 J hJ
    refine ⟨W.map Φ, inferInstance, ?_⟩
    rintro _ ⟨u, rfl⟩ hu
    exact ⟨u, w2 u fun j hj => inj (by rw [eq, hu j hj]), rfl⟩
namespace RestrictedProductData
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
  [∀ v, T2Space (G v)] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (R : RestrictedProductData I G H)
def box (m : I → ℕ) : Subgroup H := ⨅ v, (R.Kc v (m v)).comap (R.ev v)
theorem mem_box {m h} : h ∈ R.box m ↔ ∀ v, R.ev v h ∈ R.Kc v (m v) := by simp [box]
theorem box_coe (m) : (R.box m : Set H) = {h | ∀ v, R.ev v h ∈ R.Kc v (m v)} := Set.ext fun _ => R.mem_box
include R in
theorem lg1 (v) : HasCompactOpenSubgroupBasis (G v) := fun U hU => let ⟨m, h⟩ := R.CompactOpenSubgroupBasis v U hU; ⟨_, R.CompactOpenSubgroupIsOpen v m, R.CompactOpenSubgroupIsCompact v m, h⟩
include R in
theorem lgH : HasCompactOpenSubgroupBasis H := fun U hU => let ⟨m, h, h'⟩ := R.basis U hU
  ⟨R.box m, R.box_coe m ▸ R.box_open m h, R.box_coe m ▸ R.box_cpt m, fun k hk => h' k (R.mem_box.1 hk)⟩
theorem fl2 (v) : IsLocalProductBoth (R.emb v) (R.ev v).ker.subtype where
  c1 := R.emb_cont v
  c2 := continuous_subtype_val
  comm a b := R.ext _ _ fun w => by
    by_cases e : w = v
    · subst e; simp [show R.ev w b.1 = 1 from b.2]
    · simp [R.ev_ne _ _ _ e]
  surj h := ⟨R.ev v h, ⟨(R.emb v (R.ev v h))⁻¹ * h, by simp [R.ev_emb]⟩, by simp⟩
  lg1 := R.lg1 v
  lg2 U hU := by
    obtain ⟨U', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨J, a, b, c⟩ := R.lgH U' h1
    have cl : IsClosed ((R.ev v).ker : Set H) := isClosed_singleton.preimage (R.ev_cont v)
    exact ⟨J.subgroupOf _, a.preimage continuous_subtype_val, cl.isClosedEmbedding_subtypeVal.isCompact_preimage b,
      fun k hk => h2 (c hk)⟩
  nb J1 J2 h1 h2 := by
    let p : H → (R.ev v).ker := fun h => ⟨(R.emb v (R.ev v h))⁻¹ * h, by simp [R.ev_emb]⟩
    have pc : Continuous p := ((((R.emb_cont v).comp (R.ev_cont v)).inv).mul continuous_id).subtype_mk _
    refine mem_of_superset (((h1.preimage (R.ev_cont v)).inter (h2.preimage pc)).mem_nhds ⟨by simp, ?_⟩)
      fun h hh => ⟨_, hh.1, _, hh.2, by simp [p]⟩
    have : p 1 = 1 := Subtype.ext (by simp [p])
    simp [this]
variable {N : ∀ v, Set (G v)} {χ : ∀ v, G v → ℂ} {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y}
theorem loc (ha : Admis τ) (hi : Irred τ) (hu : IsUnitarizableSmooth τ) {Λ : Y →ₗ[ℂ] ℂ} (hΛ : R.IsWhittakerAtEveryPlace N χ τ Λ) (h0 : Λ ≠ 0) (v)
    (hU : LocalWhittakerUniqueness (N v) (χ v)) : ∃ 𝒰, IsWhittakerModel (N v) (χ v) 𝒰 ∧
    (∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∀ y h, (fun g => Λ' (τ (R.upd h v g) y)) ∈ 𝒰) ∧
    ∀ y x, ∀ W ∈ 𝒰, ∃ y', ∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∀ h, Λ' (τ h y') = W (R.ev v h) * Λ' (τ (R.upd h v x) y) := by
  obtain ⟨ip, p1, p2, p3⟩ := hu
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := smoothFlathProperty_holds _ _ _ _ (R.fl2 v) Y τ ip ha hi ⟨p1, p2⟩ p3
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  have wh : ∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∀ T : AlgebraicIntertwiners υ τ (R.emb v), ∀ u ∈ N v, ∀ x,
      (Λ' ∘ₗ T.1) (υ u x) = χ v u * (Λ' ∘ₗ T.1) x := fun Λ' h T u hu x => by
    rw [LinearMap.comp_apply, T.2, h v u hu]; rfl
  obtain ⟨T0, hT⟩ : ∃ T0 : AlgebraicIntertwiners υ τ (R.emb v), Λ ∘ₗ T0.1 ≠ 0 := by
    by_contra! e
    refine h0 (LinearMap.ext fun y => ?_)
    obtain ⟨m, ι, q, -, -, -, -, s⟩ := pk.split {y}
    rw [← s y (Finset.mem_singleton_self _), map_sum]
    exact Finset.sum_eq_zero fun a _ => LinearMap.congr_fun (e (ι a)) _
  set lam := Λ ∘ₗ T0.1
  obtain ⟨𝒰, w1, w2⟩ := exists_function_model_of_functional pk.admU u1 hT
  have key : ∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∀ h (T : AlgebraicIntertwiners υ τ (R.emb v)), ∃ c : ℂ, ∀ g u,
      Λ' (τ (R.upd h v g) (T.1 u)) = c * lam (υ g u) := fun Λ' h' h T => by
    obtain ⟨c, hc⟩ := hU U υ pk.admU u1 ⟨ipU, pk.pdU.1, pk.pdU.2, pk.invU⟩ lam _ (wh Λ hΛ T0)
      (wh Λ' h' (AlgebraicMultiplicityRepresentation (R.fl2 v).toGen2 υ τ ⟨h * (R.emb v (R.ev v h))⁻¹, by simp [R.ev_emb]⟩ T)) hT
    refine ⟨c, fun g u => Eq.trans ?_ (LinearMap.congr_fun hc (υ g u))⟩
    rw [upd, LB.pi_mul, ← T.2]; rfl
  refine ⟨𝒰, ⟨w1, fun W hW u hu g => ?_⟩, fun Λ' h' y h => ?_, fun y x W hW => ?_⟩
  · obtain ⟨x, rfl⟩ := (w2 W).1 hW
    simp only [LB.pi_mul]; exact wh Λ hΛ T0 u hu _
  · obtain ⟨m, ι, q, -, -, -, -, s⟩ := pk.split {y}
    choose c hc using fun a => key Λ' h' h (ι a)
    refine (w2 _).2 ⟨∑ a, c a • q a y, funext fun g => ?_⟩
    conv_lhs => rw [← s y (Finset.mem_singleton_self _)]
    simp only [map_sum, hc, map_smul, smul_eq_mul]
  · obtain ⟨u, rfl⟩ := (w2 W).1 hW
    obtain ⟨m, ι, q, -, -, -, -, s⟩ := pk.split {y}
    refine ⟨∑ a, lam (υ x (q a y)) • (ι a).1 u, fun Λ' h' h => ?_⟩
    choose c hc using fun a => key Λ' h' h (ι a)
    conv_rhs => rw [← s y (Finset.mem_singleton_self _)]
    conv_lhs => rw [← R.update_eval_self h v]
    simp only [map_sum, hc, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
theorem line {G : Type} [Group G] [TopologicalSpace G] {N : Set G} {χ K 𝒰} (hs : SphOne N χ K) (h : IsWhittakerModel N χ 𝒰) {W W'}
    (hW : W ∈ 𝒰) (s : Sph K W) (hW' : W' ∈ 𝒰) (s' : ∀ k ∈ K, rt k W' = W') (g) : W' g = W g * W' 1 := by
  have : W' - W' 1 • W = 0 := by
    by_contra e
    refine hs 𝒰 h _ (sub_mem hW' (Submodule.smul_mem _ _ hW)) e (fun k hk => funext fun x => ?_) (by simp [s.1])
    simp only [rt, Pi.sub_apply, Pi.smul_apply]
    rw [show W' (x * k) = W' x from congrFun (s' k hk) x, show W (x * k) = W x from congrFun (s.2 k hk) x]
  have := congrFun this g
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  linear_combination this
variable (N χ) in
theorem restrictedProductWhittakerUniqueness_holds : RestrictedProductWhittakerUniqueness R N χ := by
  classical
  intro hU hS Y _ _ τ ha hi hu Λ hΛ h0
  choose 𝒰 w1 w2 w3 using fun v => R.loc ha hi hu hΛ h0 v (hU v)
  have lev : ∀ y, ∃ m : I → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧ (∀ k, (∀ v, R.ev v k ∈ R.Kc v (m v)) → τ k y = y) ∧
      ∀ (Λ' : Y →ₗ[ℂ] ℂ) v h, ∀ k ∈ R.Kc v (m v), (rt k fun g => Λ' (τ (R.upd h v g) y)) = fun g => Λ' (τ (R.upd h v g) y) :=
    fun y => by
    obtain ⟨m, m1, m2⟩ := R.basis _ ((ha.1 y).mem_nhds (by simp))
    refine ⟨m, m1, m2, fun Λ' v h k hk => funext fun g => ?_⟩
    have : τ (R.emb v k) y = y := m2 _ fun w => by
      by_cases e : w = v
      · subst e; rwa [R.ev_emb]
      · rw [R.ev_ne _ _ _ e]; exact one_mem _
    simp only [rt, update_mul_eq_update_mul_embedding, LB.pi_mul, this]
  have gd : ∀ W, R.Pure 𝒰 W → ∀ y, ∃ S : Finset I, (∀ v ∉ S, Sph (R.Kc v 0) (W v)) ∧ ∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' →
      (∀ v ∉ S, ∀ h, Λ' (τ h y) = W v (R.ev v h) * Λ' (τ (R.upd h v 1) y)) ∧ ∀ h k, (∀ v ∉ S, R.ev v k ∈ R.Kc v 0) →
        (∀ v ∈ S, R.ev v k = 1) → Λ' (τ (h * k) y) = Λ' (τ h y) := fun W hW y => by
    obtain ⟨m, m1, m2, m3⟩ := lev y
    have hf := Filter.eventually_cofinite.1 ((hW.2.and hS).and m1)
    have g : ∀ v ∉ hf.toFinset, (Sph (R.Kc v 0) (W v) ∧ SphOne (N v) (χ v) (R.Kc v 0)) ∧ m v = 0 := fun v hv => by
      simpa only [Finite.mem_toFinset, mem_setOf_eq, not_not] using hv
    refine ⟨hf.toFinset, fun v hv => (g v hv).1.1, fun Λ' h' => ⟨fun v hv h => ?_, fun h k a b => ?_⟩⟩
    · have := line (g v hv).1.2 (w1 v) (hW.1 v) (g v hv).1.1 (w2 v Λ' h' y h) ((g v hv).2 ▸ m3 Λ' v h) (R.ev v h)
      rwa [update_eval_self] at this
    · rw [LB.pi_mul, m2 k fun v => ?_]
      by_cases e : v ∈ hf.toFinset
      · rw [b v e]; exact one_mem _
      · rw [(g v e).2]; exact a v e
  have op : ∀ W : ∀ v, G v → ℂ, (∀ v, W v ∈ 𝒰 v) → ∀ y (S : Finset I), ∃ y', ∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∀ h h',
      (∀ v ∉ S, R.ev v h' = R.ev v h) → (∀ v ∈ S, R.ev v h' = 1) →
      Λ' (τ h y') = (∏ v ∈ S, W v (R.ev v h)) * Λ' (τ h' y) := fun W hW y S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨y, fun Λ' _ h h' a _ => by simp [R.ext h' h fun v => a v (by simp)]⟩
    | insert a S hS ih =>
      obtain ⟨y1, h1⟩ := ih
      obtain ⟨y', h2⟩ := w3 a y1 1 (W a) (hW a)
      refine ⟨y', fun Λ' e h h' b c => ?_⟩
      rw [h2 Λ' e, h1 Λ' e _ h' (fun v hv => ?_) fun v hv => c v (Finset.mem_insert_of_mem hv), Finset.prod_insert hS,
        mul_assoc, Finset.prod_congr rfl fun v hv => by rw [R.eval_update_of_ne _ _ fun o : v = a => hS (o ▸ hv)]]
      by_cases o : v = a
      · subst o; rw [eval_update_self, c v (Finset.mem_insert_self _ _)]
      · rw [R.eval_update_of_ne _ _ o, b v (by simp [o, hv])]
  have KEY : ∀ W, R.Pure 𝒰 W → ∀ y, ∃ y', ∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∀ h,
      Λ' (τ h y') = Λ' y * ∏ᶠ v, W v (R.ev v h) := fun W hW y => by
    obtain ⟨S, s1, s2⟩ := gd W hW y
    obtain ⟨y', h'⟩ := op W hW.1 y S
    refine ⟨y', fun Λ' e h => ?_⟩
    obtain ⟨h1, a, b⟩ := R.exists_cut S h
    rw [h' Λ' e h h1 a b, R.base (f := fun h => Λ' (τ h y)) s1 (s2 Λ' e).1 (fun k c d => by
      simpa using (s2 Λ' e).2 1 k c d) h1 b, fp_S (R.ae_one hW.2 h) S, map_one, Module.End.one_apply, mul_left_comm]
    congr 3; funext v
    split_ifs with o
    · rfl
    · rw [a v o]
  obtain ⟨y0, e0⟩ : ∃ y0, Λ y0 = 1 := by
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h0
    exact ⟨(Λ y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  let W0 : ∀ v, G v → ℂ := fun v g => Λ (τ (R.upd 1 v g) y0)
  have W1 : ∀ v, W0 v 1 = 1 := fun v => by simp [W0, restrictedProduct_update_one, e0]
  have P0 : R.Pure 𝒰 W0 := ⟨fun v => w2 v Λ hΛ y0 1, by
    obtain ⟨m, m1, -, m3⟩ := lev y0
    exact m1.mono fun v e => ⟨W1 v, e ▸ m3 Λ v 1⟩⟩
  refine ⟨fun Λ' h' => ⟨Λ' y0, ?_⟩, ⟨𝒰, w1, P0.2.mono fun v e => ⟨_, P0.1 v, e⟩, fun y => ?_⟩, fun 𝒰' a b W hW => ?_⟩
  · obtain ⟨y', hy⟩ := KEY W0 P0 y0
    let Z : Submodule ℂ Y := ⨅ h, LinearMap.ker ((Λ' - Λ' y0 • Λ) ∘ₗ τ h)
    have mZ : ∀ y, y ∈ Z ↔ ∀ h, Λ' (τ h y) = Λ' y0 * Λ (τ h y) := fun y => by simp [Z, sub_eq_zero]
    rcases hi.2 Z (fun g y e => (mZ _).2 fun h => by rw [← LB.pi_mul]; exact (mZ _).1 e _) with e | e
    · have : y' ∈ Z := (mZ _).2 fun h => by rw [hy Λ' h', hy Λ hΛ, e0, one_mul]
      rw [e, Submodule.mem_bot] at this
      simpa [this, W1, e0] using hy Λ hΛ 1
    · exact LinearMap.ext fun y => by simpa using (mZ y).1 (e ▸ Submodule.mem_top) 1
  · obtain ⟨S, s1, s2⟩ := gd W0 P0 y
    obtain ⟨m, -, -, m3⟩ := lev y
    choose V v1 v2 using fun v => (w1 v).1.2.2.2.2 _ (R.CompactOpenSubgroupIsOpen v (m v))
    have := fun v => Submodule.finiteDimensional_inf_left (V v) (𝒰 v)
    refine Submodule.span_mono ?_ (R.span_lem (fun v => V v ⊓ 𝒰 v) S W0 _ s1
      (fun v _ h => ⟨v2 v _ (w2 v Λ hΛ y h) (m3 Λ v h), w2 v Λ hΛ y h⟩) (s2 Λ hΛ).1 (s2 Λ hΛ).2)
    rintro _ ⟨W, p1, p2, rfl⟩
    refine ⟨W, ⟨fun v => ?_, S.eventually_cofinite_notMem.mono fun v hv => p2 v hv ▸ s1 v hv⟩, rfl⟩
    by_cases e : v ∈ S
    · exact (p1 v e).2
    · rw [p2 v e]; exact P0.1 v
  · have eq : ∀ v, 𝒰' v ≤ 𝒰 v := fun v => by
      have m : W0 v ∈ 𝒰' v := by
        refine Submodule.span_induction (p := fun f _ => (fun g => f (R.upd 1 v g)) ∈ 𝒰' v) ?_ (zero_mem _)
          (fun _ _ _ _ p q => add_mem p q) (fun c _ _ p => Submodule.smul_mem _ c p) (b y0)
        rintro _ ⟨W, hW, rfl⟩
        convert Submodule.smul_mem _ (∏ᶠ w, if w ∈ ({v} : Finset I) then 1 else W w 1) (hW.1 v) using 1
        funext g
        dsimp only
        rw [fp_S (R.ae_one hW.2 _) {v}, Finset.prod_singleton, eval_update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
        congr 2; funext w
        split_ifs with o
        · rfl
        · rw [R.eval_update_of_ne _ _ (by simpa using o), map_one]
      rcases (a v).2.2.2.1 (𝒰' v ⊓ 𝒰 v) inf_le_left
        (fun g f e => ⟨(a v).1 g f e.1, (w1 v).1.1 g f e.2⟩) with e | e
      · have : W0 v ∈ 𝒰' v ⊓ 𝒰 v := ⟨m, P0.1 v⟩
        rw [e, Submodule.mem_bot] at this
        simpa [this] using W1 v
      · exact e ▸ inf_le_right
    obtain ⟨y', hy⟩ := KEY W ⟨fun v => eq v (hW.1 v), hW.2⟩ y0
    exact ⟨y', fun h => by rw [hy Λ hΛ, e0, one_mul]⟩
end RestrictedProductData
end LocalHarmonicAnalysis
