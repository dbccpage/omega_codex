import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_prime_not_dvd_of_eventually {P : ℕ → Prop} (h : ∀ᶠ l in atTop, P l) : ∃ l : ℕ, l.Prime ∧ ¬ p ∣ l ∧ P l := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (max a (p + 1))
  exact ⟨l, lp, fun d => by have := (Nat.prime_dvd_prime_iff_eq hp.out lp).1 d; omega, ha l ((le_max_left _ _).trans hl)⟩
theorem proPKernel_layer_le_of_le_subgroupOf {P : Type} [Group P] [TopologicalSpace P] {V N : Subgroup P} (h : ProPQuotientKernel p (⊤ : Subgroup V) ≤ N.subgroupOf V) : ProPQuotientKernel p V ≤ N := by
  rintro _ ⟨x, hx, rfl⟩
  refine h ⟨⟨x, trivial⟩, Subgroup.mem_sInf.2 fun O hO => ?_, rfl⟩
  have c : Continuous (Subgroup.topEquiv.symm : V → (⊤ : Subgroup V)) := Continuous.subtype_mk continuous_id _
  exact Subgroup.mem_sInf.1 hx (O.comap (Subgroup.topEquiv.symm : V ≃* (⊤ : Subgroup V)).toMonoidHom)
    ⟨hO.1.preimage c, hO.2.1.comap _, hO.2.2.imp fun e he => by rw [Subgroup.index_comap_of_surjective _ (Subgroup.topEquiv.symm : V ≃* (⊤ : Subgroup V)).surjective, he]⟩
section
variable {X : Fr p} {k : Type} [Field k] {V V' V'' : Subgroup X.P} {Y T Z : CurvesPositiveChar.Fn k} {d : Derivation k Y.F Y.F} {r : X.T.KK → Y.F} {d' : Derivation k T.F T.F} {r' : X.T.KK → T.F} {K' : Dv k T.F}
  {d'' : Derivation k Z.F Z.F} {r'' : X.T.KK → Z.F} {K'' : Dv k Z.F}
def isGoodLevelMap (V : Subgroup X.P) (d : Derivation k Y.F Y.F) (r : X.T.KK → Y.F) (d' : Derivation k T.F T.F) (r' : X.T.KK → T.F) (K' : Dv k T.F) (ψ : Y.F →ₐ[k] T.F) : Prop :=
  (∀ a ∈ fx (Qb p) X.T.af V, X.v a ≤ 1 → ψ (r a) = r' a) ∧ CurvesPositiveChar.DerivationExtends (d := d) ψ d' K' ∧ preservesOrders ψ
theorem isGoodLevelMap_comp {ψ : Y.F →ₐ[k] T.F} {φ : T.F →ₐ[k] Z.F} (le : fx (Qb p) X.T.af V ≤ fx (Qb p) X.T.af V') (h : isGoodLevelMap V d r d' r' K' ψ) (h' : isGoodLevelMap V' d' r' d'' r'' K'' φ) : isGoodLevelMap V d r d'' r'' K'' (φ.comp ψ) :=
  ⟨fun a m l => (congrArg φ (h.1 a m l)).trans (h'.1 a (le m) l), ⟨fun a => (h'.2.1.1 _).trans (congrArg φ (h.2.1.1 a)), h'.2.1.2⟩, preservesOrders_comp h.2.2 h'.2.2⟩
end
theorem sections_are_leads_five_abelian_steps_up (zk : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (ly : LayerLevelsStatement) (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (hs : CurvesPositiveChar.HS) (_ : CurvesPositiveChar.RiemannRochWithForms) (_ : CurvesPositiveChar.ReductionPointsAndForms) (rd : CurvesPositiveChar.ReductionDivisorsAndGenus) (rg : CurvesPositiveChar.DeckGroupsReduce) (tx : LevelReducesToLevel) (kM : CurvesPositiveChar.LevelCoveringStatement) (fX : CurvesPositiveChar.FX) (sv : CurvesPositiveChar.FixedSectionPowerIsForm) (rl : RestrictionOfForms) (nf : NextLayerLatticeEmbeds) (ff : NormsInFreeQuotient)
    (mm : MM) (xa : FrameAuxiliaryStatement) (gm : SectionAuxiliaryStatement) : MB' := by
  intro p _ X z U hz hU ζ K N₁ Λ₀ S j hK hζ ez la hS
  subst ez
  classical
  obtain ⟨⟨k, _, ρ, hρ⟩, rc2⟩ := rc p
  obtain ⟨_, _, hk⟩ := rc2 k ρ hρ
  have ck : ∀ {n : ℕ}, ¬ p ∣ n → (n : k) ≠ 0 := fun h e => h ((CharP.cast_eq_zero_iff k p _).1 e)
  have kc : ∀ {n : ℕ}, (n : k) ≠ 0 → ¬ p ∣ n ∧ n ≠ 0 := fun h => ⟨fun e => h ((CharP.cast_eq_zero_iff k p _).2 e), fun e => h (by simp [e])⟩
  have p2 : ¬ p ∣ 2 := fun h => X.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
  have fe : ∀ {V V' : OpenNormalSubgroup X.P}, ¬ p ∣ V'.toSubgroup.index → V'.toSubgroup ≤ V.toSubgroup → fx (Qb p) X.T.af V.toSubgroup ≤ fx (Qb p) X.T.af V'.toSubgroup :=
    fun hV' le => ((tl p X (ζ 1) _ hz hV').2 _ le).2.1
  obtain ⟨U₁, e₁, h₁, t₁, s₁⟩ := exists_tame_abelian_step_derivedSeries_le ly X U hU two_ne_zero p2
  have l₁ : U₁.toSubgroup ≤ U.toSubgroup := e₁ ▸ Lw_le_self
  have la₁ := rl p X (ζ 1) U₁ hz h₁ K N₁ U l₁ Λ₀ la
  obtain ⟨l, lp, pl, hl⟩ := exists_prime_not_dvd_of_eventually (p := p) (nf p X (ζ 1) U₁ hz h₁ k ρ hρ (t₁ one_lt_two))
  obtain ⟨U₂, e₂, h₂, -, s₂⟩ := exists_tame_abelian_step_derivedSeries_le ly X U₁ h₁ lp.ne_zero pl
  have l₂ : U₂.toSubgroup ≤ U₁.toSubgroup := e₂ ▸ Lw_le_self
  obtain ⟨Λ₂, la₂, vl₂, i₂⟩ := hl lp K N₁ _ U₂.toSubgroup l₂ hK la₁ e₂
  obtain ⟨Y₀, d₀, r₀, K₀, D₀⟩ := exists_levelReductionData_of_not_dvd_index zk tl rf hs hρ hz U hU
  obtain ⟨Y₁, d₁, r₁, K₁, D₁⟩ := exists_levelReductionData_of_not_dvd_index zk tl rf hs hρ hz U₁ h₁
  obtain ⟨Y₂, d₂, r₂, K₂, D₂⟩ := exists_levelReductionData_of_not_dvd_index zk tl rf hs hρ hz U₂ h₂
  obtain ⟨M₂, eM₂, va₂⟩ := vl₂ Y₂ d₂ r₂ K₂ D₂.1 D₂.2.1
  obtain ⟨t₂, ty₂⟩ := (hs p k Y₂ d₂ _ D₂.2.2.1).1
  obtain ⟨n, nk, hn⟩ := fX p k Y₂ d₂ _ D₂.2.2.1 _ t₂ K₂ (reduction_property_of_levelReductionData rd zk tl hρ hz U₂ h₂ D₂).1 ty₂ D₂.2.1 hk M₂ va₂ (S.image r₂)
  obtain ⟨U₃, e₃, h₃, -, s₃⟩ := exists_tame_abelian_step_derivedSeries_le ly X U₂ h₂ (kc nk).2 (kc nk).1
  have l₃ : U₃.toSubgroup ≤ U₂.toSubgroup := e₃ ▸ Lw_le_self
  obtain ⟨Y₃, d₃, r₃, K₃, D₃⟩ := exists_levelReductionData_of_not_dvd_index zk tl rf hs hρ hz U₃ h₃
  obtain ⟨φ, γ, cφ, xφ, -, rφ, hγ⟩ := exists_algHom_between_level_reductions zk tl rg hρ hz h₂ h₃ l₃ D₂ D₃
  obtain ⟨σ₀, oσ⟩ := exists_orderOf_eq_in_deck_group zk ly U₂.toOpenSubgroup U₃.toOpenSubgroup (kc nk).2 e₃ γ fun σ => (hγ σ).2.1
  obtain ⟨N', Nk, hN'⟩ := hn Y₃ φ (γ σ₀) (by rw [oσ]) (by rw [oσ]; exact nk) (hγ σ₀).1 ((rφ _).1 ⟨σ₀, rfl⟩)
  obtain ⟨U₄, e₄, h₄, -, s₄⟩ := exists_tame_abelian_step_derivedSeries_le ly X U₃ h₃ (kc Nk).2 (kc Nk).1
  have l₄ : U₄.toSubgroup ≤ U₃.toSubgroup := e₄ ▸ Lw_le_self
  obtain ⟨Y₄, d₄, r₄, K₄, D₄⟩ := exists_levelReductionData_of_not_dvd_index zk tl rf hs hρ hz U₄ h₄
  have l₄₂ : U₄.toSubgroup ≤ U₂.toSubgroup := l₄.trans l₃
  have la₄ := rl p X (ζ 1) U₄ hz h₄ K N₁ U₂ l₄₂ Λ₂ la₂
  have ne₄ : U₄.toSubgroup ≠ ⊤ := fun e => t₁ one_lt_two (top_le_iff.1 (e ▸ l₄₂.trans l₂))
  obtain ⟨l', lp', pl', hl'⟩ := exists_prime_not_dvd_of_eventually (p := p) (nf p X (ζ 1) U₄ hz h₄ k ρ hρ ne₄)
  obtain ⟨U₅, e₅, h₅, -, s₅⟩ := exists_tame_abelian_step_derivedSeries_le ly X U₄ h₄ lp'.ne_zero pl'
  have l₅ : U₅.toSubgroup ≤ U₄.toSubgroup := e₅ ▸ Lw_le_self
  obtain ⟨Λ₅, la₅, vl₅, i₅⟩ := hl' lp' K N₁ _ U₅.toSubgroup l₅ hK la₄ e₅
  obtain ⟨Y₅, d₅, r₅, K₅, D₅⟩ := exists_levelReductionData_of_not_dvd_index zk tl rf hs hρ hz U₅ h₅
  obtain ⟨M₅, eM₅, va₅⟩ := vl₅ Y₅ d₅ r₅ K₅ D₅.1 D₅.2.1
  obtain ⟨t₅, ty₅⟩ := (hs p k Y₅ d₅ _ D₅.2.2.1).1
  have l₅₂ : U₅.toSubgroup ≤ U₂.toSubgroup := l₅.trans l₄₂
  have l₅₀ : U₅.toSubgroup ≤ U.toSubgroup := l₅₂.trans (l₂.trans l₁)
  obtain ⟨ψ₀, -, c₀, x₀, -⟩ := exists_algHom_between_level_reductions zk tl rg hρ hz hU h₁ l₁ D₀ D₁
  obtain ⟨ψ₁, -, c₁, x₁, -⟩ := exists_algHom_between_level_reductions zk tl rg hρ hz h₁ h₂ l₂ D₁ D₂
  obtain ⟨ψ₃, -, c₃, x₃, -⟩ := exists_algHom_between_level_reductions zk tl rg hρ hz h₃ h₄ l₄ D₃ D₄
  obtain ⟨ψ₄, -, c₄, x₄, -⟩ := exists_algHom_between_level_reductions zk tl rg hρ hz h₄ h₅ l₅ D₄ D₅
  have f₃ := preservesOrders_of_level_step tx kM hρ hz h₃ (kc Nk).1 Nk e₄ D₃ D₄ c₃
  have g₀ : isGoodLevelMap U.toSubgroup d₀ r₀ d₁ r₁ K₁ ψ₀ := ⟨c₀, x₀, (preservesOrders_of_level_step tx kM hρ hz hU p2 (ck p2) e₁ D₀ D₁ c₀).2⟩
  have g₁ : isGoodLevelMap U₁.toSubgroup d₁ r₁ d₂ r₂ K₂ ψ₁ := ⟨c₁, x₁, (preservesOrders_of_level_step tx kM hρ hz h₁ pl (ck pl) e₂ D₁ D₂ c₁).2⟩
  have g₂ : isGoodLevelMap U₂.toSubgroup d₂ r₂ d₃ r₃ K₃ φ := ⟨cφ, xφ, (preservesOrders_of_level_step tx kM hρ hz h₂ (kc nk).1 nk e₃ D₂ D₃ cφ).2⟩
  have g₃ : isGoodLevelMap U₃.toSubgroup d₃ r₃ d₄ r₄ K₄ ψ₃ := ⟨c₃, x₃, f₃.2⟩
  have g₄ : isGoodLevelMap U₄.toSubgroup d₄ r₄ d₅ r₅ K₅ ψ₄ := ⟨c₄, x₄, (preservesOrders_of_level_step tx kM hρ hz h₄ pl' (ck pl') e₅ D₄ D₅ c₄).2⟩
  have g₂₅ := isGoodLevelMap_comp (fe h₃ l₃) g₂ (isGoodLevelMap_comp (fe h₄ l₄) g₃ g₄)
  have g₀₅ := isGoodLevelMap_comp (fe h₂ (l₂.trans l₁)) (isGoodLevelMap_comp (fe h₁ l₁) g₀ g₁) g₂₅
  obtain ⟨ψ₂₅, γ₅, c₂₅, -, gl₂₅, r₂₅, hγ₅⟩ := exists_algHom_between_level_reductions zk tl rg hρ hz h₂ h₅ l₅₂ D₂ D₅
  obtain rfl : ψ₂₅ = (ψ₄.comp ψ₃).comp φ := algHom_unique_of_reduction_compat D₂ c₂₅ g₂₅.1
  have i₅₂ : ∀ E ∈ Λ₂, E ∘ Subgroup.inclusion l₅₂ ∈ Λ₅ := fun E hE => i₅ _ (Submodule.mem_map_of_mem hE)
  have FX := hN' Y₅ (ψ₄.comp ψ₃) d₅ K₅ (fun f hf => let ⟨y, hy⟩ := f₃.1.1 f hf; ⟨ψ₄ y, by rw [← map_pow, hy]; rfl⟩) gl₂₅ g₂₅.2.1 M₅ va₅ (map_forms_mem_of_level_le l₅₂ D₂ g₂₅.1 eM₂ eM₅ i₅₂)
    (fun δ hδ => by obtain ⟨σ, rfl⟩ := (r₂₅ δ).2 hδ; exact deck_map_preserves_forms zk D₅ la₅ eM₅ (hγ₅ σ).2.2)
  have sec : ∀ h ∈ S, h ∈ fx (Qb p) X.T.af U₅.toSubgroup ∧ X.v h ≤ 1 ∧ r₅ h ∈ LL (p ^ j • K₅) ∧ (ψ₄.comp ψ₃) (φ (r₂ h)) = r₅ h := fun h hh => by
    obtain ⟨v1, ll⟩ := reduction_mem_riemannRochSpace_of_isSectionOfDegree tl hz U hU D₀ (hS h hh)
    have m0 := (hS h hh).1
    have t := preservesOrders_section_pullback g₀₅.2.2 D₀.2.1 g₀₅.2.1 ll
    rw [g₀₅.1 h m0 v1] at t
    exact ⟨fe h₅ l₅₀ m0, v1, t, g₂₅.1 h (fe h₂ (l₂.trans l₁) m0) v1⟩
  refine ⟨U₅, l₅₀, Λ₅, h₅, fun n h => s₅ _ (s₄ _ (s₃ _ (s₂ _ (s₁ _ h)))), la₅, fun E hE => i₅₂ _ (i₂ _ (Submodule.mem_map_of_mem hE)), fun N hN fq kd on => ?_⟩
  obtain ⟨J, hJ⟩ := (sv p k Y₅ d₅ _ D₅.2.2.1 _ t₅ K₅ (reduction_property_of_levelReductionData rd zk tl hρ hz U₅ h₅ D₅).1 ty₅ D₅.2.1 hk M₅ va₅).exists
  obtain ⟨b, hb⟩ := mm p X (ζ 1) U₅ hz h₅ k ρ hρ ζ K N₁ Λ₅ N hζ rfl la₅ hN fq kd on Y₅ d₅ r₅ K₅ D₅.1 D₅.2.1 M₅ eM₅ J
  obtain ⟨A₀, hA⟩ := eventually_atTop.1 (hJ.and hb)
  refine eventually_atTop.2 ⟨A₀ + b, fun B hB => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, B = A + b := ⟨B - b, by omega⟩
  obtain ⟨a1, a2⟩ := hA A (by omega)
  filter_upwards [a1, a2, eventually_ge_atTop (max j 1)] with a ha ⟨κ, eκ, hκ⟩ ja
  refine ⟨κ, eκ, fun h hh => ?_⟩
  obtain ⟨mL, v1, ll, e25⟩ := sec h hh
  have ja' : j ≤ a := (le_max_left _ _).trans ja
  have a1' : 1 ≤ a := (le_max_right _ _).trans ja
  have κ0 : κ ≠ 0 := norm_ne_zero_iff.1 (eκ ▸ pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 ((hζ a).1.ne_one (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)))))
  have hLL : r₅ h ^ p ^ (a - j) ∈ LL (p ^ (a + 0) • K₅) := by
    have t := pow_mem_LL_mul_smul ll (p ^ (a - j))
    rwa [← pow_add, Nat.sub_add_cancel ja'] at t
  obtain ⟨zz, hz'⟩ := ha.2 0 _ hLL fun β σ w c ac => by
    obtain ⟨q1, q2, q3⟩ := FX β σ w c ac
    exact ⟨q1, q2, by rw [map_pow, ← e25, q3 _ (Finset.mem_image_of_mem _ hh)]⟩
  rw [← pow_mul, ← pow_add, zero_add] at hz'
  obtain ⟨c, c1, hc⟩ := gm p zz (1 / 2) (by norm_num)
  have nv : H.NormalizedValueCondition p X.v := ⟨X.gd.1, X.gd.2.1⟩
  have kp : 0 < ‖κ‖ := norm_pos_iff.2 κ0
  have fr : ∀ _ : Unit, H.NormalizedValueCondition p X.v ∧ 0 < ‖κ‖ ∧ (∃ s, IsSmoothWithCoordinate X.v X.D (fx _ X.T.af U₅.toOpenSubgroup) s) ∧ SetSubgroupPairCondition (X.TowerInertiaSet X.v) N U₅.toOpenSubgroup :=
    fun _ => ⟨nv, kp, ⟨X.x, ((tl p X (ζ 1) U₅ hz h₅).2 _ le_rfl).1.1⟩, on⟩
  have fk := (ff p X.P U₅.toOpenSubgroup N hN fq).1
  have G := hc p X Unit (fun _ => X.v) ζ (fun _ => ‖κ‖) N U₅.toOpenSubgroup hζ (proPKernel_layer_le_of_le_subgroupOf fq.2.2.1) hN fq.1 fk fr rfl
  have XA' := xa p X Unit (fun _ => X.v) ζ (fun _ => ‖κ‖) N U₅.toOpenSubgroup hζ (proPKernel_layer_le_of_le_subgroupOf fq.2.2.1) hN fq.1 fk fr
  have X0 := XA' (1 / 2) (by norm_num) _ rfl
  have X1 := XA' 1 one_pos _ rfl
  have c0 : 0 < c := (H.val_prime_pos_and_lt_one nv).1.trans_le (G.1 ())
  have bd : ∀ c' ξ, ξ ∈ (KillingClassForms X.T (fun _ : Unit => X.v) X.D ζ (fun _ => ‖κ‖) N N U₅.toSubgroup c') → X.v ξ ≤ ‖κ‖ := fun c' ξ ⟨_, _, _, _, _, q⟩ => (q ()).1
  have mono : ∀ ξ ∈ (KillingClassForms X.T (fun _ : Unit => X.v) X.D ζ (fun _ => ‖κ‖) N N U₅.toSubgroup c), ξ ∈ (KillingClassForms X.T (fun _ : Unit => X.v) X.D ζ (fun _ => ‖κ‖) N N U₅.toSubgroup 1) := fun ξ ⟨O, e, q1, q2, q3, q4⟩ =>
    ⟨O, e, q1, q2, q3, fun u => ⟨(q4 u).1, (q4 u).2.1, (q4 u).2.2.mono fun _ q y w => (q y w).trans_le (mul_le_mul_of_nonneg_right c1.le kp.le)⟩⟩
  exact exists_mem_valuation_pow_sub_smul_lt X.gd.1 X.gd.2.1 X.odd (H.val_prime_pos_and_lt_one nv).2 (CurvesPositiveChar.absValueResidueHom X.gd.1 D₅.1) (CurvesPositiveChar.absValueResidueHom_surjective X.gd.1 D₅.1) (fun _ => rfl) (CurvesPositiveChar.absValueResidueHom_eq_zero_iff X.gd.1 D₅.1) _ (KillingClassForms X.T (fun _ : Unit => X.v) X.D ζ (fun _ => ‖κ‖) N N U₅.toSubgroup (1 / 2)) (KillingClassForms X.T (fun _ : Unit => X.v) X.D ζ (fun _ => ‖κ‖) N N U₅.toSubgroup 1) (KillingClassForms X.T (fun _ : Unit => X.v) X.D ζ (fun _ => ‖κ‖) N N U₅.toSubgroup 1)
    κ0 ja' (bd _) X0.1 (fun ξ hξ ξ' hξ' => (X0.2 ξ hξ).2.1 ξ' hξ')
    (fun μ hμ => ⟨bd _ μ hμ, let ⟨μ', m', q⟩ := (X1.2 μ hμ).2.2.2 le_rfl (1 / 2) (by norm_num); ⟨μ', m', by simpa using q ()⟩⟩)
    (fun g gL g1 gG => hκ g gL g1 gG)
    (fun n ξ hξ => let ⟨μ, m, q⟩ := G.2 n ξ hξ; ⟨μ, mono μ m, bd _ μ m, (q ()).trans_lt (pow_lt_pow_left₀ (mul_lt_of_lt_one_left kp c1) (mul_nonneg c0.le kp.le) (pow_pos (Fact.out : p.Prime).pos zz).ne')⟩)
    mL v1 hz'
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
