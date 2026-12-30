import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.PeterWeylAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.SymplecticIsomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.WhittakerDecay
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
section
variable {H H' : Type} [Group H] [Group H']
def FinOn (S : Set H) (f : H → ℂ) : Prop := FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' S))
theorem FinOn.of_le {S : Set H} {f : H → ℂ} (V : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ V]
    (h : ∀ k ∈ S, rt k f ∈ V) : FinOn S f :=
  Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk))
theorem FinOn.mul {S : Set H} {f g : H → ℂ} (hf : FinOn S f) (hg : FinOn S g) : FinOn S (f * g) := by
  have a := (Submodule.fg_iff_finiteDimensional _).2 hf
  have b := (Submodule.fg_iff_finiteDimensional _).2 hg
  have := (Submodule.fg_iff_finiteDimensional _).1 (a.mul b)
  exact FinOn.of_le _ fun k hk => Submodule.mul_mem_mul (M := Submodule.span ℂ ((fun k => rt k f) '' S))
    (N := Submodule.span ℂ ((fun k => rt k g) '' S)) (Submodule.subset_span ⟨k, hk, rfl⟩)
    (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem FinOn.comp {S : Set H} {S' : Set H'} (p : H →* H') (h : ∀ k ∈ S, p k ∈ S') {f : H' → ℂ}
    (hf : FinOn S' f) : FinOn S (f ∘ p) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' S')) := hf
  refine FinOn.of_le ((Submodule.span ℂ ((fun k => rt k f) '' S')).map (LinearMap.funLeft ℂ ℂ p)) fun k hk =>
    ⟨_, Submodule.subset_span ⟨_, h k hk, rfl⟩, ?_⟩
  ext x; simp [LinearMap.funLeft]
theorem FinOn.rt {S : Set H} {f : H → ℂ} (hf : FinOn S f) {y : H} (h : ∀ k ∈ S, k * y ∈ S) :
    FinOn S (rt y f) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S)) := hf
  exact FinOn.of_le (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S)) fun k hk => by rw [rightTranslate_rightTranslate]; exact Submodule.subset_span ⟨_, h k hk, rfl⟩
theorem finOn_range {K : Type} {j : K → H} {f : H → ℂ} :
    FinOn (Set.range j) f ↔ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => rt (j k) f)) := by
  rw [FinOn, ← Set.range_comp]; rfl
end
section
variable {n : ℕ} {α : ℝ} (N : MpR n α)
instance mprT2 : T2Space N.G := ⟨fun x y h => by
  by_cases e : N.pr x = N.pr y
  · exact N.cov.isSeparatedMap x y e h
  · exact separated_by_continuous N.cov.continuous e⟩
theorem mpr_cpt : IsCompact {y : N.G | N.pr y ∈ Kre n} := by
  have h : ∀ g : Sp n ℝ, ∃ U ∈ 𝓝 g, ∃ A, IsCompact A ∧ ∀ y, N.pr y ∈ U → y ∈ A := fun g => by
    obtain ⟨y, rfl⟩ := N.surj g
    obtain ⟨e, hy, he⟩ := N.cov.isLocalHomeomorph y
    obtain ⟨K, hK, h1, h2⟩ := exists_compact_subset e.open_target (e.map_source hy)
    have hA : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono h2)
    refine ⟨K, he ▸ mem_interior_iff_mem_nhds.1 h1, _, hA.union (hA.image (continuous_const_mul N.zz)),
      fun x hx => ?_⟩
    have : N.pr x = N.pr (e.symm (N.pr x)) := by
      conv_rhs => rw [he]
      exact (e.right_inv (h2 (he ▸ hx))).symm.trans (by rw [he])
    rcases realMetaplectic_eq_or_eq_center_mul N this with a | a
    · exact Or.inl ⟨_, hx, a.symm⟩
    · exact Or.inr ⟨_, ⟨_, hx, rfl⟩, a.symm⟩
  choose U hU A hA hs using h
  obtain ⟨t, -, ht⟩ := (Kre_compact (n := n)).elim_nhds_subcover U fun g _ => hU g
  refine (t.isCompact_biUnion fun g _ => hA g).of_isClosed_subset
    (Kre_compact.isClosed.preimage N.cov.continuous) fun y hy => ?_
  obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.1 (ht hy)
  exact Set.mem_iUnion₂.2 ⟨g, hg, hs g y h⟩
end
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
theorem isOpen_congruenceSubgroup_subgroupOf (m : ℕ) : IsOpen ((Kvc n v m).subgroupOf N.K' : Set N.K') :=
  (Kvc_open m).preimage continuous_subtype_val
theorem exists_congruenceSubgroup_of_eventually {p : N.K' → Prop} (h : ∀ᶠ k in 𝓝 1, p k) : ∃ m, ∀ g ∈ Kvc n v m, ∃ h : g ∈ N.K', p ⟨g, h⟩ := by
  obtain ⟨m, hm⟩ := exists_Kvc (N.K'_open.isOpenEmbedding_subtypeVal.image_mem_nhds.2 h)
  exact ⟨m, fun g hg => by obtain ⟨k, hk, rfl⟩ := hm g hg; exact ⟨k.2, hk⟩⟩
end
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable (C) in
def RealCoverCompact : Subgroup (∀ w, (C.re w).G) where
  carrier := {y | ∀ w, (C.re w).pr (y w) ∈ Kre n}
  one_mem' := fun w => by simp
  mul_mem' := fun a b w => by simpa using mul_mem (a w) (b w)
  inv_mem' := fun a w => by simpa using a w
instance compactSpace_coverMaximalCompact : CompactSpace (RealCoverCompact C) := isCompact_iff_compactSpace.1 (by
  have := isCompact_univ_pi fun w => mpr_cpt (C.re w)
  convert this using 1
  ext g; simp only [Set.mem_pi, Set.mem_univ, true_imp_iff]; rfl)
variable (C M) in
def realCoverEmbedding : (∀ w, (C.re w).G) →* AdelicMetaplecticGroup C M := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
theorem realCoverEmbedding_eq (y) : realCoverEmbedding C M y = ((y, 1), 1) := rfl
variable (C M) in
def Lev (f : AdelicMetaplecticGroup C M → ℂ) : Prop :=
  ∃ (J0 : ∀ v : S0, Subgroup (C.fin v).K') (J : ∀ v, Subgroup (M v).K'),
    (∀ v, IsOpen (J0 v : Set (C.fin v).K')) ∧ (∀ v, IsOpen (J v : Set (M v).K')) ∧ (∀ᶠ v in cofinite, J v = ⊤) ∧
    ∀ k : AdelicMetaplecticGroup C M, k.1.1 = 1 → (∀ v, ∃ j ∈ J0 v, k.1.2 v = (C.fin v).s j) →
      (∀ v, ∃ j ∈ J v, k.2.1.2 v = (M v).s j) → rt k f = f
theorem Lev.mul {f g : AdelicMetaplecticGroup C M → ℂ} (hf : Lev C M f) (hg : Lev C M g) : Lev C M (f * g) := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := hf
  obtain ⟨a', b', h1', h2', h3', h4'⟩ := hg
  refine ⟨fun v => a v ⊓ a' v, fun v => b v ⊓ b' v, fun v => (h1 v).inter (h1' v), fun v => (h2 v).inter (h2' v),
    by filter_upwards [h3, h3'] with v e e'; rw [e, e', inf_idem], fun k k1 k2 k3 => ?_⟩
  have e := h4 k k1 (fun v => (k2 v).imp fun _ h => ⟨h.1.1, h.2⟩) fun v => (k3 v).imp fun _ h => ⟨h.1.1, h.2⟩
  have e' := h4' k k1 (fun v => (k2 v).imp fun _ h => ⟨h.1.2, h.2⟩) fun v => (k3 v).imp fun _ h => ⟨h.1.2, h.2⟩
  show rt k f * rt k g = f * g
  rw [e, e']
theorem good_ae : ∀ᶠ v : Pf F S0 in cofinite, OddUnram v.1 (ψ.loc v) := by
  filter_upwards [ψ.unram, eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (toFiniteAdelesAway F S0).toMonoidHom (Units.mk0 (2 : F) two_ne_zero))] with v a b
  exact ⟨by simpa [map_ofNat] using b, a⟩
theorem Lev.level_comp_metaplecticProjection {c : GA F S0 n → ℂ} {m0 : ℕ} {m : Pf F S0 → ℕ} (hm : ∀ᶠ v in cofinite, m v = 0)
    (h : ∀ (j : GS F S0 n) j', (∀ v, j v ∈ Kvc n v.1 m0) → j' ∈ KfG S0 n m → rt ((1, j), j') c = c) :
    Lev C M (c ∘ prH C M) := by
  refine ⟨fun v => (Kvc n v.1 m0).subgroupOf _, fun v => (Kvc n v.1 (m v)).subgroupOf _, fun v => isOpen_congruenceSubgroup_subgroupOf _ _,
    fun v => isOpen_congruenceSubgroup_subgroupOf _ _, ?_, fun k k1 k2 k3 => ?_⟩
  · filter_upwards [hm, good_ae (ψ := ψ)] with v e g
    rw [e, Kvc_zero, Subgroup.subgroupOf_eq_top, ((M v).good g).1]
  · have e : prH C M k = ((1, (prH C M k).1.2), (prH C M k).2) :=
      Prod.ext (Prod.ext (funext fun w => by rw [← proj_real_component_eq, k1]; simp) rfl) rfl
    have := h (prH C M k).1.2 (prH C M k).2 (fun v => by
      obtain ⟨j, hj, e⟩ := k2 v
      rw [← pr_fin_eq_prH_component, e, (C.fin v).projSection]; exact hj) fun v => by
      obtain ⟨j, hj, e⟩ := k3 v
      rw [← proj_finite_component_eq, e, (M v).projSection]; exact hj
    funext x
    rw [← e] at this
    simpa [metaplecticProjection_mul] using congrFun this (prH C M x)
theorem Lev.rt {f : AdelicMetaplecticGroup C M → ℂ} (hf : Lev C M f) (y : C.G) : Lev C M (rt (y, 1) f) := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := hf
  have := fun v => exists_congruenceSubgroup_of_eventually (C.fin v) (LA.ev_conj (C.fin v) (y.2 v)⁻¹ (p := (· ∈ a v)) ((h1 v).mem_nhds (one_mem _)))
  choose m hm using this
  refine ⟨fun v => (Kvc n v.1 (m v)).subgroupOf _, b, fun v => isOpen_congruenceSubgroup_subgroupOf _ _, h2, h3, fun k k1 k2 k3 => ?_⟩
  have := h4 ((y, 1)⁻¹ * k * (y, 1)) (by simp [k1]) (fun v => by
    obtain ⟨j, hj, e⟩ := k2 v
    obtain ⟨_, j', hj', e'⟩ := hm v _ hj
    refine ⟨j', hj', ?_⟩
    show (y.2 v)⁻¹ * k.1.2 v * y.2 v = _
    rw [e, show (y.2 v)⁻¹ * (C.fin v).s j = _ from e']; simp) (by simpa using k3)
  rw [rightTranslate_rightTranslate]; conv_rhs => rw [← this, rightTranslate_rightTranslate]
  congr 1; group
theorem ker_comm {z : AdelicMetaplecticGroup C M} (hz : prH C M z = 1) (a : AdelicMetaplecticGroup C M) : a * z = z * a := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (Ghf_ext fun w => ?_)
  · rcases ((C.re w).ker (z.1.1 w)).1 (congrFun (congrArg (·.1.1) hz) w) with e | e
    · simp [e]
    · simp [e, (C.re w).central]
  · rcases ((C.fin w).ker (z.1.2 w)).1 (congrFun (congrArg (·.1.2) hz) w) with e | e
    · simp [e]
    · simp [e, (C.fin w).central]
  · rcases ker_F (z := z.2) (congrArg (·.2) hz) w with e | e
    · simp [e]
    · simp [e, (M w).central]
theorem kFinite_of_level_of_realFinite {f : AdelicMetaplecticGroup C M → ℂ} (hg : Gen f) (hl : Lev C M f)
    (hf : FinOn (Set.range fun k : RealCoverCompact C => realCoverEmbedding C M k.1) f) : FinOn {k | prH C M k ∈ AdelicMaximalCompactSp S0 n} f := by
  classical
  obtain ⟨a, b, h1, h2, h3, h4⟩ := hl
  choose m0 hm0 using fun v => exists_congruenceSubgroup_of_eventually (C.fin v) (p := (· ∈ a v)) ((h1 v).mem_nhds (one_mem _))
  have : ∀ v : Pf F S0, ∃ m, (OddUnram v.1 (ψ.loc v) → b v = ⊤ → m = 0) ∧
      ∀ g ∈ Kvc n v.1 m, ∃ h : g ∈ (M v).K', ⟨g, h⟩ ∈ b v := fun v => by
    by_cases h : OddUnram v.1 (ψ.loc v) ∧ b v = ⊤
    · refine ⟨0, fun _ _ => rfl, fun g hg => ⟨?_, h.2 ▸ Subgroup.mem_top _⟩⟩
      rw [((M v).good h.1).1]; exact Kvc_le 0 hg
    · obtain ⟨m, hm⟩ := exists_congruenceSubgroup_of_eventually (M v) (p := (· ∈ b v)) ((h2 v).mem_nhds (one_mem _))
      exact ⟨m, fun a b => (h ⟨a, b⟩).elim, hm⟩
  choose m hz hm using this
  have hz' : ∀ᶠ v in cofinite, m v = 0 := by
    filter_upwards [h3, good_ae (ψ := ψ)] with v e g using hz v g e
  let U : Subgroup (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) := (Subgroup.pi Set.univ fun v => Kvc n v.1 (m0 v)).prod (KfG S0 n m)
  have Uo : IsOpen (U : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) :=
    (isOpen_set_pi Set.finite_univ fun v _ => Kvc_open _).prod (isOpen_adelicCongruenceSp hz')
  obtain ⟨T, -, hT⟩ := cover_cosets Uo ((isCompact_univ_pi fun v : S0 => isCompact_integralSp (n := n) (v := v.1)).prod
    (Kf_compact (S0 := S0) (n := n)))
  let lf : GS F S0 n × FiniteAdelicSymplecticGroup F S0 n → AdelicMetaplecticGroup C M := fun t => liftH C M ((1, t.1), t.2)
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' Set.range fun k : RealCoverCompact C => realCoverEmbedding C M k.1)) := hf
  refine FinOn.of_le (⨆ t : T, (Submodule.span ℂ ((fun k => rt k f) '' Set.range fun k : RealCoverCompact C => realCoverEmbedding C M k.1)).map
    (rtL (lf t))) fun k hk => ?_
  obtain ⟨t, ht, hu⟩ := hT ((prH C M k).1.2, (prH C M k).2) ⟨fun v _ => hk.2.1 v, hk.2.2⟩
  set u := t⁻¹ * ((prH C M k).1.2, (prH C M k).2) with hu'
  choose p0 q0 using fun v => hm0 v _ (hu.1 v trivial)
  choose p q using fun v => hm v _ (hu.2 v)
  let j : AdelicMetaplecticGroup C M := ((1, fun v => (C.fin v).s ⟨_, p0 v⟩), ⟨(u.2, fun v => (M v).s ⟨_, p v⟩),
    mem_Ghf.2 ⟨fun v => (M v).projSection _, .of_forall fun v => ⟨_, rfl⟩⟩⟩)
  have hj : rt j f = f := h4 j rfl (fun v => ⟨_, q0 v, rfl⟩) fun v => ⟨_, q v, rfl⟩
  have pj : prH C M j = ((1, u.1), u.2) :=
    Prod.ext (Prod.ext (funext fun w => map_one (C.re w).pr) (funext fun v => (C.fin v).projSection _)) rfl
  have cj : j * realCoverEmbedding C M k.1.1 = realCoverEmbedding C M k.1.1 * j := Prod.ext (Prod.ext (by simp [j, realCoverEmbedding_eq]) (by simp [realCoverEmbedding_eq]))
    (by simp [realCoverEmbedding_eq])
  have pI : prH C M (realCoverEmbedding C M k.1.1) = (((prH C M k).1.1, 1), 1) :=
    Prod.ext (Prod.ext rfl (funext fun v => map_one (C.fin v).pr)) rfl
  have hz : prH C M (k * (lf t * j * realCoverEmbedding C M k.1.1)⁻¹) = 1 := by
    rw [metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_mul, metaplecticProjection_mul, pj, pI, metaplecticProjection_lift, mul_inv_eq_one, hu']
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  set z := k * (lf t * j * realCoverEmbedding C M k.1.1)⁻¹ with hz'
  have e : rt k f = (eR z.1 * eF z.2) • rt (lf t) (rt (realCoverEmbedding C M k.1.1) f) := by
    funext x
    have : x * k = z * (x * lf t * realCoverEmbedding C M k.1.1 * j) := by
      rw [mul_assoc _ _ j, ← cj, mul_assoc x, ← mul_assoc z, ← ker_comm hz, hz']; group
    rw [rightTranslate_apply₂, this, hg _ _ hz]
    exact congrArg _ (congrFun hj _)
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ⟨t, ht⟩
    ⟨_, Submodule.subset_span ⟨_, ⟨⟨k.1.1, hk.1⟩, rfl⟩, rfl⟩, rfl⟩)
end SymplecticTransfer.E5
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ} {FR : C.G → ℂ}
theorem sec_psi (h : Sec C M ρ false f) (x) : ∃ φ ∈ ρ, Psi f x = ex φ := by
  obtain ⟨φ, hφ, e⟩ := h.2.2.2 x
  refine ⟨φ, hφ, funext fun a => ?_⟩
  rw [E4.Psi, e a]
  exact inv_mul_cancel_left₀ (mul_ne_zero (E4.γH_ne _) (ad_ne _ _)) _
theorem sec_mk (hg : Gen f) (hc : ∀ x : AdelicMetaplecticGroup C M, Continuous fun y => f (x * realCoverEmbedding C M y)) (hl : Lev C M f)
    (hf : FinOn {k | prH C M k ∈ AdelicMaximalCompactSp S0 n} f) (hN : IsSiegelUnipotentInvariant f) (hp : ∀ x, ∃ φ ∈ ρ, Psi f x = ex φ) :
    Sec C M ρ false f := ⟨⟨hg.isZ, hc, hl⟩, hf, hN, fun x => by
  obtain ⟨φ, hφ, e⟩ := hp x
  exact ⟨φ, hφ, fun a => by rw [apply_leviLift_mul f, e]; rfl⟩⟩
theorem leviWhittaker_smul_apply (c : ℂ) (V : AdelicGL F S0 (Fin n) → ℂ) (a) : WL ψ l (c • V) a = c * WL ψ l V a := by
  simp only [WL, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul _ _
theorem Wh_mH_mul_eq_whittaker_Psi (hg : Gen f) (hN : IsSiegelUnipotentInvariant f) (a x) :
    Wh C M l f (mH C M a * x) = γH C M a * ad (rh n) a * WL ψ l (Psi f x) a := by
  rw [sectionWhittakerValue_eq_leviWhittaker, Psi_leviLift_mul hg hN, leviWhittaker_smul_apply]; simp [WL]
theorem sectionWhittakerValue_genuine (hg : Gen f) : Gen (Wh C M l f) := fun z x hz => by
  rw [sectionWhittakerValue_eq_leviWhittaker, sectionWhittakerValue_eq_leviWhittaker, Psi_gen hg z x hz, leviWhittaker_smul_apply, smul_eq_mul]
theorem continuous_proj_mul_realCoverEmbedding (x : AdelicMetaplecticGroup C M) : Continuous fun y => (prH C M (x * realCoverEmbedding C M y)).1 :=
  (continuous_pi fun w => (C.re w).cov.continuous.comp (continuous_const.mul (continuous_apply w))).prodMk
    (continuous_const (y := fun v => (C.fin v).pr (x.1.2 v * 1)))
theorem metaplecticProjection_realCoverEmbedding (y) : prH C M (realCoverEmbedding C M y) = ((fun w => (C.re w).pr (y w), 1), 1) :=
  Prod.ext (Prod.ext rfl (funext fun v => map_one (C.fin v).pr)) rfl
theorem sectionOccursIn_mul (h : SectionOccursIn ψ M C l ρ false FR) {c : SAdicSymplecticGroup F S0 n → ℂ} (hc : Continuous c)
    (hP : ∀ a u g, u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) → c ((mA (a, 1) * u).1 * g) = c g)
    (hK : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : SemilocalMaximalCompact₂ S0 n => rt k.1 c)))
    (hL : ∃ m : ℕ, ∀ j : GS F S0 n, (∀ v, j v ∈ Kvc n v.1 m) → rt (1, j) c = c) :
    SectionOccursIn ψ M C l ρ false fun y => c (C.pr y) * FR y := by
  obtain ⟨f, hf, x0, rfl⟩ := h
  obtain ⟨m, hm⟩ := hL
  have hp : ∀ x, Psi (((c ∘ Prod.fst) ∘ prH C M) * f) x = c (prH C M x).1 • Psi f x := fun x => by
    funext a
    have := hP a.1 1 (prH C M x).1 (one_mem _)
    rw [mul_one] at this
    simp only [E4.Psi, Pi.mul_apply, Function.comp, metaplecticProjection_mul, metaplecticProjection_leviLift, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
    rw [show (mA a).1 = (mA (a.1, 1)).1 from rfl, this]; ring
  refine ⟨((c ∘ Prod.fst) ∘ prH C M) * f, sec_mk (fun z x hz => ?_) (fun x => (hc.comp (continuous_proj_mul_realCoverEmbedding x)).mul (hf.1.2.1 x))
    (Lev.mul (Lev.level_comp_metaplecticProjection (m0 := m) (m := 0) (by simp) fun j j' h _ => ?_) hf.1.2.2) (FinOn.mul ?_ hf.2.1)
    (fun u hu x => ?_) (fun x => ?_), x0, funext fun y => ?_⟩
  · simp only [Pi.mul_apply, Function.comp, metaplecticProjection_mul, hz, one_mul, GenFn.gen hf.1 z x hz, smul_eq_mul]; ring
  · funext g; exact congrFun (hm j h) g.1
  · exact FinOn.comp (S' := Set.range (Subtype.val : SemilocalMaximalCompact₂ S0 n → _)) ((MonoidHom.fst _ _).comp (adelicCoverProjectionHom C M))
      (fun k hk => ⟨⟨(prH C M k).1, mem_semilocalMaximalCompact_iff.2 ⟨hk.1, hk.2.1⟩⟩, rfl⟩) (finOn_range.2 hK)
  · have := hP 1 u (prH C M x).1 hu
    rw [show ((1, 1) : AdelicGL F S0 (Fin n)) = 1 from rfl, adelicSiegelLevi_one, one_mul] at this
    simp only [Pi.mul_apply, Function.comp, metaplecticProjection_mul, metaplecticProjection_unipotentLift hu, Prod.fst_mul, this, hf.2.2.1 u hu]
  · obtain ⟨φ, hφ, e⟩ := sec_psi hf x
    exact ⟨_, ρ.smul_mem (c (prH C M x).1) hφ, by rw [hp, e]; rfl⟩
  · simp only [sectionWhittakerValue_eq_leviWhittaker]; rw [hp, leviWhittaker_smul_apply]; rfl
theorem sectionOccursIn_rightTranslate (h : SectionOccursIn ψ M C l ρ false FR) {y0 : C.G} (hK : C.pr y0 ∈ SemilocalMaximalCompact₂ S0 n) :
    SectionOccursIn ψ M C l ρ false fun y => FR (y * y0) := by
  obtain ⟨f, hf, x0, rfl⟩ := h
  refine ⟨rt (y0, 1) f, sec_mk (fun z x hz => ?_) (fun x => ?_) (Lev.rt hf.1.2.2 y0)
    (FinOn.rt hf.2.1 fun k hk => ?_) (fun u hu x => ?_) (fun x => ?_), x0, funext fun y => ?_⟩
  · simp only [rightTranslate_apply₂, mul_assoc, GenFn.gen hf.1 z _ hz]
  · refine ((hf.1.2.1 (x * (y0, 1))).comp (f := fun y => y0.1⁻¹ * y * y0.1) (by fun_prop)).congr fun y => ?_
    simp only [Function.comp, rightTranslate_apply₂]
    congr 1
    exact Prod.ext (Prod.ext (by simp [realCoverEmbedding_eq, mul_assoc]) (by simp [realCoverEmbedding_eq])) (by simp [realCoverEmbedding_eq])
  · show prH C M (k * (y0, 1)) ∈ AdelicMaximalCompactSp S0 n
    rw [metaplecticProjection_mul]; exact mul_mem_KA hk hK
  · simp only [rightTranslate_apply₂, mul_assoc, hf.2.2.1 u hu]
  · rw [Psi_rightTranslate]; exact sec_psi hf _
  · simp only [sectionWhittakerValue_eq_leviWhittaker]; rw [Psi_rightTranslate]; simp
theorem occF_translate_central (h : SectionOccursIn ψ M C l ρ false FR) {y0 : C.G} (hK : C.pr y0 ∈ SemilocalMaximalCompact₂ S0 n)
    (hc : ∀ g, C.pr y0 * g = g * C.pr y0) : SectionOccursIn ψ M C l ρ false fun y => FR (y * y0) := sectionOccursIn_rightTranslate h hK
variable (C) in
def uR (ΦR : C.S) (FR : C.G → ℂ) (g : SAdicSymplecticGroup F S0 n) : ℂ := ωR C ΦR (C.lift g) (eA n F) * FR (C.lift g)
def one (M : Mps ψ n) : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1 := fun v => integralIndicatorSchwartz n v.1
theorem one_pure : IsPureSchwartzTensor (one M) := .of_forall fun _ => rfl
def AA (l : LeviMeasureData F S0 n) (ΦR : C.S) (f : AdelicMetaplecticGroup C M → ℂ) (x0 : Ghf M) (x : AdelicMetaplecticGroup C M) : ℂ :=
  ωA C M ΦR (one M) x (eA n _) 0 * Wh C M l f (x * (1, x0))
theorem AA_eq_of_prH_eq (hg : Gen f) (ΦR x0) {x y : AdelicMetaplecticGroup C M} (h : prH C M x = prH C M y) :
    AA l ΦR f x0 x = AA l ΦR f x0 y :=
  Gen.mul_eq (f := fun x => ωA C M ΦR (one M) x (eA n _) 0) (g := fun x => Wh C M l f (x * (1, x0)))
    (fun z x hz => ωA_Z one_pure ⟨hz, rfl⟩ x _ _) (fun z x hz => by
      simpa only [mul_assoc] using sectionWhittakerValue_genuine hg z _ hz) h
theorem weil_mul_sectionWhittakerValue_eq (ΦR x0) (y : C.G) : AA l ΦR f x0 (y, 1) = ωR C ΦR y (eA n F) * Wh C M l f (y, x0) := by
  have : (fun i => toSemilocalRing F S0 (eA n F i)) = eA n _ := lastBasisVector_map _
  rw [AA, ← this]
  simp only [Prod.mk_mul_mk, mul_one, one_mul]
  congr 1
  have e : ∏ᶠ v, ((M v).ω ((1 : Ghf M).1.2 v) (one M v)).1 (fun i => finiteAdeleEval v ((0 : Fin n → Af F S0) i)) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v => by
      have : (fun i => finiteAdeleEval v ((0 : Fin n → Af F S0) i)) = 0 := by funext i; simp
      rw [this]; simp [one, integralIndicatorSchwartz, integralVectorIndicator]
  exact (congrArg _ e).trans (mul_one _)
theorem uR_pr_eq_weil_mul (h : SectionOccursIn ψ M C l ρ false FR) (ΦR : C.S) (y : C.G) :
    uR C ΦR FR (C.pr y) = ωR C ΦR y (eA n F) * FR y := by
  obtain ⟨f, hf, x0, rfl⟩ := h
  rw [uR, ← weil_mul_sectionWhittakerValue_eq, ← weil_mul_sectionWhittakerValue_eq]
  exact AA_eq_of_prH_eq (GenFn.gen hf.1) _ _ (Prod.ext (semilocalCover_proj_lift _) rfl)
theorem ex_Γ [NeZero n] (hρ : l.Cusp ρ) {φ} (hφ : φ ∈ ρ) : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, ex φ (γ * a) = ex φ a :=
  fun γ h a => by
    rw [ex, E2.normOneProjection_mul, E2.normOneProjection_of_mem (rationalPointsGL_le_normOne h)]
    exact (hρ.1.1 hφ).2.1 _ h _
theorem uR_unipotent_mul (hn : 1 ≤ n) (hρ : l.Cusp ρ) (h : SectionOccursIn ψ M C l ρ false FR) (ΦR : C.S) {x : GA F S0 n}
    (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) (g : SAdicSymplecticGroup F S0 n) : uR C ΦR FR (x.1 * g) = ψ.N (x.1, 1) * uR C ΦR FR g := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hf, x0, rfl⟩ := h
  obtain ⟨u, b, hu, e⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 (symplecticSemilocalEquiv_symm_mem_radical hx)
  have e' : x.1 = toR (mS u * nS b) := by rw [← e]; simp
  have hg := GenFn.gen hf.1
  have hu' : ((u, 1) : AdelicGL F S0 (Fin n)) ∈ LeviUnipotentRadical F S0 n := LatticeCoverIntegrals.mem_leviUnipotentRadical_iff_unitriangular.2 ⟨hu, UniT.one⟩
  have a1 : abDet ((u, 1) : AdelicGL F S0 (Fin n)) = 1 := mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ hu')
  rw [uR, uR, ← weil_mul_sectionWhittakerValue_eq, ← weil_mul_sectionWhittakerValue_eq, AA_eq_of_prH_eq hg _ _ (y := mH C M (u, 1) * (nH C M (nA b 0) * (C.lift g, 1))) (by
    rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift (nA_mem_siegelRadical _ _)]
    refine Prod.ext ?_ ?_
    · show C.pr _ = _ * (_ * C.pr _)
      rw [semilocalCover_proj_lift, semilocalCover_proj_lift, e', map_mul, symplecticSemilocalEquiv_siegelLevi u 1, symplecticSemilocalEquiv_siegelUnipotent b 0, mul_assoc]
    · show (1 : FiniteAdelicSymplecticGroup F S0 n) = mS 1 * (nS 0 * 1)
      simp), e', unipotentCharacter_symplecticSemilocalEquiv, genericCharacterArg_siegelLevi_mul_siegelUnipotent _ hu, ψ.semilocalChar_add]
  obtain ⟨φ, hφ, p⟩ := sec_psi hf ((C.lift g, 1) * (1, x0))
  have w := LatticeCoverIntegrals.whittaker_unipotent_mul₂ (ψ := ψ) (l := l) (ex_Γ hρ hφ) hu' 1
  rw [mul_one, E2.ψL_eq] at w
  rw [AA, AA, ωA_m one_pure, lastBasisVector_vecMul hu, zero_vecMul, ωA_n one_pure, mul_assoc (mH C M _), Wh_mH_mul_eq_whittaker_Psi hg hf.2.2.1,
    mul_assoc (nH C M _), Psi_unipotentLift_mul hg hf.2.2.1 (nA_mem_siegelRadical _ _), sectionWhittakerValue_eq_leviWhittaker, p, w, ad, a1]
  have := E4.γH_ne (C := C) (M := M) (u, 1)
  simp; field_simp
end SymplecticTransfer.E5
end
end
