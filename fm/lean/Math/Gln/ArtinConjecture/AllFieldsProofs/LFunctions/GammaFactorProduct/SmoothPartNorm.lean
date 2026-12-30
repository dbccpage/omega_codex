import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNormStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Criticality
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.LocalNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.SmoothPartLocalNorm
open ArtinAllFieldsLemmas.KatzArtinCriticality (ev ext glue glue_apply cut cut_apply cut_self principalIdele₅ principalIdele_apply unit unit_val approach
  eventually_ne_zero tendsto_cut cls_one continuous_cls nm padicEmb_algebraMap₂ emb_ne_zero prod_fibre)

variable {K : Type} [Field K] [NumberField K] {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]

omit [NumberField K] in
theorem finite_over (w : FinitePlaceType K) : {Q : FinitePlaceType K₁ | Over K K₁ Q w}.Finite := by
  obtain ⟨t, ht, ht0⟩ : ∃ t : 𝓞 K, t ∈ w.asIdeal ∧ t ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  refine (Ideal.finite_factors (I := Ideal.span {algebraMap (𝓞 K) (𝓞 K₁) t}) ?_).subset fun Q hQ => ?_
  · rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ht0
  · refine Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    rw [← Ideal.mem_comap, (show Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) = w.asIdeal from hQ)]
    exact ht

omit [NumberField K] [NumberField K₁] in
theorem over_induces {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {σ : K →+* ℂ} {τ : K₁ →+* ℂ}
    (h : τ.comp (algebraMap K K₁) = σ) {v : FinitePlaceType K} {Q : FinitePlaceType K₁}
    (hv : ArtinSoluble.Z.K.Induces ι σ v) (hQ : ArtinSoluble.Z.K.Induces ι τ Q) : Over K K₁ Q v :=
  Ideal.ext fun x => by
    rw [Ideal.mem_comap, hQ, hv, ← h]
    rfl

theorem tendsto_glue (P : Finset (FinitePlaceType K)) {α : Type} {l : Filter α}
    (g : α → ∀ w : FinitePlaceType K, (w.adicCompletion K)ˣ) (g₀ : ∀ w : FinitePlaceType K, (w.adicCompletion K)ˣ)
    (h : ∀ w, Tendsto (fun a => (g a w : w.adicCompletion K)) l (𝓝 (g₀ w : w.adicCompletion K))) :
    Tendsto (fun a => glue P (g a)) l (𝓝 (glue P g₀)) := by
  refine Units.isInducing_embedProduct.tendsto_nhds_iff.2 (Tendsto.prodMk_nhds ?_ ?_)
  · exact ((ArtinAllFieldsLemmas.KatzArtinCriticality.continuous_glue₀ P).tendsto _).comp (tendsto_pi_nhds.2 h)
  · refine (MulOpposite.continuous_op.tendsto _).comp
      (((ArtinAllFieldsLemmas.KatzArtinCriticality.continuous_glue₀ P).tendsto _).comp (tendsto_pi_nhds.2 fun w => ?_))
    simp only [Units.val_inv_eq_inv_val]
    exact (h w).inv₀ (g₀ w).ne_zero

theorem smoothPartAt_eq_inv {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (S : Set (FinitePlaceType K)) (χ : Gal K S →* ℂ_[p]ˣ)
    (k : (K →+* ℂ) → ℤ) {w : FinitePlaceType K} {x : w.adicCompletion K} {y : (FiniteAdeles₆ K)ˣ}
    (hy : y.val w = x) (hy' : ∀ w', w' ≠ w → y.val w' = 1) :
    smoothCharacterAt ι S χ k w x = inv ι (sm ι χ k y) := by
  have uniq : ∀ z : (FiniteAdeles₆ K)ˣ, z.val w = x → (∀ w', w' ≠ w → z.val w' = 1) → z = y := fun z hz hz' =>
    ext fun v => by
      by_cases e : v = w
      · subst e; rw [hz, hy]
      · rw [hz' v e, hy' v e]
  have ex : ∃ a, ∀ z : (FiniteAdeles₆ K)ˣ, z.val w = x → (∀ w', w' ≠ w → z.val w' = 1) → inv ι (sm ι χ k z) = a :=
    ⟨_, fun z hz hz' => by rw [uniq z hz hz']⟩
  exact (Classical.epsilon_spec ex y hy hy').symm

variable {Q : FinitePlaceType K₁} {w : FinitePlaceType K}

theorem tendsto_norm (h : Over K K₁ Q w) {y : (FiniteAdeles₆ K₁)ˣ} (hy : ∀ Q', Q' ≠ Q → y.val Q' = 1) :
    Tendsto (fun b => algebraMap K (w.adicCompletion K) (Algebra.norm K b)) (approach y)
      (𝓝 (locNorm K K₁ Q w (y.val Q))) := by
  refine (ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headLocNorm_holds K K₁ Q w h _).mono_left ?_
  have t (Q' : FinitePlaceType K₁) : Tendsto (algebraMap K₁ (Q'.adicCompletion K₁)) (approach y) (𝓝 (y.val Q')) :=
    ((ArtinSoluble.Z.K.Ad.continuous_ev Q').tendsto _).comp tendsto_comap
  exact le_inf (map_le_iff_le_comap.1 (t Q))
    (le_iInf fun Q' => le_iInf fun ne => le_iInf fun _ => map_le_iff_le_comap.1 (hy Q' ne ▸ t Q'))

theorem locNorm_ne_zero (h : Over K K₁ Q w) {y : (FiniteAdeles₆ K₁)ˣ} (hy : ∀ Q', Q' ≠ Q → y.val Q' = 1) :
    locNorm K K₁ Q w (y.val Q) ≠ 0 := by
  obtain ⟨L, hL⟩ := ArtinAllFieldsLemmas.LocalNormLimit.norm_exists_limit w ((approach y).map fun b => b⁻¹) fun Q' _ =>
    ⟨(y.val Q')⁻¹, tendsto_map'_iff.2 <| ((((ArtinSoluble.Z.K.Ad.continuous_ev Q').tendsto _).comp tendsto_comap).inv₀
      (y.isUnit.map (ev Q')).ne_zero).congr fun b => (map_inv₀ (algebraMap K₁ (Q'.adicCompletion K₁)) b).symm⟩
  have e : locNorm K K₁ Q w (y.val Q) * L = 1 := by
    refine tendsto_nhds_unique ((tendsto_norm h hy).mul (tendsto_map'_iff.1 hL)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ne_zero y] with b hb
    simp only [Function.comp_apply]
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb, map_one, map_one]
  exact left_ne_zero_of_mul_eq_one e

theorem main {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {S : Set (FinitePlaceType K)}
    {N : Gal K₁ (above K K₁ S) →ₜ* Gal K S} (hN : IsNorm K K₁ S N) (h : Over K K₁ Q w)
    {y₁ : (FiniteAdeles₆ K₁)ˣ} (hy₁ : ∀ Q', Q' ≠ Q → y₁.val Q' = 1) {y : (FiniteAdeles₆ K)ˣ}
    (hy : y.val w = locNorm K K₁ Q w (y₁.val Q)) (hy' : ∀ w', w' ≠ w → y.val w' = 1) :
    N (cls K₁ _ y₁) = cls K S y ∧ ∀ σ : K →+* ℂ,
      ∏ τ : K₁ →+* ℂ with τ.comp (algebraMap K K₁) = σ, ArtinSoluble.Z.K.padicEmb ι τ y₁.val =
        ArtinSoluble.Z.K.padicEmb ι σ y.val := by
  let P : Finset (FinitePlaceType K₁) := (finite_over (K₁ := K₁) w).toFinset
  have mP : ∀ Q', Q' ∈ P ↔ Over K K₁ Q' w := fun Q' => (finite_over w).mem_toFinset
  let z₁ : K₁ → (FiniteAdeles₆ K₁)ˣ := fun b => cut P (principalIdele₅ (unit b))
  let z : K₁ → (FiniteAdeles₆ K)ˣ := fun b => cut {w} (principalIdele₅ (nm (unit b)))
  have e₁ : cut P y₁ = y₁ := cut_self fun Q' hQ' => hy₁ Q' fun e => hQ' (e ▸ (mP Q).2 h)
  have t₁ : Tendsto z₁ (approach y₁) (𝓝 y₁) := by
    have := tendsto_cut P y₁
    rwa [e₁] at this
  have t : Tendsto z (approach y₁) (𝓝 y) := by
    have e : cut {w} y = y := cut_self fun v hv => hy' v (mt Finset.mem_singleton.2 hv)
    rw [← e]
    let g₀ : ∀ v : FinitePlaceType K, (v.adicCompletion K)ˣ := fun v => if v = w then Units.map (ev v).toMonoidHom y else 1
    let g : K₁ → ∀ v : FinitePlaceType K, (v.adicCompletion K)ˣ := fun b v =>
      if v = w then Units.map (ev v).toMonoidHom (principalIdele₅ (nm (unit b))) else 1
    have r : ∀ b, glue {w} (g b) = z b := fun b => ext fun v => by
      rw [glue_apply, cut_apply]
      by_cases e : v = w <;> simp [g, e]; rfl
    have r₀ : glue {w} g₀ = cut {w} y := ext fun v => by
      rw [glue_apply, cut_apply]
      by_cases e : v = w <;> simp [g₀, e]; rfl
    rw [← r₀]
    refine (tendsto_glue {w} g g₀ fun v => ?_).congr r
    by_cases e : v = w
    · subst e
      simp only [g, g₀, if_true]
      show Tendsto (fun b => (principalIdele₅ (nm (unit b))).val v) _ (𝓝 (y.val v))
      rw [hy]
      refine (tendsto_norm h hy₁).congr' ((eventually_ne_zero y₁).mono fun b hb => ?_)
      show _ = (principalIdele₅ (nm (unit b))).val v
      rw [principalIdele_apply, nm, Units.coe_map, unit_val hb]
    · simp only [g, g₀, if_neg e]
      exact tendsto_const_nhds
  have clsEq (b : K₁) : N (cls K₁ _ (z₁ b)) = cls K S (z b) := by
    refine hN w (unit b) _ _ (fun Q' hQ' => ?_) (fun Q' hQ' => ?_) ?_ fun v hv => ?_
    · rw [cut_apply, if_pos ((mP Q').2 hQ')]; rfl
    · rw [cut_apply, if_neg (mt (mP Q').1 hQ')]
    · rw [cut_apply, if_pos (Finset.mem_singleton_self w)]; rfl
    · rw [cut_apply, if_neg (mt Finset.mem_singleton.1 hv)]
  have embEq (b : K₁) (σ : K →+* ℂ) :
      ∏ τ : K₁ →+* ℂ with τ.comp (algebraMap K K₁) = σ, ArtinSoluble.Z.K.padicEmb ι τ (z₁ b).val =
        ArtinSoluble.Z.K.padicEmb ι σ (z b).val := by
    obtain ⟨v, hv, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
    obtain ⟨e, -, a, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hv
    have heach : ∀ τ ∈ Finset.univ.filter (fun τ : K₁ →+* ℂ => τ.comp (algebraMap K K₁) = σ),
        ArtinSoluble.Z.K.padicEmb ι τ (z₁ b).val = if v = w then ι (τ (unit b : K₁)) else 1 := by
      intro τ hτ
      obtain ⟨Q', hQ', -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι τ
      obtain ⟨e', -, a', -, he'⟩ := ArtinSoluble.Z.K.padicEmb_spec hQ'
      have ov := over_induces ι (Finset.mem_filter.1 hτ).2 hv hQ'
      rw [he', cut_apply]
      by_cases hvw : v = w
      · rw [if_pos hvw, if_pos ((mP Q').2 (hvw ▸ ov)), principalIdele_apply, a']
      · rw [if_neg hvw, if_neg fun m => hvw (HeightOneSpectrum.ext (ov.symm.trans ((mP Q').1 m))), map_one]
    rw [Finset.prod_congr rfl heach, he, cut_apply]
    by_cases hvw : v = w
    · rw [if_pos (Finset.mem_singleton.2 hvw), principalIdele_apply, a, nm, Units.coe_map]
      simp only [if_pos hvw]
      rw [← map_prod, prod_fibre]
    · rw [if_neg (mt Finset.mem_singleton.1 hvw), map_one]
      simp only [if_neg hvw, Finset.prod_const_one]
  have : IsClosed (clKer K S : Set (FiniteAdeles₆ K)ˣ) := Subgroup.isClosed_topologicalClosure _
  refine ⟨tendsto_nhds_unique
    ((((map_continuous N).comp (continuous_cls _)).tendsto _).comp t₁)
    ((((continuous_cls S).tendsto _).comp t).congr fun b => (clsEq b).symm), fun σ => ?_⟩
  exact tendsto_nhds_unique
    (tendsto_finsetProd _ fun τ _ =>
      (((ArtinSoluble.Z.K.Ad.continuous_padicEmb ι τ).comp Units.continuous_val).tendsto _).comp t₁)
    (((((ArtinSoluble.Z.K.Ad.continuous_padicEmb ι σ).comp Units.continuous_val).tendsto _).comp t).congr
      fun b => (embEq b σ).symm)

end ArtinAllFieldsLemmas.SmoothPartLocalNorm

open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.SmoothPartLocalNorm in
theorem ArtinAllFieldsProofs.Z.B.smoothPartNormComp_holds : ArtinAllFieldsProofs.Z.B.SmoothPartNormComp := by
  unfold ArtinAllFieldsProofs.Z.B.SmoothPartNormComp
  intro p _ ι K _ _ K₁ _ _ _ S N hN χ k Q w h x hx
  obtain ⟨y₁, hy₁, hy₁'⟩ : ∃ y : (FiniteAdeles₆ K₁)ˣ, y.val Q = x ∧ ∀ Q', Q' ≠ Q → y.val Q' = 1 :=
    ⟨ArtinAllFieldsLemmas.KatzArtinCriticality.glue {Q} fun Q' => if e : Q' = Q then e ▸ Units.mk0 x hx else 1,
      by simp [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply],
      fun Q' e => by simp [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, e]⟩
  subst hy₁
  have ne := locNorm_ne_zero h hy₁'
  obtain ⟨y, hy, hy'⟩ : ∃ y : (FiniteAdeles₆ K)ˣ, y.val w = locNorm K K₁ Q w (y₁.val Q) ∧ ∀ w', w' ≠ w → y.val w' = 1 :=
    ⟨ArtinAllFieldsLemmas.KatzArtinCriticality.glue {w} fun w' => if e : w' = w then e ▸ Units.mk0 _ ne else 1,
      by simp [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply],
      fun w' e => by simp [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, e]⟩
  rw [smoothPartAt_eq_inv ι _ _ _ rfl hy₁', smoothPartAt_eq_inv ι _ _ _ hy hy']
  obtain ⟨hc, he⟩ := main ι hN h hy₁' hy hy'
  congr 1
  simp only [sm]
  congr 1
  · exact congrArg (fun g => (χ g : ℂ_[p])) hc
  rw [← Finset.prod_fiberwise Finset.univ (fun τ : K₁ →+* ℂ => τ.comp (algebraMap K K₁))]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← he σ, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun τ hτ => by rw [(Finset.mem_filter.1 hτ).2]
