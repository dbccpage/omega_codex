import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.TateModuleAction
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.LangUnit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

theorem wmap_comp₂ (β β' : Fl p →+* Fl p) (y) : tiltEndomorphismMap β (tiltEndomorphismMap β' y) = tiltEndomorphismMap (β.comp β') y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c a => rfl
  | add x y a b => simp only [map_add, a, b]

theorem kc_iterateFrobenius {x : Fl p} {u} (hx : σF g x = x) (hu : tiltEndomorphismMap (σF g) u = u) (j : ℕ) :
    kc g (tm (x ^ p ^ j)) (tiltEndomorphismMap (iterateFrobenius _ p j) u) = kc g (tm x) u := by
  rw [kc_eq_algebraMap_kap, kc_eq_algebraMap_kap, ← kap_frob (d := tm x) ((WittVector.map_teichmuller p _ x).trans (congrArg tm hx)) hu j, WittVector.map_teichmuller, iterateFrobenius_def]

theorem kc_conj_iterateFrobenius {x : Fl p} {u} (hx : σF g x = x) (hu : tiltEndomorphismMap (σF g) u = u) (s : Γ p) (j : ℕ) :
    kc (s * g * s⁻¹) (tm (σF s x ^ p ^ j)) (tiltEndomorphismMap ((iterateFrobenius _ p j).comp (σF s)) u) = kc g (tm x) u := by
  have e (x) : σF (s * g * s⁻¹) (σF s x) = σF s (σF g x) := by rw [← σF_mul, inv_mul_cancel_right, σF_mul]
  have t (s : Γ p) : σA s (tm x) = tm (σF s x) := WittVector.map_teichmuller p _ x
  rw [← wmap_comp₂, kc_iterateFrobenius (by rw [e, hx]), kc_eq_algebraMap_kap, kc_eq_algebraMap_kap, ← t, kap_conj (by rw [t, hx]) hu]
  rw [wmap_comp₂, show (σF (s * g * s⁻¹)).comp (σF s) = (σF s).comp (σF g) from RingHom.ext e, ← wmap_comp₂, hu]

theorem F_smul_base (U : Unif p K) (z : P.Roots p) {I v} (h : L.IsBase I v) {χ : K →*₀ ℂ_[p]} {k} (hχ : HasIntegerWeights χ k) (hk : ∀ i, 1 ≤ k (I i)) {a : K} (ha : a ≠ 0) :
    L.F z I (a • v) χ k - χ a • L.F z I v χ k ∈ L.cob U (χ U.π) := by
  have ne : algChar k a ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ ((map_ne_zero τ).2 ha)
  have := Submodule.smul_mem _ (algChar k a * ∏ τ, L.per z v τ ^ k τ) (h.frac_smul_base U hχ hk ha)
  rw [smul_sub, smul_smul, mul_right_comm, show algChar k a * smooth χ k a = χ a from mul_div_cancel₀ _ ne] at this
  simpa only [Cover.F, L.per_smul z ha, mul_zpow, Finset.prod_mul_distrib, smul_smul, algChar] using this

set_option maxHeartbeats 400000 in
theorem exists_oneLeg (A : Ab K 𝒢) (z : P.Roots p) (hL : L.IsStd U) (hb : ∃ v, L.IsBase (fun _ => emb K 1) v) :
    ∃ μ : Γ p → Char p 𝒢 → Pole p (Fin 1) → ℂ_[p], (∀ g ∈ comm K, ∀ a, (μ g · a) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) ∧
      (∀ g ∈ comm K, ∀ χ, ∀ α ∈ L.cob U (χ.on A.art U.π), M.pair (μ g χ) α = 0) ∧
      ∀ s v, L.IsBase (fun _ => emb K s) v → ∃ a : 𝒢, ∀ χ k, HasIntegerWeights (χ.on A.art) k → 1 ≤ k (emb K s) →
        ∃ h, IsExp K z (A.toGal χ) s (k (emb K s)) h ∧
          ∀ g ∈ comm K, M.pair (μ g χ) (L.F z (fun _ => emb K s) v (χ.on A.art) k) = χ.toC a * h g := by
  obtain ⟨v₁, h₁⟩ := hb
  have two := A.two_le_finrank
  obtain ⟨ρ, hρ⟩ := exists_action A hL h₁
  obtain ⟨u, hu⟩ := exists_lang K U.f_pos (A.art (.mk0 U.π U.ne))
  obtain ⟨i, im, hi⟩ := hu.unit
  have on (χ : Char p 𝒢) {a : K} (h : a ≠ 0) : χ.on A.art a = χ.toC (A.art (.mk0 a h)) := by simp [Char.on, h]
  have sm (χ : Char p 𝒢) (a) (x : ℂ_[p]) : (χ a : Qp p) • x = χ.toC a * x := Algebra.smul_def _ _
  have tl {β : Fl p →+* Fl p} {x y} (h : ∀ b, ((β (tilt L.D x b)).untilt : ℂ_[p]) = L.D.T y 0 b) (b) : β (tilt L.D x b) = tilt L.D y b :=
    DFunLike.congr_fun (eq_tilt (t := β.toMonoidHom.compAddChar (tilt L.D x)) h) b
  have un (s : Γ p) (x b) : ((σF s (tilt L.D x b)).untilt : ℂ_[p]) = σC s (L.D.T x 0 b) := by rw [untilt_σF, ← untilt_tilt]; rfl
  have gx (g : K.fixingSubgroup) := tl fun b => (un g v₁ b).trans ((hρ g).2.1 b)
  have gu (g : K.fixingSubgroup) := hu.act _ _ (hρ g).2.2
  have ker {G : Type} [CommGroup G] (f : K.fixingSubgroup →* G) {g : K.fixingSubgroup} (h : g.1 ∈ comm K) : f g = 1 := by
    rw [comm, ← Subgroup.map_subtype_commutator] at h
    exact Abelianization.commutator_subset_ker f ((Subgroup.mem_map_iff_mem Subtype.val_injective).1 h)
  have gal {g : K.fixingSubgroup} (h : g.1 ∈ comm K) : A.gal g = 1 := ker A.gal.toMonoidHom h
  have fx {g} (h : g ∈ comm K) (b) : σF g (tilt L.D v₁ b) = tilt L.D v₁ b := by rw [gx ⟨g, Subgroup.commutator_le_self _ h⟩, ker ρ h, Units.val_one, one_smul]
  have fu {g} (h : g ∈ comm K) (χ) : tiltEndomorphismMap (σF g) (u χ) = u χ := by rw [gu ⟨g, Subgroup.commutator_le_self _ h⟩, ker ρ h, gal h]; simp
  obtain ⟨μ, hμ⟩ : ∃ μ : Γ p → Char p 𝒢 → Pole p (Fin 1) → ℂ_[p], ∀ g χ a, μ g χ a = i χ * kc g (tm (tilt L.D v₁ (a.e 0))) (u χ) := ⟨_, fun _ _ _ => rfl⟩
  have mem (g a) : (μ g · a) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) := by simp only [hμ]; exact mul_mem im (hu.form_mem _)
  choose Λ Λ1 Λ2 using fun g χ => exists_continuousLinearMap_pairing (μ := μ g χ) fun a => iwasawaFunctionRing₂.norm_le (mem g a) χ
  have cob : ∀ g ∈ comm K, ∀ χ, ∀ α ∈ L.cob U (χ.on A.art U.π), M.pair (μ g χ) α = 0 := by
    rintro g hg χ _ ⟨α, rfl⟩
    have key (a) : χ.on A.art U.π * Λ g χ (L.act U.π (.single a)) = Λ g χ (.single a) := by
      have : L.act U.π (.single a) = .single ⟨fun _ => p ^ U.f • a.e 0, fun _ => nsmul_pos (a.pos 0) (NeZero.ne _)⟩ := by
        rw [← L.D.inv_pows, ← L.D.inv_pows, Cover.act, (L.isAdic U.ne).pull_inv (L.D.isSys_pows a)]
        congr 1; ext i x
        rw [Fin.fin_one_eq_zero i]; exact (T_pi_smul hL two h₁ x _).trans (AddChar.map_nsmul_eq_pow _ _ _).symm
      rw [this, Λ1, Λ1, hμ, hμ, ← kc_iterateFrobenius (fx hg (a.e 0)) (fu hg χ) U.f, hu.act _ _ ⟨pure 1, inferInstance, tendsto_pure_nhds _ 1, by simp [iterateFrobenius_def]⟩,
        pow_one, LinearMap.map_smul, sm, on χ U.ne, AddChar.map_nsmul_eq_pow, mul_left_comm]
    have a := ((Λ g χ).hasSum ((L.act U.π).hasSum (M.hasSum_single α))).mul_left (χ.on A.art U.π)
    have b := (Λ g χ).hasSum (M.hasSum_single α)
    simp only [map_smul, mul_smul_comm, key] at a b
    simp [Λ2, a.unique b]
  refine ⟨μ, fun g _ => mem g, cob, fun s v hv => ?_⟩
  obtain ⟨j, c, c0, fix, cj⟩ := exists_conj hL two hv h₁
  obtain ⟨a, ha⟩ := exists_hasDeg U.f_pos (A.art (.mk0 U.π U.ne)) (β := (iterateFrobenius _ p j).comp (σF s)) fix
  replace cj (a : K) : ∀ b, σF s (tilt L.D (a • v₁) b) ^ p ^ j = tilt L.D (a • c • v) b :=
    tl (β := (iterateFrobenius _ p j).comp (σF s)) fun b => by simp [iterateFrobenius_def, un, cj]
  have cj1 := cj 1
  simp only [one_smul] at cj1
  refine ⟨a / A.art (.mk0 c c0), fun χ k hχ hk => ?_⟩
  have βu := hu.act _ _ ha χ
  obtain ⟨h, ex, val⟩ := one_place A.odd hL two (hv.smul c0) z (hu.dig χ) (left_ne_zero_of_mul_eq_one (hi χ)) hχ hk (ψ := A.toGal χ)
    (fun g => by unfold Ab.toGal; split_ifs <;> simp) fun g hg => by
    lift g to K.fixingSubgroup using hg
    have e (x) : σF (s * g.1 * s⁻¹) (σF s x) = σF s (σF g.1 x) := by rw [← σF_mul, inv_mul_cancel_right, σF_mul]
    rw [show A.toGal χ g = χ (A.gal g) from dif_pos g.2]
    refine ⟨ρ g, χ (A.art (ρ g)), (hρ g).1, fun b => by rw [← cj1, map_pow, e, gx, cj], by rw [on χ (ρ g).ne_zero, Units.mk0_val]; rfl, ?_,
      fun h => by simp [ker ρ h, gal h]⟩
    have : tiltEndomorphismMap (σF (s * g.1 * s⁻¹)) (tiltEndomorphismMap ((iterateFrobenius _ p j).comp (σF s)) (u χ)) = tiltEndomorphismMap ((iterateFrobenius _ p j).comp (σF s)) (tiltEndomorphismMap (σF g.1) (u χ)) := by
      rw [wmap_comp₂, wmap_comp₂]; exact congrArg (tiltEndomorphismMap · (u χ)) (RingHom.ext fun x => by simp [iterateFrobenius_def, e])
    rw [gu, map_smul, βu, map_smul, smul_comm, (χ a).isUnit.smul_left_cancel] at this
    rw [this, smul_smul, ← Units.val_mul, ← map_mul, mul_div_cancel]
  refine ⟨h, ex, fun g hg => mul_left_cancel₀ ((map_ne_zero (χ.on A.art)).2 c0) ?_⟩
  have := cob g hg χ _ (F_smul_base U z hv hχ (fun _ => hk) c0)
  rw [Λ2, map_sub, map_smul, ← Λ2, ← Λ2, sub_eq_zero, smul_eq_mul] at this
  rw [← this, on χ c0, ← mul_assoc, ← map_mul, mul_div_cancel, show χ.toC a * h g = i χ * χ.toC a * (th (u χ) * h g) by linear_combination -χ.toC a * h g * hi χ,
    ← val g hg, M.pair, M.pair, ← tsum_mul_left]
  exact tsum_congr fun b => by rw [hμ, ← kc_conj_iterateFrobenius (fx hg _) (fu hg χ) s j, cj1, βu, map_smul, sm]; simp only [mul_assoc]

end ArtinSoluble.C.Rec.Leg
