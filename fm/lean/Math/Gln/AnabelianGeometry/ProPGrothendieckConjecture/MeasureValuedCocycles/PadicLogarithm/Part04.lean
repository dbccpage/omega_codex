import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

private theorem smul_add_isFiniteRankAdditiveMap {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} {f f' : G → ℂ_[p]} (c : ℂ_[p])
    (h : IsFiniteRankAdditiveMap U f) (h' : IsFiniteRankAdditiveMap U f') : IsFiniteRankAdditiveMap U (c • f + f') := by
  obtain ⟨hU, hc, hm, S, hS, hs⟩ := h
  obtain ⟨-, hc', hm', S', hS', hs'⟩ := h'
  refine ⟨hU, (hc.const_smul c).add hc', fun g hg k hk => ?_, S.map (LinearMap.mulLeft ℚ_[p] c) ⊔ S', inferInstance, fun g hg => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm g hg k hk, hm' g hg k hk]; ring
  · exact Submodule.add_mem_sup ⟨f g, hs g hg, rfl⟩ (hs' g hg)

private theorem isFiniteRankAdditiveMap_sum {G D : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} (hU : IsOpen (U : Set G)) (e : D → ℂ_[p]) (f : D → G → ℂ_[p])
    (h : ∀ t, IsFiniteRankAdditiveMap U (f t)) (T : Finset D) : IsFiniteRankAdditiveMap U (∑ t ∈ T, e t • f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨hU, continuousOn_const, fun _ _ _ _ => by simp, ⊥, inferInstance, fun _ _ => by simp⟩
  | insert t T ht ih => rw [Finset.sum_insert ht]; exact smul_add_isFiniteRankAdditiveMap _ (h t) ih

private theorem galoisSign_mono {G : Type} [Group G] [TopologicalSpace G] {U V : Subgroup G} {f : G → ℂ_[p]} (h : IsFiniteRankAdditiveMap U f)
    (hV : IsOpen (V : Set G)) (hl : V ≤ U) : IsFiniteRankAdditiveMap V f := by
  obtain ⟨-, hc, hm, S, hS, hs⟩ := h
  exact ⟨hV, hc.mono hl, fun g hg k hk => hm g (hl hg) k (hl hk), S, hS, fun g hg => hs g (hl hg)⟩

private def unitsToZModPow (n : ℕ) : ℤ_[p]ˣ →* (ZMod (p ^ n))ˣ := Units.map (PadicInt.toZModPow n).toMonoidHom

private theorem rootOfUnity_pow_val_mul₂ {N : ℕ} [NeZero N] {ζ : ℂ_[p]} (h : ζ ^ N = 1) (r a y : ZMod N) : ζ ^ (r * y * a).val = (ζ ^ (r * a).val) ^ y.val := by
  rw [mul_right_comm, ZMod.val_mul, ← pow_eq_pow_mod _ h, pow_mul]

section
variable {P : Type} [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P)

omit [Pf P] in
private theorem galoisSign_ker (σ : MulAut P) : A.ex (σ A.cm) = 1 ∧ A.ey (σ A.cm) = 1 := by
  constructor <;> simp only [FreePair₂.cm, map_mul, map_inv] <;> rw [mul_inv_cancel_comm, mul_inv_cancel]

variable {n : ℕ} {ζ : ℂ_[p]} {a b : ZMod (p ^ n)} {φ : (ZMod (p ^ n))ˣ → P → ℂ_[p]}

private theorem norm_apply_cm_eq_one_and_apply_eq_mul (hCH : FreePairRootsOfUnityLemma) (hζ : IsPrimitiveRoot ζ (p ^ n)) (ha : a ≠ 0) (r : (ZMod (p ^ n))ˣ) :
    (∃ φ, A.IsNormalisedCrossedHom (ζ ^ (r.1 * a).val) (ζ ^ (r.1 * b).val) φ) ∧ ∀ φ, A.IsNormalisedCrossedHom (ζ ^ (r.1 * a).val) (ζ ^ (r.1 * b).val) φ →
    (∀ q, A.ex q = 1 → A.ey q = 1 → φ q ∈ Algebra.adjoin ℚ_[p] {ζ}) ∧
    ∀ σ u f φ', A.IsNormalisedAutomorphism (σ, u) f → A.IsNormalisedCrossedHom (ζ ^ ((r * unitsToZModPow n u).1 * a).val) (ζ ^ ((r * unitsToZModPow n u).1 * b).val) φ' →
      ‖φ (σ A.cm)‖ = 1 ∧ ∀ q, A.ex q = 1 → A.ey q = 1 → φ (σ q) = φ (σ A.cm) * φ' q := by
  have h1 : ∀ k : ℕ, (ζ ^ k) ^ p ^ n = 1 := fun k => by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have h2 : ζ ^ (r.1 * a).val ≠ 1 := by
    refine hζ.pow_ne_one_of_pos_of_lt ?_ (ZMod.val_lt _)
    simpa using ha
  obtain ⟨e, h⟩ := hCH p P A n _ (ζ ^ (r.1 * b).val) (h1 _) (h1 _) h2
  refine ⟨e, fun φ hφ => ⟨fun q hx hy => ?_, fun σ u f φ' hB hZ => (h φ hφ).2 (σ, u) f φ' hB ?_⟩⟩
  · refine Algebra.adjoin_le ?_ ((h φ hφ).1 q hx hy).2
    rintro _ (rfl | rfl) <;> exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  · rw [← rootOfUnity_pow_val_mul₂ hζ.pow_eq_one, ← rootOfUnity_pow_val_mul₂ hζ.pow_eq_one]; exact hZ

private theorem log_apply_cm_cocycle (hCH : FreePairRootsOfUnityLemma) (hζ : IsPrimitiveRoot ζ (p ^ n)) (ha : a ≠ 0) {lg : ℂ_[p] → ℂ_[p]} (hlg : IsPadicLogOnNormOne lg)
    (hφ : ∀ r : (ZMod (p ^ n))ˣ, A.IsNormalisedCrossedHom (ζ ^ (r.1 * a).val) (ζ ^ (r.1 * b).val) (φ r)) {σ σ' : MulAut P} {u u' : ℤ_[p]ˣ} {f f' : P}
    (h : A.IsNormalisedAutomorphism (σ, u) f) (h' : A.IsNormalisedAutomorphism (σ', u') f') (r : (ZMod (p ^ n))ˣ) :
    lg (φ r ((σ * σ') A.cm)) = lg (φ r (σ A.cm)) + lg (φ (r * unitsToZModPow n u) (σ' A.cm)) := by
  have e := ((norm_apply_cm_eq_one_and_apply_eq_mul A hCH hζ ha r).2 _ (hφ r)).2 σ u f _ h (hφ _)
  have e' := ((norm_apply_cm_eq_one_and_apply_eq_mul A hCH hζ ha (r * unitsToZModPow n u)).2 _ (hφ _)).2 σ' u' f' _ h' (hφ _)
  rw [MulAut.mul_apply, e.2 _ (galoisSign_ker A σ').1 (galoisSign_ker A σ').2, hlg.1 _ _ e.1 e'.1]

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

variable (p Ω n) in
private def invCyclotomicCharacterMod : (Ω ≃ₐ[ℚ] Ω) →* (ZMod (p ^ n))ˣ := ((unitsToZModPow n).comp (cy p ℚ Ω))⁻¹

private theorem invCyclotomicCharacterMod_apply (g : Ω ≃ₐ[ℚ] Ω) : invCyclotomicCharacterMod p n Ω g = (unitsToZModPow n (cy p ℚ Ω g))⁻¹ := rfl

private theorem mem_ker_invCyclotomicCharacterMod_iff (g : Ω ≃ₐ[ℚ] Ω) : g ∈ (invCyclotomicCharacterMod p n Ω).ker ↔ unitsToZModPow n (cy p ℚ Ω g) = 1 := by
  rw [MonoidHom.mem_ker, invCyclotomicCharacterMod_apply, inv_eq_one]

private theorem mem_ker_invCyclotomicCharacterMod_iff_toZModPow (g : Ω ≃ₐ[ℚ] Ω) : g ∈ (invCyclotomicCharacterMod p n Ω).ker ↔ PadicInt.toZModPow n (cy p ℚ Ω g : ℤ_[p]) = 1 := by
  rw [mem_ker_invCyclotomicCharacterMod_iff, Units.ext_iff]; rfl

private theorem continuous_cyclotomicCharacter_val : Continuous fun g : Ω ≃ₐ[ℚ] Ω => (cy p ℚ Ω g : ℤ_[p]) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Ω)

private theorem isOpen_ker_invCyclotomicCharacterMod : IsOpen ((invCyclotomicCharacterMod p n Ω).ker : Set (Ω ≃ₐ[ℚ] Ω)) := by
  have := ((isLocallyConstant_toZModPow₉ n).comp_continuous (continuous_cyclotomicCharacter_val (p := p) (Ω := Ω))) {1}
  convert this using 1
  ext g
  exact mem_ker_invCyclotomicCharacterMod_iff_toZModPow g

private theorem Vh_inf_ker_log_apply_cm (hCH : FreePairRootsOfUnityLemma) (hLG : PadicLogExistenceAndContinuity) (hζ : IsPrimitiveRoot ζ (p ^ n)) (ha : a ≠ 0) {lg : ℂ_[p] → ℂ_[p]} (hlg : IsPadicLogOnNormOne lg)
    (hφ : ∀ r : (ZMod (p ^ n))ˣ, A.IsNormalisedCrossedHom (ζ ^ (r.1 * a).val) (ζ ^ (r.1 * b).val) (φ r))
    {U : Subgroup (Ω ≃ₐ[ℚ] Ω)} {ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P} (h : A.IsNormalisedAction₂ U ρ) (r : (ZMod (p ^ n))ˣ) :
    IsFiniteRankAdditiveMap (U ⊓ (invCyclotomicCharacterMod p n Ω).ker) fun g => lg (φ r (ρ g A.cm)) := by
  obtain ⟨hU, hm, f, hf, hB⟩ := h
  obtain ⟨hc, -, -, hS⟩ := (hLG p).2 lg hlg
  have H := (norm_apply_cm_eq_one_and_apply_eq_mul A hCH hζ ha r).2 _ (hφ r)
  have h1 : ∀ g ∈ U, ‖φ r (ρ g A.cm)‖ = 1 := fun g hg => (H.2 _ _ _ _ (hB g hg) (hφ _)).1
  have hfin : FiniteDimensional ℚ_[p] (Algebra.adjoin ℚ_[p] {ζ}) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_singleton _) (by
      rintro _ rfl
      exact IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n) (by rw [hζ.pow_eq_one]; exact isIntegral_one))
  refine ⟨hU.inter isOpen_ker_invCyclotomicCharacterMod, ContinuousOn.mono (s := U) ?_ Set.inter_subset_left, fun g hg k hk => ?_,
    Subalgebra.toSubmodule (Algebra.adjoin ℚ_[p] {ζ}), hfin, fun g hg => hS _ _ hfin (H.1 _ (galoisSign_ker A _).1 (galoisSign_ker A _).2) (h1 g hg.1)⟩
  · refine hc.comp (f := fun g => φ r (ρ g A.cm)) ?_ h1
    obtain ⟨ψ, -, -, -, hφc, -⟩ := hφ r
    refine hφc.comp_continuousOn (f := fun g => ρ g A.cm) ?_
    have hx : Continuous fun g : Ω ≃ₐ[ℚ] Ω => A.x (ofAdd ((cy p ℚ Ω g : ℤ_[p]) * 1)) :=
      A.x.continuous.comp (continuous_ofAdd.comp (continuous_cyclotomicCharacter_val.mul continuous_const))
    have hy0 : Continuous fun g : Ω ≃ₐ[ℚ] Ω => A.y (ofAdd ((cy p ℚ Ω g : ℤ_[p]) * 1)) :=
      A.y.continuous.comp (continuous_ofAdd.comp (continuous_cyclotomicCharacter_val.mul continuous_const))
    have hy := (hf.mul hy0.continuousOn).mul hf.inv
    refine (((hx.continuousOn.mul hy).mul hx.continuousOn.inv).mul hy.inv).congr fun g hg => ?_
    have e1 := (hB g hg).2.2.2.1 1
    have e2 := (hB g hg).2.2.2.2 1
    simp only [FreePair₂.cm, map_mul, map_inv] at e1 e2 ⊢
    rw [e1, e2]; rfl
  · have := log_apply_cm_cocycle A hCH hζ ha hlg hφ (hB g hg.1) (hB k hk.1) r
    rw [(mem_ker_invCyclotomicCharacterMod_iff g).1 hg.2, mul_one] at this
    simp only [hm g hg.1 k hk.1, this]

private theorem Ov_comp_inv_smul {τ : Ω →+* ℂ_[p]} {w : Ideal (𝓞 Ω)} (h : IsPlaceOfEmbedding₃ τ w) (g : Ω ≃ₐ[ℚ] Ω) : IsPlaceOfEmbedding₃ (τ.comp g) (g⁻¹ • w) := fun z => by
  rw [Ideal.mem_inv_pointwise_smul_iff, h]; rfl

private theorem inv_eq_self_of_complexConjugation {c : Ω ≃ₐ[ℚ] Ω} (h : IsComplexConjugationMap c) : c⁻¹ = c := by
  obtain ⟨e, he⟩ := h
  refine inv_eq_of_mul_eq_one_right (AlgEquiv.ext fun z => e.injective ?_)
  rw [AlgEquiv.mul_apply, he, he]; simp

private theorem invCyclotomicCharacterMod_eq_neg_one [IsAlgClosure ℚ Ω] {c : Ω ≃ₐ[ℚ] Ω} (h : IsComplexConjugationMap c) : invCyclotomicCharacterMod p n Ω c = -1 := by
  obtain ⟨e, he⟩ := h
  obtain ⟨z, hz⟩ := (hasEnoughRootsOfUnity_prime_pow p ℚ Ω n).prim
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h1 : ‖e z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz.pow_eq_one, map_one]) hp
  have h2 : c z * z = 1 := e.injective (by rw [map_mul, he, map_one, Complex.conj_mul', h1]; simp)
  rw [galois_rootOfUnity_eq_pow_cyclotomicChar p ℚ Ω c n z hz.pow_eq_one, ← pow_succ, hz.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff] at h2
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  rw [invCyclotomicCharacterMod_apply, inv_eq_iff_eq_inv, inv_neg, inv_one]
  exact Units.ext (eq_neg_of_add_eq_zero_left h2)

private theorem weight_unitsToZModPow_mul_eq [IsAlgClosure ℚ Ω] (hAP : ExistsGaloisFunctionEmbeddingMap) (hO : O2) (hCH : FreePairRootsOfUnityLemma) (hWT : WeightReflectionIdentity) (hLG : PadicLogExistenceAndContinuity) (hPL : PlacesOfPadicEmbeddings)
    {U : Subgroup (Ω ≃ₐ[ℚ] Ω)} {ρ ρ' : (Ω ≃ₐ[ℚ] Ω) → MulAut P} (hρ : A.IsNormalisedAction₂ ⊤ ρ) (hW : A.HasCarryWeights ρ) (hρ' : A.IsNormalisedAction₂ U ρ')
    (hV : ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ u, A.ConjugateActionsAt U ρ ρ' w u) (w : Ideal (𝓞 Ω)) (c : (Ω ≃ₐ[ℚ] Ω)) (u u' : ℤ_[p]ˣ)
    (hw : w.IsMaximal) (hpw : (p : 𝓞 Ω) ∈ w) (hc : c = 1 ∨ IsComplexConjugationMap c) (hu : A.ConjugateActionsAt U ρ ρ' w u) (hu' : A.ConjugateActionsAt U ρ ρ' (c • w) u')
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    wt _ ((unitsToZModPow n u).1 * a) ((unitsToZModPow n u).1 * b) = wt _ ((unitsToZModPow n u').1 * a) ((unitsToZModPow n u').1 * b) := by
  obtain ⟨lg, hlg⟩ := (hLG p).1
  obtain ⟨ζ, hζ, hW⟩ := hW lg n hlg
  choose φ hφ using fun r => (norm_apply_cm_eq_one_and_apply_eq_mul (b := b) A hCH hζ ha r).1
  obtain ⟨T, hT⟩ := hAP p Ω
  obtain ⟨P1, P2, P3⟩ := hPL p Ω
  obtain ⟨⟨τ, hτ⟩, P4⟩ := P3 w hw hpw
  let s : (ZMod (p ^ n))ˣ → ℤ := fun r => wt _ (r.1 * a) (r.1 * b) - 1
  have hs : ∀ r, s (-r) = 1 - s r := fun r => by
    have := (hWT (p ^ n)).1 (r.1 * a) (r.1 * b) (by simpa using ha) (by simpa using hb) (by rw [← mul_add]; simpa using hab)
    simp only [s, Units.val_neg, neg_mul]; omega
  let f : (ZMod (p ^ n))ˣ → (Ω ≃ₐ[ℚ] Ω) → ℂ_[p] := fun r g => lg (φ r (ρ g A.cm))
  let f' : (ZMod (p ^ n))ˣ → (Ω ≃ₐ[ℚ] Ω) → ℂ_[p] := fun r g => lg (φ r (ρ' g A.cm))
  have hf : ∀ r, IsFiniteRankAdditiveMap (invCyclotomicCharacterMod p n Ω).ker (f r) := fun r => by simpa using Vh_inf_ker_log_apply_cm A hCH hLG hζ ha hlg hφ hρ r
  have hf' : ∀ r, IsFiniteRankAdditiveMap (U ⊓ (invCyclotomicCharacterMod p n Ω).ker) (f' r) := Vh_inf_ker_log_apply_cm A hCH hLG hζ ha hlg hφ hρ'
  have hop := (hf' 1).1
  obtain ⟨-, hm, k, -, hk⟩ := hρ
  obtain ⟨-, -, k', -, hk'⟩ := hρ'
  have hfm : ∀ r g h, f r (g * h) = f r g + f (r * unitsToZModPow n (cy p ℚ Ω g)) h := fun r g h => by
    simp only [f, hm g trivial h trivial]; exact log_apply_cm_cocycle A hCH hζ ha hlg hφ (hk g trivial) (hk h trivial) r
  have hsur : Function.Surjective (invCyclotomicCharacterMod p n Ω) := fun d => by
    have : Function.Surjective (unitsToZModPow (p := p) n) := IsLocalRing.surjective_units_map_of_local_ringHom _ (ZMod.ringHom_surjective _) (by
      have : Nontrivial (ZMod (p ^ n)) := ⟨a, 0, ha⟩
      exact IsLocalHom.of_surjective _ (ZMod.ringHom_surjective _))
    obtain ⟨v, hv⟩ := this d⁻¹
    obtain ⟨g, -, hg⟩ := P4 v
    exact ⟨g, by rw [invCyclotomicCharacterMod_apply, hg, hv, inv_inv]⟩
  obtain ⟨e, he⟩ := hO p Ω T _ (invCyclotomicCharacterMod p n Ω) f (fun r => s r) τ hT hsur hf (fun r g x hx => by
      have e1 := hfm (r * invCyclotomicCharacterMod p n Ω g) g (g⁻¹ * x * g)
      have e2 := hfm (r * invCyclotomicCharacterMod p n Ω g) x g
      rw [(mem_ker_invCyclotomicCharacterMod_iff x).1 hx, mul_one] at e2
      rw [show g * (g⁻¹ * x * g) = x * g by group, e2, invCyclotomicCharacterMod_apply, inv_mul_cancel_right] at e1
      rw [invCyclotomicCharacterMod_apply]
      linear_combination -e1)
    fun c hc => hW a b φ c ha hb hab hφ fun g hg => hc g ((mem_ker_invCyclotomicCharacterMod_iff_toZModPow g).2 hg)
  have hF' := isFiniteRankAdditiveMap_sum hop e f' hf' Finset.univ
  have key : ∀ (g : Ω ≃ₐ[ℚ] Ω) v y, IsPlaceOfEmbedding₃ (τ.comp g) v → A.ConjugateActionsAt U ρ ρ' v y → T (∑ t, e t • f' t) (τ.comp g) = s (unitsToZModPow n y * invCyclotomicCharacterMod p n Ω g) := by
    rintro g v y hv ⟨α, q, J, hα, hJ, hy⟩
    have hF := isFiniteRankAdditiveMap_sum hop e (fun t => f (unitsToZModPow n y * t)) (fun t => galoisSign_mono (hf _) hop inf_le_right) Finset.univ
    have h0 := (hT _ _ (smul_add_isFiniteRankAdditiveMap (-1) hF hF')).2.2.2.1 _ v J hv hJ fun x hx hx' => by
      have : ∀ t, f' t x = f (unitsToZModPow n y * t) x := fun t => by
        have e1 := log_apply_cm_cocycle A hCH hζ ha hlg hφ (hk' x hx'.1) hα t
        have e2 := log_apply_cm_cocycle A hCH hζ ha hlg hφ hα (hk x trivial) t
        rw [(mem_ker_invCyclotomicCharacterMod_iff x).1 hx'.2, mul_one, eq_mul_inv_iff_mul_eq.1 (hy x hx hx'.1), e2] at e1
        rw [mul_comm]
        simp only [f, f']
        linear_combination -e1
      simp [Finset.sum_apply, this]
    rw [(hT _ _ hF).1 (-1) _ hF', Pi.add_apply, Pi.smul_apply, he] at h0
    simp only [smul_eq_mul] at h0
    linear_combination h0
  have k1 := key 1 w u (by simpa using Ov_comp_inv_smul hτ 1) hu
  rw [map_one, mul_one] at k1
  suffices s (unitsToZModPow n u) = s (unitsToZModPow n u') by simpa [s] using this
  rcases hc with rfl | hc
  · have k2 := key 1 w u' (by simpa using Ov_comp_inv_smul hτ 1) (by simpa using hu')
    rw [map_one, mul_one, k1] at k2
    exact_mod_cast k2
  · have hint : ∀ τ', ∃ m : ℤ, T (∑ t, e t • f' t) τ' = m := fun τ' => by
      obtain ⟨g, rfl⟩ := P2 τ τ'
      obtain ⟨v, h1, h2, h3⟩ := P1 (τ.comp g)
      obtain ⟨y, hy⟩ := hV v h1 h2
      exact ⟨_, key g v y h3 hy⟩
    choose m hm using hint
    obtain ⟨l, hl⟩ := (hT _ _ hF').2.2.2.2 m hm
    have step : ∀ g : Ω ≃ₐ[ℚ] Ω, g • w = w → s (unitsToZModPow n u * invCyclotomicCharacterMod p n Ω g) + (1 - s (unitsToZModPow n u' * invCyclotomicCharacterMod p n Ω g)) = l := fun g hg => by
      have hg' : g⁻¹ • w = w := inv_smul_eq_iff.2 hg.symm
      have e1 := key g w u (hg' ▸ Ov_comp_inv_smul hτ g) hu
      have e2 := key (g * c) (c • w) u' (by have := Ov_comp_inv_smul hτ (g * c); rwa [mul_inv_rev, mul_smul, hg', inv_eq_self_of_complexConjugation hc] at this) hu'
      rw [hm, Int.cast_inj] at e1 e2
      rw [map_mul, invCyclotomicCharacterMod_eq_neg_one hc, mul_neg_one, mul_neg, hs] at e2
      rw [← e1, ← e2]
      exact hl _ c hc
    obtain ⟨g, hg, hg1⟩ := P4 (-1)
    have s1 := step 1 (one_smul _ _)
    have s2 := step g hg
    have : invCyclotomicCharacterMod p n Ω g = -1 := by
      rw [invCyclotomicCharacterMod_apply, hg1, inv_eq_iff_eq_inv, inv_neg, inv_one]
      exact Units.ext (by simp [unitsToZModPow])
    rw [this, mul_neg_one, mul_neg_one, hs, hs] at s2
    rw [map_one, mul_one, mul_one] at s1
    omega
end

theorem rational_galois_action_lemma_of_lemmas : ExistsGaloisFunctionEmbeddingMap → O2 → FreePairRootsOfUnityLemma → WeightReflectionIdentity → PadicLogExistenceAndContinuity → PlacesOfPadicEmbeddings → RationalGaloisActionLemma := by
  intro hAP hO hCH hWT hLG hPL p _ Ω _ _ _ P _ _ _ A U ρ ρ' hρ hW hρ' hV w c u u' hw hpw hc hu hu'
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have h := (hWT (p ^ n)).2 (unitsToZModPow n u * (unitsToZModPow n u')⁻¹) fun a b ha hb hab => by
    have := weight_unitsToZModPow_mul_eq A (a := ((unitsToZModPow n u')⁻¹).1 * a) (b := ((unitsToZModPow n u')⁻¹).1 * b) hAP hO hCH hWT hLG hPL hρ hW hρ' hV w c u u' hw hpw hc hu hu'
      (by simpa using ha) (by simpa using hb) (by rw [← mul_add]; simpa using hab)
    rwa [Units.mul_inv_cancel_left, Units.mul_inv_cancel_left, ← mul_assoc, ← mul_assoc, ← Units.val_mul] at this
  exact congrArg Units.val (mul_inv_eq_one.1 h)
end ProPGrothendieck.MeasureValuedCocycles
