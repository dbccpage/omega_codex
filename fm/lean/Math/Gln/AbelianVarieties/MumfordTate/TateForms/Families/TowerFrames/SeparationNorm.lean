import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.FaithfulAction
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.NaturalNormLowerBound
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.ValueNorms
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.RelationUniqueness
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {N : ℕ}

def towerValueTable (X : Tow Φ K N) {F : Type} [Field F] (φ : X.S →+* F) : Tab (g + g) Φ.ι g F :=
  fun m i α => φ ⟨_, X.fibreDerivative_mem m i α⟩

theorem towerValueTable_apply (X : Tow Φ K N) {F : Type} [Field F] (φ : X.S →+* F) (m i α) :
    towerValueTable X φ m i α = φ ⟨_, X.fibreDerivative_mem m i α⟩ := rfl

def levelMinor (Φ : Raw K₀ n g) (l : ℕ) (u : Fin (g + g) → ℤ) (j k : Φ.ι) : BaseFunction Φ :=
  dz Φ l u j 0 * dz Φ l 0 k 0 - dz Φ l u k 0 * dz Φ l 0 j 0

theorem exists_tower_thetaJet_eq_rootOfUnity_pow_mul (X : Tow Φ K N) (m m' : Fin (g + g) → ℤ) (h : ∀ s, (m s : ZMod N) = m' s) :
    ∃ e : ℕ, ∀ i α, (⟨_, X.fibreDerivative_mem m' i α⟩ : X.S) = ⟨_, X.rootOfUnity_mem₃⟩ ^ e * ⟨_, X.fibreDerivative_mem m i α⟩ := by
  obtain ⟨e, he⟩ := X.law 1 m' m (by rw [map_one, one_mulVec]; funext s; exact h s)
  exact ⟨e, fun i α => he i α⟩

theorem norm_map_tower_rootOfUnity (X : Tow Φ K N) (hN : N ≠ 0) {F : Type} [NormedField F] (hF : NatLow F) (φ : X.S →+* F) :
    ‖φ ⟨_, X.rootOfUnity_mem₃⟩‖ = 1 := by
  by_cases h : φ ⟨_, X.rootOfUnity_mem₃⟩ = 1
  · rw [h, norm_one]
  · exact (unitLow hF hN (by rw [← map_pow, X.zeta_pow₂ hN, map_one]) h).1

theorem inv_cube_le_norm_one_sub_rootOfUnity_pow (X : Tow Φ K N) (hN : N ≠ 0) {F : Type} [NormedField F] (hF : NatLow F) (φ : X.S →+* F) (b : ℕ)
    (hb : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ b ≠ 1) : ((N : ℝ) ^ 3)⁻¹ ≤ ‖1 - φ ⟨_, X.rootOfUnity_mem₃⟩ ^ b‖ := by
  obtain ⟨z, hz⟩ : ∃ z : X.S, z = ⟨_, X.rootOfUnity_mem₃⟩ ^ b := ⟨_, rfl⟩
  have hzN : z ^ N = 1 := by rw [hz, ← pow_mul, mul_comm, pow_mul, X.zeta_pow₂ hN, one_pow]
  have hconst : ∀ τ τ', (z : BaseFunction Φ) τ = (z : BaseFunction Φ) τ' := by
    intro τ τ'; rw [hz]; simp
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, (z : BaseFunction Φ) τ ≠ 1 := by
    by_contra hc
    push_neg at hc
    exact (hz ▸ hb) (Subtype.ext (funext fun τ => by simpa using hc τ))
  have hcN : ((z : BaseFunction Φ) τ₀) ^ N = 1 := by
    have := congrArg (fun f : X.S => (f : BaseFunction Φ) τ₀) hzN
    simpa using this
  have hgeo := geom_sum_mul ((z : BaseFunction Φ) τ₀) N
  rw [hcN, sub_self] at hgeo
  have hs0 := (mul_eq_zero.mp hgeo).resolve_right (sub_ne_zero.mpr hτ₀)
  have hsum : ∑ j ∈ Finset.range N, z ^ j = 0 := by
    apply Subtype.ext
    funext τ
    have : ((∑ j ∈ Finset.range N, z ^ j : X.S) : BaseFunction Φ) τ = ∑ j ∈ Finset.range N, ((z : BaseFunction Φ) τ) ^ j := by simp
    rw [this, hconst τ τ₀, hs0]
    simp
  have hφz : φ z ≠ 1 := by
    intro h1
    have h2 := congrArg φ hsum
    rw [map_sum, map_zero] at h2
    simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    have hpos := hF N hN
    rw [h2, norm_zero] at hpos
    exact absurd hpos (not_le.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))))
  have hpow : φ z ^ N = 1 := by rw [← map_pow, hzN, map_one]
  have := (unitLow hF hN hpow hφz).2
  rwa [hz, map_pow] at this

theorem norm_map_lower_bound_of_isIntegral {F : Type} [NormedField F] (φ₀ : RegK Φ K →+* F) (f : BaseFunction Φ) :
    ∃ c > (0 : ℝ), ∀ (S : Subring (BaseFunction Φ)) (hle : RegK Φ K ≤ S) (hf : f ∈ S), (∀ h ∈ S, IsIntegral (RegK Φ K) h) →
      ∀ ψ : S →+* F, ψ.comp (Subring.inclusion hle) = φ₀ → ψ ⟨f, hf⟩ ≠ 0 → c ≤ ‖ψ ⟨f, hf⟩‖ := by
  by_cases hi : IsIntegral (RegK Φ K) f
  · obtain ⟨P, hPm, hP⟩ := hi
    obtain ⟨c, hc, hroot⟩ := rootLow φ₀ P hPm
    refine ⟨c, hc, fun S hle hf _ ψ hψ hne => hroot _ ?_ hne⟩
    have h1 : P.eval₂ (Subring.inclusion hle) (⟨f, hf⟩ : S) = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P (Subring.inclusion hle) S.subtype ⟨f, hf⟩
      have hc' : S.subtype.comp (Subring.inclusion hle) = algebraMap (RegK Φ K) (BaseFunction Φ) := by ext; rfl
      rw [hc'] at this
      rw [ZeroMemClass.coe_zero]
      exact this.trans hP
    rw [← hψ, ← Polynomial.hom_eval₂, h1, map_zero]
  · exact ⟨1, one_pos, fun S hle hf hint _ _ _ => absurd (hint f hf) hi⟩

theorem exists_le_norm_towerValueTable_minor [Φ.InvertsTwo] {ν : ℕ} (hl : l ≠ 0) (hν : ν ≠ 0) (X : Tow Φ K (l ^ ν)) {F : Type} [NormedField F]
    (φ : X.S →+* F) (hF : NatLow F) (c₀ : ℝ)
    (hc₀ : ∀ (u : Fin (g + g) → Fin l) (j k : Φ.ι) (hf : levelMinor Φ l (fun s => ((u s : ℕ) : ℤ)) j k ∈ X.S),
      φ ⟨_, hf⟩ ≠ 0 → c₀ ≤ ‖φ ⟨_, hf⟩‖)
    (w : Fin (g + g) → ℤ) (hw : ∀ s, ((l ^ ν : ℕ) : ℤ) ∣ l * w s) (hw0 : ∃ s, ¬((l ^ ν : ℕ) : ℤ) ∣ w s) :
    ∃ j k, c₀ ≤ ‖towerValueTable X φ w j 0 * towerValueTable X φ 0 k 0 - towerValueTable X φ w k 0 * towerValueTable X φ 0 j 0‖ := by
  have hN : l ^ ν ≠ 0 := pow_ne_zero _ hl
  haveI : NeZero l := ⟨hl⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + 1 := ⟨ν - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hν)).symm⟩
  have hq : ∀ s, ((l ^ μ : ℕ) : ℤ) ∣ w s := fun s => by
    have := hw s
    rw [pow_succ, Nat.cast_mul, mul_comm ((l ^ μ : ℕ) : ℤ)] at this
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hl)).1 this
  choose q hq using hq
  let u₀ : Fin (g + g) → Fin l := fun s => ⟨(q s : ZMod l).val, ZMod.val_lt _⟩
  have hmod : ∀ s, (l : ℤ) ∣ q s - (((u₀ s : ℕ) : ℤ)) := fun s =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
      show ((((q s : ZMod l).val : ℕ) : ℤ) : ZMod l) = ((q s : ℤ) : ZMod l)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  have hcongr : ∀ s, ((((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) s : ZMod (l ^ (μ + 1))) = w s := by
    intro s
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
    have : w s - (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) s = ((l ^ μ : ℕ) : ℤ) * (q s - ((u₀ s : ℕ) : ℤ)) := by
      rw [hq s, Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [this, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left _ (hmod s)
  have hdz : dz Φ (l ^ (μ + 1)) (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) = dz Φ l (fun s => ((u₀ s : ℕ) : ℤ)) := by
    have := thetaJet_mul_level (Φ := Φ) (N := l) (pow_ne_zero μ hl) (fun s => ((u₀ s : ℕ) : ℤ))
    rw [← pow_succ] at this
    exact this
  have hdz0 : dz Φ (l ^ (μ + 1)) 0 = dz Φ l 0 := by
    have := thetaJet_mul_level (Φ := Φ) (N := l) (pow_ne_zero μ hl) (0 : Fin (g + g) → ℤ)
    rw [smul_zero, ← pow_succ] at this
    exact this
  have hex : ∃ j k, towerValueTable X φ (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) j 0 * towerValueTable X φ 0 k 0 -
      towerValueTable X φ (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) k 0 * towerValueTable X φ 0 j 0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨k, hk⟩ := ((X.sep F φ).2.2 0).1
    have hk' : towerValueTable X φ 0 k 0 ≠ 0 := hk
    have h0 := ((X.sep F φ).2.2 (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ))).2 0
      (towerValueTable X φ (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) k 0 / towerValueTable X φ 0 k 0) (fun j => by
        have h := hcon j k
        show towerValueTable X φ _ j 0 = _ * towerValueTable X φ 0 j 0
        rw [div_mul_eq_mul_div, eq_div_iff hk']
        linear_combination h)
    obtain ⟨s, hs⟩ := hw0
    apply hs
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hcongr s, h0 s]
    simp
  obtain ⟨j, k, hjk⟩ := hex
  have hfeq : levelMinor Φ l (fun s => ((u₀ s : ℕ) : ℤ)) j k =
      dz Φ (l ^ (μ + 1)) (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) j 0 * dz Φ (l ^ (μ + 1)) 0 k 0 -
      dz Φ (l ^ (μ + 1)) (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) k 0 * dz Φ (l ^ (μ + 1)) 0 j 0 := by
    rw [hdz, hdz0]
    rfl
  have hf : levelMinor Φ l (fun s => ((u₀ s : ℕ) : ℤ)) j k ∈ X.S := by
    rw [hfeq]
    exact X.S.sub_mem (X.S.mul_mem (X.fibreDerivative_mem _ _ _) (X.fibreDerivative_mem _ _ _)) (X.S.mul_mem (X.fibreDerivative_mem _ _ _) (X.fibreDerivative_mem _ _ _))
  have hφeq : φ ⟨_, hf⟩ = towerValueTable X φ (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) j 0 * towerValueTable X φ 0 k 0 -
      towerValueTable X φ (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) k 0 * towerValueTable X φ 0 j 0 := by
    simp only [towerValueTable_apply]
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    exact Subtype.ext hfeq
  obtain ⟨e, he⟩ := exists_tower_thetaJet_eq_rootOfUnity_pow_mul X _ w hcongr
  have hZw : ∀ i, towerValueTable X φ w i 0 =
      φ ⟨_, X.rootOfUnity_mem₃⟩ ^ e * towerValueTable X φ (((l ^ μ : ℕ) : ℤ) • fun s => ((u₀ s : ℕ) : ℤ)) i 0 := fun i => by
    simp only [towerValueTable_apply]
    rw [he i 0, map_mul, map_pow]
  refine ⟨j, k, ?_⟩
  have hmin : towerValueTable X φ w j 0 * towerValueTable X φ 0 k 0 - towerValueTable X φ w k 0 * towerValueTable X φ 0 j 0 =
      φ ⟨_, X.rootOfUnity_mem₃⟩ ^ e * φ ⟨_, hf⟩ := by
    rw [hZw j, hZw k, hφeq]
    ring
  rw [hmin, norm_mul, norm_pow, norm_map_tower_rootOfUnity X hN hF φ, one_pow, one_mul]
  exact hc₀ u₀ j k hf (by rw [hφeq]; exact hjk)

theorem sepNorm [Φ.InvertsTwo] (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hl : l ≠ 0) {F : Type} [NormedField F] (hF : NatLow F) (φ₀ : RegK Φ K →+* F) :
    ∃ C : ℕ, ∀ ν ≠ 0, ∀ (X : Tow Φ K (l ^ ν)) φ a, X.Over φ₀ φ → (∀ x, ‖φ (X.W a x)‖ ≤ 2 ^ (C * ν)) ∧
      ∀ σ, X.Fix (l * a) σ → ¬X.Fix a σ → ∃ x, (2 ^ (C * ν) : ℝ)⁻¹ ≤ ‖φ (X.W a x - σ.1 (X.W a x))‖ := by
  obtain ⟨c, hcR, hcRel⟩ := hR
  obtain ⟨c', hc'⟩ := TowerCoefficients.lift c (RegK Φ K) hcR
  choose cf hcf0 hcf using fun t : (Fin (g + g) → Fin l) × Φ.ι × Φ.ι =>
    norm_map_lower_bound_of_isIntegral (Φ := Φ) (K := K) φ₀ (levelMinor Φ l (fun s => ((t.1 s : ℕ) : ℤ)) t.2.1 t.2.2)
  have hne : (Finset.univ : Finset ((Fin (g + g) → Fin l) × Φ.ι × Φ.ι)).Nonempty :=
    ⟨(fun _ => ⟨0, Nat.pos_of_ne_zero hl⟩, Φ.o, Φ.o), Finset.mem_univ _⟩
  let c₀ := Finset.univ.inf' hne cf
  have hc₀ : 0 < c₀ := by
    show 0 < Finset.univ.inf' hne cf
    rw [Finset.lt_inf'_iff]
    exact fun t _ => hcf0 t
  have hc₀le : ∀ t, c₀ ≤ cf t := fun t => Finset.inf'_le (f := cf) (Finset.mem_univ t)
  obtain ⟨C₁, hC₁, hval⟩ := valNorm (n := g + g) (c'.map φ₀) c₀ hc₀
  obtain ⟨K₁, hK₁⟩ := pow_unbounded_of_one_lt C₁ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K₂, hK₂⟩ := pow_unbounded_of_one_lt (l : ℝ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨K₁ + 3 * K₂, fun ν hν X φ a hO => ?_⟩
  have hO' : φ.comp (Subring.inclusion X.le) = φ₀ := hO
  have hN : l ^ ν ≠ 0 := pow_ne_zero _ hl
  haveI : NeZero (l ^ ν) := ⟨hN⟩
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hN1 : (1 : ℝ) ≤ ((l ^ ν : ℕ) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
  have norms_le_uniformBound : C₁ * ((l ^ ν : ℕ) : ℝ) ^ 3 ≤ 2 ^ ((K₁ + 3 * K₂) * ν) := by
    have h1 : C₁ ≤ 2 ^ (K₁ * ν) :=
      hK₁.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right K₁ (Nat.pos_of_ne_zero hν)))
    have h2 : ((l ^ ν : ℕ) : ℝ) ^ 3 ≤ 2 ^ (3 * K₂ * ν) := by
      calc ((l ^ ν : ℕ) : ℝ) ^ 3 = ((l : ℝ) ^ ν) ^ 3 := by rw [Nat.cast_pow]
        _ ≤ (((2 : ℝ) ^ K₂) ^ ν) ^ 3 := by have := hK₂.le; gcongr
        _ = 2 ^ (3 * K₂ * ν) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    calc C₁ * ((l ^ ν : ℕ) : ℝ) ^ 3 ≤ 2 ^ (K₁ * ν) * 2 ^ (3 * K₂ * ν) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ ((K₁ + 3 * K₂) * ν) := by rw [← pow_add]; congr 1; ring
  have hδ : (2 ^ ((K₁ + 3 * K₂) * ν) : ℝ)⁻¹ ≤ (C₁ * ((l ^ ν : ℕ) : ℝ) ^ 3)⁻¹ := inv_anti₀ (by positivity) norms_le_uniformBound
  have hδ1 : (C₁ * ((l ^ ν : ℕ) : ℝ) ^ 3)⁻¹ ≤ C₁⁻¹ := by
    rw [mul_inv]; exact mul_le_of_le_one_right (inv_nonneg.2 hC₁pos.le) (inv_le_one_of_one_le₀ hN1)
  have hδ2 : (C₁ * ((l ^ ν : ℕ) : ℝ) ^ 3)⁻¹ ≤ (((l ^ ν : ℕ) : ℝ) ^ 3)⁻¹ := by
    rw [mul_inv]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hC₁)
  have hCb : C₁ ≤ 2 ^ ((K₁ + 3 * K₂) * ν) := le_trans (le_mul_of_one_le_right hC₁pos.le hN1) norms_le_uniformBound
  have hRel : Rel (c'.map φ₀) (l ^ ν) (towerValueTable X φ) := by
    have h1 : Rel (c'.map (Subring.inclusion X.le)) (l ^ ν) (fun m i α => (⟨_, X.fibreDerivative_mem m i α⟩ : X.S)) := by
      apply Rel.of_inj X.S.subtype Subtype.val_injective
      have : (c'.map (Subring.inclusion X.le)).map X.S.subtype = c := by rw [← hc']; rfl
      rw [this]
      exact hcRel _ hN
    have h2 := h1.map φ
    have : (c'.map (Subring.inclusion X.le)).map φ = c'.map φ₀ := by rw [← hO']; rfl
    rw [this] at h2
    exact h2
  have hPer : Per (l ^ ν) (φ ⟨_, X.rootOfUnity_mem₃⟩) (towerValueTable X φ) := by
    refine ⟨by rw [← map_pow, X.zeta_pow₂ hN, map_one], fun m m' h => ?_⟩
    obtain ⟨e, he⟩ := exists_tower_thetaJet_eq_rootOfUnity_pow_mul X m m' h
    exact ⟨e, fun i α => by rw [towerValueTable_apply, towerValueTable_apply, he i α, map_mul, map_pow]⟩
  have hnz : ∀ m, ∃ i, towerValueTable X φ m i 0 ≠ 0 := fun m => ((X.sep F φ).2.2 m).1
  obtain ⟨hup, hlow, hsep⟩ := hval (l ^ ν) (φ ⟨_, X.rootOfUnity_mem₃⟩) (towerValueTable X φ) hN hRel hPer hnz
  have hc₀X : ∀ (u : Fin (g + g) → Fin l) (j k : Φ.ι) (hf : levelMinor Φ l (fun s => ((u s : ℕ) : ℤ)) j k ∈ X.S),
      φ ⟨_, hf⟩ ≠ 0 → c₀ ≤ ‖φ ⟨_, hf⟩‖ :=
    fun u j k hf hne => (hc₀le (u, j, k)).trans (hcf (u, j, k) X.S X.le hf X.int φ hO' hne)
  refine ⟨fun x => ?_, fun σ hfix hnfix => ?_⟩
  · cases x with
    | none =>
      show ‖φ ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a)‖ ≤ _
      rw [map_pow, norm_pow, norm_map_tower_rootOfUnity X hN hF φ, one_pow]
      exact one_le_pow₀ (by norm_num)
    | some x =>
      show ‖towerValueTable X φ (fun s => (a * (x.1 s : ℕ) : ℤ)) x.2 0‖ ≤ _
      exact (hup _ _).trans hCb
  obtain ⟨x, hx⟩ : ∃ x, σ.1 (X.W a x) ≠ X.W a x := by
    by_contra h
    push_neg at h
    exact hnfix h
  cases x with
  | none =>
    refine ⟨none, ?_⟩
    have hσ : σ.1 (X.W a none) = ⟨_, X.rootOfUnity_mem₃⟩ ^ ((X.χ σ).val * a) := by
      show σ.1 ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a) = _
      rw [map_pow, X.character_rootOfUnity σ, ← pow_mul]
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hb : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a * ⟨_, X.rootOfUnity_mem₃⟩ ^ ((X.χ σ).val * a + M * a) =
        ⟨_, X.rootOfUnity_mem₃⟩ ^ ((X.χ σ).val * a) := by
      calc (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a * ⟨_, X.rootOfUnity_mem₃⟩ ^ ((X.χ σ).val * a + M * a)
          = ⟨_, X.rootOfUnity_mem₃⟩ ^ ((X.χ σ).val * a) * ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (l ^ ν)) ^ a := by
            rw [← pow_add, ← pow_mul, ← pow_add]; congr 1
            rw [show l ^ ν * a = M * a + a by rw [hM, Nat.succ_mul]]; ring
        _ = ⟨_, X.rootOfUnity_mem₃⟩ ^ ((X.χ σ).val * a) := by rw [X.zeta_pow₂ hN, one_pow, mul_one]
    have hb1 : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ ((X.χ σ).val * a + M * a) ≠ 1 := by
      intro h1
      apply hx
      rw [hσ, ← hb, h1, mul_one]
      rfl
    have key := inv_cube_le_norm_one_sub_rootOfUnity_pow X hN hF φ _ hb1
    have heq : φ (X.W a none - σ.1 (X.W a none)) =
        φ ⟨_, X.rootOfUnity_mem₃⟩ ^ a * (1 - φ ⟨_, X.rootOfUnity_mem₃⟩ ^ ((X.χ σ).val * a + M * a)) := by
      rw [hσ, ← hb]
      show φ ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a - _) = _
      rw [map_sub, map_mul, map_pow, map_pow]
      ring
    rw [heq, norm_mul, norm_pow, norm_map_tower_rootOfUnity X hN hF φ, one_pow, one_mul]
    exact hδ.trans (hδ2.trans key)
  | some x =>
    obtain ⟨u, i⟩ := x
    obtain ⟨v, hv⟩ : ∃ v : Fin (g + g) → ℤ, v = fun s => (a * (u s : ℕ) : ℤ) := ⟨_, rfl⟩
    have hW : ∀ j, X.W a (some (u, j)) = ⟨_, X.fibreDerivative_mem v j 0⟩ := fun j => by subst hv; rfl
    have hfun : (fun s => ((l * a : ℕ) : ℤ) * ((u s : ℕ) : ℤ)) = fun s => (l : ℤ) * v s := by
      subst hv; funext s; push_cast; ring
    have hWl : ∀ j, X.W (l * a) (some (u, j)) = ⟨_, X.fibreDerivative_mem (fun s => (l : ℤ) * v s) j 0⟩ := fun j => by
      apply Subtype.ext
      show dz Φ (l ^ ν) (fun s => ((l * a : ℕ) : ℤ) * ((u s : ℕ) : ℤ)) j 0 = dz Φ (l ^ ν) (fun s => (l : ℤ) * v s) j 0
      rw [hfun]
    obtain ⟨v', hv'⟩ : ∃ v' : Fin (g + g) → ℤ,
        (fun s => (v' s : ZMod (l ^ ν))) = X.r σ *ᵥ fun s => (v s : ZMod (l ^ ν)) :=
      ⟨fun s => ((X.r σ *ᵥ fun s => (v s : ZMod (l ^ ν))) s).val, by
        funext s; exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)⟩
    obtain ⟨e, he⟩ := X.law σ v v' hv'
    have hfr := X.fix_r hT σ (fun s => (l : ℤ) * v s) (fun j => by rw [← hWl j]; exact hfix (some (u, j)))
    have hl_w : ∀ s, ((l ^ ν : ℕ) : ℤ) ∣ (l : ℤ) * (v s - v' s) := by
      intro s
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 : (fun s => (((l : ℤ) * v s : ℤ) : ZMod (l ^ ν))) = (l : ZMod (l ^ ν)) • fun s => (v s : ZMod (l ^ ν)) := by
        funext s; simp
      rw [h1, mulVec_smul, ← hv'] at hfr
      have h2 := congrFun hfr s
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      push_cast
      rw [mul_sub, h2, sub_self]
    by_cases hcong : ∀ s, (v s : ZMod (l ^ ν)) = v' s
    · obtain ⟨e', he'⟩ := exists_tower_thetaJet_eq_rootOfUnity_pow_mul X v v' hcong
      have hσv : ∀ j, σ.1 ⟨_, X.fibreDerivative_mem v j 0⟩ = ⟨_, X.rootOfUnity_mem₃⟩ ^ (e + e') * ⟨_, X.fibreDerivative_mem v j 0⟩ := fun j => by
        rw [he j 0, he' j 0, ← mul_assoc, ← pow_add]
      have hb1 : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (e + e') ≠ 1 := by
        intro h1
        apply hx
        rw [hW i, hσv i, h1, one_mul]
      obtain ⟨i', hi'⟩ := hlow v
      refine ⟨some (u, i'), ?_⟩
      have heq : φ (⟨_, X.fibreDerivative_mem v i' 0⟩ - ⟨_, X.rootOfUnity_mem₃⟩ ^ (e + e') * ⟨_, X.fibreDerivative_mem v i' 0⟩) =
          (1 - φ ⟨_, X.rootOfUnity_mem₃⟩ ^ (e + e')) * towerValueTable X φ v i' 0 := by
        rw [map_sub, map_mul, map_pow, towerValueTable_apply]
        ring
      rw [hW i', hσv i', heq, norm_mul]
      have key := inv_cube_le_norm_one_sub_rootOfUnity_pow X hN hF φ _ hb1
      calc (2 ^ ((K₁ + 3 * K₂) * ν) : ℝ)⁻¹ ≤ (C₁ * ((l ^ ν : ℕ) : ℝ) ^ 3)⁻¹ := hδ
        _ = (((l ^ ν : ℕ) : ℝ) ^ 3)⁻¹ * C₁⁻¹ := by rw [mul_inv, mul_comm]
        _ ≤ ‖1 - φ ⟨_, X.rootOfUnity_mem₃⟩ ^ (e + e')‖ * ‖towerValueTable X φ v i' 0‖ :=
          mul_le_mul key hi' (by positivity) (norm_nonneg _)
    · push_neg at hcong
      obtain ⟨s₀, hs₀⟩ := hcong
      have hmin := exists_le_norm_towerValueTable_minor hl hν X φ hF c₀ hc₀X (v - v') (fun s => hl_w s) ⟨s₀, fun h => hs₀
        ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by rw [← neg_sub]; exact dvd_neg.2 h))⟩
      obtain ⟨i', hi'⟩ := hsep v v' (φ ⟨_, X.rootOfUnity_mem₃⟩ ^ e) (by rw [norm_pow, norm_map_tower_rootOfUnity X hN hF φ, one_pow]) hmin
      refine ⟨some (u, i'), ?_⟩
      rw [hW i', he i' 0, map_sub, map_mul, map_pow]
      exact hδ.trans (hδ1.trans hi')

end MumfordTateTateForms.LG
