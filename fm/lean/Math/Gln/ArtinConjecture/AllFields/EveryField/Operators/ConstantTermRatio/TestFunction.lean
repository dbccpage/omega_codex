import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.FarValues
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.Main
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ConstantTermLift.BigCell
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  {ι : Λ →+* ℂ_[p]} {w : Emb p K → ℤ} {ϰ ϰ' : (Z2 p)ˣ →* Λˣ} {j : ℕ}

def par (N j : ℕ) [NeZero N] : Weight N where
  __ := triv N
  wt i := -(i : ℕ) - j
  anti _ _ h := sub_lt_sub_right ((triv N).anti h) _
  low := 1 - N - j
  isLeast := ⟨(triv N).isLeast.1.imp fun _ => congrArg (· - (j : ℤ)), by rintro _ ⟨i, rfl⟩; have := i.2; dsimp only; omega⟩
  highestWeightEq i := by dsimp only [triv]; omega

instance : Unique (par N j).d := inferInstanceAs (Unique Unit)

variable (ι ϰ) in
def chr : (Z2 p)ˣ →* ℂ_[p]ˣ := (Units.map ι.toMonoidHom).comp ϰ

variable (ι) in
theorem finOrder (h : IsLocallyConstant ϰ) : IsOfFinOrder (chr ι ϰ) := by
  have : Finite (chr ι ϰ).range := (h.comp (Units.map ι.toMonoidHom)).range_finite
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (chr ι ϰ).range, Nat.card_pos, MonoidHom.ext fun z =>
    congrArg Subtype.val (pow_card_eq_one' (x := (chr ι ϰ).rangeRestrict z))⟩

theorem inc_cyc {u : K} (h : ‖u‖ = 1) : inc (toUnramifiedQuadraticIntegers (cyc u ^ j)) = (∏ σ, embIn ℂ_[p] σ u) ^ j := by
  have := An.ClassicalWeights.inc_cycPow h 1
  rw [An.cycPow, zpow_one] at this
  rw [map_pow, map_pow, this]; rfl

theorem ur_eq_one_of_norm_eq_one {u : Kˣ} (h : ‖u.val‖ = 1) : (ur j u).val = 1 := by
  have : 1 * (algHom (fun _ => -j) u).val * ur j u = 1 / _ := lower_apply (χ := 1) j u
  rwa [inc_cyc h, one_mul, one_div, ← zpow_natCast, ← _root_.zpow_neg, ← Finset.prod_zpow, ← algHom_apply fun _ => -j, mul_right_eq_self₀, or_iff_left (Units.ne_zero _)] at this

variable {F s}

theorem far_pos {𝒱 : Weight N} (low : 𝒱.low = 1 - N - j) (pos : ∀ i, (N + j : ℤ) ≤ w (F.emb (s, i))) : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, F.PosOn s 𝒱 y.1.χ :=
  (farTwistsOfWeight_spec 𝔈 S w).mono fun y h => ⟨h.2.1, fun i => by have := pos i; rw [h.2.2]; omega⟩

theorem gives_of (hι : IsEmb ι) (sm : IsLocallyConstant ϰ) {𝒱 : Weight N} [Unique 𝒱.d] (poly : 𝒱.poly = 1) (low : 𝒱.low = 1 - N - j) (V : Vectors F 𝒱) {l}
    (hl : ∀ f, An.ClassicalWeights.HasNebentypus₂ F 𝒱 ϰ f → ∀ α, l * mu F s S Λ (algebraMap Λ _ ∘ f.1) α = V.a S Λ s f α) (pos : ∀ i, (N + j : ℤ) ≤ w (F.emb (s, i)))
    {f : GL (Fin N) K → Λ} (h : HasNebentypus₃ F ϰ f) : Gives F s S ι w j l (fun x => (V.u s (chr ι ϰ) x.n x.χ)⁻¹) f := h.gives hι pos fun f h su => by
  have sh : 𝒱.shift = -j := by rw [Weight.shift]; omega
  let Φ (k) : 𝒱.End K ℂ_[p] := ι (f k) • 1
  have cc : IsCc Φ := cc_comp h.1 (fun x => ι x • (1 : 𝒱.End K ℂ_[p])) (by simp)
  have nb (z k) : ι (ϰ z) • Φ (cen N F z * k) = Φ k := by simp only [Φ, smul_smul, ← map_mul, h.2]
  have e (k : GL (Fin N) K) : ι (cyclotomicPowChar K Λ j k.det * f k) = coef 𝒱 Φ k := by
    rw [coef, smul_one_mul, trace_smul, map_mul, mul_comm, smul_eq_mul]
    by_cases z : f k = 0
    · simp [z]
    rw [trace, Fintype.sum_unique]
    refine congrArg _ (((hι.z2 _).trans (inc_cyc (su z).2)).trans (.trans ?_ (An.ClassicalWeights.V_apply 𝒱 k⁻¹ _ _).symm))
    rw [sh, map_inv, Units.val_inv_eq_inv_val, _root_.inv_zpow', neg_neg, zpow_natCast, map_pow]
    simp [Weight.ρ, poly, An.ClassicalWeights.Nm_eq_prod_embIn]
  let φ : lat K Λ 𝒱 := ⟨fun k => cyclotomicPowChar K Λ j k.det * f k, mem_lat (ι := ι) (hι := hι.inj) (hz := hι.z2) (hf := fun k n => su (right_ne_zero_of_mul n))
    (c := fun _ : Unit => 1) (hΦ := fun _ => cc.1) (e := fun k _ => (e k).trans (by simp))⟩
  have eq : (fun α => l * mv F s S j f α) = V.a S Λ s φ := by
    rw [mv_eq]
    refine funext (hl φ (An.ClassicalWeights.hasNebentypus_iff.2 fun z k => hι.inj ?_))
    rw [map_mul ι _ (φ.1 _), map_mul, hι.z2, e, e, mul_assoc, An.ClassicalWeights.coef_cen, coef, coef, ← nb z k, smul_mul_assoc (ι (ϰ z)), trace_smul]; rfl
  rw [Gives, eq]
  refine ⟨(V.isVectors S Λ).null s φ, ?_⟩
  have v := (V.isVectors S Λ).value s φ ℂ_[p] ι hι.pt hι.z2 (chr ι ϰ) Unit 1 (fun _ => Φ) (fun _ => cc) (fun _ => nb) fun k => (e k).trans (by simp)
  filter_upwards [v.filter_mono (f₁ := farTwistsOfWeight 𝔈 S w) inf_le_left, far_pos S low pos, of_far (V.isScalars.ne_zero s _ (finOrder ι sm))] with y v ps ne α
  rw [eq_inv_mul_iff_mul_eq₀ (ne ps), ← smul_eq_mul, ← v ps, Fintype.sum_unique, Pi.one_apply, smul_eq_mul, mul_one, tf, Fintype.sum_unique, Fintype.sum_unique,
    Model.tM, tv, (alg_lower ps.1 j).2, sh, poly]
  have (g : GL (Fin N) K) : ι (f g) / Loc.sm (lower j y.1.χ) g.det = ι (f g) / Loc.sm y.1.χ g.det := by
    by_cases z : f g = 0
    · simp [z]
    · rw [sm_lower_eq_mul_ur ps.1, ur_eq_one_of_norm_eq_one (su z).2, mul_one]
  simp [this, Φ, sub_eq_add_neg]

variable (F N j) in
def parallelVectors : Vectors F (par N j) := (nonempty_vectors Fact.out F _).some

variable (F N j) in
theorem exists_gives (hι : IsEmb ι) (sm : IsLocallyConstant ϰ) (s) : ∃ l, IsUnit l ∧ ∀ w : Emb p K → ℤ, (∀ i, (N + j : ℤ) ≤ w (F.emb (s, i))) →
    ∀ f : GL (Fin N) K → Λ, HasNebentypus₃ F ϰ f → Gives F s S ι w j l (fun x => ((parallelVectors F N j).u s (chr ι ϰ) x.n x.χ)⁻¹) f := by
  have := hι.inj.isDomain ι
  have := ι.charZero
  exact (An.ClassicalWeights.exists_unit s S (parallelVectors F N j) ϰ).imp fun l => .imp_right fun h w pos f => gives_of S hι sm rfl rfl _ h pos

variable (F a b) in
include F in
theorem size_add (χ : Kˣ →ₜ* ℂ_[p]ˣ) : size (par (a + b) 0) χ = size (par a 0) χ + size (par b a) χ := by
  have d : 2 ∣ ∑ σ, (par a 0).doubledWeightSize (integerWeights χ σ) := by
    simp only [← F.emb.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Weight.doubledWeightSize, ← Finset.sum_add_distrib]
    exact Finset.dvd_sum fun _ _ => Finset.dvd_sum fun _ _ => by omega
  rw [size, size, size, ← Int.add_ediv_of_dvd_left d, ← Finset.sum_add_distrib]
  refine congrArg (· / 2) (Fintype.sum_congr _ _ fun σ => (Fin.sum_univ_add _).trans (congrArg _ (Fintype.sum_congr _ _ fun i => ?_)))
  simp only [par, Fin.val_natAdd]; omega

variable (F N) in
theorem exists_hasNebentypus_isUnit (sm : IsLocallyConstant ϰ) : ∃ f : GL (Fin N) K → Λ, HasNebentypus₃ F ϰ f ∧ support f ⊆ cpt K N ∧ ∀ j s, ∃ α, IsUnit (mv F s S j f α) := by
  obtain ⟨pr, c, e⟩ := GroupRingFactorisation.exists_continuous_center_equivariant (F := F) (N := N)
  have cc := GroupRingFactorisation.cc_ind ((sm.comp_continuous c).inv.comp Units.val)
  refine ⟨_, ⟨cc, fun z g => by simp [Set.indicator, GroupRingFactorisation.cen_mul_mem, e, mul_comm z]⟩, Set.support_indicator_subset, fun j s => ?_⟩
  rw [mv_eq]
  exact mu_unit F s S Λ (isCont_cyclotomicPowChar_mul cc j) (fun k n => Set.support_indicator_subset (right_ne_zero_of_mul n)) (g := 1) (by simp [RationalInterpolation.one_mem_cpt])

open ArtinAllFieldsProofs.BigCellConstantTerm in
theorem exists_big {f₁ : GL (Fin a) K → Λ} {f₂ : GL (Fin b) K → Λ} (h₁ : HasNebentypus₃ F ϰ f₁) (h₂ : HasNebentypus₃ F ϰ' f₂) (s₁ : support f₁ ⊆ cpt K a) (s₂ : support f₂ ⊆ cpt K b) :
    ∃ f, HasNebentypus₃ F (ϰ * ϰ') f ∧ RadInv f ∧ (∀ l, parabolicConstantTerm f l = f₁ l.1 * f₂ l.2) ∧ ∀ g, f g ≠ 0 → ‖g.det.val‖ = 1 := by
  let φ (l : GL (Fin a) K × GL (Fin b) K) := f₁ l.1 * f₂ l.2
  have su (l) (n : φ l ≠ 0) : l ∈ cpt K a ×ˢ cpt K b := ⟨s₁ (left_ne_zero_of_mul n), s₂ (right_ne_zero_of_mul n)⟩
  have val {x n} (hx : x ∈ radInt K a b) (hn : n ∈ radInt K b a) (l) : bigFn φ (rad x * levi l * lowerRadical n) = φ l := by
    have u₁ := isUnits_det_units l.1
    have u₂ := isUnits_det_units l.2
    simp only [bigFn, bA, bB, bC, bD, blk_symm_phi, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
      mul_nonsing_inv_cancel_right _ _ u₂, nonsing_inv_mul_cancel_left _ _ u₂]
    rw [if_pos ⟨u₂, hx, hn⟩, Matrix.mul_assoc, add_sub_cancel_right, fL, if_pos ⟨u₁, u₂⟩, toGeneralLinear_coe, toGeneralLinear_coe]
  have nb (z g) (ne : bigFn φ g ≠ 0) : (ϰ * ϰ') z * bigFn φ (cen _ F z * g) = bigFn φ g := by
    obtain ⟨⟨x, l, n⟩, ⟨hx, -, hn⟩, rfl⟩ := support_bigFn φ g ne
    have : cen (a + b) F z = levi (cen a F z, cen b F z) := Units.ext <| by
      show _ = tri (Units.val _, Units.val _) 0
      simp only [GroupRingFactorisation.coe_cen]
      rw [← tri_one, tri, ← map_smul, fromBlocks_smul, smul_zero, smul_zero]; rfl
    dsimp only at hx hn ⊢
    rw [← Vec.OverconvergentVectorExistence.conj_cen, this, ← map_mul, val hx hn, val hx hn]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ _ (h₁.2 z l.1) (h₂.2 z l.2))
  refine ⟨bigFn φ, ⟨isCc_bigFn φ ⟨(h₁.1.1.comp_continuous continuous_fst).mul (h₂.1.1.comp_continuous continuous_snd),
    .of_support_subset_isCompact (RationalInterpolation.isCompact_cpt.prod RationalInterpolation.isCompact_cpt) su⟩, fun z g => ?_⟩, radInv_bigFn φ, cosetSum_bigFn φ, fun g ne => ?_⟩
  · refine (eq_or_ne _ 0).elim (fun o : bigFn φ g = 0 => ?_) (nb z g)
    rw [o, Units.mul_right_eq_zero]
    by_contra ne
    exact ne (by rw [← nb z⁻¹ _ ne, map_inv (cen _ F), inv_mul_cancel_left, o, mul_zero])
  obtain ⟨⟨x, l, n⟩, ⟨hx, -, hn⟩, rfl⟩ := support_bigFn φ g ne
  have m := su l (val hx hn l ▸ ne)
  have : (rad x * levi l * lowerRadical n).det.val = l.1.det.val * l.2.det.val := show (tri 1 x * tri (l.1.val, l.2.val) 0 * blk (fromBlocks 1 0 n 1)).det = _ by simp [det_tri, blk]
  rw [this, norm_mul, m.1.2, m.2.2, one_mul]

end ArtinAllFields.EF.Op.ConstantTermRatio
