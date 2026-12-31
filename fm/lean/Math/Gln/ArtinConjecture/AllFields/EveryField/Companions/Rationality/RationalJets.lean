import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.Holomorphy
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.RationalRatios
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

namespace RationalJets
open PowerSeries
open ArtinSoluble.C.Rec (CompletedUnramifiedField)

section
variable {F : Type} [NormedField F] {q : F} {A U : F⟦X⟧} {a u : ℕ → F}

def HasValuesAtHighPowers (q : F) (A : F⟦X⟧) (a : ℕ → F) : Prop := ∀ᶠ n in atTop, HasSum (fun k => (q ^ n) ^ k * A.coeff k) (a n)

theorem HasValuesAtHighPowers.sub (h : HasValuesAtHighPowers q A a) (k : HasValuesAtHighPowers q U u) (c : F) : HasValuesAtHighPowers q (A - .C c * U) fun n => a n - c * u n := by
  filter_upwards [h, k] with n h k
  simpa [mul_sub, mul_left_comm] using h.sub (k.mul_left c)

theorem HasValuesAtHighPowers.div (q0 : q ≠ 0) {r : ℕ} (h : HasValuesAtHighPowers q (X ^ r * A) a) : HasValuesAtHighPowers q A fun n => a n / (q ^ n) ^ r := by
  filter_upwards [h] with n h
  have := ((hasSum_nat_add_iff' r).2 h).div_const ((q ^ n) ^ r)
  rw [Finset.sum_eq_zero fun i hi => by simp [coeff_X_pow_mul', Finset.mem_range.1 hi |>.not_ge], sub_zero] at this
  refine this.congr_fun fun k => ?_
  rw [coeff_X_pow_mul, pow_add]; field_simp

variable [CompleteSpace F] (q0 : q ≠ 0) (q1 : ‖q‖ < 1)
include q1

theorem HasValuesAtHighPowers.lim (h : HasValuesAtHighPowers q A a) : Tendsto a atTop (𝓝 (A.coeff 0)) := by
  obtain ⟨n₀, h0⟩ := h.exists
  obtain ⟨B, hB⟩ := h0.summable.tendsto_atTop_zero.norm.bddAbove_range
  have := tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one (norm_nonneg q) q1).mul_right B)
    (fun k => ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one q1).pow k).mul_const (A.coeff k)) (by
      filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn k
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB ⟨k, rfl⟩) (by positivity))
      simp only [norm_mul, norm_pow]
      rw [← mul_assoc, ← mul_pow, ← pow_succ']
      have := pow_le_pow_of_le_one (norm_nonneg q) q1.le hn
      gcongr ?_ ^ k * _)
  rw [tsum_eq_single 0 fun k hk => by simp [hk], pow_zero, one_mul] at this
  exact this.congr' (h.mono fun n h => h.tsum_eq)

include q0
theorem HasValuesAtHighPowers.mem {Z : Set F} (cl : IsClosed Z) (hZ : ∀ x ∈ Z, ∀ y ∈ Z, ∀ n : ℕ, (x - y) / q ^ n ∈ Z) (hu : HasValuesAtHighPowers q U u) (ne : U.coeff 0 ≠ 0) (k : ℕ) :
    ∀ {A a}, HasValuesAtHighPowers q (U * A) a → (∀ᶠ n in atTop, a n / u n ∈ Z) → A.coeff k ∈ Z := by
  have base {A a} (h : HasValuesAtHighPowers q (U * A) a) (e : ∀ᶠ n in atTop, a n / u n ∈ Z) : A.coeff 0 ∈ Z := by
    have := cl.mem_of_tendsto ((h.lim q1).div (hu.lim q1) ne) e
    rwa [show (U * A).coeff 0 = U.coeff 0 * A.coeff 0 by simp, mul_div_cancel_left₀ _ ne] at this
  induction k with
  | zero => exact base
  | succ k ih =>
    intro A a h e
    have h' := h.sub hu (A.coeff 0)
    rw [show U * A - .C (A.coeff 0) * U = X ^ 1 * (U * .mk fun i => A.coeff (i + 1)) by
      rw [coeff_zero_eq_constantCoeff_apply]; linear_combination U * eq_X_mul_shift_add_const A] at h'
    simpa using ih (h'.div q0) (by
      filter_upwards [e, (hu.lim q1).eventually_ne ne] with n e' n0
      convert hZ _ e' _ (base h e) n using 1
      field_simp)

theorem HasValuesAtHighPowers.unique (h : HasValuesAtHighPowers q A a) (k : HasValuesAtHighPowers q U a) : A = U := sub_eq_zero.1 <| PowerSeries.ext fun i =>
  HasValuesAtHighPowers.mem q0 q1 (Z := {0}) (U := 1) (u := fun _ => 1) isClosed_singleton (by simp)
    (.of_forall fun n => by convert hasSum_ite_eq 0 (1 : F) using 2 with k; by_cases h : k = 0 <;> simp [h, coeff_one]) (by simp) i
    (a := 0) (by simpa [Pi.zero_def] using h.sub k 1) (by simp)
end

theorem null_mul {J : Type} (Ω : ℂ_[p]⟦X⟧) {A : J → ℂ_[p]⟦X⟧} (h : ∀ k, Tendsto (fun α => (A α).coeff k) cofinite (𝓝 0)) (k) :
    Tendsto (fun α => (Ω * A α).coeff k) cofinite (𝓝 0) := by
  simpa [coeff_mul] using tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal k) fun x _ => (h x.2).const_mul (Ω.coeff x.1)

variable (C) in
theorem p_ne : (p : C) ≠ 0 := by
  rw [← map_natCast (algebraMap ℂ_[p] C), map_ne_zero]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
variable (C) in
theorem p_lt : ‖(p : C)‖ < 1 := by
  rw [← map_natCast (algebraMap ℂ_[p] C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem div_mem {x y : ℂ_[p]} (h : x ∈ CompletedUnramifiedField p K) (k : y ∈ CompletedUnramifiedField p K) : x / y ∈ CompletedUnramifiedField p K := mul_mem h (ArtinSoluble.C.Rec.LF.inv_mem_Wf k)

open ArtinAllFieldsProofs.TorusCharacters in
theorem exists_rat (γ : Path 𝒯 t C m) : ∃ γ₀ : Path 𝒯 t (cp p) m, γ₀.toDir = γ.toDir ∧ ∀ g, (γ₀.χ g).1 ∈ CompletedUnramifiedField p K := by
  obtain ⟨φ, -, h1, h2, -, h3⟩ := exists_model (K := K)
  obtain ⟨l, hl⟩ := h3 _ 𝒯.π
  let ψ := (ContinuousMonoidHom.snd _ _).comp φ
  have val (u : Kˣ) : (L.Loc.algHom m u : ℂ_[p]) = ∏ σ : Emb p K, algebraMap (PadicAlgCl p) ℂ_[p] (σ u) ^ m σ := L.Loc.algHom_apply m u
  have mo (u : Kˣ) : (L.Loc.algHom m u : ℂ_[p]) = algebraMap _ _ (Blk.mono m u) := by simp only [val, Blk.mono, map_prod, map_zpow₀]
  have key {u v : Kˣ} (hu : ‖(u : K)‖ = 1) (hv : ‖(v : K)‖ = 1) (e : 𝒯.S.π u = 𝒯.S.π v) : L.Loc.algHom m u = L.Loc.algHom m v := Units.ext <| by
    rw [mo, mo, (algebraMap (PadicAlgCl p) C).injective ((γ.centre u hu).symm.trans ((congrArg (fun g => (γ.χ g : C)) e).trans (γ.centre v hv)))]
  obtain ⟨χ, hχ⟩ := exists_liftₜ (𝒯 := 𝒯) ((L.Loc.algHom m).comp ((Vec.CoefficientExtension₂.incl K).comp ψ)) fun g h =>
    (key (v := 1) (Pow.norm_of_sub_one (ψ g).2) (by simp) (((𝒯.S.π.comp (Vec.CoefficientExtension₂.incl K)).toMonoidHom.isOfFinOrder
      (finOrder_of_kill (ψ g) fun l => h (l.comp ψ))).eq_one'.trans (map_one _).symm)).trans (map_one _)
  refine ⟨⟨γ.toDir, χ, fun u hu => Eq.trans (congrArg Units.val ?_) (mo u)⟩, rfl, fun g => ?_⟩
  · show χ (𝒯.S.π u) = _
    rw [pi_unit, hχ]
    refine key (Pow.norm_of_sub_one (ψ _).2) hu ?_
    rw [pi_unit, pi_unit, hl, hl]
    exact congrArg l ((h1 (ψ _)).trans (Prod.ext (h2 u _ (artin_eq_mk_art u) hu).1.symm rfl))
  · obtain ⟨s, rfl⟩ := 𝒯.onto g
    show (χ (𝒯.π s)).1 ∈ _
    rw [hχ]
    refine (val _).symm ▸ prod_mem fun σ _ => ?_
    have e := ArtinSoluble.C.Rec.LF.emb_mem_Wf ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp σ) ((ψ s).1 : K)
    obtain ⟨n, k | k⟩ := (m σ).eq_nat_or_neg <;> simp only [k, zpow_neg, zpow_natCast]
    exacts [pow_mem e n, ArtinSoluble.C.Rec.LF.inv_mem_Wf (pow_mem e n)]

theorem ev_jet (γ : Path 𝒯 t C m) {f : Chars 𝒯.G C → C} (h : An.HolOn (𝒯.hyp t C m) f) : HasValuesAtHighPowers (p : C) (γ.jet f) fun n => f (γ.pt (p ^ n)) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (p_lt C)).eventually (γ.hasSum_jet h)

variable (γ₀ : Path 𝒯 t (cp p) m) {f : GL (Fin N) K → Z2 p}

theorem pt_rat (rat : ∀ g, (γ₀.χ g).1 ∈ CompletedUnramifiedField p K) : ∀ᶠ n : ℕ in atTop, ∀ g, (γ₀.pt (p ^ n) g).1 ∈ CompletedUnramifiedIntegers p K := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_norm_lt_one (p_lt (cp p))).eventually (ArtinAllFieldsProofs.CurveJets.expChar_smul_directionLog_mem_ball γ₀ one_pos)] with n h g
  have lg : P.padicLogarithm (γ₀.κ g).1 ∈ CompletedUnramifiedField p K := ArtinSoluble.C.Rec.LF.isClosed_Wf.mem_of_tendsto (HasLog.of_compact p γ₀.κ g).tendsto_padicLog
    (.of_forall fun _ => div_mem (sub_mem (pow_mem (γ₀.mem g).1 _) (one_mem _)) (natCast_mem _ _))
  refine ⟨(CompletedUnramifiedField p K).mul_mem (rat g) (ArtinSoluble.C.Rec.LF.isClosed_Wf.mem_of_tendsto (HasLog.hasSum_exp_padicLog (C := ℂ_[p]) (h.2 g).1)
    (.of_forall fun s => (CompletedUnramifiedField p K).sum_mem fun i _ => div_mem (pow_mem ?_ _) (natCast_mem _ _))), (HasLog.of_compact p (γ₀.pt (p ^ n)) g).norm_eq.le⟩
  exact (congrArg (· ∈ CompletedUnramifiedField p K) (h.2 g).2).mpr ((CompletedUnramifiedField p K).mul_mem (pow_mem (natCast_mem _ _) _) lg)

theorem det_eq (h : f ∈ Vec.lat K (Z2 p) 𝒱) {x : GL (Fin N) K} (k : ‖(x.det : K)‖ ≠ 1) : f x = 0 := by
  refine Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := Z2 p) (φ := fun _ => Z2 p) x)).2 ?_ h
  rintro _ ⟨g, hg, rfl⟩
  by_contra ne
  exact k (show x ∈ Vec.cpt K N from hg.1 (by simpa using ne)).2

theorem jet_map (γ : Path 𝒯 t C m) (e : γ.toDir = γ₀.toDir) (h : IsRow M t m 𝒱 f) (α) :
    γ.jet (vec M t f α) = PowerSeries.map (algebraMap ℂ_[p] C) (γ₀.jet (vec M t f α)) := by
  refine (ev_jet γ (h.hol α)).unique (p_ne C) (p_lt C) ?_
  have T (C : CompleteFieldOverPadicComplex p) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (p_lt C)
  filter_upwards [ev_jet γ₀ (h.hol α), (T _).eventually (ArtinAllFieldsProofs.CurveJets.expChar_smul_directionLog_mem_ball γ₀ one_pos), (T _).eventually (ArtinAllFieldsProofs.CurveJets.expChar_smul_directionLog_mem_ball γ one_pos),
    (T _).eventually γ₀.pt_mem] with n s a b mem
  obtain ⟨k, c, un⟩ := h.under_at mem
  have ex (g) : (An.expChar ((p : C) ^ n • ArtinAllFieldsProofs.CurveJets.lg γ) g : C) = algebraMap ℂ_[p] C (An.expChar ((p : cp p) ^ n • ArtinAllFieldsProofs.CurveJets.lg γ₀) g).1 := by
    letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
    refine HasLog.eq_of_padicLog_eq (b.2 g).1 (by rw [← map_one (algebraMap ℂ_[p] C), ← map_sub, norm_algebraMap']; exact (a.2 g).1) ?_
    rw [(HasLog.of_compact p (A := ℂ_[p]) _ g).padicLog_map (algebraMap ℂ_[p] C) (continuous_algebraMap _ _), (b.2 g).2]
    refine Eq.trans ?_ (congrArg (algebraMap ℂ_[p] C) (a.2 g).2).symm
    simp [ArtinAllFieldsProofs.CurveJets.lg, e]
  have qu : quo f (γ.pt (p ^ n)) = algebraMapCLM ℂ_[p] C ∘ quo f (γ₀.pt (p ^ n)) := funext fun x => by
    by_cases k : ‖(x.det : K)‖ = 1
    · have : (γ.pt (p ^ n) (𝒯.S.π x.det) : C) = algebraMap ℂ_[p] C (γ₀.pt (p ^ n) (𝒯.S.π x.det)).1 :=
        (congrArg₂ (· * ·) ((γ.centre _ k).trans ((IsScalarTower.algebraMap_apply _ ℂ_[p] C _).trans (congrArg _ (γ₀.centre _ k).symm))) (ex _)).trans (map_mul _ _ _).symm
      simp [quo, this]
    · simp [quo, det_eq h.mem k]
  have v : vec M t f α (γ.pt (p ^ n)) = algebraMapCLM ℂ_[p] C (vec M t f α (γ₀.pt (p ^ n))) := by rw [vec, qu]; exact An.tt_map M un _ α
  rw [v]
  simpa using (algebraMapCLM ℂ_[p] C).hasSum s

theorem jet_null (h : IsRow M t m 𝒱 f) (k) : Tendsto (fun α => (γ₀.jet (vec M t f α)).coeff k) cofinite (𝓝 0) := by
  obtain ⟨U, le, a, c, hc⟩ := γ₀.jet_le (A := cp p)
  obtain ⟨b, b0, hb⟩ := h.null le a
  exact squeeze_zero_norm (fun α => hc _ (b α) (h.hol α U le a) (hb · · α) k) (by simpa using b0.mul_const (c ^ k))

theorem exists_unit {J : Type} {A : J → ℂ_[p]⟦X⟧} {a : J → ℕ → ℂ_[p]} (h : ∀ i, HasValuesAtHighPowers (p : ℂ_[p]) (A i) (a i)) (r : ∀ i j, ∀ᶠ n in atTop, a i n / a j n ∈ CompletedUnramifiedField p K) :
    ∃ Ω : ℂ_[p]⟦X⟧, IsUnit Ω ∧ ∀ i k, (Ω * A i).coeff k ∈ CompletedUnramifiedField p K := by
  by_cases z : ∀ i, A i = 0
  · exact ⟨1, isUnit_one, by simp [z]⟩
  obtain ⟨j, z⟩ := not_forall.1 z
  obtain ⟨U, hU⟩ := isUnit_divided_by_X_pow_order z
  have e := h j
  rw [← X_pow_order_mul_divXPowOrder (f := A j), ← hU] at e
  refine ⟨↑U⁻¹, Units.isUnit _, fun i k => HasValuesAtHighPowers.mem (F := ℂ_[p]) (p_ne (cp p)) (p_lt (cp p)) ArtinSoluble.C.Rec.LF.isClosed_Wf
    (fun x hx y hy n => div_mem (sub_mem hx hy) (pow_mem (natCast_mem _ _) _)) (e.div (p_ne (cp p)))
    (by simpa using (U.isUnit.map constantCoeff).ne_zero) k (a := a i) (by simpa using h i) ((r i j).mono fun n r => ?_)⟩
  rw [div_div_eq_mul_div, mul_div_right_comm]
  exact mul_mem r (pow_mem (pow_mem (natCast_mem _ _) _) _)

theorem ev_le {J : Type} {a : J → ℂ_[p]} (h : Tendsto a cofinite (𝓝 0)) : ∀ᶠ e : ℕ in atTop, ∀ α, ‖(p : ℂ_[p]) ^ e * a α‖ ≤ 1 := by
  obtain ⟨B, hB⟩ := h.norm.bddAbove_range_of_cofinite
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (p_lt (cp p))).norm.mul_const B).eventually_le_const (u := 1) (by simp)] with e he α
  exact (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (hB ⟨α, rfl⟩) (norm_nonneg _)).trans he)
end RationalJets

theorem jet_rat [Finite I] {f : I → GL (Fin N) K → Z2 p} (h : ∀ b, IsRow M t m 𝒱 (f b)) (d : Dir 𝒯 t) : ∃ Ω : ℂ_[p]⟦X⟧, IsUnit Ω ∧ ∀ k, ∃ (e : ℕ) (r : I → Pole p (M.Idx N) → CompletedUnramifiedIntegers p K),
    (∀ b, Tendsto (fun α => (r b α : ℂ_[p])) cofinite (𝓝 0)) ∧ ∀ (C : CompleteFieldOverPadicComplex p) (γ : Path 𝒯 t C m), γ.toDir = d → ∀ b α,
      (p : C) ^ e * (Ω.map (algebraMap ℂ_[p] C) * γ.jet (vec M t (f b) α)).coeff k = algebraMap ℂ_[p] C (r b α) := by
  by_cases ex : ∃ (C : CompleteFieldOverPadicComplex p) (γ : Path 𝒯 t C m), γ.toDir = d
  swap
  · exact ⟨1, isUnit_one, fun k => ⟨0, 0, fun _ => tendsto_const_nhds, fun C γ e => (ex ⟨C, γ, e⟩).elim⟩⟩
  obtain ⟨C₁, γ₁, rfl⟩ := ex
  obtain ⟨γ₀, e₀, rat⟩ := RationalJets.exists_rat γ₁
  obtain ⟨Ω, un, hΩ⟩ := RationalJets.exists_unit (p := p) (K := K) (fun i : I × _ => RationalJets.ev_jet γ₀ ((h i.1).hol i.2)) fun i j => by
    filter_upwards [RationalJets.pt_rat γ₀ rat, (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (RationalJets.p_lt (cp p))).eventually γ₀.pt_mem] with n a b
    exact ratio_mem (h i.1) (h j.1) b a _ _
  refine ⟨Ω, un, fun k => ?_⟩
  have nul (b) := RationalJets.null_mul Ω (RationalJets.jet_null γ₀ (h b)) k
  obtain ⟨e, he⟩ := (eventually_all.2 fun b => RationalJets.ev_le (nul b)).exists
  refine ⟨e, fun b α => ⟨_, (ArtinSoluble.C.Rec.CompletedUnramifiedField p K).mul_mem (pow_mem (natCast_mem _ p) e) (hΩ (b, α) k), he b α⟩,
    fun b => by simpa using (nul b).const_mul ((p : ℂ_[p]) ^ e), fun C γ eq b α => ?_⟩
  rw [RationalJets.jet_map γ₀ γ (eq.trans e₀.symm) (h b), ← map_mul, PowerSeries.coeff_map]
  simp only [map_mul, map_pow, map_natCast]

end ArtinAllFields.EF.Companions₂.OrderRationality
