import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part11
namespace ComplementsTheory
section
open scoped NumberField Classical Topology WithZeroTopology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace H
variable {k : Fld} [NumberField k] {ω : IdeleGroup₂ k →* ℂˣ}
lemma sum_q {A : Type} [CommGroup A] {Z : Subgroup A} [Fintype (A ⧸ Z)] (ω : A →* ℂˣ) (z : Z ≤ ω.ker) (n : ω ≠ 1) :
    ∑ i : A ⧸ Z, (ω i.out : ℂ) = 0 := by
  have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (QuotientGroup.lift Z ω z)) fun e =>
    n (MonoidHom.ext fun b => Units.ext (by simpa using DFunLike.congr_fun e (b : A ⧸ Z)))
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← QuotientGroup.out_eq' i]
  rfl
lemma hecke_functional_equation_explicit (hT : T.Theta) (h : IsOpenKernelHeckeCharacter ω) {γ} (hγ : IsConductorDifferentIdele ω γ) : ∃ f g : ℂ → ℂ,
    Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * Gam (odd ω) s * LFunctionOfCoefficients (hc ω) s ∧
      g s = s * (1 - s) * Gam (odd ω) s * LFunctionOfCoefficients (hc ω⁻¹) s) ∧
    (∀ s, f s = Cst k * (Complex.I ^ (odd ω).card * ((∏' v, tl ω v) * ab γ s) * g (1 - s))) ∧
    (ω ≠ 1 → f 1 = 0) ∧ (ω = 1 → f 1 ≠ 0) := by
  obtain ⟨c, c0, H⟩ := hT k
  have := Fintype.ofFinite (IdeleGroup₂ k ⧸ UnitPrincipalIdeles k)
  let a : IdeleGroup₂ k ⧸ UnitPrincipalIdeles k → IdeleGroup₂ k := Quotient.out
  have ha : ∀ i, (a i : IdeleGroup₂ k ⧸ UnitPrincipalIdeles k) = i := QuotientGroup.out_eq'
  choose N hN hF using finiteFourier_localFunctionProduct_testFamily h hγ
  choose F G dF dG h1 h2 h3 using fun i => H (N (a i)) _ (odd ω) (GlobalUnitGroup k) (hN (a i)) le_rfl (by simp) (localFunctionProduct_testFamily_unit_invariant h (a i))
  simp only [hF] at h1 h3
  have t0 := (hasProd_localFactor_and_tprod_ne_zero h).2
  have C0 : (Cst k : ℂ) ≠ 0 := by exact_mod_cast cst_pos.ne'
  set t := ∏' v, tl ω v
  set K : IdeleGroup₂ k → ℂ := fun b => Cst k * ab b (-1) * (ab γ 1 * wf ω⁻¹ γ * t) with hK
  have K0 : ∀ b, K b ≠ 0 := fun b => by simp [hK, C0, ab_ne, wf_ne, t0]
  have da : ∀ b : IdeleGroup₂ k, Differentiable ℂ (ab b) := fun b => by unfold ab; fun_prop
  have f1 : ∑ i, wf ω (a i) * ab (a i) 1 * F i 1 = (if odd ω = ∅ then if ∀ v, UnrAt ω⁻¹ v then
      c * Cst k * (ab γ 1 * wf ω⁻¹ γ * t) else 0 else 0) * ∑ i, wf ω (a i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ab (a i) 1 * ab (a i) (-1) = 1 := by rw [ab, ab, ← Complex.exp_add]; simp
    rw [h3, localFunctionProduct_testFamily_zero (isOpenKernelHeckeCharacter_inv h), Subgroup.relIndex_self]
    split_ifs
    · push_cast; linear_combination wf ω (a i) * c * Cst k * (ab γ 1 * wf ω⁻¹ γ * t) * this
    all_goals simp
  refine ⟨fun s => ∑ i, wf ω (a i) * ab (a i) s * F i s,
    fun s => ∑ i, wf ω⁻¹ (γ / a i) * ab (γ / a i) s * ((K (a i))⁻¹ * G i s), by fun_prop, by fun_prop,
    fun s hs => ⟨?_, ?_⟩, fun s => ?_, fun n => ?_, fun e => ?_⟩
  · rw [L_sum h a (by simp only [ha]; exact Function.bijective_id) hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h1 i s hs).2.2.1]; ring
  · rw [L_sum (isOpenKernelHeckeCharacter_inv h) (fun i => γ / a i) (by
      simp only [QuotientGroup.mk_div, ha]; exact (Equiv.divLeft (γ : IdeleGroup₂ k ⧸ UnitPrincipalIdeles k)).bijective) hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ q, UnitCosetDirichletTerm (GlobalUnitGroup k) (odd ω) (fun y => K (a i) * LocalFunctionProduct (fm ω⁻¹ (γ / a i)) y) s q =
      K (a i) * UnitCosetDirichletTerm (GlobalUnitGroup k) (odd ω) (LocalFunctionProduct (fm ω⁻¹ (γ / a i))) s q := fun q => by simp only [UnitCosetDirichletTerm, mul_assoc]
    rw [(h1 i s hs).2.2.2, odd_inv, funext this, tsum_mul_left]
    have := K0 (a i)
    field_simp
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : wf ω (γ / a i) * wf ω (a i) = wf ω γ := by rw [← wf_mul, div_mul_cancel]
    have e2 : ab (a i) s * (ab (a i) (-1) * ab γ 1) = ab γ s * ab (γ / a i) (1 - s) := by
      simp only [ab, ideleLog_div, ← Complex.exp_add]; congr 1; push_cast; ring
    have := wf_ne (ω := ω) (γ / a i)
    have := wf_ne (ω := ω) (a i)
    have := ab_ne (a i) (-1)
    have := ab_ne γ 1
    rw [h2, hK, wf_inv, wf_inv, ← e1, mul_assoc, eq_div_of_mul_eq (mul_ne_zero (ab_ne _ _) (ab_ne _ _)) e2]
    field_simp
  · beta_reduce; rw [f1]
    split_ifs with p u
    · obtain ⟨e, z⟩ := wf_Z h (fun v x hx => inv_eq_one.1 (u v x hx)) p
      simp only [e]
      exact mul_eq_zero_of_right _ (sum_q ω z n)
    all_goals simp
  · beta_reduce; rw [f1]
    subst e
    simp [odd, UnrAt, wf, c0, C0, ab_ne, t0]
lemma cst_one (hT : T.Theta) (k : Fld) [NumberField k] : (Cst k : ℂ) = 1 := by
  have h : IsOpenKernelHeckeCharacter (1 : IdeleGroup₂ k →* ℂˣ) := ⟨by simp, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ := ex_G h
  obtain ⟨f, g, df, dg, h1, h2, -, h3⟩ := hecke_functional_equation_explicit hT h hγ
  obtain rfl : f = g := (df.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (dg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by simp)] with s hs
      rw [(h1 s hs).1, (h1 s hs).2]; rfl)
  have o : odd (1 : IdeleGroup₂ k →* ℂˣ) = ∅ := by simp [odd]
  have e : (∏' v, tl (1 : IdeleGroup₂ k →* ℂˣ) v) * (∏' v, tl (1 : IdeleGroup₂ k →* ℂˣ) v) * ab γ 1 = 1 :=
    (((hasProd_localFactor_and_tprod_ne_zero h).1.mul (hasProd_localFactor_and_tprod_ne_zero h).1).mul (ab_has γ 1)).unique (hasProd_one.congr_fun fun v => by
      have c : cond (ptV k v) (lc 1 v) = 0 := (unr_iff h).2 fun _ _ => rfl
      have g := hγ v
      rw [c, Nat.cast_zero, zero_add] at g
      have q := q_pos (ptV k v)
      have w : vol v * vol v * ((ptV k v).q : ℝ) ^ nPsi (ptV k v) (ps v) = 1 := by
        rw [vol, (psi'.sd _ _ (psi_good _)).2, ← Real.rpow_intCast, ← Real.rpow_add q, ← Real.rpow_add q]
        simp
      have w' := congrArg (fun t : ℝ => (t : ℂ)) w
      rw [tl, tate_unr (lc_cont h v) c g, g, mul_one, Complex.cpow_neg, Complex.cpow_intCast, ← vol]
      have := zpow_ne_zero (nPsi (ptV k v) (ps v)) (q_ne (ptV k v))
      push_cast at w'
      rw [show lc (1 : IdeleGroup₂ k →* ℂˣ) v (ec v γ) = 1 from rfl, Units.val_one]
      field_simp
      linear_combination w')
  have a := h2 1
  have b := h2 0
  have z : ab γ 0 = 1 := by simp [ab]
  rw [o] at a b
  rw [sub_self, b, z, sub_zero] at a
  have : ((Cst k * Cst k : ℝ) : ℂ) = 1 := mul_right_cancel₀ (h3 rfl) (by
    simp only [Finset.card_empty, pow_zero] at a
    push_cast; linear_combination -a - Cst k * Cst k * f 1 * e)
  have p := cst_pos (k := k)
  have : Cst k = 1 := by have : Cst k * Cst k = 1 := by exact_mod_cast this
                         nlinarith
  rw [this]; simp
end H
end IdelicClassFields
namespace IdelicClassFields
theorem hfe (hT : T.Theta) : T.HeckeFunctionalEquation₂ := fun k _ ω h => by
  obtain ⟨γ, hγ⟩ := H.ex_G h
  obtain ⟨f, g, df, dg, h1, h2, h3⟩ := H.hecke_functional_equation_explicit hT h hγ
  refine ⟨f, g, df, dg, h1, (H.eps_ev h hγ).mono fun S hS s => ?_, h3⟩
  rw [h2, H.cst_one hT, one_mul, hS]
end IdelicClassFields
end
end
section
namespace IdelicClassFields
theorem heckeFunctionalEquation_holds₂ : T.HeckeFunctionalEquation₂ := hfe theta
theorem second_inequality_classFieldTheory : T.SecondNormIndexInequality := S.i2 heckeFunctionalEquation_holds₂
theorem classFieldTheoryStatements_holds : WeilGroupLocal.ClassFieldTheoryStatements := S.classFieldTheory_holds first_inequality_classFieldTheory heckeFunctionalEquation_holds₂
theorem chebotarev_holds₂ : WeilGroupLocal.Cheb := S.cheb' first_inequality_classFieldTheory heckeFunctionalEquation_holds₂
end IdelicClassFields
end
section
open Filter Topology
noncomputable section
namespace IdelicClassFields
namespace LA
section
variable {F : Type} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
def kg (Φ : F → F) (a z : F) : F := limUnder atTop fun n => Φ^[n] z / a ^ n
structure IsApproximateDilation (Φ : F → F) (a : F) : Prop where
  ne : a ≠ 0
  lt : ‖a‖ < 1
  est : ∀ z, ‖z‖ < 1 → ‖Φ z - a * z‖ ≤ ‖z‖ ^ 2
variable {Φ : F → F} {a z : F}
omit [CompleteSpace F] in
lemma norm_of_sub {x y : F} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
omit [CompleteSpace F] in
lemma IsApproximateDilation.one (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) : ‖Φ z‖ = ‖a‖ * ‖z‖ := by
  have e := h.est z (hz.trans h.lt)
  rcases eq_or_ne z 0 with rfl | z0
  · simpa using e
  rw [← norm_mul]
  refine norm_of_sub (e.trans_lt ?_)
  rw [norm_mul, sq]; exact mul_lt_mul_of_pos_right hz (norm_pos_iff.2 z0)
omit [CompleteSpace F] in
lemma IsApproximateDilation.it (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) (n : ℕ) : ‖Φ^[n] z‖ = ‖a‖ ^ n * ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h.one, ih, pow_succ]; · ring
    rw [ih]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.lt.le)).trans_lt hz
omit [CompleteSpace F] in
lemma IsApproximateDilation.norm_iterate_le_of_isApproximateDilation (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) (n : ℕ) : ‖Φ^[n] z‖ ≤ ‖a‖ ^ n := by
  rw [h.it hz]; exact mul_le_of_le_one_right (by positivity) (hz.trans h.lt).le
omit [CompleteSpace F] in
lemma IsApproximateDilation.step (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) (n : ℕ) :
    ‖Φ^[n + 1] z / a ^ (n + 1) - Φ^[n] z / a ^ n‖ ≤ ‖z‖ ^ 2 / ‖a‖ * ‖a‖ ^ n := by
  have a0 := norm_pos_iff.2 h.ne
  have := h.ne
  rw [show Φ^[n + 1] z / a ^ (n + 1) - Φ^[n] z / a ^ n = (Φ (Φ^[n] z) - a * Φ^[n] z) / a ^ (n + 1) by
    rw [Function.iterate_succ_apply']; field_simp; ring, norm_div, norm_pow, div_le_iff₀ (by positivity)]
  refine (h.est _ ?_).trans (le_of_eq ?_)
  · rw [h.it hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.lt.le)).trans_lt (hz.trans h.lt)
  · rw [h.it hz]; field_simp; ring
lemma IsApproximateDilation.tend (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) : Tendsto (fun n => Φ^[n] z / a ^ n) atTop (𝓝 (kg Φ a z)) :=
  (cauchySeq_of_le_geometric ‖a‖ _ h.lt fun n => by
    rw [dist_comm, dist_eq_norm]; exact h.step hz n).tendsto_limUnder
lemma IsApproximateDilation.sub (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) : ‖kg Φ a z - z‖ ≤ ‖z‖ ^ 2 / ‖a‖ := by
  refine le_of_tendsto' ((h.tend hz).sub_const z).norm fun n => ?_
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [← sub_add_sub_cancel _ (Φ^[n] z / a ^ n)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h.step hz n).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h.lt.le))) ih)
lemma IsApproximateDilation.norm (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) : ‖kg Φ a z‖ = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | z0
  · simpa using h.sub hz
  refine norm_of_sub ((h.sub hz).trans_lt ?_)
  rw [div_lt_iff₀ (norm_pos_iff.2 h.ne), sq]; exact mul_lt_mul_of_pos_left hz (norm_pos_iff.2 z0)
lemma IsApproximateDilation.lin (h : IsApproximateDilation Φ a) (hz : ‖z‖ < ‖a‖) {w z' b : F} (hw : ‖w‖ < ‖a‖) (hz' : ‖z'‖ < ‖a‖)
    (e : ∀ n, ‖Φ^[n] w - (b * Φ^[n] z + Φ^[n] z')‖ ≤ (‖a‖ ^ n) ^ 2) : kg Φ a w = b * kg Φ a z + kg Φ a z' := by
  have a0 := norm_pos_iff.2 h.ne
  refine sub_eq_zero.1 (tendsto_nhds_unique ((h.tend hw).sub (((h.tend hz).const_mul b).add (h.tend hz')))
    (squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one a0.le h.lt)))
  rw [← mul_div_assoc, ← add_div, ← sub_div, norm_div, norm_pow, div_le_iff₀ (by positivity), ← sq]
  exact e n
omit [CompleteSpace F] in
lemma binom (hz : ‖z‖ < 1) (k : ℕ) : ‖(1 + z) ^ k - 1 - k * z‖ ≤ ‖z‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (1 + z) ^ (k + 1) - 1 - (k + 1 : ℕ) * z = ((1 + z) ^ k - 1 - k * z) * (1 + z) + k * z ^ 2 by
      push_cast; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _)
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hz.le))).trans ih
    · rw [norm_pow]; exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one F k)
end
end LA
end IdelicClassFields
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
abbrev IntGroupRing (Γ : Type) [Group Γ] : Type := MonoidAlgebra ℤ Γ
def o {Γ : Type} [Group Γ] : Γ →* IntGroupRing Γ := MonoidAlgebra.of ℤ Γ
section
variable {Γ : Type} [Group Γ] [Fintype Γ]
def SubgroupNormElement (P : Subgroup Γ) : IntGroupRing Γ := ∑ g ∈ Finset.univ.filter (· ∈ P), o g
def TateCohomologyVanishes (P : Subgroup Γ) (A : Type) [AddCommGroup A] [Module (IntGroupRing Γ) A] : Prop :=
  (∀ a : A, (∀ g ∈ P, o g • a = a) → ∃ b, a = SubgroupNormElement P • b) ∧
  ∀ a : A, SubgroupNormElement P • a = 0 → a ∈ AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : A, x = o g • b - b}
def HigmanCondition (Γ : Type) [Group Γ] [Fintype Γ] (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] : Prop :=
  ∃ θ : Y →+ Y, ∀ y, ∑ g : Γ, o g • θ (o g⁻¹ • y) = y
def lS (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntGroupRing Γ) A] :
    Submodule (IntGroupRing Γ) A := LinearMap.range (l • (LinearMap.id : A →ₗ[IntGroupRing Γ] A))
variable {P₀ A : Type} [AddCommGroup P₀] [Module (IntGroupRing Γ) P₀] [AddCommGroup A] [Module (IntGroupRing Γ) A]
def S1 (l : ℕ) (π : P₀ →ₗ[IntGroupRing Γ] A) : Submodule (IntGroupRing Γ) (P₀ × A) :=
  LinearMap.ker (π ∘ₗ LinearMap.fst _ P₀ A - l • LinearMap.snd _ P₀ A)
abbrev P1 (l : ℕ) (π : P₀ →ₗ[IntGroupRing Γ] A) : Type :=
  S1 l π ⧸ (LinearMap.range ((l • (LinearMap.id : P₀ →ₗ[IntGroupRing Γ] P₀)).prod π)).comap (S1 l π).subtype
def ProjectiveDimensionLeOneAt (Γ : Type) [Group Γ] [Fintype Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntGroupRing Γ) A] : Prop :=
  ∀ (n : ℕ) (π : (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] A), (∀ a, ∃ p b, a = π p + l • b) → HigmanCondition Γ (P1 l π)
def eg (g : Γ) (Y M : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup M] [Module (IntGroupRing Γ) M] : ℕ :=
  Nat.card {f : Y →+ M // ∀ y, f (o g • y) = o g • f y}
def Add (h : ModuleCat.{0} (IntGroupRing Γ) → ℤ) : Prop :=
  (∀ (X Y Z : ModuleCat.{0} (IntGroupRing Γ)) (f : X →ₗ[IntGroupRing Γ] Y) (g : Y →ₗ[IntGroupRing Γ] Z), Module.Finite (IntGroupRing Γ) Y →
    Function.Injective f → Function.Exact f g → Function.Surjective g → h Y = h X + h Z) ∧
  ∀ X : ModuleCat.{0} (IntGroupRing Γ), Finite X → h X = 0
end
structure Tate (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
    [Module (IntGroupRing Γ) 𝔅] [AddCommGroup Cb] [Module (IntGroupRing Γ) Cb] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
    (C : Submodule (IntGroupRing Γ) Cb) (d : Cb →ₗ[IntGroupRing Γ] 𝔅) (ι : Kx →ₗ[IntGroupRing Γ] Cb) : Prop where
  prime : l.Prime
  nb : ∃ P : Sylow l Γ, TateCohomologyVanishes (P : Subgroup Γ) 𝔅 ∧ TateCohomologyVanishes (P : Subgroup Γ) C
  tfB : ∀ b, l • b ∈ LinearMap.range d → b ∈ LinearMap.range d
  tfC : ∀ c, l • c ∈ C → c ∈ C
  fg : Module.Finite (IntGroupRing Γ) (𝔅 ⧸ C.map d)
  inj : Function.Injective ι
  ker : ∀ a, d (ι a) = 0
  div : ∀ c, d c = 0 → ∃ a c', d c' = 0 ∧ c = ι a + l • c'
  tf : ∀ c a, d c = 0 → l • c = ι a → c ∈ LinearMap.range ι
  divE : ∀ c ∈ C, d c = 0 → ∃ a, ∃ c' ∈ C, d c' = 0 ∧ c = ι a + l • c'
  fgE : Module.Finite (IntGroupRing Γ) (C.comap ι)
  euler : ∀ h, Add (Γ := Γ) h → h (ModuleCat.of _ (𝔅 ⧸ C.map d)) =
    h (ModuleCat.of _ (C.comap ι)) + h (ModuleCat.of _ (IntGroupRing Γ))
namespace T
def NakayamaRimKernel : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (P : Sylow l Γ) (X Y : Type)
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y] (f : X →ₗ[IntGroupRing Γ] Y),
  l.Prime → Function.Surjective f → TateCohomologyVanishes (P : Subgroup Γ) X → TateCohomologyVanishes (P : Subgroup Γ) Y →
  ProjectiveDimensionLeOneAt Γ l (LinearMap.ker f)
def Cartan : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (X X' M : Type)
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup X'] [Module (IntGroupRing Γ) X'] [AddCommGroup M]
  [Module (IntGroupRing Γ) M] [Finite X] [Finite X'] [Finite M], l.Prime → (∀ x : X, l • x = 0) →
  (∀ x : X', l • x = 0) → (∀ x : M, l • x = 0) → HigmanCondition Γ X → HigmanCondition Γ X' →
  (∀ g : Γ, ¬ l ∣ orderOf g → eg g X M = eg g X' M) →
  Nat.card (X →ₗ[IntGroupRing Γ] M) = Nat.card (X' →ₗ[IntGroupRing Γ] M)
def Euler : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (A E M : Type) [AddCommGroup A]
  [Module (IntGroupRing Γ) A] [AddCommGroup E] [Module (IntGroupRing Γ) E] [AddCommGroup M] [Module (IntGroupRing Γ) M] [Finite M]
  (m n : ℕ) (φ : A →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)) (j : E →ₗ[IntGroupRing Γ] A) (π : (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] A),
  l.Prime → (∀ x : M, l • x = 0) → Module.Finite (IntGroupRing Γ) E → Function.Injective j →
  (∀ e, φ (j e) = 0) → (∀ a, φ a = 0 → ∃ e a', φ a' = 0 ∧ a = j e + l • a') →
  (∀ a e, l • a = j e → a ∈ LinearMap.range j) → (∀ a, ∃ p b, a = π p + l • b) →
  (∀ h, Add (Γ := Γ) h → h (ModuleCat.of _ ((Fin m → IntGroupRing Γ) ⧸ LinearMap.range φ)) =
    h (ModuleCat.of _ E) + h (ModuleCat.of _ (IntGroupRing Γ))) →
  Finite (P1 l π) ∧ ∀ g : Γ, ¬ l ∣ orderOf g →
    eg g (Fin m → IntGroupRing Γ) M * eg g (P1 l π) M = eg g (Fin n → IntGroupRing Γ) M * eg g (IntGroupRing Γ) M
def NBGluingOverComponents : Prop := ∀ (Γ : Type) [Group Γ] [Fintype Γ] (P : Subgroup Γ) (A Y : Type)
  [AddCommGroup A] [Module (IntGroupRing Γ) A] [MulAction Γ Y] (pr : Y → A →+ A),
  (∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) → (∀ y a, pr y (pr y a) = pr y a) →
  (∀ a, (∀ y, pr y a = 0) → a = 0) →
  (∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) →
  (∀ y, (∀ a, pr y a = a → (∀ g ∈ P ⊓ MulAction.stabilizer Γ y, o g • a = a) →
      ∃ b, pr y b = b ∧ a = SubgroupNormElement (P ⊓ MulAction.stabilizer Γ y) • b) ∧
    ∀ a, pr y a = a → SubgroupNormElement (P ⊓ MulAction.stabilizer Γ y) • a = 0 → a ∈ AddSubgroup.closure
      {x | ∃ g ∈ P ⊓ MulAction.stabilizer Γ y, ∃ b : A, pr y b = b ∧ x = o g • b - b}) → TateCohomologyVanishes P A
def AlgebraicGreenbergWilesBound : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb Kx : Type) [AddCommGroup 𝔅]
  [Module (IntGroupRing Γ) 𝔅] [AddCommGroup Cb] [Module (IntGroupRing Γ) Cb] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  (C : Submodule (IntGroupRing Γ) Cb) (d : Cb →ₗ[IntGroupRing Γ] 𝔅) (ι : Kx →ₗ[IntGroupRing Γ] Cb) (M : Type) [AddCommGroup M]
  [Module (IntGroupRing Γ) M] [Finite M] (H Ω I : Type) [Group H] [AddCommGroup Ω] [DistribMulAction H Ω]
  [Fintype I] (p : H →* Γ) (κ : Kx →+ Ω) (ψ : I → C →+ ZMod l) (L : I → AddSubgroup M),
  Tate l Γ C d ι → (∀ m : M, l • m = 0) → Function.Surjective p → Function.Injective κ →
  (∀ g a, κ (o (p g) • a) = g • κ a) → (∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range) →
  (∀ a, ∃ ω : Ω, l • ω = κ a) → Nat.card {ω : Ω // l • ω = 0} = l →
  (∀ ω : Ω, l • ω = 0 → ω ∈ κ.range) →
  let Sel := {x : 𝔅 →ₗ[IntGroupRing Γ] M | ∃ m : I → M, (∀ i, m i ∈ L i) ∧
    ∀ c : C, x (d c) = ∑ i, ∑ γ : Γ, (ψ i (o γ⁻¹ • c)).val • o γ • m i}
  Sel.Finite ∧ ∃ S : Finset (H → M →+ Ω),
    (∀ φ ∈ S, (∀ g h m, φ (g * h) m = φ g m + g • φ h (o (p g)⁻¹ • m)) ∧ (∀ g m, l • φ g m = 0) ∧
      ∀ m, ∃ (α : Ω) (a : Kx) (c : C) (y : Cb), l • α = κ a ∧ ι a = c - l • y ∧
        (∀ g, p g = 1 → φ g m = g • α - α) ∧ ∀ i, m ∈ L i → ψ i c = 0) ∧
    Sel.ncard ≤ (∏ i, Nat.card (L i)) * S.card
end T
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
variable {Γ : Type} [Group Γ] [Fintype Γ]
def HigmanCriterion (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] : Prop :=
  ∃ θ : Y →+ Y, ∀ y, ∑ g : S, o (g : Γ) • θ (o (g : Γ)⁻¹ • y) = y
def H0 (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] : Prop :=
  ∀ a : Y, (∀ g ∈ S, o g • a = a) → ∃ b, a = SubgroupNormElement S • b
def TateMinusOneVanishes (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] : Prop :=
  ∀ a : Y, SubgroupNormElement S • a = 0 → a ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b : Y, x = o g • b - b}
variable {Y U V W : Type} [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup U] [Module (IntGroupRing Γ) U]
  [AddCommGroup V] [Module (IntGroupRing Γ) V] [AddCommGroup W] [Module (IntGroupRing Γ) W]
omit [Fintype Γ] in
theorem oo (g h : Γ) (y : Y) : o g • o h • y = o (g * h) • y := by rw [map_mul, mul_smul]
omit [Fintype Γ] in
theorem o1 (y : Y) : o (1 : Γ) • y = y := by rw [map_one, one_smul]
omit [Fintype Γ] in
theorem sn (r : IntGroupRing Γ) (n : ℕ) (y : Y) : r • n • y = n • r • y := smul_comm _ _ _
theorem nm_smul (S : Subgroup Γ) (y : Y) : SubgroupNormElement S • y = ∑ g : S, o (g : Γ) • y := by
  rw [SubgroupNormElement, Finset.sum_smul]
  exact Finset.sum_subtype _ (by simp) (fun g => o g • y)
theorem normElement_smul_eq_sum_inv (S : Subgroup Γ) (y : Y) : SubgroupNormElement S • y = ∑ g : S, o (g : Γ)⁻¹ • y := by
  rw [nm_smul]
  exact (Equiv.sum_comp (Equiv.inv S) (fun g : S => o (g : Γ) • y)).symm
theorem of_smul_normElement_smul {S : Subgroup Γ} {g : Γ} (hg : g ∈ S) (y : Y) : o g • SubgroupNormElement S • y = SubgroupNormElement S • y := by
  rw [nm_smul, Finset.smul_sum]
  simp_rw [oo]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨g, hg⟩ : S)) (fun g : S => o (g : Γ) • y)
theorem normElement_smul_of_smul {S : Subgroup Γ} {g : Γ} (hg : g ∈ S) (y : Y) : SubgroupNormElement S • o g • y = SubgroupNormElement S • y := by
  rw [nm_smul, nm_smul]
  simp_rw [oo]
  exact Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : S)) (fun g : S => o (g : Γ) • y)
theorem normElement_smul_of_fixed {S : Subgroup Γ} {y : Y} (h : ∀ g ∈ S, o g • y = y) :
    SubgroupNormElement S • y = Nat.card S • y := by
  rw [nm_smul, Finset.sum_congr rfl (fun (g : S) _ => h g g.2)]
  simp
theorem HigmanCriterion.h0 {S : Subgroup Γ} (h : HigmanCriterion S Y) : H0 S Y := by
  obtain ⟨θ, hθ⟩ := h
  intro a ha
  refine ⟨θ a, ?_⟩
  rw [nm_smul]
  conv_lhs => rw [← hθ a]
  exact Finset.sum_congr rfl fun g _ => by rw [ha _ (S.inv_mem g.2)]
theorem HigmanCriterion.hm {S : Subgroup Γ} (h : HigmanCriterion S Y) : TateMinusOneVanishes S Y := by
  obtain ⟨θ, hθ⟩ := h
  intro a ha
  have : a = ∑ g : S, (o (g : Γ) • θ (o (g : Γ)⁻¹ • a) - θ (o (g : Γ)⁻¹ • a)) := by
    rw [Finset.sum_sub_distrib, hθ, ← map_sum, ← normElement_smul_eq_sum_inv, ha, map_zero, sub_zero]
  rw [this]
  exact AddSubgroup.sum_mem _ fun g _ => AddSubgroup.subset_closure ⟨g, g.2, _, rfl⟩
theorem sum_coset (S : Subgroup Γ) {B : Type} [AddCommMonoid B] (F : Γ → B) :
    ∑ g, F g = ∑ q : Γ ⧸ S, ∑ s : S, F (q.out * s) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun x : (Γ ⧸ S) × S => x.1.out * x.2) ⟨?_, ?_⟩ _ _ fun _ => rfl
  · rintro ⟨q, s⟩ ⟨q', s'⟩ h
    have h1 : q = q' := by
      have := congrArg (QuotientGroup.mk (s := S)) h
      simpa using this
    subst h1
    simpa using h
  · intro g
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S g
    exact ⟨⟨(g : Γ ⧸ S), s⁻¹⟩, by simp [hs]⟩
theorem higmanCriterion_of_higmanCondition (h : HigmanCondition Γ Y) (S : Subgroup Γ) : HigmanCriterion S Y := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨∑ q : Γ ⧸ S, (DistribSMul.toAddMonoidHom Y (o q.out⁻¹)).comp
    (θ.comp (DistribSMul.toAddMonoidHom Y (o q.out))), fun y => ?_⟩
  conv_rhs => rw [← hθ y, ← Equiv.sum_comp (Equiv.inv Γ), sum_coset S, Finset.sum_comm,
    ← Equiv.sum_comp (Equiv.inv S)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Finset.smul_sum, oo]
theorem exists_inv {l n : ℕ} (hl : l.Prime) (hn : ¬ l ∣ n) (hY : ∀ y : Y, l • y = 0) :
    ∃ m : ℕ, ∀ y : Y, m • n • y = y := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hl).2 hn).symm hl.one_lt
  refine ⟨m, fun y => ?_⟩
  rw [← mul_smul, mul_comm, ← Nat.div_add_mod (n * m) l, hm, add_smul, mul_smul, hY, one_smul,
    zero_add]
theorem higmanCondition_of_higmanCriterion {l : ℕ} (hl : l.Prime) {S : Subgroup Γ} (hS : ¬ l ∣ S.index)
    (hY : ∀ y : Y, l • y = 0) (h : HigmanCriterion S Y) : HigmanCondition Γ Y := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨m, hm⟩ := exists_inv hl hS hY
  refine ⟨m • θ, fun y => ?_⟩
  rw [sum_coset S]
  have : ∀ q : Γ ⧸ S, ∑ s : S, o (q.out * s) • (m • θ) (o (q.out * s)⁻¹ • y) = m • y := by
    intro q
    have := congrArg (fun z => m • o q.out • z) (hθ (o q.out⁻¹ • y))
    simp only [Finset.smul_sum, oo, mul_inv_cancel, o1] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidHom.smul_apply, sn, mul_inv_rev]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, smul_comm, ← Nat.card_eq_fintype_card]
  exact hm y
theorem higmanCriterion_of_not_dvd_card {l : ℕ} (hl : l.Prime) {S : Subgroup Γ} (hS : ¬ l ∣ Nat.card S)
    (hY : ∀ y : Y, l • y = 0) : HigmanCriterion S Y := by
  obtain ⟨m, hm⟩ := exists_inv hl hS hY
  refine ⟨m • AddMonoidHom.id Y, fun y => ?_⟩
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, sn, oo, mul_inv_cancel, o1]
  rw [Finset.sum_const, Finset.card_univ, smul_comm, ← Nat.card_eq_fintype_card]
  exact hm y
omit [Fintype Γ] in
theorem mem_multiplesSubmodule {l : ℕ} {y : Y} : y ∈ lS Γ l Y ↔ ∃ z, l • z = y := by
  simp [lS]
omit [Fintype Γ] in
theorem lq (l : ℕ) (y : Y ⧸ lS Γ l Y) : l • y = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_multiplesSubmodule.2 ⟨y, rfl⟩
theorem HigmanCriterion.h0l {S : Subgroup Γ} (h : HigmanCriterion S Y) (l : ℕ) (a : Y)
    (ha : ∀ g ∈ S, ∃ z, o g • a = a + l • z) : ∃ b z, a = SubgroupNormElement S • b + l • z := by
  obtain ⟨θ, hθ⟩ := h
  choose z hz using ha
  refine ⟨θ a, ∑ g : S, o (g : Γ) • θ (z _ (S.inv_mem g.2)), ?_⟩
  rw [nm_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← hθ a]
  exact Finset.sum_congr rfl fun g _ => by
    rw [hz _ (S.inv_mem g.2), map_add, smul_add, map_nsmul, sn]
theorem h0_quot {S : Subgroup Γ} (l : ℕ) (h : ∀ a : Y, (∀ g ∈ S, ∃ z, o g • a = a + l • z) →
    ∃ b z, a = SubgroupNormElement S • b + l • z) : H0 S (Y ⧸ lS Γ l Y) := by
  intro a ha
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, z, e⟩ := h a fun g hg => by
    have := ha g hg
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_multiplesSubmodule] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨z, by rw [hz]; abel⟩
  refine ⟨Submodule.Quotient.mk b, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_multiplesSubmodule]
  exact ⟨z, by rw [e]; abel⟩
theorem h0_ker {S : Subgroup Γ} (j : V →ₗ[IntGroupRing Γ] W) (hj : Function.Surjective j) (hV : H0 S V)
    (hW : TateMinusOneVanishes S W) (v : V) (h0 : j v = 0) (hv : ∀ g ∈ S, o g • v = v) :
    ∃ u, j u = 0 ∧ v = SubgroupNormElement S • u := by
  obtain ⟨b, rfl⟩ := hV v hv
  have key : ∀ w ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b : W, x = o g • b - b},
      ∃ c, j c = w ∧ SubgroupNormElement S • c = 0 := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hj b
      exact ⟨o g • c - c, by simp, by rw [smul_sub, normElement_smul_of_smul hg, sub_self]⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, by simp [h1, h3], by simp [h2, h4]⟩
    | neg x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨-c, by simp [h1], by simp [h2]⟩
  obtain ⟨c, h1, h2⟩ := key _ (hW (j b) (by rw [← map_smul, h0]))
  exact ⟨b - c, by simp [h1], by rw [smul_sub, h2, sub_zero]⟩
theorem retr {l : ℕ} (hl : l.Prime) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hB : ∀ b : B, l • b = 0) (i : A →+ B) (hi : Function.Injective i) :
    ∃ r : B →+ A, ∀ a, r (i a) = a := by
  haveI := Fact.mk hl
  haveI : NeZero l := ⟨hl.ne_zero⟩
  letI := AddCommGroup.zmodModule hB
  letI := AddCommGroup.zmodModule (G := A) (n := l) fun a => hi (by rw [map_nsmul, hB, map_zero])
  obtain ⟨r, hr⟩ := (i.toZModLinearMap l).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  exact ⟨r.toAddMonoidHom, fun a => LinearMap.congr_fun hr a⟩
theorem sect {l : ℕ} (hl : l.Prime) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ a : A, l • a = 0) (p : A →+ B) (hp : Function.Surjective p) :
    ∃ s : B →+ A, ∀ b, p (s b) = b := by
  haveI := Fact.mk hl
  haveI : NeZero l := ⟨hl.ne_zero⟩
  letI := AddCommGroup.zmodModule hA
  letI := AddCommGroup.zmodModule (G := B) (n := l) fun b => by
    obtain ⟨a, rfl⟩ := hp b
    rw [← map_nsmul, hA, map_zero]
  obtain ⟨r, hr⟩ := Module.projective_lifting_property (p.toZModLinearMap l) LinearMap.id hp
    (h := @Module.Projective.of_free _ _ _ _ _ (Module.Free.of_divisionRing (ZMod l) B))
  exact ⟨r.toAddMonoidHom, fun a => LinearMap.congr_fun hr a⟩
end TateCohomologyVanishing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
section
variable {l : ℕ} {P V : Type} [Group P] [Fintype P] [AddCommGroup V]
omit [Fintype P] in
theorem aa (a : P →* AddMonoid.End V) (g h : P) (v : V) : a g (a h v) = a (g * h) v := by
  rw [map_mul]; rfl
omit [Fintype P] in
theorem a1 (a : P →* AddMonoid.End V) (v : V) : a 1 v = v := by
  rw [map_one]; rfl
theorem fp (hl : l.Prime) (hP : IsPGroup l P) (a : P →* AddMonoid.End V) (S : AddSubgroup V)
    (hV : ∀ v : V, l • v = 0) (hS : ∀ g, ∀ v ∈ S, a g v ∈ S)
    (h0 : ∀ v ∈ S, (∀ g, a g v = v) → v = 0) (v : V) (hv : v ∈ S) : v = 0 := by
  by_contra hne
  haveI := Fact.mk hl
  let T : AddSubgroup V := AddSubgroup.closure (Set.range fun g => a g v)
  have hTS : T ≤ S := (AddSubgroup.closure_le _).2 (by rintro _ ⟨g, rfl⟩; exact hS g v hv)
  have hT : ∀ g, ∀ x ∈ T, a g x ∈ T := by
    intro g x hx
    have : T ≤ T.comap (a g : V →+ V) := (AddSubgroup.closure_le _).2 (by
      rintro _ ⟨h, rfl⟩
      exact AddSubgroup.subset_closure ⟨g * h, (aa a g h v).symm⟩)
    exact this hx
  haveI : Finite T := AddCommGroup.finite_of_fg_isAddTorsion T fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l, hl.pos, Subtype.ext (hV x)⟩
  letI : MulAction P T :=
    { smul := fun g x => ⟨a g x, hT g x x.2⟩
      one_smul := fun x => Subtype.ext (a1 a x)
      mul_smul := fun g h x => Subtype.ext (aa a g h x).symm }
  have hvT : v ∈ T := AddSubgroup.subset_closure ⟨1, a1 a v⟩
  have hd : l ∣ Nat.card T := by
    have h1 : addOrderOf (⟨v, hvT⟩ : T) = l :=
      addOrderOf_eq_prime (Subtype.ext (hV v)) fun h => hne (congrArg Subtype.val h)
    exact h1 ▸ addOrderOf_dvd_natCard _
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point T hd
    (a := 0) fun g => Subtype.ext (map_zero (a g))
  exact hb0 (Subtype.ext (h0 b (hTS b.2) fun g => congrArg Subtype.val (hb g)).symm)
def FixedAddSubgroup₂ (a : P →* AddMonoid.End V) : AddSubgroup V where
  carrier := {v | ∀ g, a g v = v}
  add_mem' := fun hx hy g => by rw [map_add, hx g, hy g]
  zero_mem' := fun g => map_zero _
  neg_mem' := fun hx g => by rw [map_neg, hx g]
def shift (P W : Type) [Group P] [AddCommGroup W] : P →* AddMonoid.End (P → W) where
  toFun h := { toFun := fun c g => c (h⁻¹ * g), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one' := by ext c g; show c (1⁻¹ * g) = c g; simp
  map_mul' := fun h k => by
    ext c g; show c ((h * k)⁻¹ * g) = c (k⁻¹ * (h⁻¹ * g)); rw [mul_inv_rev, mul_assoc]
theorem keyK (hl : l.Prime) (hP : IsPGroup l P) (a : P →* AddMonoid.End V)
    (hV : ∀ v : V, l • v = 0) (h0 : ∀ v, (∀ g, a g v = v) → ∃ b, v = ∑ g, a g b) :
    (∃ θ : V →+ V, ∀ y, ∑ g, a g (θ (a g⁻¹ y)) = y) ∧
      Nat.card V = Nat.card (FixedAddSubgroup₂ a) ^ Nat.card P := by
  let N : V →+ FixedAddSubgroup₂ a :=
    { toFun := fun v => ⟨∑ g, a g v, fun h => by
        rw [map_sum]
        exact (Finset.sum_congr rfl fun g _ => aa a h g v).trans
          (Equiv.sum_comp (Equiv.mulLeft h) fun g => a g v)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun c d => Subtype.ext (by simp [Finset.sum_add_distrib]) }
  have hN : ∀ v, (N v : V) = ∑ g, a g v := fun v => rfl
  obtain ⟨σ, hσ⟩ := sect hl hV N fun w => by
    obtain ⟨b, hb⟩ := h0 w w.2
    exact ⟨b, Subtype.ext (by rw [hN, ← hb])⟩
  let Φ : (P → FixedAddSubgroup₂ a) →+ V :=
    { toFun := fun c => ∑ g, a g (σ (c g))
      map_zero' := by simp
      map_add' := fun c d => by simp [Finset.sum_add_distrib] }
  have hΦ : ∀ c, Φ c = ∑ g, a g (σ (c g)) := fun _ => rfl
  have hΦe : ∀ h c, Φ (shift P _ h c) = a h (Φ c) := by
    intro h c
    rw [hΦ, hΦ, map_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [aa]
    show a (h * g) (σ (c (h⁻¹ * (h * g)))) = _
    rw [inv_mul_cancel_left]
  have hΦc : ∀ w : FixedAddSubgroup₂ a, Φ (fun _ => w) = w := fun w => by rw [hΦ, ← hN, hσ]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    refine fp hl hP (shift P _) Φ.ker (fun c => funext fun g => Subtype.ext (hV _))
      (fun g c hc => by rw [AddMonoidHom.mem_ker] at hc ⊢; rw [hΦe, hc, map_zero])
      (fun c hc hfix => ?_) c hc
    have h1 : c = fun _ => c 1 := funext fun g => by
      have := congrFun (hfix g) g
      rw [← this]
      show c (g⁻¹ * g) = _
      rw [inv_mul_cancel]
    rw [AddMonoidHom.mem_ker, h1, hΦc] at hc
    rw [h1, show c 1 = 0 from Subtype.ext hc]; rfl
  obtain ⟨r, hr⟩ := retr hl hV Φ hinj
  let Ψ : V →+ (P → FixedAddSubgroup₂ a) :=
    { toFun := fun y g => r (a g⁻¹ y) 1
      map_zero' := by ext; simp
      map_add' := fun c d => by ext; simp }
  have hΨ : ∀ y g, Ψ y g = r (a g⁻¹ y) 1 := fun _ _ => rfl
  have hΨΦ : ∀ c, Ψ (Φ c) = c := fun c => funext fun g => by
    rw [hΨ, ← hΦe, hr]
    show c (g⁻¹⁻¹ * 1) = _
    simp
  have hinj' : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    refine fp hl hP a Ψ.ker hV (fun h y hy => ?_) (fun y hy hfix => ?_) c hc
    · rw [AddMonoidHom.mem_ker] at hy ⊢
      funext g
      have := congrFun hy (h⁻¹ * g)
      rw [hΨ, mul_inv_rev, inv_inv] at this
      rw [hΨ, aa, this]; rfl
    · have h1 := hΦc ⟨y, hfix⟩
      have h2 := hΨΦ fun _ => ⟨y, hfix⟩
      rw [h1, show Ψ y = 0 from hy] at h2
      exact (congrArg Subtype.val (congrFun h2 1)).symm
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => hinj' (hΨΦ _)
  refine ⟨⟨σ.comp ((Pi.evalAddMonoidHom _ 1).comp r), hΦΨ⟩, ?_⟩
  rw [← Nat.card_fun]
  exact (Nat.card_eq_of_bijective Φ ⟨hinj, fun y => ⟨_, hΦΨ y⟩⟩).symm
end
variable {Γ : Type} [Group Γ] [Fintype Γ] {Y : Type} [AddCommGroup Y] [Module (IntGroupRing Γ) Y]
def act (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] : S →* AddMonoid.End Y where
  toFun g := DistribSMul.toAddMonoidHom Y (o (g : Γ))
  map_one' := by ext y; exact o1 y
  map_mul' := fun g h => by ext y; exact (oo _ _ y).symm
theorem H0.higmanCriterion_of_isPGroup {l : ℕ} (hl : l.Prime) {S : Subgroup Γ} (hS : IsPGroup l S)
    (hY : ∀ y : Y, l • y = 0) (h : H0 S Y) : HigmanCriterion S Y :=
  (keyK hl hS (act S Y) hY fun v hv => by
    obtain ⟨b, hb⟩ := h v fun g hg => hv ⟨g, hg⟩
    exact ⟨b, by rw [hb, nm_smul]; rfl⟩).1
end TateCohomologyVanishing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
variable {Γ : Type} [Group Γ] [Fintype Γ]
theorem higmanCondition_intGroupRing : HigmanCondition Γ (IntGroupRing Γ) := by
  refine ⟨{ toFun := fun x => MonoidAlgebra.single 1 (x.coeff 1)
            map_zero' := by simp
            map_add' := fun x y => by simp [MonoidAlgebra.single_add] }, fun y => ?_⟩
  ext h
  simp [o, MonoidAlgebra.single_mul_single, Finsupp.single_apply]
theorem higmanCondition_pi_intGroupRing (I : Type) : HigmanCondition Γ (I → IntGroupRing Γ) := by
  obtain ⟨θ, hθ⟩ := higmanCondition_intGroupRing (Γ := Γ)
  refine ⟨θ.compLeft I, fun y => funext fun i => ?_⟩
  rw [Finset.sum_apply]
  exact hθ (y i)
theorem higmanCondition_finsupp_intGroupRing (I : Type) : HigmanCondition Γ (I →₀ IntGroupRing Γ) := by
  obtain ⟨θ, hθ⟩ := higmanCondition_intGroupRing (Γ := Γ)
  refine ⟨Finsupp.mapRange.addMonoidHom θ, fun y => Finsupp.ext fun i => ?_⟩
  rw [Finsupp.finsetSum_apply]
  exact hθ (y i)
omit [Fintype Γ] in
theorem intGroupRing_eq_zero_of_nsmul_eq_zero {l : ℕ} (hl : l ≠ 0) (x : IntGroupRing Γ) (h : l • x = 0) : x = 0 := by
  ext g
  have : (l • x).coeff g = 0 := by rw [h]; rfl
  rw [MonoidAlgebra.coeff_smul] at this
  simpa [hl] using this
variable {F X Y A B R P₀ : Type} [AddCommGroup F] [Module (IntGroupRing Γ) F] [AddCommGroup X]
  [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup A] [Module (IntGroupRing Γ) A]
  [AddCommGroup B] [Module (IntGroupRing Γ) B] [AddCommGroup R] [Module (IntGroupRing Γ) R]
  [AddCommGroup P₀] [Module (IntGroupRing Γ) P₀]
theorem h0_ker_quotient_multiples {S : Subgroup Γ} {l : ℕ} (hF : HigmanCriterion S F) (tf : ∀ x : F, l • x = 0 → x = 0)
    (q : F →ₗ[IntGroupRing Γ] X) (hq : Function.Surjective q) (hX : TateCohomologyVanishes S X) :
    H0 S (LinearMap.ker q ⧸ lS Γ l (LinearMap.ker q)) := by
  refine h0_quot l fun r hr => ?_
  obtain ⟨b, φ, e⟩ := hF.h0l l (r : F) fun g hg => by
    obtain ⟨z, hz⟩ := hr g hg
    exact ⟨z, congrArg Subtype.val hz⟩
  obtain ⟨x, hx⟩ := hX.1 (q φ) fun g hg => by
    obtain ⟨z, hz⟩ := hr g hg
    have h1 : o g • (r : F) = r + l • (z : F) := congrArg Subtype.val hz
    rw [e, smul_add, of_smul_normElement_smul hg, sn, add_assoc, add_right_inj, ← smul_add] at h1
    have h2 := tf (o g • φ - (φ + z)) (by rw [smul_sub, h1, sub_self])
    rw [← map_smul, sub_eq_zero.1 h2, map_add, show q z = 0 from z.2, add_zero]
  obtain ⟨φ', rfl⟩ := hq x
  have h3 : q (φ - SubgroupNormElement S • φ') = 0 := by rw [map_sub, map_smul, hx, sub_self]
  have h4 : (r : F) - l • (φ - SubgroupNormElement S • φ') = SubgroupNormElement S • (b + l • φ') := by
    rw [e, smul_add, sn, smul_sub]; abel
  obtain ⟨u, hu, hu'⟩ := h0_ker q hq hF.h0 hX.2 (SubgroupNormElement S • (b + l • φ'))
    (by rw [← h4, map_sub, map_nsmul, h3, show q r = 0 from r.2]; simp) fun g hg => of_smul_normElement_smul hg _
  refine ⟨⟨u, hu⟩, ⟨_, h3⟩, Subtype.ext ?_⟩
  show (r : F) = SubgroupNormElement S • u + l • (φ - SubgroupNormElement S • φ')
  rw [← hu', ← h4]; abel
def mq (l : ℕ) (f : X →ₗ[IntGroupRing Γ] Y) : (X ⧸ lS Γ l X) →ₗ[IntGroupRing Γ] (Y ⧸ lS Γ l Y) :=
  (lS Γ l X).mapQ (lS Γ l Y) f fun x hx => by
    obtain ⟨z, rfl⟩ := mem_multiplesSubmodule.1 hx
    exact mem_multiplesSubmodule.2 ⟨f z, (map_nsmul _ _ _).symm⟩
omit [Fintype Γ] in
theorem mapModMultiples_mk (l : ℕ) (f : X →ₗ[IntGroupRing Γ] Y) (x : X) :
    mq l f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl
omit [Fintype Γ] in
theorem quotient_mk_eq_iff_exists_nsmul {l : ℕ} {x y : X} : (Submodule.Quotient.mk x : X ⧸ lS Γ l X) = Submodule.Quotient.mk y ↔
    ∃ z, l • z = x - y := by rw [Submodule.Quotient.eq, mem_multiplesSubmodule]
omit [Fintype Γ] in
theorem mem_S1 {l : ℕ} {π : P₀ →ₗ[IntGroupRing Γ] A} {x : P₀ × A} : x ∈ S1 l π ↔ π x.1 = l • x.2 := by
  simp [S1, sub_eq_zero]
omit [Fintype Γ] in
theorem quotient_mk_eq_iff_exists_smul {l : ℕ} {π : P₀ →ₗ[IntGroupRing Γ] A} {x y : S1 l π} :
    (Submodule.Quotient.mk x : P1 l π) = Submodule.Quotient.mk y ↔
    ∃ p, l • p = x.1.1 - y.1.1 ∧ π p = x.1.2 - y.1.2 := by
  rw [Submodule.Quotient.eq]
  simp [Prod.ext_iff]
omit [Fintype Γ] in
theorem p1l {l : ℕ} {π : P₀ →ₗ[IntGroupRing Γ] A} (x : P1 l π) : l • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, ← Submodule.Quotient.mk_zero, quotient_mk_eq_iff_exists_smul]
  exact ⟨x.1.1, by simp, by simp [mem_S1.1 x.2]⟩
theorem h0_prod {S : Subgroup Γ} (h : H0 S X) (h' : H0 S Y) : H0 S (X × Y) := by
  intro a ha
  obtain ⟨b, hb⟩ := h a.1 fun g hg => congrArg Prod.fst (ha g hg)
  obtain ⟨c, hc⟩ := h' a.2 fun g hg => congrArg Prod.snd (ha g hg)
  exact ⟨(b, c), Prod.ext hb hc⟩
theorem h0_p1 {S : Subgroup Γ} {l : ℕ} (i : R →ₗ[IntGroupRing Γ] B) (q : B →ₗ[IntGroupRing Γ] A)
    (hi : Function.Injective i) (hq : Function.Surjective q) (ex : Function.Exact i q)
    (tf : ∀ x : B, l • x = 0 → x = 0) (hR : H0 S (R ⧸ lS Γ l R)) (hB : TateMinusOneVanishes S (B ⧸ lS Γ l B))
    (hP : HigmanCriterion S P₀) (ι : P₀ →ₗ[IntGroupRing Γ] B) (π : P₀ →ₗ[IntGroupRing Γ] A) (hπ : ∀ p, q (ι p) = π p)
    (hs : ∀ a, ∃ p b, a = π p + l • b) : H0 S (P1 l π) := by
  let j := (mq l ι).coprod (-mq l i)
  have hj : ∀ p r, j (Submodule.Quotient.mk p, Submodule.Quotient.mk r) =
      Submodule.Quotient.mk (ι p - i r) := fun p r => by
    rw [Submodule.Quotient.mk_sub, sub_eq_add_neg]; rfl
  have hqi : ∀ r, q (i r) = 0 := ex.apply_apply_eq_zero
  have js : Function.Surjective j := by
    intro b
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨p, a, e⟩ := hs (q b)
    obtain ⟨b', rfl⟩ := hq a
    obtain ⟨r, hr⟩ := (ex (ι p + l • b' - b)).1 (by simp [hπ, e])
    exact ⟨(Submodule.Quotient.mk p, Submodule.Quotient.mk r), by
      rw [hj, quotient_mk_eq_iff_exists_nsmul]; exact ⟨-b', by rw [hr, smul_neg]; abel⟩⟩
  intro x hx
  obtain ⟨⟨⟨p, a⟩, hpa⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := hq a
  have hpa' : π p = l • q b := mem_S1.1 hpa
  obtain ⟨r, hr⟩ := (ex (ι p - l • b)).1 (by simp [hπ, hpa'])
  obtain ⟨⟨p', r'⟩, hu, hu'⟩ := h0_ker j js (h0_prod (h0_quot l (hP.h0l l)) hR) hB
    (Submodule.Quotient.mk p, Submodule.Quotient.mk r)
    (by rw [hj, ← Submodule.Quotient.mk_zero, quotient_mk_eq_iff_exists_nsmul]; exact ⟨b, by rw [hr]; abel⟩) fun g hg => by
      have := hx g hg
      rw [← Submodule.Quotient.mk_smul, quotient_mk_eq_iff_exists_smul] at this
      obtain ⟨p0, h1, h2⟩ := this
      have h1 : l • p0 = o g • p - p := h1
      have h2 : π p0 = o g • q b - q b := h2
      obtain ⟨r0, h0⟩ := (ex (ι p0 - (o g • b - b))).1 (by simp [hπ, h2])
      refine Prod.ext (quotient_mk_eq_iff_exists_nsmul.2 ⟨p0, h1⟩) (quotient_mk_eq_iff_exists_nsmul.2 ⟨r0, hi ?_⟩)
      rw [map_nsmul, h0, map_sub, map_smul, hr, smul_sub, ← map_nsmul, h1, map_sub, map_smul,
        smul_sub, smul_sub, sn]
      abel
  obtain ⟨p', rfl⟩ := Submodule.Quotient.mk_surjective _ p'
  obtain ⟨r', rfl⟩ := Submodule.Quotient.mk_surjective _ r'
  rw [hj, ← Submodule.Quotient.mk_zero, quotient_mk_eq_iff_exists_nsmul, sub_zero] at hu
  obtain ⟨b1, hb1⟩ := hu
  obtain ⟨p2, hp2⟩ := (quotient_mk_eq_iff_exists_nsmul (x := p) (y := SubgroupNormElement S • p')).1 (congrArg Prod.fst hu')
  obtain ⟨r2, hr2⟩ := (quotient_mk_eq_iff_exists_nsmul (x := r) (y := SubgroupNormElement S • r')).1 (congrArg Prod.snd hu')
  refine ⟨Submodule.Quotient.mk ⟨(p', q b1), mem_S1.2 ?_⟩, ?_⟩
  · show π p' = l • q b1
    rw [← map_nsmul, hb1, map_sub, hqi, hπ, sub_zero]
  rw [← Submodule.Quotient.mk_smul, quotient_mk_eq_iff_exists_smul]
  refine ⟨p2, hp2, ?_⟩
  show π p2 = q b - SubgroupNormElement S • q b1
  have := tf ((b - SubgroupNormElement S • b1) - (ι p2 - i r2)) (by
    rw [smul_sub, smul_sub, smul_sub, ← sn, hb1, ← map_nsmul, ← map_nsmul, hp2, hr2, map_sub,
      map_sub, hr, map_smul, map_smul, smul_sub]
    abel)
  rw [← map_smul, ← map_sub, sub_eq_zero.1 this, map_sub, hqi, hπ, sub_zero]
end TateCohomologyVanishing
open TateCohomologyVanishing
theorem pDker : T.NakayamaRimKernel := by
  intro l Γ _ _ P X Y _ _ _ _ f hl hf hX hY n π hπ
  haveI := Fact.mk hl
  let q : (X →₀ IntGroupRing Γ) →ₗ[IntGroupRing Γ] X := Finsupp.linearCombination (IntGroupRing Γ) id
  have hq : Function.Surjective q := Finsupp.linearCombination_surjective _ Function.surjective_id
  have hF := higmanCriterion_of_higmanCondition (higmanCondition_finsupp_intGroupRing (Γ := Γ) X) P
  have tf : ∀ x : X →₀ IntGroupRing Γ, l • x = 0 → x = 0 := fun x hx =>
    Finsupp.ext fun i => intGroupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero _ (congrArg (fun z : X →₀ IntGroupRing Γ => z i) hx)
  have hR := h0_ker_quotient_multiples hF tf q hq hX
  have hB := (h0_ker_quotient_multiples hF tf (f ∘ₗ q) (hf.comp hq) hY).higmanCriterion_of_isPGroup hl P.isPGroup' (lq l)
  let i : LinearMap.ker q →ₗ[IntGroupRing Γ] LinearMap.ker (f ∘ₗ q) :=
    Submodule.inclusion (LinearMap.ker_le_ker_comp q f)
  let q' : LinearMap.ker (f ∘ₗ q) →ₗ[IntGroupRing Γ] LinearMap.ker f :=
    q.restrict fun x hx => hx
  have hq' : Function.Surjective q' := fun a => by
    obtain ⟨x, hx⟩ := hq a
    exact ⟨⟨x, by show f (q x) = 0; rw [hx]; exact a.2⟩, Subtype.ext hx⟩
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property q' π hq'
  refine higmanCondition_of_higmanCriterion hl (S := P) P.not_dvd_index p1l (H0.higmanCriterion_of_isPGroup hl P.isPGroup' p1l ?_)
  refine h0_p1 i q' (Submodule.inclusion_injective _) hq' (fun b => ⟨fun hb => ?_, ?_⟩)
    (fun x hx => Subtype.ext (tf _ (congrArg Subtype.val hx))) hR hB.hm
    (higmanCriterion_of_higmanCondition (higmanCondition_pi_intGroupRing _) _) ι π (LinearMap.congr_fun hι) hπ
  · exact ⟨⟨b, congrArg Subtype.val hb⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    exact Subtype.ext r.2
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
theorem card_mid {V W : Type} [AddCommGroup V] [AddCommGroup W] (g : V →+ W) :
    Nat.card V = Nat.card g.range * Nat.card g.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv]
theorem fin_mid {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (f : U →+ V)
    (g : V →+ W) (h : Exact f g) [Finite U] [Finite W] : Finite V := by
  haveI : Finite g.ker := Finite.of_surjective
    (fun u => (⟨f u, h.apply_apply_eq_zero u⟩ : g.ker)) fun x => by
      obtain ⟨u, hu⟩ := (h x).1 x.2
      exact ⟨u, Subtype.ext hu⟩
  apply Nat.finite_of_card_ne_zero
  rw [card_mid g]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
theorem card_eq_mul_of_shortExact {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (f : U →+ V)
    (g : V →+ W) (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Nat.card V = Nat.card U * Nat.card W := by
  rw [card_mid g, AddMonoidHom.range_eq_top.2 hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq,
    mul_comm, ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv]
variable {Γ : Type} [Group Γ]
abbrev ModuleInvariant (Γ : Type) [Group Γ] : Type 1 := ∀ (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y], ℤ
def IsAdditiveInvariant (l : ℕ) (d : ModuleInvariant Γ) : Prop :=
  ∀ (X Y Z : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y]
    [AddCommGroup Z] [Module (IntGroupRing Γ) Z] (f : X →ₗ[IntGroupRing Γ] Y) (g : Y →ₗ[IntGroupRing Γ] Z), Finite Y →
    (∀ y : Y, l • y = 0) → Injective f → Exact f g → Surjective g → d Y = d X + d Z
def tS (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntGroupRing Γ) A] :
    Submodule (IntGroupRing Γ) A := LinearMap.ker (l • (LinearMap.id : A →ₗ[IntGroupRing Γ] A))
variable {l : ℕ} {d : ModuleInvariant Γ} {X Y Z : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup Y]
  [Module (IntGroupRing Γ) Y] [AddCommGroup Z] [Module (IntGroupRing Γ) Z]
theorem mem_torsionBySubmodule {y : Y} : y ∈ tS Γ l Y ↔ l • y = 0 := by simp [tS]
theorem lt (y : tS Γ l Y) : l • y = 0 := Subtype.ext (mem_torsionBySubmodule.1 y.2)
theorem IsAdditiveInvariant.sub (h : IsAdditiveInvariant l d) (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [Subsingleton Y] :
    d Y = 0 := by
  have := h Y Y Y LinearMap.id LinearMap.id inferInstance (fun _ => Subsingleton.elim _ _)
    injective_id (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => Subsingleton.elim _ _⟩) surjective_id
  omega
theorem IsAdditiveInvariant.iso (h : IsAdditiveInvariant l d) (f : X →ₗ[IntGroupRing Γ] Y) (hf : Bijective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d X = d Y := by
  have := h X Y PUnit f 0 inferInstance hY hf.1 (fun y => ⟨fun _ => hf.2 y, fun _ => rfl⟩)
    fun _ => ⟨0, rfl⟩
  rw [this, h.sub PUnit, add_zero]
theorem IsAdditiveInvariant.mid (h : IsAdditiveInvariant l d) (f : X →ₗ[IntGroupRing Γ] Y) (g : Y →ₗ[IntGroupRing Γ] Z) (e : Exact f g) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d Y = d (LinearMap.range f) + d (LinearMap.range g) :=
  h _ _ _ (LinearMap.range f).subtype g.rangeRestrict inferInstance hY Subtype.val_injective
    (fun y => ⟨fun hy => ⟨⟨y, (e y).1 (congrArg Subtype.val hy)⟩, rfl⟩,
      by rintro ⟨⟨_, x, rfl⟩, rfl⟩; exact Subtype.ext (e.apply_apply_eq_zero x)⟩)
    g.surjective_rangeRestrict
theorem IsAdditiveInvariant.invariant_range_of_injective (h : IsAdditiveInvariant l d) (f : X →ₗ[IntGroupRing Γ] Y) (hf : Injective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d (LinearMap.range f) = d X :=
  (h.iso f.rangeRestrict ⟨fun _ _ e => hf (congrArg Subtype.val e), f.surjective_rangeRestrict⟩
    fun y => Subtype.ext (hY y)).symm
theorem IsAdditiveInvariant.invariant_range_of_surjective (h : IsAdditiveInvariant l d) (f : X →ₗ[IntGroupRing Γ] Y) (hf : Surjective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d (LinearMap.range f) = d Y :=
  h.iso (LinearMap.range f).subtype ⟨Subtype.val_injective, fun y => ⟨⟨y, hf y⟩, rfl⟩⟩ hY
def mt' (l : ℕ) (f : X →ₗ[IntGroupRing Γ] Y) : tS Γ l X →ₗ[IntGroupRing Γ] tS Γ l Y :=
  f.restrict fun x hx => mem_torsionBySubmodule.2 (by rw [← map_nsmul, mem_torsionBySubmodule.1 hx, map_zero])
theorem factor (p : X →ₗ[IntGroupRing Γ] Y) (m : X →ₗ[IntGroupRing Γ] Z) (hp : Surjective p)
    (h : ∀ x, p x = 0 → m x = 0) : ∃ δ : Y →ₗ[IntGroupRing Γ] Z, ∀ x, δ (p x) = m x :=
  ⟨(LinearMap.ker p).liftQ m h ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun x => by
    simp; rfl⟩
theorem snake (l : ℕ) (f : X →ₗ[IntGroupRing Γ] Y) (g : Y →ₗ[IntGroupRing Γ] Z) (hf : Injective f) (e : Exact f g)
    (hg : Surjective g) : ∃ δ : tS Γ l Z →ₗ[IntGroupRing Γ] X ⧸ lS Γ l X,
      Injective (mt' l f) ∧ Exact (mt' l f) (mt' l g) ∧ Exact (mt' l g) δ ∧ Exact δ (mq l f) ∧
      Exact (mq l f) (mq l g) ∧ Surjective (mq l g) := by
  let W : Submodule (IntGroupRing Γ) (Y × X) :=
    LinearMap.ker (l • LinearMap.fst _ Y X - f ∘ₗ LinearMap.snd _ Y X)
  have hW : ∀ w : Y × X, w ∈ W ↔ l • w.1 = f w.2 := fun w => by simp [W, sub_eq_zero]
  have gf := e.apply_apply_eq_zero
  let p : W →ₗ[IntGroupRing Γ] tS Γ l Z := (g ∘ₗ LinearMap.fst _ Y X ∘ₗ W.subtype).codRestrict _ fun w =>
    mem_torsionBySubmodule.2 (by
      show l • g w.1.1 = 0
      rw [← map_nsmul, (hW _).1 w.2, gf])
  have hp : Surjective p := by
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (e (l • y)).1 (by rw [map_nsmul, mem_torsionBySubmodule.1 hz])
    exact ⟨⟨(y, x), (hW _).2 hx.symm⟩, rfl⟩
  obtain ⟨δ, hδ⟩ := factor p ((lS Γ l X).mkQ ∘ₗ LinearMap.snd _ Y X ∘ₗ W.subtype) hp (by
    rintro ⟨⟨y, x⟩, hw⟩ h
    obtain ⟨x', rfl⟩ := (e y).1 (congrArg Subtype.val h)
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_multiplesSubmodule.2 ⟨x', hf (by
      rw [map_nsmul]; exact (hW _).1 hw)⟩))
  have hδ' : ∀ w : W, δ (p w) = Submodule.Quotient.mk w.1.2 := hδ
  refine ⟨δ, fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), fun y => ⟨fun h => ?_, ?_⟩,
    fun z => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, ?_⟩, fun y => ⟨fun h => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨x, hx⟩ := (e y).1 (congrArg Subtype.val h)
    exact ⟨⟨x, mem_torsionBySubmodule.2 (hf (by rw [map_nsmul, hx, mem_torsionBySubmodule.1 y.2, map_zero]))⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (gf x)
  · obtain ⟨⟨⟨y, x⟩, hw⟩, rfl⟩ := hp z
    rw [hδ', Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule] at h
    obtain ⟨x', hx'⟩ := h
    have hx' : l • x' = x := hx'
    have hw' : l • y = f x := (hW _).1 hw
    refine ⟨⟨y - f x', mem_torsionBySubmodule.2 (by rw [smul_sub, ← map_nsmul, hx', hw', sub_self])⟩,
      Subtype.ext ?_⟩
    show g (y - f x') = g y
    rw [map_sub, gf, sub_zero]
  · rintro ⟨y, rfl⟩
    exact hδ' ⟨(y, 0), (hW _).2 (by simpa using mem_torsionBySubmodule.1 y.2)⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapModMultiples_mk, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨_, hδ' ⟨(y, x), (hW _).2 hy⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hp z
    rw [hδ', mapModMultiples_mk, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule]
    exact ⟨_, (hW _).1 w.2⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mapModMultiples_mk, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule] at h
    obtain ⟨z, hz⟩ := h
    obtain ⟨y', rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (e (y - l • y')).1 (by rw [map_sub, map_nsmul, hz, sub_self])
    exact ⟨Submodule.Quotient.mk x, by rw [mapModMultiples_mk, quotient_mk_eq_iff_exists_nsmul, hx]; exact ⟨-y', by rw [smul_neg]; abel⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapModMultiples_mk, mapModMultiples_mk, gf]; rfl
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y, rfl⟩ := hg z
    exact ⟨Submodule.Quotient.mk y, rfl⟩
def HasFiniteTorsionAndCotorsion (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntGroupRing Γ) A] : Prop :=
  Finite (A ⧸ lS Γ l A) ∧ Finite (tS Γ l A)
def hh (l : ℕ) (d : ModuleInvariant Γ) : ModuleInvariant Γ := fun A _ _ => d (A ⧸ lS Γ l A) - d (tS Γ l A)
theorem HasFiniteTorsionAndCotorsion.mid (f : X →ₗ[IntGroupRing Γ] Y) (g : Y →ₗ[IntGroupRing Γ] Z) (hf : Injective f)
    (e : Exact f g) (hg : Surjective g) (hX : HasFiniteTorsionAndCotorsion Γ l X) (hZ : HasFiniteTorsionAndCotorsion Γ l Z) : HasFiniteTorsionAndCotorsion Γ l Y := by
  obtain ⟨δ, -, h2, -, -, h5, -⟩ := snake l f g hf e hg
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hZ
  exact ⟨fin_mid (mq l f).toAddMonoidHom (mq l g).toAddMonoidHom h5,
    fin_mid (mt' l f).toAddMonoidHom (mt' l g).toAddMonoidHom h2⟩
theorem IsAdditiveInvariant.add (h : IsAdditiveInvariant l d) (f : X →ₗ[IntGroupRing Γ] Y) (g : Y →ₗ[IntGroupRing Γ] Z) (hf : Injective f)
    (e : Exact f g) (hg : Surjective g) (hX : HasFiniteTorsionAndCotorsion Γ l X) (hZ : HasFiniteTorsionAndCotorsion Γ l Z) :
    hh l d Y = hh l d X + hh l d Z := by
  obtain ⟨_, _⟩ := hX.mid f g hf e hg hZ
  obtain ⟨δ, h1, h2, h3, h4, h5, h6⟩ := snake l f g hf e hg
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hZ
  have a1 := h.invariant_range_of_injective _ h1 lt
  have a2 := h.mid _ _ h2 lt
  have a3 := h.mid _ _ h3 lt
  have a4 := h.mid _ _ h4 (lq l)
  have a5 := h.mid _ _ h5 (lq l)
  have a6 := h.invariant_range_of_surjective _ h6 (lq l)
  unfold hh
  omega
theorem hasFiniteTorsionAndCotorsion_of_finite [Finite X] : HasFiniteTorsionAndCotorsion Γ l X :=
  ⟨Finite.of_surjective _ (Submodule.Quotient.mk_surjective _), inferInstance⟩
theorem IsAdditiveInvariant.hsub (h : IsAdditiveInvariant l d) (h1 : ∀ x : X, ∃ y, l • y = x) (h2 : ∀ x : X, l • x = 0 → x = 0) :
    HasFiniteTorsionAndCotorsion Γ l X ∧ hh l d X = 0 := by
  haveI : Subsingleton (X ⧸ lS Γ l X) :=
    Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => mem_multiplesSubmodule.2 (h1 x))
  haveI : Subsingleton (tS Γ l X) := ⟨fun a b => Subtype.ext
    ((h2 _ (mem_torsionBySubmodule.1 a.2)).trans (h2 _ (mem_torsionBySubmodule.1 b.2)).symm)⟩
  exact ⟨⟨inferInstance, inferInstance⟩, by unfold hh; rw [h.sub, h.sub, sub_zero]⟩
theorem IsAdditiveInvariant.hkill (h : IsAdditiveInvariant l d) [Finite X] (h1 : ∀ x : X, l • x = 0) : hh l d X = 0 := by
  haveI := (hasFiniteTorsionAndCotorsion_of_finite (Γ := Γ) (l := l) (X := X)).1
  have a := h.iso (lS Γ l X).mkQ ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := mem_multiplesSubmodule.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    exact h1 y, Submodule.mkQ_surjective _⟩ (lq l)
  have b := h.iso (tS Γ l X).subtype ⟨Subtype.val_injective, fun x => ⟨⟨x, mem_torsionBySubmodule.2 (h1 x)⟩, rfl⟩⟩ h1
  unfold hh
  omega
theorem IsAdditiveInvariant.hfin (h : IsAdditiveInvariant l d) (n : ℕ) : ∀ (X : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] [Finite X],
    Nat.card X = n → hh l d X = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ _ _ hn
  by_cases ht : lS Γ l X = ⊤
  · have h1 : Surjective fun x : X => l • x := fun x => mem_multiplesSubmodule.1 (ht ▸ Submodule.mem_top)
    exact (h.hsub h1 fun x hx => (Finite.injective_iff_surjective.2 h1)
      (hx.trans (nsmul_zero l).symm)).2
  · haveI := (hasFiniteTorsionAndCotorsion_of_finite (Γ := Γ) (l := l) (X := X)).1
    rw [h.add (lS Γ l X).subtype (lS Γ l X).mkQ Subtype.val_injective
      (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) hasFiniteTorsionAndCotorsion_of_finite hasFiniteTorsionAndCotorsion_of_finite,
      h.hkill (X := X ⧸ lS Γ l X) (lq l), ih _ ?_ _ rfl, add_zero]
    rw [← hn]
    exact Finite.card_subtype_lt (by
      by_contra hc
      exact ht (eq_top_iff.2 fun x _ => by_contra fun hx => hc ⟨x, hx⟩) : ∃ x, x ∉ lS Γ l X).choose_spec
end TateCohomologyVanishing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
variable {Γ : Type} [Group Γ] [Fintype Γ] {l : ℕ} {d : ModuleInvariant Γ} {X Y Z M : Type} [AddCommGroup X]
  [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup Z] [Module (IntGroupRing Γ) Z]
  [AddCommGroup M] [Module (IntGroupRing Γ) M]
theorem fgZ (h : Module.Finite (IntGroupRing Γ) X) : Module.Finite ℤ X := Module.Finite.trans (IntGroupRing Γ) X
omit [Fintype Γ] in
theorem fg_inj (f : X →ₗ[IntGroupRing Γ] Y) (hf : Injective f) (h : Module.Finite ℤ Y) : Module.Finite ℤ X :=
  Module.Finite.of_injective f.toAddMonoidHom.toIntLinearMap hf
omit [Fintype Γ] in
theorem fg_surj (f : X →ₗ[IntGroupRing Γ] Y) (hf : Surjective f) (h : Module.Finite ℤ X) :
    Module.Finite ℤ Y := Module.Finite.of_surjective f.toAddMonoidHom.toIntLinearMap hf
omit [Fintype Γ] in
theorem hasFiniteTorsionAndCotorsion_of_moduleFinite (hl : l ≠ 0) (h : Module.Finite ℤ X) : HasFiniteTorsionAndCotorsion Γ l X := by
  have t : ∀ (A : Type) [AddCommGroup A], Module.Finite ℤ A → (∀ a : A, l • a = 0) → Finite A :=
    fun A _ _ hA => Module.finite_of_fg_torsion A fun x =>
      ⟨⟨l, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hl)⟩, by simpa using hA x⟩
  exact ⟨t _ (fg_surj (lS Γ l X).mkQ (Submodule.mkQ_surjective _) h) (lq l),
    t _ (fg_inj (tS Γ l X).subtype Subtype.val_injective h) lt⟩
theorem IsAdditiveInvariant.isAdd (hl : l ≠ 0) (h : IsAdditiveInvariant l d) : Add (Γ := Γ) fun X => hh l d X := by
  refine ⟨fun X Y Z f g hY hf e hg => ?_, fun X _ => h.hfin _ X rfl⟩
  haveI := fgZ hY
  exact h.add f g hf e hg
    (hasFiniteTorsionAndCotorsion_of_moduleFinite hl (Module.Finite.of_injective f.toAddMonoidHom.toIntLinearMap hf))
    (hasFiniteTorsionAndCotorsion_of_moduleFinite hl (Module.Finite.of_surjective g.toAddMonoidHom.toIntLinearMap hg))
omit [Fintype Γ] in
theorem p1_seq (π : X →ₗ[IntGroupRing Γ] Y) (tf : ∀ x : X, l • x = 0 → x = 0)
    (hs : ∀ a, ∃ p b, a = π p + l • b) : ∃ (α : tS Γ l Y →ₗ[IntGroupRing Γ] P1 l π)
    (β : P1 l π →ₗ[IntGroupRing Γ] X ⧸ lS Γ l X), Injective α ∧ Exact α β ∧ Exact β (mq l π) ∧
    Surjective (mq l π) := by
  let α0 : tS Γ l Y →ₗ[IntGroupRing Γ] S1 l π := (LinearMap.inr _ X Y ∘ₗ (tS Γ l Y).subtype).codRestrict _
    fun a => mem_S1.2 (by simpa using (mem_torsionBySubmodule.1 a.2).symm)
  obtain ⟨β, hβ⟩ := factor (Z := X ⧸ lS Γ l X) (Y := P1 l π) (Submodule.mkQ _)
    ((lS Γ l X).mkQ ∘ₗ LinearMap.fst _ X Y ∘ₗ (S1 l π).subtype) (Submodule.mkQ_surjective _)
    fun x hx => by
      obtain ⟨p, hp, -⟩ := (quotient_mk_eq_iff_exists_smul (x := x) (y := 0)).1 hx
      exact (Submodule.Quotient.mk_eq_zero _).2 (mem_multiplesSubmodule.2 ⟨p, by simpa using hp⟩)
  have hβ' : ∀ x, β (Submodule.Quotient.mk x) = Submodule.Quotient.mk x.1.1 := hβ
  refine ⟨Submodule.mkQ _ ∘ₗ α0, β, fun a b h => ?_, fun x => ⟨fun h => ?_, ?_⟩,
    fun x => ⟨fun h => ?_, ?_⟩, fun y => ?_⟩
  · obtain ⟨p, h1, h2⟩ := (quotient_mk_eq_iff_exists_smul (x := α0 a) (y := α0 b)).1 h
    have h1 : l • p = 0 - 0 := h1
    have h2 : π p = a - b := h2
    rw [tf p (by simpa using h1), map_zero] at h2
    exact Subtype.ext (sub_eq_zero.1 h2.symm)
  · obtain ⟨⟨⟨p, a⟩, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hβ', Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule] at h
    obtain ⟨p0, h⟩ := h
    have h : l • p0 = p := h
    have hx' : π p = l • a := mem_S1.1 hx
    refine ⟨⟨a - π p0, mem_torsionBySubmodule.2 (by rw [smul_sub, ← map_nsmul, h, hx', sub_self])⟩, ?_⟩
    refine (quotient_mk_eq_iff_exists_smul.2 ⟨p0, ?_, ?_⟩).symm
    · show l • p0 = p - 0
      rw [h, sub_zero]
    · show π p0 = a - (a - π p0)
      abel
  · rintro ⟨a, rfl⟩
    exact hβ' (α0 a)
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapModMultiples_mk, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨_, hβ' ⟨(p, a), mem_S1.2 ha.symm⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hβ', mapModMultiples_mk, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule]
    exact ⟨_, (mem_S1.1 x.2).symm⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨p, b, rfl⟩ := hs y
    exact ⟨Submodule.Quotient.mk p, by rw [mapModMultiples_mk, quotient_mk_eq_iff_exists_nsmul]; exact ⟨-b, by rw [smul_neg]; abel⟩⟩
def Eqv (S : Subgroup Γ) (Y M : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup M]
    [Module (IntGroupRing Γ) M] : AddSubgroup (Y →+ M) where
  carrier := {f | ∀ g ∈ S, ∀ y, f (o g • y) = o g • f y}
  add_mem' := fun hx hy g hg y => by simp [hx g hg, hy g hg]
  zero_mem' := fun g _ y => by simp
  neg_mem' := fun hx g hg y => by simp [hx g hg]
theorem equivariantHomCard_eq_card_zpowers (g : Γ) : eg g Y M = Nat.card (Eqv (Subgroup.zpowers g) Y M) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ⟨fun h k hk y => ?_,
    fun h => h g (Subgroup.mem_zpowers g)⟩)
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 hk
  induction n with
  | zero => simp [o1]
  | succ n ih =>
    show f (o (g ^ (n + 1)) • y) = o (g ^ (n + 1)) • f y
    rw [pow_succ', ← oo, h, ← oo]
    exact congrArg _ (ih (Subgroup.npow_mem_zpowers g n))
def pre (S : Subgroup Γ) (M : Type) [AddCommGroup M] [Module (IntGroupRing Γ) M] (f : X →ₗ[IntGroupRing Γ] Y) :
    Eqv S Y M →+ Eqv S X M where
  toFun φ := ⟨φ.1.comp f.toAddMonoidHom, fun g hg x => by
    show φ.1 (f (o g • x)) = _
    rw [map_smul, φ.2 g hg]; rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl
omit [Fintype Γ] in
theorem pre_inj (S : Subgroup Γ) (g : Y →ₗ[IntGroupRing Γ] Z) (hg : Surjective g) :
    Injective (pre S M g) := fun a b h => Subtype.ext (AddMonoidHom.ext fun z => by
  obtain ⟨y, rfl⟩ := hg z
  exact DFunLike.congr_fun (congrArg Subtype.val h) y)
omit [Fintype Γ] in
theorem pre_desc (S : Subgroup Γ) (g : Y →ₗ[IntGroupRing Γ] Z) (hg : Surjective g) (φ : Eqv S Y M)
    (h : ∀ y, g y = 0 → φ.1 y = 0) : ∃ ψ, pre S M g ψ = φ := by
  let ψ := g.toAddMonoidHom.liftOfSurjective hg ⟨φ.1, h⟩
  have hψ : ∀ y, ψ (g y) = φ.1 y := fun y =>
    g.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨φ.1, h⟩ y
  refine ⟨⟨ψ, fun k hk z => ?_⟩, Subtype.ext (AddMonoidHom.ext hψ)⟩
  obtain ⟨y, rfl⟩ := hg z
  rw [← map_smul, hψ, hψ, φ.2 k hk]
theorem eqv_mul (hl : l.Prime) {S : Subgroup Γ} (hM : HigmanCriterion S M) (f : X →ₗ[IntGroupRing Γ] Y)
    (g : Y →ₗ[IntGroupRing Γ] Z) (hY : ∀ y : Y, l • y = 0) (hf : Injective f) (e : Exact f g)
    (hg : Surjective g) :
    Nat.card (Eqv S Y M) = Nat.card (Eqv S Z M) * Nat.card (Eqv S X M) := by
  refine card_eq_mul_of_shortExact (pre S M g) (pre S M f) (pre_inj S g hg) (fun φ => ⟨fun h => ?_, ?_⟩) fun φ => ?_
  · refine pre_desc S g hg φ fun y hy => ?_
    obtain ⟨x, rfl⟩ := (e y).1 hy
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · rintro ⟨ψ, rfl⟩
    refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
    show ψ.1 (g (f x)) = 0
    rw [e.apply_apply_eq_zero, map_zero]
  · obtain ⟨r, hr⟩ := retr hl hY f.toAddMonoidHom hf
    have hr : ∀ x, r (f x) = x := hr
    obtain ⟨θ, hθ⟩ := hM
    refine ⟨⟨{ toFun := fun y => ∑ k : S, o (k : Γ) • θ (φ.1 (r (o (k : Γ)⁻¹ • y)))
               map_zero' := by simp
               map_add' := fun a b => by simp [Finset.sum_add_distrib] }, fun h hh y => ?_⟩,
      Subtype.ext (AddMonoidHom.ext fun x => ?_)⟩
    · show ∑ k : S, _ = o h • ∑ k : S, _
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : S))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [← mul_smul, mul_assoc, ← map_mul]
    · show ∑ k : S, o (k : Γ) • θ (φ.1 (r (o (k : Γ)⁻¹ • f x))) = φ.1 x
      rw [← hθ (φ.1 x)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← f.map_smul, hr, φ.2 _ (S.inv_mem k.2)]
theorem equivariantHomCard_eq_quotient_multiples (g : Γ) (hM : ∀ m : M, l • m = 0) : eg g Y M = eg g (Y ⧸ lS Γ l Y) M := by
  rw [equivariantHomCard_eq_card_zpowers, equivariantHomCard_eq_card_zpowers]
  refine (Nat.card_eq_of_bijective (pre _ M (lS Γ l Y).mkQ)
    ⟨pre_inj _ _ (Submodule.mkQ_surjective _), fun φ =>
      pre_desc _ _ (Submodule.mkQ_surjective _) φ fun y hy => ?_⟩).symm
  obtain ⟨z, rfl⟩ := mem_multiplesSubmodule.1 ((Submodule.Quotient.mk_eq_zero _).1 hy)
  rw [map_nsmul, hM]
theorem equivariantHomCard_ne_zero (g : Γ) [Finite Y] [Finite M] : eg g Y M ≠ 0 := by
  haveI : Finite (Y →+ M) := DFunLike.finite _
  rw [equivariantHomCard_eq_card_zpowers]
  exact Nat.card_pos.ne'
theorem isAdditiveInvariant_equivariantHomCard (hl : l.Prime) [Finite M] (hM : ∀ m : M, l • m = 0) (g : Γ) (hg : ¬ l ∣ orderOf g)
    (p : ℕ) : IsAdditiveInvariant (Γ := Γ) l fun Y _ _ => ((eg g Y M).factorization p : ℤ) := by
  intro X Y Z _ _ _ _ _ _ f k _ hY hf e hk
  haveI := Finite.of_injective f hf
  haveI := Finite.of_surjective k hk
  have := eqv_mul hl (higmanCriterion_of_not_dvd_card hl (S := Subgroup.zpowers g) (by rwa [Nat.card_zpowers]) hM)
    f k hY hf e hk
  rw [← equivariantHomCard_eq_card_zpowers, ← equivariantHomCard_eq_card_zpowers, ← equivariantHomCard_eq_card_zpowers] at this
  simp only [this, Nat.factorization_mul (equivariantHomCard_ne_zero g) (equivariantHomCard_ne_zero g), Finsupp.add_apply]
  push_cast
  ring
end TateCohomologyVanishing
open TateCohomologyVanishing
theorem euler : T.Euler := by
  intro l Γ _ _ A E M _ _ _ _ _ _ _ m n φ j π hl hM hE hj h0 hdiv htf hπ heu
  have tfp : ∀ (k : ℕ) (x : Fin k → IntGroupRing Γ), l • x = 0 → x = 0 := fun k x hx =>
    funext fun i => intGroupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero _ (congrFun hx i)
  have fp : ∀ k : ℕ, HasFiniteTorsionAndCotorsion Γ l (Fin k → IntGroupRing Γ) := fun k => hasFiniteTorsionAndCotorsion_of_moduleFinite hl.ne_zero (fgZ (Γ := Γ) inferInstance)
  have fΛ : HasFiniteTorsionAndCotorsion Γ l (IntGroupRing Γ) := hasFiniteTorsionAndCotorsion_of_moduleFinite hl.ne_zero (fgZ (Γ := Γ) inferInstance)
  have fE : HasFiniteTorsionAndCotorsion Γ l E := hasFiniteTorsionAndCotorsion_of_moduleFinite hl.ne_zero (fgZ hE)
  have fR : HasFiniteTorsionAndCotorsion Γ l (LinearMap.range φ) := hasFiniteTorsionAndCotorsion_of_moduleFinite hl.ne_zero (fg_inj
    (LinearMap.range φ).subtype Subtype.val_injective (fgZ (Γ := Γ) inferInstance))
  let j' : E →ₗ[IntGroupRing Γ] LinearMap.ker φ := j.codRestrict _ h0
  have hj' : Injective j' := fun _ _ e => hj (congrArg Subtype.val e)
  have e1 := LinearMap.exact_map_mkQ_range j'
  have e2 : Exact (LinearMap.ker φ).subtype φ.rangeRestrict := fun a =>
    ⟨fun h => ⟨⟨a, congrArg Subtype.val h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact Subtype.ext a.2⟩
  have hQ : ∀ d : ModuleInvariant Γ, IsAdditiveInvariant l d → HasFiniteTorsionAndCotorsion Γ l (LinearMap.ker φ ⧸ LinearMap.range j') ∧
      hh l d (LinearMap.ker φ ⧸ LinearMap.range j') = 0 := fun d hd => by
    refine hd.hsub (fun x => ?_) fun x hx => ?_
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨e, a, ha, h⟩ := hdiv x x.2
      refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
      rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨-e, Subtype.ext ?_⟩
      show j (-e) = l • a - x
      rw [h, map_neg]; abel
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨e, he⟩ := hx
      obtain ⟨e', he'⟩ := htf x e (congrArg Subtype.val he).symm
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨e', Subtype.ext he'⟩
  have fQ := (hQ (fun _ _ _ => 0) (by intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl)).1
  have fK := fE.mid j' _ hj' e1 (Submodule.mkQ_surjective _) fQ
  have fA := fK.mid _ _ Subtype.val_injective e2 φ.surjective_rangeRestrict fR
  obtain ⟨α, β, s1, s2, s3, s4⟩ := p1_seq π (tfp n) hπ
  haveI := fA.1
  haveI := fA.2
  haveI := (fp n).1
  haveI := (fp m).1
  haveI := fΛ.1
  haveI : Finite (P1 l π) := fin_mid α.toAddMonoidHom β.toAddMonoidHom s2
  refine ⟨this, fun g hg => ?_⟩
  rw [equivariantHomCard_eq_quotient_multiples (Y := Fin m → IntGroupRing Γ) g hM, equivariantHomCard_eq_quotient_multiples (Y := Fin n → IntGroupRing Γ) g hM, equivariantHomCard_eq_quotient_multiples (Y := IntGroupRing Γ) g hM]
  refine Nat.eq_of_factorization_eq (mul_ne_zero (equivariantHomCard_ne_zero g) (equivariantHomCard_ne_zero g))
    (mul_ne_zero (equivariantHomCard_ne_zero g) (equivariantHomCard_ne_zero g)) fun p => ?_
  simp only [Nat.factorization_mul (equivariantHomCard_ne_zero g) (equivariantHomCard_ne_zero g), Finsupp.add_apply]
  have hd := isAdditiveInvariant_equivariantHomCard hl hM g hg p
  have key : ∀ d : ModuleInvariant Γ, IsAdditiveInvariant l d → d ((Fin m → IntGroupRing Γ) ⧸ lS Γ l (Fin m → IntGroupRing Γ)) + d (P1 l π) =
      d ((Fin n → IntGroupRing Γ) ⧸ lS Γ l (Fin n → IntGroupRing Γ)) + d (IntGroupRing Γ ⧸ lS Γ l (IntGroupRing Γ)) := fun d hd => by
    have a1 : hh l d ((Fin m → IntGroupRing Γ) ⧸ LinearMap.range φ) = hh l d E + hh l d (IntGroupRing Γ) :=
      heu _ (hd.isAdd hl.ne_zero)
    have a2 := hd.add j' _ hj' e1 (Submodule.mkQ_surjective _) fE fQ
    have a3 := hd.add _ _ Subtype.val_injective e2 φ.surjective_rangeRestrict fK fR
    have a4 := hd.add _ _ Subtype.val_injective (LinearMap.exact_subtype_mkQ (LinearMap.range φ))
      (Submodule.mkQ_surjective _) fR (hasFiniteTorsionAndCotorsion_of_moduleFinite hl.ne_zero (fgZ (Γ := Γ) inferInstance))
    have a5 := (hQ d hd).2
    have b1 := hd.invariant_range_of_injective _ s1 p1l
    have b2 := hd.mid _ _ s2 p1l
    have b3 := hd.mid _ _ s3 (lq l)
    have b4 := hd.invariant_range_of_surjective _ s4 (lq l)
    haveI : Subsingleton (tS Γ l (Fin m → IntGroupRing Γ)) := ⟨fun a b => Subtype.ext
      ((tfp _ _ (mem_torsionBySubmodule.1 a.2)).trans (tfp _ _ (mem_torsionBySubmodule.1 b.2)).symm)⟩
    haveI : Subsingleton (tS Γ l (IntGroupRing Γ)) := ⟨fun a b => Subtype.ext
      ((intGroupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero a.1 (mem_torsionBySubmodule.1 a.2)).trans (intGroupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero b.1 (mem_torsionBySubmodule.1 b.2)).symm)⟩
    have c1 : hh l d (Fin m → IntGroupRing Γ) = d ((Fin m → IntGroupRing Γ) ⧸ lS Γ l (Fin m → IntGroupRing Γ)) := by
      unfold hh; rw [hd.sub (tS Γ l (Fin m → IntGroupRing Γ)), sub_zero]
    have c2 : hh l d (IntGroupRing Γ) = d (IntGroupRing Γ ⧸ lS Γ l (IntGroupRing Γ)) := by
      unfold hh; rw [hd.sub (tS Γ l (IntGroupRing Γ)), sub_zero]
    have c3 : hh l d A = d (A ⧸ lS Γ l A) - d (tS Γ l A) := rfl
    omega
  exact_mod_cast key _ hd
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
