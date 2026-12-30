import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.ContinuousFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.InverseGamma
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open NumberField Filter Topology Rec
open ThetaClass (nrm)
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime] [Fintype ι] {K : ι → Type} [∀ i, NormedField (K i)]
  [∀ i, NormedAlgebra ℚ_[p] (K i)] [∀ i, FiniteDimensional ℚ_[p] (K i)] [∀ i, IsUltrametricDist (K i)]
  (e : ℂ →+* ℂ_[p]) (j : ∀ i, F →+* K i) (cx : ∀ i, Emb p (K i) → F →+* ℂ) (P Mx : Set (Pl F))

structure Places where
  pl : (F →+* ℂ) → Pl F
  v : ι → Pl F
  cmp : ∀ τ, Cmp (e.comp τ) (pl τ)
  compl : ∀ i, TateFactorsClassNumber.Lat.IsCompl p (v i) (j i)
  inj : Function.Injective v
  range : Set.range v = Mx
  hcx : ∀ i τ x, e (cx i τ x) = τ (j i x)
  uncurryInjective : Function.Injective (Sigma.uncurry cx)
  conto : ∀ i τ, pl τ = v i ↔ ∃ s, cx i s = τ
  sub : P ⊆ .range pl
  et : ∃ τ, pl τ ∉ P ∪ Mx
  po : ∃ τ, pl τ ∈ P \ Mx

def sel (v : Pl F) (z : F × F) : F := if v ∈ P then z.2 else z.1

namespace Places
variable {e j cx P Mx} (S : Places e j cx P Mx) {f : F × F → ℂ_[p]}

def N (y : F) : ℂ_[p] := ∏ τ with S.pl τ ∈ P \ Mx, e (τ y)

def four : (F × F → ℂ_[p]) →ₗ[ℂ_[p]] F × F → ℂ_[p] := .pi fun z => S.N z.2⁻¹ • .proj (z.1, z.2⁻¹)

theorem four_apply (z) : S.four f z = S.N z.2⁻¹ * f (z.1, z.2⁻¹) := rfl

def mon (a : (F →+* ℂ) → ℕ) (z : F × F) : ℂ_[p] := ∏ τ with S.pl τ ∉ Mx, e (τ (sel P (S.pl τ) z)) ^ a τ

def mix (Ψ : ∀ i, K i → ℂ_[p]) (z : F × F) : ℂ_[p] := ∏ i, Ψ i (j i (sel P (S.v i) z))

def IsMixedContinuous (f : F × F → ℂ_[p]) : Prop := IsCts (P ∪ Mx) (P \ Mx) (.range S.pl \ (P ∪ Mx)) f

def wt (k : (F →+* ℂ) → ℤ) (τ : F →+* ℂ) : ℤ := if S.pl τ ∈ P then 1 - k τ else k τ

theorem val_p {v} (h : v ∈ Set.range S.pl) : v.valuation F p < 1 := by
  obtain ⟨τ, rfl⟩ := h; simpa [LF.norm_p_lt p ℂ_[p]] using (S.cmp τ 1 p).not

theorem norm_N (h : S.IsMixedContinuous f) {z} (ne : f z ≠ 0) : ‖S.N z.2‖ = 1 := (norm_prod _ _).trans <|
  Finset.prod_eq_one fun τ m => (S.cmp τ).eq_one.2 ((h.supp.choose_spec.2 z.1 z.2 ne).2.2 _ (Finset.mem_filter.1 m).2)

theorem isMixedContinuous_fourier (h : S.IsMixedContinuous f) : S.IsMixedContinuous (S.four f) := by
  have fin := (Set.finite_range _).subset S.sub
  refine isCts_comp_inv_snd (f := fun z => S.N z.2 * f z) ?_ hp.1.ne_zero fun v hv => S.val_p (S.sub hv.1)
  suffices ∀ s : Finset _, (∀ τ ∈ s, S.pl τ ∈ P \ Mx) → S.IsMixedContinuous fun z => (∏ τ ∈ s, e (τ z.2)) * f z from this _ (by simp)
  intro s hs
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons τ s _ ih =>
    rw [Finset.forall_mem_cons] at hs; simp only [Finset.prod_cons, mul_assoc]
    exact isCts_snd_mul (ih hs.2) (fin.union (S.range ▸ Set.finite_range S.v)) fin.diff hp.1.ne_zero (LF.norm_p_lt p _) (S.cmp τ) hs.1

theorem lc (h : S.IsMixedContinuous f) {Ψ : ∀ i, K i → ℂ_[p]} (hΨ : ∀ i, IsLocallyConstant (Ψ i)) {z₀} (h0 : S.mix Ψ z₀ ≠ 0) {a}
    (l : LC Pᶜ P (S.mix Ψ * (f / S.mon a))) : (∀ z, f z ≠ 0 → S.mon a z ≠ 0) ∧ LC (P ∪ Mx)ᶜ (P \ Mx) (f / S.mon a) ∧
      ∀ z, ∃ z', S.mix Ψ z' ≠ 0 ∧ (f / S.mon a) z' = (f / S.mon a) z := by
  choose b b1 b2 using fun n : ℕ => HeckeSeries₂.approx (S.range ▸ Set.finite_range S.v : Mx.Finite) (Nat.cast_ne_zero.2 n.factorial_ne_zero) fun _ => 1
  let w (z : F × F) (n) := z + b n • (z₀ - z)
  have sw (v z n) : sel P v (w z n) = sel P v z + b n * (sel P v z₀ - sel P v z) := by unfold sel; split_ifs <;> rfl
  have near (z) {M : ℕ} (hM : 0 < M) : ∀ᶠ n in atTop, Near (P ∪ Mx)ᶜ M (w z n).1 z.1 ∧ Near (P \ Mx) M (w z n).2 z.2 := by
    filter_upwards [ev_fact (z₀ - z).1 (Nat.cast_ne_zero.2 hM.ne'), ev_fact (z₀ - z).2 (Nat.cast_ne_zero.2 hM.ne')] with n h1 h2
    exact ⟨fun v hv => by simpa [w] using h1 v _ (b2 n v (hv ∘ .inr)), fun v hv => by simpa [w] using h2 v _ (b2 n v hv.2)⟩
  have t1 (z) : ∀ᶠ n in atTop, S.mix Ψ (w z n) = S.mix Ψ z₀ := by
    refine (eventually_all.2 fun i => ?_).mono fun n h => Fintype.prod_congr _ _ h
    refine Tendsto.eventually (f := fun n => j i (sel P (S.v i) (w z n))) ?_ ((hΨ i).eventually_eq (j i (sel P (S.v i) z₀)))
    have := Cmp.tendsto (b := fun n => b n - 1) (S.compl i).le hp.1.ne_zero (LF.norm_p_lt p _) fun c hc =>
      (ev_fact 1 hc).mono fun n h => by simpa using h _ _ (b1 n ⟨_, S.range.le ⟨i, rfl⟩⟩)
    simpa [sw] using ((this.add_const 1).mul_const (j i (sel P (S.v i) z₀ - sel P (S.v i) z))).const_add (j i (sel P (S.v i) z))
  have t2 (z) (ne : S.mon a z ≠ 0) : Tendsto (fun n => (f / S.mon a) (w z n)) atTop (𝓝 ((f / S.mon a) z)) := by
    refine .div (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_) (tendsto_finset_prod _ fun τ m => .pow ?_ _) ne
    · obtain ⟨M, hM, h⟩ := h.cont ε hε
      exact (near z hM).mono fun n e => mem_closedBall_iff_norm.2 (h _ _ _ _ e.1 e.2)
    have := (S.cmp τ).tendsto (b := b) hp.1.ne_zero (LF.norm_p_lt p _) fun c hc =>
      (ev_fact 1 hc).mono fun n h => by simpa using h _ _ (b2 n _ (Finset.mem_filter.1 m).2)
    simpa [sw] using (this.mul_const (e (τ (sel P (S.pl τ) z₀ - sel P (S.pl τ) z)))).const_add (e (τ (sel P (S.pl τ) z)))
  obtain ⟨M, hM, l⟩ := l
  have ne {z z' : F × F} (ne : f z ≠ 0) (n1 : Near (P ∪ Mx)ᶜ (M * p) z.1 z'.1) (n2 : Near (P \ Mx) (M * p) z.2 z'.2) : S.mon a z' ≠ 0 := by
    obtain ⟨-, s1, s2⟩ := h.supp.choose_spec.2 z.1 z.2 ne
    obtain ⟨σ, hσ⟩ := S.et; obtain ⟨τ, hτ⟩ := S.po
    have u1 := ne_zero_of_eq_one (near_unit n1 hσ (S.val_p ⟨_, rfl⟩) (s1 _ ⟨⟨_, rfl⟩, hσ⟩)).1
    have u2 := ne_zero_of_eq_one (near_unit n2 hτ (S.val_p ⟨_, rfl⟩) (s2 _ hτ)).1
    exact Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (by unfold sel; split_ifs; exacts [by simpa using u2, by simpa using u1])
  have ne' (z) (h : f z ≠ 0) : S.mon a z ≠ 0 := ne h (by simp [Near]) (by simp [Near])
  have lc : LC (P ∪ Mx)ᶜ (P \ Mx) (f / S.mon a) := .of_ne (mul_pos hM hp.1.pos) fun z z' h n1 n2 => by
    replace h := (div_ne_zero_iff.1 h).1
    refine tendsto_nhds_unique_of_eventuallyEq (t2 z (ne' z h)) (t2 z' (ne h n1 n2)) ?_
    have key (x x' c : F) : ∀ᶠ n in atTop, ∀ v : Pl F, (v ∉ Mx → v.valuation F (x - x') ≤ v.valuation F M) →
        v.valuation F (x + b n * (c - x) - (x' + b n * (c - x'))) ≤ v.valuation F M := by
      filter_upwards [ev_fact (x - x') (Nat.cast_ne_zero.2 hM.ne')] with n h1 v h2
      rw [show x + b n * (c - x) - (x' + b n * (c - x')) = -((b n - 1) * (x - x')) by ring, Valuation.map_neg]
      by_cases hv : v ∈ Mx; · exact h1 v _ (b1 n ⟨v, hv⟩)
      rw [map_mul]; exact mul_le_of_le_one_of_le (Valuation.map_sub_le _ ((b2 n v hv).trans (HeckeSeries₂.val_nat _ _)) (by simp)) (h2 hv)
    filter_upwards [t1 z, t1 z', key z.1 z'.1 z₀.1, key z.2 z'.2 z₀.2] with n e1 e2 k1 k2
    have := l (w z n) (w z' n) (fun v hv => k1 v fun m => near_dvd n1 (dvd_mul_right _ _) v (·.elim hv m))
      fun v hv => k2 v fun m => near_dvd n2 (dvd_mul_right _ _) v ⟨hv, m⟩
    rw [Pi.mul_apply, Pi.mul_apply, e1, e2] at this; exact mul_left_cancel₀ h0 this
  refine ⟨ne', lc, fun z => ?_⟩
  obtain ⟨M, hM, l⟩ := lc; obtain ⟨n, e, n1, n2⟩ := ((t1 z).and (near z hM)).exists
  exact ⟨_, e.trans_ne h0, l _ _ n1 n2⟩

variable {k : (F →+* ℂ) → ℤ} {a : (F →+* ℂ) → ℕ} {χ ε : ∀ i, K i →*₀ ℂ_[p]} {Ψ : ∀ i, K i → ℂ_[p]} {γ : Fˣ} {φ : F × UnitsAt P → ℂ}
  (h : S.IsMixedContinuous f) (ha : ∀ τ, S.pl τ ∉ Mx → (a τ : ℤ) = -S.wt k τ)
  (hε : ∀ i (U : Unif p (K i)) x (r : ℤ), ‖x‖ = ‖U.π‖ ^ r → ε i x = algChar 1 x / ((p : ℂ_[p]) ^ U.f) ^ r)
  (hΨ : ∀ i y, Ψ i y = if ‖y‖ = ‖j i (sel P (S.v i) (γ, γ.1⁻¹))‖ then algChar (fun τ => S.wt k (cx i τ)) y / χ i y else 0)
  (hγ : γ ∈ UnitsAt (.range S.pl \ Mx)) (sup : ∀ x, φ x ≠ 0 → ∀ v ∈ Set.range S.pl \ P, v.valuation F x.1 = 1)
  (eq : ∀ (x : F) (y : UnitsAt P), (∀ v ∈ Set.range S.pl \ P, v.valuation F x = 1) →
    e (φ (x, y)) * ∏ i, (if S.v i ∈ P then ε i (j i (γ * y.1)) / χ i (j i (γ * y.1)) else χ i (j i (γ * x))) =
      f (γ * x, γ * y.1) * ∏ τ, e (τ (sel P (S.pl τ) (x, y.1))) ^ k τ)
include h ha hε hΨ hγ sup eq

set_option maxHeartbeats 500000 in
theorem formula (z) : e (φ z) = (S.mix Ψ * (e (nrm P γ / ∏ τ, τ γ ^ k τ) • S.four f / S.mon a)) (γ * z.1, (γ.1 * z.2.1)⁻¹) := by
  obtain ⟨x, y⟩ := z
  simp only [Pi.mul_apply, Pi.div_apply, Pi.smul_apply, four_apply, inv_inv, smul_eq_mul]
  by_cases hx : ∀ v ∈ Set.range S.pl \ P, v.valuation F x = 1; swap
  · rw [not_imp_comm.1 (sup (x, y)) hx, map_zero, eq_comm]
    push Not at hx; obtain ⟨v, hv, hx⟩ := hx
    by_cases m : v ∈ Mx
    · obtain ⟨i, rfl⟩ := S.range.ge m
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
      rw [hΨ, if_neg]; rw [(S.compl i).eq_iff]; simpa [sel, hv.2]
    · have : f (γ * x, γ * y.1) = 0 := by_contra fun ne => hx (by
        simpa [hγ v ⟨hv.1, m⟩] using (h.supp.choose_spec.2 _ _ ne).2.1 v ⟨hv.1, (·.elim hv.2 m)⟩)
      simp [this]
  have x0 : x ≠ 0 := by rintro rfl; obtain ⟨τ, h⟩ := S.et; simpa using hx _ ⟨⟨τ, rfl⟩, h ∘ .inl⟩
  have y0 : γ.1 * y.1 ≠ 0 := by simp
  specialize eq x y hx
  let A (τ) := e (τ (sel P (S.pl τ) (γ * x, γ * y.1))) ^ k τ
  have pw {u : ℂ_[p]} (hu : u ≠ 0) (r : ℤ) : u⁻¹ ^ (1 - r) * u = u ^ r := by rw [inv_zpow', ← zpow_add_one₀ hu]; simp
  have e1 : S.N (γ * y.1) / S.mon a (γ * x, (γ.1 * y.1)⁻¹) = ∏ τ with S.pl τ ∉ Mx, A τ := by
    simp only [N, mon, Finset.prod_filter, ← Finset.prod_div_distrib]; congr! 1 with τ
    by_cases m : S.pl τ ∈ Mx; · simp [m]
    rw [← zpow_natCast, ha τ m, zpow_neg]
    by_cases s : S.pl τ ∈ P <;> simp only [A, sel, wt, Set.mem_diff, m, s, not_false_iff, and_true, if_true, if_false, div_inv_eq_mul, one_mul, map_inv₀]
    exact (mul_comm _ _).trans (pw (u := e (τ (γ * y.1))) (by simp) _)
  have e2 : nrm P γ = ∏ i, if S.v i ∈ P then ((S.v i).asIdeal.absNorm : ℂ) ^ ord (S.v i) γ else 1 := by
    rw [nrm, finprod_mem_def, finprod_eq_prod_of_mulSupport_subset (s := Finset.univ.map ⟨_, S.inj⟩), Finset.prod_map]; · rfl
    refine Function.mulSupport_subset_iff'.2 fun v hv => Set.mulIndicator_apply_eq_one.2 fun s => ?_
    rw [(HeckeSeries₂.ord_eq_zero v γ.ne_zero).2 (hγ v ⟨S.sub s, fun m => hv (by simpa using S.range.ge m)⟩), zpow_zero]
  have e3 : S.mix Ψ (γ * x, (γ.1 * y.1)⁻¹) * e (nrm P γ) *
      ∏ i, (if S.v i ∈ P then ε i (j i (γ * y.1)) / χ i (j i (γ * y.1)) else χ i (j i (γ * x))) = ∏ τ with S.pl τ ∈ Mx, A τ := by
    have : Finset.univ.filter (S.pl · ∈ Mx) = Finset.univ.map ⟨_, S.uncurryInjective⟩ := by
      ext τ; simp [Sigma.uncurry, ← S.conto]; rw [← Set.ext_iff.1 S.range]; simp [eq_comm]
    rw [this, Finset.prod_map, Fintype.prod_sigma, e2, map_prod, mix, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr! 1 with i
    have pc (τ) := (S.conto i _).2 ⟨τ, rfl⟩
    simp only [Function.Embedding.coeFn_mk, Sigma.uncurry, A, pc, S.hcx, hΨ, (S.compl i).eq_iff, wt, sel]
    by_cases s : S.v i ∈ P <;> simp only [s, if_true, if_false]
    · obtain ⟨U⟩ := LF.nonempty_unif (p := p) (K := K i)
      rw [if_pos (by simp [y.2 _ s]), hε i U _ (ord (S.v i) γ) (by rw [← (S.compl i).norm_eq U γ.ne_zero, (S.compl i).eq_iff]; simp [y.2 _ s]),
        (S.compl i).absNorm, LF.card_residue U, map_zpow₀, map_natCast, Nat.cast_pow]
      generalize γ.1 * y.1 = w at y0
      have : χ i (j i w) ≠ 0 := by simpa
      have := LF.p_ne p ℂ_[p]
      trans algChar (fun τ => 1 - k (cx i τ)) (j i w)⁻¹ * algChar 1 (j i w)
      · simp only [map_inv₀]; field_simp
      · simp only [algChar, ← Finset.prod_mul_distrib, map_inv₀, Pi.one_apply, zpow_one]
        exact Fintype.prod_congr _ _ fun τ => pw (by simpa) _
    · obtain ⟨τ⟩ := LF.nonempty_emb p (K i)
      rw [if_pos (by simp [hx _ ⟨⟨_, pc τ⟩, s⟩]), map_one, mul_one, div_mul_cancel₀ _ (by simpa)]; rfl
  have e4 : ∏ τ, A τ = e (∏ τ, τ γ ^ k τ) * ∏ τ, e (τ (sel P (S.pl τ) (x, y.1))) ^ k τ := by
    simp only [A, sel, ← mul_ite, map_mul, mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀]
  rw [← Finset.prod_filter_mul_prod_filter_not _ (S.pl · ∈ Mx), ← e1, ← e3] at e4
  have D0 : ∏ i, (if S.v i ∈ P then ε i (j i (γ * y.1)) / χ i (j i (γ * y.1)) else χ i (j i (γ * x))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> simp [x0]
  have g0 : e (∏ τ, τ γ ^ k τ) ≠ 0 := (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (by simp))
  refine mul_right_cancel₀ D0 ?_
  rw [eq, ← (inv_mul_eq_iff_eq_mul₀ g0).2 e4, map_div₀]; ring

theorem split (hφ : IsTest P ∅ 0 φ) (sm : ∀ i, IsLocallyConstant (Ψ i)) (alg : ∀ i x, χ i x ∈ e.fieldRange) :
    ∃ g₁ g₂ : F × F → ℂ, (∀ z, e (g₁ z) = S.mix Ψ z) ∧ (∀ z, (e (nrm P γ / ∏ τ, τ γ ^ k τ) • S.four f) z = e (g₂ z) * S.mon a z) ∧
      (∀ z, g₂ z ≠ 0 → (e (nrm P γ / ∏ τ, τ γ ^ k τ) • S.four f) z ≠ 0) ∧ LC (P ∪ Mx)ᶜ (P \ Mx) g₂ ∧
      (∀ z, (g₁ * g₂) z ≠ 0 → ∀ v ∈ P, v.valuation F (γ * z.2) = 1) ∧ ∀ z, φ z = (g₁ * g₂) (γ * z.1, (γ.1 * z.2.1)⁻¹) := by
  have fm := S.formula h ha hε hΨ hγ sup eq
  have h' : S.IsMixedContinuous _ := isCts_smul (S.isMixedContinuous_fourier h) (e (nrm P γ / ∏ τ, τ γ ^ k τ)) subset_rfl
  generalize e (nrm P γ / ∏ τ, τ γ ^ k τ) • S.four f = f' at fm h'
  have un (z) (ne : (S.mix Ψ * (f' / S.mon a)) z ≠ 0) (v) (hv : v ∈ P) : v.valuation F (γ * z.2) = 1 := by
    by_cases m : v ∈ Mx
    · obtain ⟨i, rfl⟩ := S.range.ge m
      have := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul ne) i (Finset.mem_univ i)
      rw [hΨ, ite_ne_right_iff, (S.compl i).eq_iff] at this; simp only [sel, hv, if_true] at this; simp [this.1]
    · simp [hγ v ⟨S.sub hv, m⟩, (h'.supp.choose_spec.2 z.1 z.2 (div_ne_zero_iff.1 (right_ne_zero_of_mul ne)).1).2.2 v ⟨hv, m⟩]
  obtain ⟨l, r⟩ := lc_test e hp.1.ne_zero (fun v hv => S.val_p (S.sub hv)) S.po.choose_spec.1 hφ γ un fm
  obtain ⟨ne, ⟨M, hM, l⟩, ex⟩ := S.lc h' sm (z₀ := (γ, γ.1⁻¹)) (Finset.prod_ne_zero_iff.2 fun i _ => by
    have : sel P (S.v i) (γ, γ.1⁻¹) ≠ 0 := by unfold sel; split_ifs <;> simp
    rw [hΨ, if_pos rfl]; exact div_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (by simpa)) (by simpa)) l
  have r1 (z) : S.mix Ψ z ∈ e.fieldRange := prod_mem fun i _ => by
    rw [hΨ]; split_ifs; exacts [div_mem (prod_mem fun τ _ => zpow_mem (e.mem_fieldRange.2 ⟨_, S.hcx i τ _⟩) _) (alg _ _), zero_mem _]
  have r2 (z) : (f' / S.mon a) z ∈ e.fieldRange := by
    obtain ⟨z', ne, e⟩ := ex z; have := div_mem (r z') (r1 z'); rwa [Pi.mul_apply, mul_div_cancel_left₀ _ ne, e] at this
  simp only [RingHom.mem_fieldRange] at r1 r2
  choose g₁ h1 using r1; choose g₂ h2 using r2
  have h3 (z) : e ((g₁ * g₂) z) = (S.mix Ψ * (f' / S.mon a)) z := by simp only [Pi.mul_apply, map_mul, h1, h2]
  exact ⟨g₁, g₂, h1, fun z => by rw [h2]; exact (div_mul_cancel_of_imp (not_imp_not.1 (ne z))).symm,
    fun z => mt fun h => e.injective (by simp [h2, h]), ⟨M, hM, fun z z' a b => e.injective (by rw [h2, h2, l z z' a b])⟩,
    fun z ne => un z (by rwa [← h3, map_ne_zero]), fun z => e.injective (by rw [h3, fm])⟩

end Places
end ArtinSoluble.C.Zeta.Flip.MixedPlaces
