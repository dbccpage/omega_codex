import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.OneBlock
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.InvariantForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.MeromorphicExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnePlace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BlochKatoComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Boundary.IdentityTheorems
noncomputable section
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Loc Function
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {χ ψ : Chars Kˣ ℂ_[p]}
attribute [local instance] Vec.CoefficientExtension₂.ultra
open C.Rec (CompletedUnramifiedIntegers)
open Chars

theorem near_le {c : ℕ} (h : Blk.Near c χ) {x : ℂ_[p]} (m : Blk.tOf χ ^ c * x = p ∨
    ∃ d : Kˣ, ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1 ∧ Blk.tOf χ ^ c * x = χ d - 1) : ‖x‖ ≤ 1 := not_lt.1 fun l => by
  obtain ⟨M, b⟩ := h.bdd.exists_norm_le
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt M l
  exact (b (x ^ n) (Submonoid.pow_mem _ (Submonoid.subset_closure (by exact m)) n)).not_gt (by rwa [norm_pow])

theorem twist_one (χ : Chars Kˣ ℂ_[p]) : Blk.twist (1 : Chars Kˣ ℂ_[p]) (.id _) χ = χ := ext_val fun _ => one_mul _

theorem isSec_h [HasQuad K] {Fr : Blk.Frame K} (D : Blk.Bd Fr) {U : Set (Chars Kˣ ℂ_[p])} (af : Affinoid U) (m : χ ∈ U) {r : ℝ} {c : ℕ} (hc : r ^ c < (p : ℝ)⁻¹)
    (n : Blk.Near c χ) (near : ∀ ψ ∈ U, Blk.Near D.c ψ) (le : ∀ ψ ∈ U, ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(ψ u : ℂ_[p]) - χ u‖ ≤ r) (σ) :
    Blk.IsSec (monomials Kˣ ℂ_[p]) U fun ψ => D.h (Blk.twist (1 : Chars Kˣ ℂ_[p]) (.id _) ψ) σ := by
  obtain ⟨R, η, u⟩ := (Blk.isFam_twist af (1 : Chars Kˣ ℂ_[p]) (.id _)).exists_fn ⟨χ, m⟩
  suffices h : Blk.Near D.c η from u.isSec (D.h η σ) fun _ _ => D.map_h _ h σ
  have e (ψ) (m : ψ ∈ U) (v) : R.ev ψ (η v) = ψ v := ((u ψ m).2 v).trans (one_mul _)
  have t (ψ) (m : ψ ∈ U) : R.ev ψ (Blk.tOf η) = Blk.tOf ψ := by rw [Blk.tOf, map_sub, e ψ m, map_one]; rfl
  constructor
  · have t0 := n.unit.ne_zero
    have big := near_le n (.inl (mul_div_cancel₀ _ (pow_ne_zero c t0)))
    rw [norm_div, Pow.norm_p, norm_pow, div_le_one (by positivity)] at big
    refine R.isUnit ((UnifLim.inverse af.unif (f := fun ψ => Blk.tOf ψ / Blk.tOf χ) (((Approx.apply _).sub (.const 1)).mul af (.const _)).unif (r := r / ‖Blk.tOf χ‖)
      (div_nonneg ((norm_nonneg _).trans (le χ m 1 norm_one)) (norm_nonneg _))
      ((div_lt_one (by positivity)).2 (lt_of_pow_lt_pow_left₀ c (norm_nonneg _) (hc.trans_le big))) fun ψ m => ?_).mul af.unif (.const (Blk.tOf χ)⁻¹)) fun ψ m => ?_
    · rw [div_sub_one t0, norm_div]
      gcongr
      rw [Blk.tOf, Blk.tOf, sub_sub_sub_cancel_right]
      exact le ψ m _ (Pow.norm_of_sub_one (by rw [Units.val_mk0, add_sub_cancel_right, Pow.norm_p]; exact Pow.inv_p_lt p))
    · have := (near ψ m).unit.ne_zero
      rw [t ψ m, Ring.inverse_eq_inv]; field_simp
  refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset ((Submonoid.closure_le (S := .unitClosedBall R.R)).2 fun x h =>
    mem_closedBall_zero_iff.2 (R.norm_le fun ψ m => near_le (near ψ m) ?_))
  rw [← t ψ m, ← map_pow, ← map_mul]
  exact h.imp (fun h => by rw [h, map_natCast]) fun ⟨d, a, b, h⟩ => ⟨d, a, b, by rw [h, map_sub, e ψ m, map_one]⟩

variable (𝔈 K) in
theorem eventually_exists_sm_pow_ne_one {k : ℕ} (k0 : 0 < k) : ∀ᶠ x in Vec.far 𝔈 K, ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ sm x.χ u ^ k ≠ 1 := Vec.eventually_far.2 fun j => by
  obtain ⟨G, _, _, _, E, S, h⟩ := Vec.exists_isUniv K
  obtain ⟨u, l, e⟩ := h.surj E.γ
  obtain ⟨i, hi⟩ := Vec.CoefficientExtension₂.exists_pow p K (pow_pos (Pow.inv_p_pos p) (j + 1))
  have u1 : ‖((u ^ p ^ i : Kˣ) : K)‖ = 1 := by rw [Units.val_pow_eq_pow_val, norm_pow, Pow.norm_of_sub_one l, one_pow]
  have ne : k * Vec.logNorm ((u ^ p ^ i : Kˣ) : K) ≠ 0 := by rw [← h.ℓ_π _ u1]; simp [e, E.ℓ_γ, k0.ne', hp.out.ne_zero]
  refine (eventually_atTop.1 (((tendsto_pow_atTop_atTop_of_one_lt (r := (p : ℝ)) (mod_cast hp.out.one_lt)).const_mul_atTop
    (norm_pos_iff.2 ne)).eventually_gt_atTop 1)).imp fun n H x le f => ⟨_, u1, ?_⟩
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 x.η
  rw [Ne, ← Units.val_eq_one, Units.val_pow_eq_pow_val, f.sm_eq (u ^ p ^ i) (hi _ l), mul_div_assoc, ← hz, z.pow_eq_one_iff]
  simpa [mul_assoc] using H _ le

theorem off_pow (a : IsAlg χ) {k : ℕ} {u : Kˣ} (u1 : ‖(u : K)‖ = 1) (h : sm χ u ^ k ≠ 1) : Blk.Off (χ ^ k) := by
  have pw (k : ℕ) : IsAlg (χ ^ k) ∧ sm (χ ^ k) = sm χ ^ k := by
    induction k with
    | zero => exact ⟨(isAlg_of_smooth (.const 1)).1, sm_eq_of_isLocallyConstant (.const 1)⟩
    | succ k ih => exact ⟨(ih.1.mul a).1, by rw [pow_succ, auxCharacterMap_mul_of_isAlg ih.1 a, ih.2, pow_succ]⟩
  have key (m κ) (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → κ u = Blk.mono m u) : Blk.Avoids (χ ^ k) κ := (Ideal.eq_bot_or_top _).resolve_left fun z => h <| by
    have q (u : Kˣ) (n : ‖(u : K)‖ = 1) : (χ ^ k) u = algHom m u := Units.ext <| by
      rw [sub_eq_zero.1 (Ideal.span_eq_bot.1 z _ ⟨u, rfl⟩), e u n]; exact (LocalCharacterWeights.coe_prod_char m u).symm
    rw [← Chars.pow_apply, ← (pw k).2, sm, weights_congr_units q, (isAlg_algHom m).2, Chars.div_apply, q u u1, div_self']
  refine ⟨fun m _ => key m _ fun _ _ => rfl, fun m _ => key m _ fun u n => ?_⟩
  have b : ‖Algebra.norm ℚ_[p] (u : K)‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod]
    exact Finset.prod_eq_one fun σ _ => (LocalCharacterWeights.norm_emb σ _).trans n
  rw [Padic.norm_eq_zpow_neg_valuation (by simp), zpow_eq_one_iff_right₀ (by positivity) (mod_cast hp.out.ne_one)] at b
  rw [Pi.mul_apply, Blk.absK, b, zpow_zero, mul_one]

def IsPos (χ : Chars Kˣ ℂ_[p]) : Prop := IsAlg χ ∧ ∀ σ, 1 ≤ integerWeights χ σ

variable {F : Model 𝔈 K} {Fr : Blk.Frame K} (ber : BerkovichSpaces.HasMultivector F .one Fr)
include ber

set_option maxHeartbeats 800000 in
theorem mero [HasQuad K] {D : Blk.Bd Fr} {κ} {V : Vec.Vectors F .one} {S : Vec.Site K E} (hS : S.IsUniv) {b} (hb : CharacterCase.IsPair D κ V S b) (t : Bool)
    {r : ℝ} (r1 : r < 1) {δ₀ : Chars G ℂ_[p]} (pos₀ : IsPos (δ₀.comp S.π)) (m₀ : δ₀ ∈ ball ℂ_[p] .univ r) :
    ∃ f g : Chars G ℂ_[p] → ℂ_[p], Approx (ball ℂ_[p] .univ r) f ∧ Approx (ball ℂ_[p] .univ r) g ∧ g δ₀ ≠ 0 ∧
      ∀ δ : Chars G ℂ_[p], IsPos (δ.comp S.π) → δ ∈ ball ℂ_[p] .univ r → f δ = g δ * ∏ σ ∈ cmType K t, (κ σ : ℂ_[p]) ^ integerWeights (δ.comp S.π) σ := by
  have af : Affinoid (ball ℂ_[p] (.univ : Set G) r) := affinoid_ball (p := p) r1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Line K 1, Λ.IsMax := by
    let f : GL (Fin 1) K →* ℝ := normHom.toMonoidHom.comp ((Units.coeHom K).comp Matrix.GeneralLinearGroup.det)
    refine ⟨⟨f.ker, (IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).preimage (f := fun g : GL (Fin 1) K => g.1.det) (by simp only [Matrix.det_fin_one]; exact Units.continuous_val.matrix_elem 0 0) |> cast
      (congrArg IsOpen (Set.ext fun _ => mem_sphere_zero_iff_norm)), fun g (h : ‖g.1.det‖ = 1) => by simpa [Fin.forall_fin_one] using h.le,
      fun u h => (congrArg (fun x : Kˣ => ‖x.1‖) (det_sc u)).trans h, 1, .const 1⟩, fun _ _ h => h, rfl⟩
  have cc := FarAux.isCc_nebentypusIndicator Λ
  have one (g) (h : g ∈ Λ.J) : nebentypusIndicator Λ.J Λ.ϰ g = 1 := (FarAux.nebentypusIndicator_of_mem Λ ⟨g, h⟩).trans (by simp [hΛ.one])
  obtain ⟨a, oa, va⟩ := FarAux.exists_dil_tM_eq_smul (ϰ := 1) V S t cc (FarAux.support_nebentypusIndicator_subset Λ) fun z k => by
    have m := Λ.J.mul_mem_cancel_left (x := Vec.cen 1 F z) (y := k) (Λ.cen (z.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom) (Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers F z))
    by_cases h : k ∈ Λ.J
    · simp [one _ h, one _ (m.2 h)]
    · simp [FarAux.nebentypusIndicator_of_notMem Λ _ h, FarAux.nebentypusIndicator_of_notMem Λ _ (mt m.1 h)]
  obtain ⟨lev, z, int, k, k0, crit⟩ := ber ℂ_[p] 1 (fun _ => .const 1) (fun i j h => (h (Subsingleton.elim i j)).elim) 0
    ⟨⟨0, rfl⟩, fun _ ⟨_, e⟩ => e.ge⟩ (fun _ => 1) (by simp [algHom_apply])
  obtain ⟨ζ, ζ0, crit⟩ := crit t _ cc
  replace ζ0 := (ζ0 ⟨cc, Λ.J, fun g _ _ => ⟨fun h => by simp [one g h], FarAux.nebentypusIndicator_of_notMem Λ g⟩⟩).ne_zero
  obtain ⟨ω, hω⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 1
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (Pow.inv_p_pos p) r1
  obtain ⟨_, -, b0⟩ := val_pair hb
  have nr := (isLocal hS).near (C := ℂ_[p]) (R := ℂ_[p]) 1
  obtain ⟨n, even, far, hol⟩ := (Nat.frequently_even.and_eventually (((S.far_of 1 (by simpa using hS.ℓ_π)
    (va.and ((hb.value t).and (S.of_far ((eventually_exists_sm_pow_ne_one 𝔈 K k0).and (eventually_exists_sm_pow_ne_one 𝔈 K (2 ^ (1 * F.a)).factorial_pos)))))).and
    (E.far_of_near ω (b0.and ((nr c).and (nr D.c)))) r r1).and
    ((E.tendsto_θ ω).eventually (((E.overFun_val (CharacterCase.PluckerOverconvergence.isPoint (CompletedUnramifiedIntegers p K)) (hb.isOver t)).smul oa).1.approx af)))).exists
  replace far := fun δ (m : δ ∈ ball ℂ_[p] .univ r) => (far even δ fun d _ => m d trivial).imp_left (· ω 1 hω)
  have wθ := ((map_continuous S.π).tendsto' 1 1 (map_one _)).eventually (E.θ_eventually ω n)
  generalize E.θ ω n = θ at far hol wθ
  have wt {δ : Chars G ℂ_[p]} {χ} (l : S.Lifts (θ * δ) χ) (h : IsPos (δ.comp S.π)) : IsAlg χ ∧ integerWeights χ = integerWeights (δ.comp S.π) :=
    isAlg_of_wt fun σ => (wt_congr ((wθ.and (LocalCharacterWeights.eventually_norm p K)).mono fun u h => Units.ext ((l u h.2).symm.trans (by simp [h.1]))) σ).trans (h.1 σ)
  have pos {δ χ} (l h) := posOn_one F (@wt δ χ l h).1 ((wt l h).2 ▸ h.2) t
  let o : Emb p K → Weight.one.d := fun _ => ()
  have a0 : a (θ * δ₀) o o ≠ 0 := fun e => by
    have l : S.Lifts (θ * δ₀) ((θ * δ₀).comp S.π) := fun _ _ => rfl
    have := congrArg (‖· o o‖) (((far δ₀ m₀).1 _ (wt l pos₀).1 l).1 (pos l pos₀))
    simp only [Pi.smul_apply, norm_smul, e, norm_zero, mul_zero, FarAux.dil, Model.pull, 𝔈.norm_pull (F.isUnit_mulMat _ _), norm_eq_zero] at this
    exact (pos l pos₀).t_ne_zero cc (fun h => one_ne_zero ((one 1 (one_mem _)).symm.trans (congrFun h 1)))
      (funext fun i => Matrix.ext fun _ _ => congrArg (· i) this)
  obtain ⟨ξ, l, Z, ξ1, l0, holZ, form⟩ := exists_form F hΛ hS a0 o
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = fun δ : Chars G ℂ_[p] => ξ * θ.comp S.π * δ.comp S.π := ⟨_, rfl⟩
  replace form := fun δ => form (θ * δ) (χ δ) (hχ ▸ mul_assoc ..)
  have lift (δ) : S.Lifts (θ * δ) (χ δ) := fun u n => by simp [hχ, ξ1 u n]
  have val (δ h m) := (far δ m).1 _ (wt (lift δ) h).1 (lift δ)
  have cl (δ : Chars G ℂ_[p]) (h : IsPos (δ.comp S.π)) (m : δ ∈ ball ℂ_[p] .univ r) : BerkovichSpaces.Clear F.a (fun _ : Fin 1 => (1 : Chars Kˣ ℂ_[p])) (χ δ) := by
    obtain ⟨u, u1, ne⟩ := (val δ h m).2.2.2
    have off (k) (a : 0 < k) (b : k ≤ 2 ^ (1 * F.a)) := off_pow (k := k) (wt (lift δ) h).1 u1 fun e =>
      ne (orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one e).trans (Nat.dvd_factorial a b)))
    simp only [BerkovichSpaces.Clear, twist_one, Fin.prod_univ_one]
    exact ⟨fun _ => pow_one (χ δ) ▸ off 1 one_pos Nat.one_le_two_pow, fun e a b => (off _ (Nat.pos_of_ne_zero fun z => a (funext (Fin.forall_fin_one.2 z))) (b 0)).2⟩
  have aU : Affinoid (χ '' ball ℂ_[p] .univ r) := hχ ▸ af.affine _ _
  have back {f : Chars Kˣ ℂ_[p] → ℂ_[p]} (h : Approx (χ '' ball ℂ_[p] .univ r) f) : Approx (ball ℂ_[p] .univ r) fun δ => f (χ δ) := by
    subst hχ; exact h.affine af _ _ fun δ m => ⟨δ, m, rfl⟩
  have pr (δ) (u : Kˣ) (h : ‖(u : K) - 1‖ < 1) : (χ δ u : ℂ_[p]) = ((θ * δ) (S.π u) : ℂ_[p]) • ((1 : Chars Kˣ ℂ_[p]) u : ℂ_[p]) :=
    ((mul_one _).trans (lift δ u (Pow.norm_of_sub_one h))).symm
  obtain ⟨g, hg, g0, vec⟩ := int.hol _ (cl δ₀ pos₀ m₀) _ aU ⟨δ₀, m₀, rfl⟩
  obtain ⟨N, x, v, hv, vec⟩ := vec (fun j ψ => D.h _ (F.emb (t, j.2))) fun j => isSec_h D aU ⟨δ₀, m₀, rfl⟩ hc ((far δ₀ m₀).2.2.1 _ (pr δ₀))
    (Set.forall_mem_image.2 fun δ m => (far δ m).2.2.2 _ (pr δ)) (Set.forall_mem_image.2 fun δ m u n => by
      rw [← show _ = (χ δ u : ℂ_[p]) from lift δ u n, ← show _ = (χ δ₀ u : ℂ_[p]) from lift δ₀ u n]
      simp only [Chars.mul_apply, Units.val_mul, ← mul_sub, norm_mul, norm_eq_one θ, one_mul]
      exact Pow.sub_le (m (S.π u) trivial) (m₀ (S.π u) trivial) (by ring)) _
  refine ⟨fun δ => ζ * ∑ i, x i * Z (χ δ) (v i (χ δ)), fun δ => g (χ δ) * l (E.val (CompletedUnramifiedIntegers p K).subtype (b t) (θ * δ) • a (θ * δ) o o),
    (Approx.const _).mul af (UnifLim.sum _ fun i _ => ((Approx.const _).mul af (back (holZ _ aU lev _ (hv i) fun ψ m => (vec ψ m).1 i))).unif).approx,
    (back hg).mul af (((hol.unif.map (.proj o)).map (.proj o)).map l).approx,
    mul_ne_zero g0 (by rw [l.map_smul]; exact mul_ne_zero ((far δ₀ m₀).2.1.1 t) l0), fun δ h m => ?_⟩
  obtain ⟨dil, pair, good, -⟩ := val δ h m
  have ps := pos (lift δ) h
  obtain ⟨alg, w⟩ := wt (lift δ) h
  obtain ⟨y, ratio, pair⟩ := pair ps
  replace dil : F.pull _ 1 (F.tM t .one (χ δ) _ o o) = V.u t 1 n (χ δ) • a (θ * δ) o o := congrArg (· o o) (dil ps)
  have u0 : V.u t 1 n (χ δ) ≠ 0 := fun e => by
    have := congrArg norm dil
    rw [norm_smul, e, norm_zero, zero_mul, Model.pull, 𝔈.norm_pull (F.isUnit_mulMat _ _), norm_eq_zero] at this
    exact ps.t_ne_zero cc (fun h => one_ne_zero ((one 1 (one_mem _)).symm.trans (congrFun h 1))) (funext fun i => Matrix.ext fun _ _ => congrArg (· i) this)
  have key := crit (χ δ) ⟨alg, fun σ => (w ▸ h.2 σ : 1 ≤ integerWeights (χ δ) σ).trans (zero_add _).ge, good⟩ _ (form δ).1
  have fac : ((∏ i, Weight.one.fact (integerWeights (χ δ) (F.emb (t, i))) : ℕ) : ℂ_[p]) = ∏ σ : cmType K t, ((integerWeights (χ δ) σ.1 - 1).toNat.factorial : ℂ_[p]) := by
    rw [Finset.prod_coe_sort (cmType K t) fun σ => ((integerWeights (χ δ) σ - 1).toNat.factorial : ℂ_[p]), cmType, Finset.prod_filter, ← F.emb.prod_comp, Fintype.prod_prod_type_right]
    simp [Weight.fact, show Weight.one.wt = 0 from rfl, -Fintype.univ_bool]
  rw [ratio_det (D := D) (x := fun _ => y) (δ := fun _ : Fin 1 => Blk.twist (1 : Chars Kˣ ℂ_[p]) (.id _) (χ δ)) (fun _ => by rwa [twist_one])
    (fun t j => F.emb (t, j)) ⟨F.emb.bijective, F.side_emb⟩ _ (int.alt _ (cl δ h m) _ (form δ).1),
    (form δ).2 _ (FarAux.has_t Λ ps) (Matrix.GeneralLinearGroup.scalar _ (FarAux.primeUnit₅ K ^ (n / 2))), Line.t, dil, det_sc, l.map_smul, map_pow, Units.val_pow_eq_pow_val,
    Fin.prod_univ_one, fac, show FarAux.primeUnit₅ K = Blk.primeUnit₂ from rfl] at key
  dsimp only at pair ⊢
  rw [← (vec _ ⟨δ, m, rfl⟩).2 _ (form δ).1, l.map_smul, ← w, ← Finset.prod_coe_sort (cmType K t)]
  rw [Finset.prod_mul_distrib] at pair
  refine mul_left_cancel₀ (mul_ne_zero u0 (pow_ne_zero (n / 2) (χ δ Blk.primeUnit₂).ne_zero)) ?_
  simp only [smul_eq_mul] at key ⊢
  generalize z _ _ _ = q at key ⊢
  linear_combination ζ * g (χ δ) * q * pair - g (χ δ) * E.val (CompletedUnramifiedIntegers p K).subtype (b t) (θ * δ) * (∏ σ : cmType K t, (κ σ.1 : ℂ_[p]) ^ integerWeights (χ δ) σ.1) * key

set_option maxHeartbeats 400000 in
theorem scales [HasQuad K] (h7 : 7 ≤ p) (D : Blk.Bd Fr) (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) : CharacterCase.Scales Fr 𝔈.toRoots 1 := by
  obtain ⟨κ, hκ⟩ := CharacterCase.exists_scales (by omega) Fr 𝔈.toRoots
  obtain ⟨G, _, _, _, E, S, hS⟩ := Vec.exists_isUniv K
  obtain ⟨s, hs⟩ := hS.exists_sec
  obtain ⟨V⟩ := Vec.nonempty_vectors h7 F .one
  obtain ⟨b, hb⟩ := CharacterCase.exists_pair h7 mu D hκ V S
  obtain ⟨n, q, -, univ⟩ := Purity₂.BoundaryIdentity.exists_torus (p := p) (∅ : Set G)
  let π := pull (C := ℂ_[p]) (q.comp S.π)
  have ex (σ : Emb p K) : ∃ c, ∀ δ, logForm c δ = wt (π δ) σ :=
    have ⟨c, _, h⟩ := exists_logForm_wt ℂ_[p] univ_mem σ
    ⟨_, fun δ => ((h _).trans (logForm_comp c δ _)).symm⟩
  choose c hc using ex
  have ind : LinearIndependent ℂ_[p] fun σ => logForm (c σ) := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 (linearIndependent_wt p K ℂ_[p]) a <| funext fun χ => by
      obtain ⟨ε, ε0, ε1⟩ := exists_between (Pow.inv_p_pos p)
      obtain ⟨r, -, r1, m⟩ := exists_ball (p := p) (χ.comp s)
      obtain ⟨k, hk⟩ := (eventually_pow_mem_ball p ℂ_[p] (.univ : Set G) r1 ε0).exists
      let H := Pow.nearOne ℂ_[p] ε0.le (ε1.trans (Pow.inv_p_lt p))
      have : IsMulTorsionFree H := .of_not_isOfFinOrder fun x ne fin => ne <| by
        obtain ⟨n, n0, e⟩ := fin.exists_pow_eq_one
        exact Subtype.ext (Units.ext (Pow.eq_one_of_pow p n0.ne' (lt_of_le_of_lt x.2 ε1) (congrArg (·.1.1) e)))
      obtain ⟨f, e⟩ := univ (H := H) ⟨(χ.comp s ^ p ^ k).toMonoidHom.codRestrict H fun g => hk _ m g trivial, (map_continuous (χ.comp s ^ p ^ k)).subtype_mk _⟩
        fun _ h => h.elim
      obtain ⟨δ, w⟩ : ∃ δ, ∀ σ : Emb p K, wt (π δ) σ = wt ⇑(χ ^ p ^ k) σ := ⟨.comp ⟨H.subtype, continuous_subtype_val⟩ f, wt_congr <|
        mem_of_superset ((Vec.CoefficientExtension₂.isOpen_U K).mem_nhds (one_mem _)) fun u l => (congrArg (fun f : G →ₜ* H => (f (S.π u)).1) e).trans
          (show (χ.comp s ^ p ^ k) (S.π u) = (χ ^ p ^ k) u by simp [hs u l])⟩
      have := congrFun z δ
      simp only [Finset.sum_apply, Pi.smul_apply, hc, w, wt_pow, smul_eq_mul, mul_left_comm (a _), ← Finset.mul_sum] at this
      simpa [hp.out.ne_zero] using this
  have one (t) := eq_one_of_mero (X := {δ | IsPos (π δ)}) (φ := fun δ => ∏ σ ∈ cmType K t, (κ σ : ℂ_[p]) ^ integerWeights (π δ) σ)
    ((GermDense.positive (p := p) ind 1).mono fun δ h => by
      choose w l e using h
      obtain ⟨a, b⟩ := isAlg_of_wt (χ := π δ) (k := (w ·)) fun σ => by rw [← hc, e, Int.cast_natCast]
      exact ⟨a, by simpa [b] using l⟩)
    (fun _ => Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (Units.ne_zero _))
    (fun χ h ψ k => by
      simp only [Set.mem_setOf_eq, IsPos, map_mul, h.1.mul k.1, Pi.add_apply, zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib, true_and, and_true]
      exact fun σ => one_le_two.trans (add_le_add (h.2 σ) (k.2 σ)))
    (fun χ h ξ f => by
      have k := isAlg_of_wt (χ := π ξ) (k := 0) fun σ => (wt_of_finOrder _ (π.isOfFinOrder f) σ).trans Int.cast_zero.symm
      simpa only [Set.mem_setOf_eq, IsPos, map_mul, h.1.mul k.1, k.2, add_zero, true_and, and_true] using h.2)
    fun r r1 δ₀ pos m => by
      have mem (δ) (m : δ ∈ ball ℂ_[p] .univ r) : δ.comp q ∈ ball ℂ_[p] .univ r := fun _ _ => m _ trivial
      have back {f : Chars G ℂ_[p] → ℂ_[p]} (h : Approx (ball ℂ_[p] .univ r) f) : Approx (ball ℂ_[p] .univ r) fun δ => f (δ.comp q) := by
        refine (h.affine (affinoid_ball (p := p) r1) 1 q fun δ m => ?_).congr fun δ _ => congrArg f (one_mul _)
        rw [one_mul]; exact mem δ m
      obtain ⟨f, g, hf, hg, g0, e⟩ := mero ber hS hb t r1 (δ₀ := δ₀.comp q) pos (mem _ m)
      exact ⟨_, _, back hf, back hg, g0, fun δ a b => e (δ.comp q) a (mem δ b)⟩
  have all (w : Emb p K → ℕ) : ∏ σ, (κ σ : ℂ_[p]) ^ (w σ + 1) = 1 := by
    obtain ⟨δ, e⟩ := exists_logForm_eq (p := p) ind fun σ => ((w σ + 1 : ℕ) : ℤ)
    obtain ⟨a, b⟩ := isAlg_of_wt fun σ => (hc σ δ).symm.trans (e σ)
    have k (t) := one t δ ⟨a, by simp [b]⟩
    simp only [b, zpow_natCast] at k
    rw [← prod_types, k, k, one_mul]
  have base := all 0
  simp only [Pi.zero_apply, zero_add, pow_one] at base
  rwa [show κ = 1 from funext fun σ => by
    have := all (Pi.single σ 1)
    simp only [pow_succ, Finset.prod_mul_distrib, base] at this
    simpa [Pi.single_apply] using this] at hκ

end ArtinSoluble.L.Multivectors.BalancedPairs
