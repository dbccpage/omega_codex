import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Jets
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.GenericLocalParameters
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Variety
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' : (J → ℂ) → ℂ} {U U' : Set (J → ℂ)} {G : (J → ℂ) → ℂ}

open Classical in
variable (L) in
def fn (x : U) : regRing L U →ₐ[ℂ] (J → ℂ) → ℂ := Pi.algHom _ _ fun z => ev L (if h : z ∈ U then ⟨z, h⟩ else x)

theorem fn_apply (x z : U) (g : regRing L U) : fn L x g z = ev L z g := by simp [fn]

theorem fn_eventually (hU : IsAff L U) (x : U) {g : regRing L U} (hg : ∀ z : U, g.1 z = G z) : fn L x g =ᶠ[𝓝 x.1] G :=
  mem_of_superset (hU.isOpen.mem_nhds x.2) fun z hz => (fn_apply x ⟨z, hz⟩ g).trans (hg _)

theorem fn_analytic (hU : IsAff L U) (x : U) (g : regRing L U) : AnalyticAt ℂ (fn L x g) x := by
  obtain ⟨G, hG, rfl⟩ := exists_mk hU g
  exact (hG.analyticAt (hU.isOpen.mem_nhds x.2)).congr (fn_eventually hU x (mk_apply hG)).symm

theorem theta_eq_zero (hθ : θ ∈ theta L H) {x} (h : θ =ᶠ[𝓝 x] 0) : θ = 0 :=
  AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ => hθ.1 z) analyticOnNhd_const h

theorem eq_zero (hU : IsAff L U) (x : U) {g : regRing L U} (h0 : fn L x g =ᶠ[𝓝 x.1] 0) : g = 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_mk hU g
  obtain ⟨H, -, a, -, b, hb, e⟩ := id hG
  obtain rfl : b = 0 := theta_eq_zero hb (x := x) (by
    filter_upwards [(fn_eventually hU x (mk_apply hG)).symm.trans h0, hU.isOpen.mem_nhds x.2] with z h hz
    simpa [e z hz] using h)
  ext z; simp [e z z.2]

theorem isDomain (hU : IsAff L U) (x : U) : IsDomain (regRing L U) := by
  have : Nonempty U := ⟨x⟩
  suffices NoZeroDivisors (regRing L U) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {a b} hab => or_iff_not_imp_right.2 fun hb => ?_⟩
  ext z; by_contra hz
  refine hb (eq_zero hU z ?_)
  filter_upwards [(fn_analytic hU z a).continuousAt.eventually_ne (y := 0) (by rwa [fn_apply])] with w hw
  simpa [hw] using congrFun (congrArg (fn L z) hab) w

theorem card_le (hU : IsAff L U) {ι : Type} [Fintype ι] {g : ι → regRing L U} (hg : AlgebraicIndependent ℂ g) :
    Fintype.card ι ≤ Fintype.card J := by
  classical
  obtain ⟨H, h, θ, hθ, a, ha, e⟩ : ∃ H, IsPol L H ∧ ∃ θ ∈ theta L H, ∃ a : ι → _, (∀ i, a i ∈ theta L H) ∧
      ∀ z : U, θ z ≠ 0 ∧ ∀ i, (g i).1 z = a i z / θ z := by
    choose G hG eG using fun i => exists_mk hU (g i)
    obtain ⟨H, h, θ, hθ, rfl⟩ := hU
    obtain ⟨m, hm, e⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun i => isReg_eventually h hθ (hG i))).exists
    choose a ha e using e
    exact ⟨_, h.nsmul hm, _, pow_mem_theta hθ m, a, ha, fun z => ⟨pow_ne_zero m z.2, fun i => eG i ▸ e i z z.2⟩⟩
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_gt (Fintype.card ι ^ Fintype.card J * Module.finrank ℂ (theta L H))
  have n0 : 0 < n := by omega
  have h0 : Fintype.card ι * n ≠ 0 := mul_ne_zero (by omega) n0.ne'
  have mem : ∀ (k : ι → Fin n) (s : Finset ι), ∏ i ∈ s, a i ^ (k i).1 * θ ^ (n - k i) ∈ theta L ((s.card * n) • H) := by
    intro k s
    induction s using Finset.cons_induction with
    | empty => simpa using one_mem_theta
    | cons i s hi ih =>
      have := mul_mem_theta (mul_mem_theta (pow_mem_theta (ha i) (k i)) (pow_mem_theta hθ (n - k i))) ih
      rw [← add_smul, ← add_smul, Nat.add_sub_cancel' (k i).2.le] at this
      rwa [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm]
  have := (h.nsmul h0).finite
  have : LinearIndependent ℂ fun k => (⟨_, mem k .univ⟩ : theta L ((Fintype.card ι * n) • H)) := by
    refine .of_comp ((LinearMap.pi fun z : U => (∏ _ : ι, (θ z ^ n)⁻¹) • LinearMap.proj z.1) ∘ₗ Submodule.subtype _) ?_
    convert (((MvPolynomial.basisMonomials ι ℂ).linearIndependent.map'
      ((regRing L U).val.comp (MvPolynomial.aeval g)).toLinearMap
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp hg))).comp
      (fun k : ι → Fin n => Finsupp.equivFunOnFinite.symm (Fin.val ∘ k))
      ((Equiv.injective _).comp Fin.val_injective.comp_left)) using 1
    ext k z
    change (∏ _ : ι, (θ z ^ n)⁻¹) * (∏ i, a i ^ (k i).1 * θ ^ (n - k i)) z =
      ev L z (MvPolynomial.aeval g (MvPolynomial.monomial _ (1 : ℂ)))
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_pow, Finset.prod_apply,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := (e z).1
    change _ * (a i z ^ _ * θ z ^ _) = (g i).1 z ^ (k i).1
    rw [(e z).2, pow_sub₀ _ this (k i).2.le, div_pow]; field_simp
  have := this.fintype_card_le_finrank
  rw [h.finrank_smul h0, Fintype.card_fun, Fintype.card_fin] at this
  have := (Nat.pow_le_pow_right n0 hlt).trans this
  rw [Nat.pow_succ', mul_pow, mul_right_comm] at this
  exact hn.not_ge (Nat.le_of_mul_le_mul_right this (by positivity))

theorem square_mem (h : θ ∈ theta L H) (h' : θ' ∈ theta L H) (c : J → ℂ) :
    (fun z => θ (z + c) * θ' (z + -c)) ∈ theta L (H + H) := by
  refine mem_theta_iff.2 ⟨fun z => ((h.1 _).comp (by fun_prop)).mul ((h'.1 _).comp (by fun_prop)), fun a ha z => ?_⟩
  simp only [add_right_comm z a, theta_add_period h ha, theta_add_period h' ha]
  rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; simp; ring

theorem exists_par (hU : IsAff L U) (y : U) : ∃ t : J → regRing L U, IsPar (ev L y) t := by
  classical
  have := isDomain hU y
  have := finiteType hU
  obtain ⟨t, ht⟩ : ∃ t : J → regRing L U, ∀ g : regRing L U, IsAlgebraic (Algebra.adjoin ℂ (range t)) g :=
    exists_algebraic fun s hs => (Fintype.card_coe s).ge.trans (card_le hU hs)
  obtain ⟨f, f0, hf⟩ := generic_par t ht
  obtain ⟨x, hx⟩ : ∃ x : U, ev L x f ≠ 0 := by by_contra! h; exact f0 (Subtype.ext (funext h))
  let φ (x : U) : regRing L U →+* Germ (𝓝 (0 : J → ℂ)) ℂ :=
    (Germ.coeRingHom _).comp (RingHom.pi fun w => (Pi.evalRingHom _ (x.1 + w)).comp (fn L x).toRingHom)
  have nh : ∀ x : U, ∀ᶠ w in 𝓝 0, x.1 + w ∈ U := fun x => by
    have := hU.isOpen.mem_nhds x.2; rwa [← map_add_left_nhds_zero] at this
  have key : ∀ x y : U, ∀ g, ∃ a b, ev L y a ≠ 0 ∧ φ y a * φ x g = φ y b := fun x y g => by
    obtain ⟨G, hG, rfl⟩ := exists_mk hU g
    obtain ⟨H, h, θ, hθ, rfl⟩ := id hU
    obtain ⟨m, b, hb, e⟩ := (isReg_iff h hθ).1 hG
    obtain ⟨u, hu, u1⟩ := exists_one h m (y + -(x - y))
    have reg : ∀ a ∈ theta L (m • H), IsReg L {z | θ z ≠ 0} fun z => a (z + (x - y)) * u (z + -(x - y)) / θ z ^ (m + m) :=
      fun a ha => (isReg_iff h hθ).2 ⟨m + m, _, by rw [add_smul]; exact square_mem ha hu (x - y), fun _ _ => rfl⟩
    refine ⟨mk (reg _ (pow_mem_theta hθ m)), mk (reg _ hb), ?_, Germ.coe_eq.2 ?_⟩
    · rw [ev_apply, mk_apply, u1, add_sub_cancel, mul_one]
      exact div_ne_zero (pow_ne_zero m x.2) (pow_ne_zero _ y.2)
    · filter_upwards [nh x, nh y] with w hx hy
      change fn L y _ (y + w) * fn L x _ (x + w) = fn L y _ (y + w)
      rw [fn_apply y ⟨_, hy⟩, fn_apply y ⟨_, hy⟩, fn_apply x ⟨_, hx⟩]
      simp only [ev_apply, mk_apply, e _ hx, show y.1 + w + (x - y) = x + w by abel, Pi.pow_apply]
      replace hx : θ (x + w) ≠ 0 := hx
      field_simp
  have val : ∀ x g, Germ.valueRingHom (φ x g) = ev L x g := fun x g => by
    change fn L x g (x + 0) = _; rw [add_zero, fn_apply]
  refine (hf _ hx).transport (φ x) (φ y) _ (val x) (val y) ?_ (key x y) (key y x)
  refine (injective_iff_map_eq_zero _).2 fun g hg => eq_zero hU y ?_
  rw [← map_add_left_nhds_zero]
  exact eventually_map.2 (Germ.coe_eq.1 hg)

theorem mem_pow_aux {R : Type} [CommRing R] [Algebra ℂ R] (F : R →ₐ[ℂ] (J → ℂ) → ℂ) (x : J → ℂ) (e : R →ₐ[ℂ] ℂ)
    (he : ∀ g, F g x = e g) (hF : ∀ g, DifferentiableAt ℂ (F g) x) {t : J → R} (ht : IsPar e t)
    (hl : ∀ l, ∃ g, e g = 0 ∧ fderiv ℂ (F g) x = l) (r : ℕ) (g : R) (ho : F g =O[𝓝 x] fun z => ‖z - x‖ ^ r) :
    g ∈ RingHom.ker e ^ r := by
  let D : R →ₗ[ℂ] (J → ℂ) →L[ℂ] ℂ :=
    ⟨⟨fun g => fderiv ℂ (F g) x, fun a b => by rw [map_add, fderiv_add (hF a) (hF b)]⟩,
      fun c a => by dsimp only; rw [map_smul, fderiv_const_smul (hF a)]; rfl⟩
  let T : (J → ℂ) →ₗ[ℂ] J → ℂ := LinearMap.pi fun j => (D (t j)).toLinearMap
  have lin : ∀ g, e g = 0 → ∃ c : J → ℂ, g - ∑ i, c i • t i ∈ RingHom.ker e * RingHom.ker e ∧ ∀ v, D g v = ∑ i, c i * T v i := by
    intro g hg
    obtain ⟨c, hc⟩ := ht.linear hg
    have : D (g - ∑ i, c i • t i) = 0 := Submodule.mul_induction_on hc (fun a (ha : e a = 0) b (hb : e b = 0) => by
      change fderiv ℂ (F _) x = 0
      rw [map_mul, fderiv_mul (hF a) (hF b)]; ext; simp [he, ha, hb]) fun a b ha hb => by simp [ha, hb]
    rw [map_sub, sub_eq_zero] at this
    exact ⟨c, hc, fun v => by simp [this, T]⟩
  have sur : Function.Surjective T := LinearMap.injective_iff_surjective.1 <| (injective_iff_map_eq_zero _).2 fun v hv => by
    ext j
    obtain ⟨g, hg, (hd : D g = _)⟩ := hl (.proj j)
    obtain ⟨c, -, hc⟩ := lin g hg
    simpa [hd, hv] using hc v
  have line : ∀ v : J → ℂ, Tendsto (fun s : ℂ => x + s • v) (𝓝[≠] 0) (𝓝 x) := fun v =>
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have lead : ∀ r : ℕ, ∀ g ∈ RingHom.ker e ^ r, ∃ P : MvPolynomial J ℂ, g - P.aeval t ∈ RingHom.ker e ^ (r + 1) ∧
      ∀ v, Tendsto (fun s : ℂ => F g (x + s • v) / s ^ r) (𝓝[≠] 0) (𝓝 (P.eval (T v))) := by
    intro r
    induction r with
    | zero => exact fun g _ => ⟨.C (e g), by simp, fun v => by
        simpa [he, Function.comp_def] using (hF g).continuousAt.tendsto.comp (line v)⟩
    | succ r ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) ?_
      · obtain ⟨P, p1, p2⟩ := ih a ha
        obtain ⟨c, c1, c2⟩ := lin b hb
        refine ⟨P * ∑ i, c i • .X i, ?_, fun v => ?_⟩
        · have h1 := Ideal.mul_mem_mul ha c1
          have h2 := Ideal.mul_mem_mul p1 (show ∑ i, c i • t i ∈ RingHom.ker e by simp [ht.zero])
          simp only [← mul_assoc, ← pow_succ] at h1 h2
          convert add_mem h1 h2 using 1
          simp only [map_mul, map_sum, map_smul, MvPolynomial.aeval_X]; ring
        · have := ((hF b).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
          rw [show fderiv ℂ (F b) x v = _ from c2 v, he, show e b = 0 from hb] at this
          convert (p2 v).mul this using 2
          · simp only [map_mul, Pi.mul_apply, smul_eq_mul]; ring
          · simp
      · rintro a b ⟨P, p1, p2⟩ ⟨Q, q1, q2⟩
        exact ⟨P + Q, by rw [map_add, add_sub_add_comm]; exact add_mem p1 q1, fun v => by
          simpa [add_div] using (p2 v).add (q2 v)⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have o := ho.trans_isLittleO (Asymptotics.isLittleO_pow_sub_pow_sub x r.lt_succ_self)
    obtain ⟨P, p1, p2⟩ := lead r g (ih o.isBigO)
    obtain rfl : P = 0 := MvPolynomial.funext <| sur.forall.2 fun v => by
      rw [map_zero]
      refine tendsto_nhds_unique (p2 v) ((o.comp_tendsto (line v)).trans_isBigO ?_).tendsto_div_nhds_zero
      exact .of_bound (‖v‖ ^ r) (.of_forall fun s => by simp [norm_smul, mul_pow, mul_comm])
    simpa using p1

theorem mem_pow (h : IsAff L U) (x : U) (r : ℕ) (g : regRing L U) (hg : ∀ z : U, g.1 z = G z)
    (ho : G =O[𝓝 x.1] fun z => ‖z - x‖ ^ r) : g ∈ RingHom.ker (ev L x) ^ r := by
  obtain ⟨t, ht⟩ := exists_par h x
  refine mem_pow_aux (fn L x) x _ (fn_apply x x) (fun g => (fn_analytic h x g).differentiableAt) ht (fun l => ?_) r g
    ((fn_eventually h x hg).trans_isBigO ho)
  obtain ⟨G, hG, h0, hd⟩ := reg_tangent h x.2 l
  exact ⟨mk hG, h0, (fn_eventually h x (mk_apply hG)).fderiv_eq.trans hd.fderiv⟩

end ArtinSoluble.Z.K.Variety
