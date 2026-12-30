import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.CentralAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.HolomorphicVectors
noncomputable section
namespace ArtinSoluble.L.Multivectors.FarAux
open Filter Topology Function C.Rec Loc Vec
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {G R A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  [CommRing R] [Algebra ℂ_[p] R] [NormedAddCommGroup A] [NormedSpace ℂ_[p] A]

theorem far_all {P : Chars G ℂ_[p] → Prop} (h : ∀ᶠ χ in E.near ℂ_[p], P χ) : E.Far fun n δ => ∀ ζ, P (E.θ ζ n * δ) := fun _ r1 =>
  (eventually_prod_principal_iff.1 ((FarTwistSite.near_all r1).eventually h)).mono fun _ h _ δ m ζ => h (ζ, δ) m

section One
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {F : Model 𝔈 K} {𝒱 : Weight N} {ν : Chars Kˣ ℂ_[p]}

theorem support_nebentypusIndicator_subset (Λ : Line K N) : support (nebentypusIndicator Λ.J Λ.ϰ) ⊆ cpt K N := fun x h => mem_cpt Λ (not_imp_comm.1 (nebentypusIndicator_of_notMem Λ x) h)

variable (F) in
theorem nebentypusIndicator_central_mul [Nontrivial R] {Λ : Line K N} {η : Fin N → Kˣ →* Rˣ} {ω} (h : Λ.IsSph η ω) (ϰ : Kˣ →* ℂ_[p]ˣ)
    (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ∏ i, (η i u : R) = algebraMap ℂ_[p] R (ϰ u)) (z k) :
    (ϰ.comp (Units.map (ofUnramifiedQuadraticIntegers F).toMonoidHom) z : ℂ_[p]) * nebentypusIndicator Λ.J Λ.ϰ (Vec.cen N F z * k) = nebentypusIndicator Λ.J Λ.ϰ k := by
  have z1 : ‖(z.map (ofUnramifiedQuadraticIntegers F).toMonoidHom : K)‖ = 1 := z.1.2.2.eq_of_not_lt fun k => CoefficientExtension₂.mem_max.2 k z.isUnit
  have m : Vec.cen N F z ∈ Λ.J := Λ.cen _ z1
  replace e : (Λ.ϰ ⟨_, m⟩ : ℂ_[p]) = _ := (algebraMap ℂ_[p] R).injective ((nebentypus_centre_eq_prod h _ z1).trans (e _ z1))
  by_cases q : k ∈ Λ.J
  · rw [nebentypusIndicator_of_mem Λ ⟨k, q⟩, show Vec.cen N F z * k = (⟨_, m⟩ * ⟨k, q⟩ : Λ.J) from rfl, nebentypusIndicator_of_mem, map_mul, Units.val_mul, e, mul_inv]
    exact mul_inv_cancel_left₀ (Units.ne_zero _) _
  · rw [nebentypusIndicator_of_notMem Λ k q, nebentypusIndicator_of_notMem Λ _ (mt (Λ.J.mul_mem_cancel_left m).1 q), mul_zero]

theorem exists_lifts {S : Site K E} (hS : S.IsUniv) (pro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(ν u : ℂ_[p]) - 1‖ < 1) :
    ∃ δ : Chars G ℂ_[p], S.Lifts δ ν := by
  have := CoefficientExtension₂.ultra K
  obtain ⟨s, e⟩ := hS.exists_sec
  refine ⟨ν.comp s, fun u hu => congrArg Units.val (?_ : ν (s (S.π u)) = ν u)⟩
  obtain ⟨m, hm, v, k⟩ := CoefficientExtension₂.teich p hu
  rw [show S.π u = S.π v from div_eq_one.1 (CoefficientExtension₂.eq_one p hm (by rw [← map_div, ← map_pow, k, map_one])), e _ v.2, eq_comm, ← div_eq_one,
    ← map_div, ← Units.val_eq_one]
  replace pro := pro (u / v) (by rw [Units.val_div_eq_div_val, norm_div, hu, Pow.norm_of_sub_one v.2, div_one])
  replace k : (ν (u / v) : ℂ_[p]) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow, k, map_one]; rfl
  obtain ⟨n, hn⟩ := (Pow.eventually_pow p ℂ_[p] pro (half_pos (Pow.inv_p_pos p))).exists
  have f := isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp [hp.out.ne_one] at hm), k⟩
  have := HasLog.norm_padicLog_eq₂ ((hn _ le_rfl).trans_lt (half_lt_self (Pow.inv_p_pos p)))
  rw [padicLog_eq_zero_of_isOfFinOrder f.pow, norm_zero] at this
  exact (pow_eq_one_iff_of_coprime (hm.pow_left n)).1 ⟨eq_of_norm_sub_eq_zero this.symm, k⟩

variable (V : Vectors F 𝒱) (S : Site K E) (s : Bool) {Φ : GL (Fin N) K → ℂ_[p]} {ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ} (cc : IsCc Φ)
  (su : support Φ ⊆ cpt K N) (neb : ∀ z k, (ϰ z : ℂ_[p]) * Φ (Vec.cen N F z * k) = Φ k)
include cc su neb

theorem exists_dil_tM_eq_smul : ∃ a : Chars G ℂ_[p] → EndValuedBanachSpace F 𝒱, E.OverFun a ∧ ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s 𝒱 y.1.χ →
    dil (y.1.n / 2) (F.tM s 𝒱 y.1.χ Φ) = V.u s ϰ y.1.n y.1.χ • a y.2 := by
  have this (C : 𝒱.End K ℂ_[p]) := V.exists_boundary_holomorphicFunction S s ⟨ϰ, fun k => Φ k • C, ⟨cc.1.comp (· • C), cc.2.smul_right (f' := fun _ => C)⟩,
    fun z k => by rw [smul_smul, neb]⟩ fun k h => su fun e => h (by simp [coef, e])
  choose a ha val using fun u v => this (.single v u 1)
  refine ⟨fun χ u v => a u v χ, .pi fun u => .pi (ha u), (eventually_all.2 fun u => eventually_all.2 (val u)).mono fun y h o => ?_⟩
  ext u v α
  have z (u v) : F.tM s 𝒱 y.1.χ (fun _ => 0) u v = 0 := by
    have := o.t_smul cc 0
    rw [zero_smul, zero_smul] at this
    ext a; exact congrFun₃ this a u v
  refine .trans ?_ (h u v o α)
  rw [dil_apply, tf, Fintype.sum_eq_single u, Fintype.sum_eq_single v]
  · simp
  all_goals intro w ne; simp [Matrix.single_apply, ne.symm, z]

theorem exists_far (η₀ : ℤ_[p]ˣ) (hS : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = ((η₀ : ℤ_[p]) : ℚ_[p]) * logNorm (u : K))
    (pro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(ν u : ℂ_[p]) - 1‖ < 1) (Φ0 : Φ ≠ 0) :
    ∃ a : Chars G ℂ_[p] → EndValuedBanachSpace F 𝒱, E.OverFun a ∧ E.Far fun n δ => ∀ ζ χ, χ = E.θ ζ n * δ → ∀ ψ, ψ = ν * χ.comp S.π → F.PosOn s 𝒱 ψ →
      V.u s ϰ n ψ ≠ 0 ∧ dil (n / 2) (F.tM s 𝒱 ψ Φ) = V.u s ϰ n ψ • a χ := by
  obtain ⟨G₀, _, _, _, E₀, S₀, U⟩ := exists_isUniv K
  obtain ⟨a, ha, val⟩ := exists_dil_tM_eq_smul V S₀ s cc su neb
  obtain ⟨φ, hφ, eφ⟩ := U.exists_hom S
  obtain ⟨ν₀, l⟩ := exists_lifts U pro
  refine ⟨_, ha.affine ν₀ hφ, ((S₀.far_of 1 (by simpa using U.ℓ_π) val).affine ν₀ hφ.mem).mono fun n δ _ h ζ χ eχ ψ eψ o => ?_⟩
  obtain ⟨η, hη⟩ := exists_unit_roots 𝔈 ζ
  obtain ⟨z, hz⟩ := CoefficientExtension₂.exists_roots 𝔈 (η * η₀)
  have e : E₀.θ z n = (E.θ ζ n).comp φ := ContinuousMonoidHom.ext fun g => Units.ext <| by
    obtain ⟨u, hu, rfl⟩ := U.exists_unit g
    show _ = (E.θ ζ n (φ (S₀.π u)) : ℂ_[p])
    rw [eφ u hu, Edge.θ_apply, Edge.θ_apply, hz, hη, hS u hu, U.ℓ_π u hu]
    exact congrArg (ex 𝔈) (by push_cast; ring)
  replace e : E₀.θ z n * (ν₀ * δ.comp φ) = ν₀ * χ.comp φ := by rw [mul_left_comm, e, eχ]; rfl
  replace h := h z _ hz ψ o.isAlg
  rw [e] at h
  replace h := h (fun u hu => by show (ν₀ (S₀.π u) : ℂ_[p]) * χ (φ (S₀.π u)) = _; rw [l u hu, eφ u hu, eψ]; rfl) o
  refine ⟨fun e => o.t_ne_zero cc Φ0 ?_, h⟩
  ext α u v
  have := congrArg (‖· u v‖) h
  simp only [e, zero_smul, dil, Model.pull, 𝔈.norm_pull (F.isUnit_mulMat _ _), Pi.zero_apply, norm_zero, norm_eq_zero] at this
  exact DFunLike.congr_fun this α

end One

variable {V : Type} [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] {W : Basic}
  {F : ∀ v, Model 𝔈 (K v)} {𝒱 : Weight W.N}

theorem overFun_scalar (σ : Scalar F 𝒱 G A) {a : ∀ v, Chars G ℂ_[p] → EndValuedBanachSpace (F v) 𝒱} (h : ∀ v, E.OverFun (a v)) :
    E.OverFun fun χ => σ (a · χ) (fn χ) :=
  have : E.OverFun (fn (p := p) (H := G)) :=
    ⟨(Chars.hol_measure (.id ℂ_[p] C(G, ℂ_[p]))).holNear E, 1, .of_forall fun χ => (ContinuousMap.norm_le _ zero_le_one).2 (by simp)⟩
  (Edge.OverFun.multilinear (A := Meas p G A) σ h).bilin (ContinuousLinearMap.coeLM ℂ_[p]) (fun f x => f.le_opNorm x) this

def atTwist (σ : Scalar F 𝒱 G A) (χ : Chars G ℂ_[p]) : MultilinearMap ℂ_[p] (fun v => EndValuedBanachSpace (F v) 𝒱) A :=
  (ContinuousLinearMap.apply ℂ_[p] A (fn χ)).toLinearMap.compMultilinearMap σ.toMultilinearMap

theorem hecke_val [Module R A] [IsScalarTower ℂ_[p] R A] (h𝒱 : 𝒱.IsBasic W) {Λ : ∀ v, Line (K v) W.N} {η : ∀ v, Fin W.N → (K v)ˣ →* Rˣ}
    {ω : ∀ v, GL (Fin W.N) (K v) → R} (sph : ∀ v, (Λ v).IsSph (η v) (ω v)) {δ : ∀ v, Chars (K v)ˣ ℂ_[p]}
    {ℓ : MultilinearMap ℂ_[p] (fun v => EndValuedBanachSpace (F v) 𝒱) A} (h : IsHecke Λ ω δ ℓ) {t a : ∀ v, EndValuedBanachSpace (F v) 𝒱} (ht : ∀ v, (Λ v).Has (δ v) (t v))
    (ϰ : ∀ v, Chars (K v)ˣ ℂ_[p]) (e : ∏ v, ∏ i, (η v i (primeUnit₅ _) : R) = algebraMap ℂ_[p] R (∏ v, ϰ v (primeUnit₅ _))) {n : ℕ} {u : V → ℂ_[p]}
    (val : ∀ v, dil n (t v) = u v • a v) : ℓ t = (∏ v, u v * ((ϰ v * δ v ^ W.N) (primeUnit₅ _) : ℂ_[p]) ^ n) • ℓ a := by
  have key (s : Finset V) :
      ℓ t = (∏ v ∈ s, ((δ v (primeUnit₅ _) : ℂ_[p]) ^ W.N • ∏ i, (η v i (primeUnit₅ _) : R)) ^ n) • ℓ (s.piecewise (fun v => dil n (t v)) t) := by
    induction s using Finset.induction with
    | empty => simp
    | insert v s m ih =>
      have := form_dil h𝒱 (sph v) (h (s.piecewise (fun v => dil n (t v)) t) (fun v => s.piecewise_cases _ _ _ (has_dil (ht v) n) (ht v)) v)
        (ℓ.map_update_smul _ v) (ht v) n
      rw [Finset.prod_insert m, mul_comm, mul_smul, Finset.piecewise_insert, ← this, update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ _ m).symm, ih]
  rw [key .univ, Finset.piecewise_univ, funext val, ℓ.map_smul_univ, Finset.prod_pow, Finset.prod_smul, e, Algebra.smul_def, ← map_mul,
    ← map_pow, algebraMap_smul, smul_smul, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact congrArg (· • ℓ a) (Finset.prod_congr rfl fun v _ => by simp; ring)

end ArtinSoluble.L.Multivectors.FarAux
