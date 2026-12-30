import Gln.Functoriality.SmallRank.Curves.MoretBailly.PlaneModels
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.Curves.MoretBailly.ZerosOfCombinations
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GeometricMonodromy
import Gln.Functoriality.SmallRank.Curves.MoretBailly.TotallyRealField
import Gln.Functoriality.SmallRank.Curves.MoretBailly.LocalFields
section
open Polynomial Filter Topology
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.SimpleRootsOfFibre
section fib
variable {A K M : Type} [Field A] [Field K] [Algebra A K] [Fintype M]

theorem bivariateEval_eq_eval_fibre (Φ : A[X][Y]) (a b : K) :
    ev2 Φ a b = ((Φ.map (mapRingHom (algebraMap A K))).map (evalRingHom a)).eval b :=
  (map_evalRingHom_eval _ _ _).symm

theorem bivariateEval_derivative (Φ : A[X][Y]) (a b : K) :
    ev2 (derivative Φ) a b = (derivative ((Φ.map (mapRingHom (algebraMap A K))).map (evalRingHom a))).eval b := by
  rw [derivative_map, derivative_map]
  exact (map_evalRingHom_eval _ _ _).symm

variable {Φ : A[X][Y]} {a : K} {c : M → K}
  (h : (Φ.map (mapRingHom (algebraMap A K))).map (evalRingHom a) = ∏ x, (Polynomial.X - C (c x)))
include h

theorem root_c (x : M) : ev2 Φ a (c x) = 0 := by
  rw [bivariateEval_eq_eval_fibre, h, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)

theorem root_eq (b : K) (hb : ev2 Φ a b = 0) : ∃ x, c x = b := by
  rw [bivariateEval_eq_eval_fibre, h, eval_prod, Finset.prod_eq_zero_iff] at hb
  obtain ⟨x, -, hx⟩ := hb
  refine ⟨x, ?_⟩
  simp only [eval_sub, eval_X, eval_C] at hx
  exact (sub_eq_zero.1 hx).symm

theorem simple2 (x₁ x₂ : M) (e : c x₁ = c x₂) (hd : ev2 (derivative Φ) a (c x₁) ≠ 0) : x₁ = x₂ := by
  classical
  by_contra hne
  apply hd
  rw [bivariateEval_derivative, h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₁),
    ← Finset.mul_prod_erase (Finset.univ.erase x₁) _ (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ x₂⟩), e]
  simp [derivative_mul]

theorem der_ne (hinj : Function.Injective c) (x : M) : ev2 (derivative Φ) a (c x) ≠ 0 := by
  classical
  rw [bivariateEval_derivative, h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, add_zero, eval_prod]
  rw [Finset.prod_ne_zero_iff]
  intro y hy
  exact sub_ne_zero.2 fun e => (Finset.mem_erase.1 hy).1 (hinj e).symm
end fib

section ana
variable {k : Type} [NontriviallyNormedField k]

theorem inj_nhds [CompleteSpace k] (Φ : k[X][Y]) (p : k × k) (h1 : (derivative Φ).evalEval p.1 p.2 ≠ 0) :
    ∃ V ∈ 𝓝 p, ∀ q₁ ∈ V, ∀ q₂ ∈ V, q₁.1 = q₂.1 → Φ.evalEval q₁.1 q₁.2 = Φ.evalEval q₂.1 q₂.2 → q₁ = q₂ := by
  let G : k × k → k := fun q => Φ.evalEval q.1 q.2
  let F : k × k → k × k := fun q => (q.1, G q)
  have hG : AnalyticAt k G p := AnalyticArcBranch.analyticAt_evalEval Φ p
  have hF : AnalyticAt k F p := analyticAt_fst.prod hG
  let D := fderiv k G p
  have hD : HasFDerivAt G D p := hG.differentiableAt.hasFDerivAt
  have hD1 : D (0, 1) = (derivative Φ).evalEval p.1 p.2 := by
    have h2 : HasDerivAt (fun w : k => (p.1, w)) ((0, 1) : k × k) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.2 (l := G) hD h2).unique (AnalyticArcBranch.der_ev Φ p.1 p.2)
  let E : k × k →L[k] k × k := (ContinuousLinearMap.fst k k k).prod D
  have hE : HasFDerivAt F E p := hasFDerivAt_fst.prodMk hD
  have hinj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, w⟩ h
    have hu : u = 0 := congrArg Prod.fst h
    subst hu
    have hw : D (0, w) = 0 := congrArg Prod.snd h
    have : ((0, w) : k × k) = w • ((0, 1) : k × k) := by simp
    rw [this, map_smul, hD1, smul_eq_mul] at hw
    simp [(mul_eq_zero.1 hw).resolve_right h1]
  have hsurj : Function.Surjective E := LinearMap.injective_iff_surjective (f := E.toLinearMap).1 hinj
  let i : (k × k) ≃L[k] (k × k) := (LinearEquiv.ofBijective E.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hi : fderiv k F p = i := by rw [hE.fderiv]; ext <;> rfl
  have hs : HasStrictFDerivAt F (i : k × k →L[k] k × k) p := hi ▸ hF.hasStrictFDerivAt
  let H := hs.toOpenPartialHomeomorph F
  have hp : p ∈ H.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨H.source, H.open_source.mem_nhds hp, fun q₁ m₁ q₂ m₂ e1 e2 => H.injOn m₁ m₂ ?_⟩
  show F q₁ = F q₂
  exact Prod.ext e1 e2

theorem box [CompleteSpace k] (P P' R : k[X][Y]) (τ b b' : k) (hP1 : (derivative P).evalEval τ b ≠ 0)
    (h0 : P'.evalEval τ b' = 0) (h1 : (derivative P').evalEval τ b' ≠ 0)
    (hR : R.evalEval τ b' = b * (derivative P').evalEval τ b') :
    ∃ (w : k → k) (U' : Set (k × k)), IsOpen U' ∧ (τ, b) ∈ U' ∧ ∀ s t, (s, t) ∈ U' →
      P'.evalEval s (w s) = 0 ∧ (derivative P').evalEval s (w s) ≠ 0 ∧ (derivative P).evalEval s t ≠ 0 ∧
      ∀ c, R.evalEval s (w s) = c * (derivative P').evalEval s (w s) → P.evalEval s c = 0 → P.evalEval s t = 0 →
        c = t := by
  obtain ⟨η, hη, hp, hz⟩ := AnalyticArcBranch.branch P' (τ, b') h0 h1
  have hτ : η τ = b' := hp
  have hcont : ∀ g : k[X][Y], ContinuousAt (fun s => g.evalEval s (η s)) τ := fun g =>
    ((TwistedCurveLocalPoints.continuous_evalEval g).continuousAt).comp (f := fun s => (s, η s)) (continuousAt_id.prodMk hη.continuousAt)
  have hne : (derivative P').evalEval τ (η τ) ≠ 0 := by rw [hτ]; exact h1
  let c : k → k := fun s => R.evalEval s (η s) / (derivative P').evalEval s (η s)
  have hc : ContinuousAt c τ := (hcont R).div (hcont _) hne
  have hcτ : c τ = b := by
    show R.evalEval τ (η τ) / _ = b
    rw [hτ, hR, mul_div_cancel_right₀ _ h1]
  obtain ⟨V, hV, hinj⟩ := inj_nhds P (τ, b) hP1
  have hV2 : ∀ᶠ s in 𝓝 τ, (s, c s) ∈ V := by
    have h3 : ContinuousAt (fun s => (s, c s)) τ := continuousAt_id.prodMk hc
    exact h3.eventually_mem (by
      show V ∈ 𝓝 (τ, c τ)
      rw [hcτ]; exact hV)
  have hne2 : ∀ᶠ s in 𝓝 τ, (derivative P').evalEval s (η s) ≠ 0 := (hcont _).eventually_ne hne
  have hD : ∀ᶠ q in 𝓝 ((τ, b) : k × k), (derivative P).evalEval q.1 q.2 ≠ 0 :=
    (TwistedCurveLocalPoints.continuous_evalEval (derivative P)).continuousAt.eventually_ne hP1
  obtain ⟨B, hB, hBo, hτB⟩ := eventually_nhds_iff.1 (hz.and (hne2.and hV2))
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 (inter_mem hV hD)
  refine ⟨η, (B ×ˢ Set.univ) ∩ W, (hBo.prod isOpen_univ).inter hWo, ⟨⟨hτB, trivial⟩, hpW⟩, fun s t hst => ?_⟩
  obtain ⟨⟨hs, -⟩, hW'⟩ := hst
  obtain ⟨e0, e1, e2⟩ := hB s hs
  have hWV := hW hW'
  refine ⟨e0, e1, hWV.2, fun c' hc' hc0 ht0 => ?_⟩
  have e3 : c' = c s := by
    show c' = R.evalEval s (η s) / _
    rw [hc', mul_div_cancel_right₀ _ e1]
  rw [e3] at hc0 ⊢
  exact congrArg Prod.snd (hinj (s, c s) e2 (s, t) hWV.1 rfl (hc0.trans ht0.symm))
end ana
end MoretBaillyTheory.SimpleRootsOfFibre
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.SimpleRootsOfFibre

theorem r_open (eqv : T.EquivariantFibreSeparation) (planeModelEquation_of_statements : T.PlaneModelEquation) {F Fb : Type} [Field F] [CharZero F] [Field Fb] [Algebra F Fb]
    [IsAlgClosure F Fb] {Γ : Type} [Group Γ] [Finite Γ] (φ : ArithmeticGaloisGroup F Fb →* Γ)
    (hT : ∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → φ g = 1) {a : Fb} (p : PlaceOverPoint₂ a)
    (hl : ∀ σ : Fb ≃ₐ[F] Fb, ∃ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ)
    (hi : ∀ h : ArithmeticGaloisGroup F Fb, DecOn p h.1 Set.univ id → φ h = 1) :
    ∃ Cs : Finset Fb, ∀ σ : Fb ≃ₐ[F] Fb, (∀ c ∈ Cs, σ c = c) → specialisedGaloisHom φ p hl hi σ = 1 := by
  classical
  let M := φ.range
  let act₀ : ArithmeticGaloisGroup F Fb →* Equiv.Perm M := (MulAction.toPermHom M M).comp φ.rangeRestrict
  have hact : ∀ g (m : M), ((act₀ g m : M) : Γ) = φ g * m := fun _ _ => rfl
  haveI : Fintype M := Fintype.ofFinite _
  have c1 : ∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → act₀ g = 1 := by
    obtain ⟨T, hT⟩ := hT
    refine ⟨T, fun g hg => Equiv.ext fun m => Subtype.ext ?_⟩
    rw [hact, hT g hg, one_mul]
    rfl
  have c2 : ∀ m m' : M, ∃ h : ArithmeticGaloisGroup F Fb, act₀ h m = m' := by
    rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩
    refine ⟨g' * g⁻¹, Subtype.ext ?_⟩
    rw [hact]
    simp
  have c3 : ∀ (_ : Unit) (h : ArithmeticGaloisGroup F Fb), DecOn p h.1 Set.univ id → act₀ h = 1 := fun _ h hh =>
    Equiv.ext fun m => Subtype.ext (by rw [hact, hi h hh, one_mul]; rfl)
  obtain ⟨y₀, hy₀, hinj⟩ := eqv F Fb M act₀ c1 c2 Unit (fun _ => a) (fun _ => p) c3
  obtain ⟨-, -, Φ₀, -, hf, -⟩ := planeModelEquation_of_statements F Fb M act₀ y₀ hy₀
  refine ⟨Finset.univ.image (fun m => p.π (y₀ m)), fun σ hσ => ?_⟩
  obtain ⟨g, hg⟩ := hl σ
  rw [rH_eq_of_decOn φ p hl hi g σ hg]
  have hO := (hf a p).1 1
  have e1 : p.π (y₀ (act₀ g 1)) = p.π (y₀ 1) := by
    rw [hy₀.1, pi_move p p g hg.1 _ hO, decOn_ind p g _ hg]
    exact hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have e2 := hinj () e1
  have e3 := congrArg Subtype.val e2
  rw [hact] at e3
  simpa using e3

section twE
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb] {Γ : Type} [Group Γ]
  (φ : ArithmeticGaloisGroup F Fb →* Γ) {a : Fb} (p : PlaceOverPoint₂ a) (hl : ∀ σ : Fb ≃ₐ[F] Fb, ∃ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ)
  (hi : ∀ h : ArithmeticGaloisGroup F Fb, DecOn p h.1 Set.univ id → φ h = 1) (E : IntermediateField F Fb)

def twE : ArithmeticGaloisGroup E Fb →* Equiv.Perm (geoImg φ) := (tw φ p hl hi).comp (up E)

theorem coe_twistedAction₂ (g : ArithmeticGaloisGroup E Fb) (δ : geoImg φ) :
    ((twE φ p hl hi E g δ : geoImg φ) : Γ) = φ (up E g) * δ * (specialisedGaloisHom φ p hl hi (ind (up E g)))⁻¹ := rfl

theorem twistedAction_transitive (δ δ' : geoImg φ) : ∃ h : ArithmeticGaloisGroup E Fb, twE φ p hl hi E h δ = δ' := by
  haveI := alg_sub E
  obtain ⟨h, hh, e⟩ := tw_trans φ p hl hi δ δ'
  exact ⟨⟨h.1, mem_ar_of_geo h.1 hh⟩, e⟩

theorem exists_finset_twistedAction_eq_one (hT : ∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → φ g = 1)
    (hC : ∃ Cs : Finset Fb, ∀ σ : Fb ≃ₐ[F] Fb, (∀ c ∈ Cs, σ c = c) → specialisedGaloisHom φ p hl hi σ = 1) :
    ∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup E Fb, (∀ z ∈ T, g.1 z = z) → twE φ p hl hi E g = 1 := by
  classical
  obtain ⟨T, hT⟩ := hT
  obtain ⟨Cs, hC⟩ := hC
  refine ⟨T ∪ Cs.image (cH Fb), fun g hg => tw_one φ p hl hi _ (hT _ fun z hz => hg z (Finset.mem_union_left _ hz))
    (hC _ fun c hc => ?_)⟩
  apply cH_injective
  rw [← ind_spec, up_val]
  exact hg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))

theorem twistedAction_inertia_eq_one (h : ArithmeticGaloisGroup E Fb) (hh : DecOn p h.1 Set.univ id) : twE φ p hl hi E h = 1 := by
  have e : ind (up E h) = 1 := AlgEquiv.ext fun c => decOn_ind p (up E h) _ hh c
  exact tw_one φ p hl hi _ (hi _ hh) (by rw [e, map_one])

theorem twistedAction_decomposition_fixes_one (g : ArithmeticGaloisGroup E Fb) (σ : Fb ≃ₐ[F] Fb) (h : DecOn p g.1 Set.univ σ) :
    twE φ p hl hi E g 1 = 1 := by
  have e : ind (up E g) = σ := AlgEquiv.ext fun c => decOn_ind p (up E g) _ h c
  apply Subtype.ext
  rw [coe_twistedAction₂, e, rH_eq_of_decOn φ p hl hi (up E g) σ h]
  simp

variable {X : Type} [MulAction Γ X] {y : X → AlgClosureRatFunc Fb} (hy : EqI ((MulAction.toPermHom Γ X).comp φ) y) (x₀ : X)
  (hfx : ∀ σ : Fb ≃ₐ[F] Fb, (∀ z ∈ E, σ z = z) → ∀ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ → φ g • x₀ = x₀)
include hy hfx

theorem eqI_y2 : EqI (twE φ p hl hi E) (fun δ : geoImg φ => y ((δ : Γ) • x₀)) := by
  refine ⟨fun g δ => ?_, fun δ => hy.2 _⟩
  obtain ⟨g₂, h₂⟩ := hl (ind (up E g))
  have e1 : (specialisedGaloisHom φ p hl hi (ind (up E g))) • x₀ = x₀ := by
    rw [rH_eq_of_decOn φ p hl hi g₂ _ h₂]
    exact hfx _ (fun z hz => ind_up E g ⟨z, hz⟩) g₂ h₂
  have e2 : (specialisedGaloisHom φ p hl hi (ind (up E g)))⁻¹ • x₀ = x₀ := inv_smul_eq_iff.2 e1.symm
  have e3 := hy.1 (up E g) ((δ : Γ) • x₀)
  show y (((twE φ p hl hi E g δ : geoImg φ) : Γ) • x₀) = _
  rw [coe_twistedAction₂, mul_smul, mul_smul, e2]
  exact e3
end twE

theorem fix_res {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb] {a : Fb} (p : PlaceOverPoint₂ a)
    (g : ArithmeticGaloisGroup F Fb) (σ : Fb ≃ₐ[F] Fb) (h : DecOn p g.1 Set.univ σ) (z : AlgClosureRatFunc Fb) (hz : z ∈ p.O)
    (e : p.π (g.1 z) = p.π z) : σ (p.π z) = p.π z := by
  have h1 := pi_move p p g h.1 z hz
  rw [decOn_ind p g _ h, e] at h1
  exact h1.symm

section tr
variable {A Fb k Ω : Type} [Field A] [Field Fb] [Field k] [Field Ω]

theorem ev_zero (rF : A →+* Fb) (rk : A →+* k) (j : Fb →+* Ω) (f : k →+* Ω) (hj : j.comp rF = f.comp rk)
    (Q : A[X][Y]) {x y : Fb} {s t : k} (hx : j x = f s) (hy : j y = f t) :
    TwistedCurveLocalPoints.ev rF Q x y = 0 ↔ TwistedCurveLocalPoints.ev rk Q s t = 0 := by
  have h := TwistedCurveLocalPoints.bridge rF rk j f hj Q hx hy
  constructor
  · intro e
    rw [e, map_zero] at h
    exact f.injective (by rw [← h, map_zero])
  · intro e
    rw [e, map_zero] at h
    exact j.injective (by rw [h, map_zero])

theorem ev_j (rF : A →+* Fb) (j : Fb →+* Ω) (Q : A[X][Y]) (a : Fb) (u : Ω) :
    TwistedCurveLocalPoints.ev (j.comp rF) Q (j a) u = (((Q.map (mapRingHom rF)).map (evalRingHom a)).map j).eval u := by
  unfold TwistedCurveLocalPoints.ev
  rw [← map_evalRingHom_eval, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
  congr 2
  apply Polynomial.ringHom_ext
  · intro c; simp
  · simp

theorem root_lift {M : Type} [Fintype M] (rF : A →+* Fb) (j : Fb →+* Ω) (Q : A[X][Y]) (a : Fb) (c : M → Fb)
    (h : (Q.map (mapRingHom rF)).map (evalRingHom a) = ∏ x, (Polynomial.X - C (c x))) (u : Ω)
    (hu : TwistedCurveLocalPoints.ev (j.comp rF) Q (j a) u = 0) : ∃ x, j (c x) = u := by
  rw [ev_j, h, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hu
  obtain ⟨x, -, hx⟩ := hu
  refine ⟨x, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C] at hx
  exact (sub_eq_zero.1 hx).symm
end tr
end MoretBaillyTheory.SimpleRootsOfFibre
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.SimpleRootsOfFibre

theorem loc_alg (eqv : T.EquivariantFibreSeparation) (planeModelEquation_of_statements : T.PlaneModelEquation) {F Fb : Type} [Field F] [CharZero F] [Field Fb] [Algebra F Fb]
    [IsAlgClosure F Fb] {Γ : Type} [Group Γ] [Finite Γ] (φ : ArithmeticGaloisGroup F Fb →* Γ)
    (hT : ∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → φ g = 1) {a : Fb} (p : PlaceOverPoint₂ a)
    (hl : ∀ σ : Fb ≃ₐ[F] Fb, ∃ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ)
    (hi : ∀ h : ArithmeticGaloisGroup F Fb, DecOn p h.1 Set.univ id → φ h = 1) (E : IntermediateField F Fb) [Fintype (geoImg φ)]
    {X : Type} [MulAction Γ X] {y : X → AlgClosureRatFunc Fb} (hy : EqI ((MulAction.toPermHom Γ X).comp φ) y) (x₀ : X)
    (hfx : ∀ σ : Fb ≃ₐ[F] Fb, (∀ z ∈ E, σ z = z) → ∀ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ → φ g • x₀ = x₀) :
    ∃ (y' : geoImg φ → AlgClosureRatFunc Fb) (Φ' R : E[X][Y]), EqI (twE φ p hl hi E) y' ∧ Function.Injective (fun δ => p.π (y' δ)) ∧
      (∀ (a' : Fb) (p' : PlaceOverPoint₂ a'), (∀ δ, y' δ ∈ p'.O) ∧
        (Φ'.map (mapRingHom (algebraMap E Fb))).map (evalRingHom a') = ∏ δ, (Polynomial.X - C (p'.π (y' δ)))) ∧
      ∀ (a' : Fb) (p' : PlaceOverPoint₂ a') (δ : geoImg φ), ev2 R a' (p'.π (y' δ)) =
        p'.π (y ((δ : Γ) • x₀)) * ev2 (derivative Φ') a' (p'.π (y' δ)) := by
  haveI := alg_sub E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨y', hy', hinj⟩ := eqv E Fb (geoImg φ) (twE φ p hl hi E)
    (exists_finset_twistedAction_eq_one φ p hl hi E hT (r_open eqv planeModelEquation_of_statements φ hT p hl hi)) (twistedAction_transitive φ p hl hi E) Unit (fun _ => a) (fun _ => p)
    (fun _ h hh => twistedAction_inertia_eq_one φ p hl hi E h hh)
  obtain ⟨-, -, Φ', -, hf, -, hR⟩ := planeModelEquation_of_statements E Fb (geoImg φ) _ y' hy'
  obtain ⟨R, hR⟩ := hR _ (eqI_y2 φ p hl hi E hy x₀ hfx)
  exact ⟨y', Φ', R, hy', hinj (), hf, hR⟩

theorem local_lem (eqv : T.EquivariantFibreSeparation) (planeModelEquation_of_statements : T.PlaneModelEquation) {F Fb : Type} [Field F] [CharZero F] [Field Fb] [Algebra F Fb]
    [IsAlgClosure F Fb] {k : Type} [NontriviallyNormedField k] [ProperSpace k] [Algebra F k] {Ω : Type} [Field Ω]
    [Algebra k Ω] (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x))
    {Γ : Type} [Group Γ] [Finite Γ] {X : Type} [Fintype X] [MulAction Γ X] (φ : ArithmeticGaloisGroup F Fb →* Γ)
    (hT : ∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → φ g = 1)
    {y : X → AlgClosureRatFunc Fb} (hy : EqI ((MulAction.toPermHom Γ X).comp φ) y) (Φ : F[X][Y])
    (hf : ∀ (a : Fb) (p : PlaceOverPoint₂ a), (∀ x, y x ∈ p.O) ∧
      (Φ.map (mapRingHom (algebraMap F Fb))).map (evalRingHom a) = ∏ x, (Polynomial.X - C (p.π (y x))))
    (τ : F) (p₀ : PlaceOverPoint₂ (algebraMap F Fb τ)) (x₀ : X) (hinj : Function.Injective fun x => p₀.π (y x))
    (hl : ∀ σ : Fb ≃ₐ[F] Fb, ∃ g : ArithmeticGaloisGroup F Fb, DecOn p₀ g.1 Set.univ σ)
    (hi : ∀ h : ArithmeticGaloisGroup F Fb, DecOn p₀ h.1 Set.univ id → φ h = 1)
    (hfix : ∀ σ ∈ EmbeddingDecompositionGroup₂ F k j, ∀ g : ArithmeticGaloisGroup F Fb, DecOn p₀ g.1 Set.univ σ → φ g • x₀ = x₀) :
    ∃ U' : Set (k × k), IsOpen U' ∧
      (∃ bb : k, (algebraMap F k τ, bb) ∈ U' ∧
        (Φ.map (mapRingHom (algebraMap F k))).evalEval (algebraMap F k τ) bb = 0 ∧
        (derivative (Φ.map (mapRingHom (algebraMap F k)))).evalEval (algebraMap F k τ) bb ≠ 0) ∧
      ∀ (a' b' : Fb) (s t : k), (s, t) ∈ U' → j a' = algebraMap k Ω s → j b' = algebraMap k Ω t →
        ev2 (derivative Φ) a' b' ≠ 0 ∧ ∀ (p' : PlaceOverPoint₂ a') (x' : X), p'.π (y x') = b' →
          ∃ δ : ArithmeticGaloisGroup F Fb, Geo δ.1 ∧ φ δ • x₀ = x' ∧ ∀ σ ∈ EmbeddingDecompositionGroup₂ F k j, ∀ g₁ g₂ : ArithmeticGaloisGroup F Fb,
            DecOn p' g₁.1 Set.univ σ → DecOn p₀ g₂.1 Set.univ σ → φ g₁ = φ δ * φ g₂ * (φ δ)⁻¹ := by
  classical
  haveI : Fintype (geoImg φ) := Fintype.ofFinite _
  let E := F1 (k := k) j hj
  have hfx : ∀ σ : Fb ≃ₐ[F] Fb, (∀ z ∈ E, σ z = z) → ∀ g : ArithmeticGaloisGroup F Fb, DecOn p₀ g.1 Set.univ σ → φ g • x₀ = x₀ :=
    fun σ h g hg => hfix σ (mem_embeddingDecompositionGroup_of_fixes j hj σ h) g hg
  obtain ⟨y', Φ', R, hy', hinj', hf', hR⟩ := loc_alg eqv planeModelEquation_of_statements φ hT p₀ hl hi E hy x₀ hfx
  let f := algebraMap k Ω
  let rk : E →+* k := e1 j hj
  have hjr : j.comp (algebraMap F Fb) = f.comp (algebraMap F k) := RingHom.ext hj
  have hjr' : j.comp (algebraMap E Fb) = f.comp rk := RingHom.ext fun z => (e1_spec j hj z).symm
  have ha₀ : j (algebraMap F Fb τ) = f (algebraMap F k τ) := hj τ
  have hb₀ : p₀.π (y x₀) ∈ E := mem_of_fix j hj _ fun σ hσ => by
    obtain ⟨g, hg⟩ := hl σ
    refine fix_res p₀ g σ hg _ ((hf _ p₀).1 x₀) ?_
    rw [← hy.1 g x₀]
    show p₀.π (y (φ g • x₀)) = _
    rw [hfix σ hσ g hg]
  have hb₁ : p₀.π (y' 1) ∈ E := mem_of_fix j hj _ fun σ hσ => by
    obtain ⟨g, hg⟩ := hl σ
    have hm : g.1 ∈ ArithmeticGaloisGroup E Fb := mem_arithmeticGroup_of_fixes E g fun z hz => by
      rw [decOn_ind p₀ g _ hg]; exact apply_eq_of_mem_dj j hj σ hσ z hz
    refine fix_res p₀ g σ hg _ ((hf' _ p₀).1 1) ?_
    have h3 := hy'.1 ⟨g.1, hm⟩ 1
    rw [twistedAction_decomposition_fixes_one φ p₀ hl hi E ⟨g.1, hm⟩ σ hg] at h3
    exact congrArg p₀.π h3.symm
  obtain ⟨bb, hbb⟩ : ∃ bb : k, j (p₀.π (y x₀)) = f bb := ⟨rk ⟨_, hb₀⟩, (e1_spec j hj ⟨_, hb₀⟩).symm⟩
  obtain ⟨bb', hbb'⟩ : ∃ bb : k, j (p₀.π (y' 1)) = f bb := ⟨rk ⟨_, hb₁⟩, (e1_spec j hj ⟨_, hb₁⟩).symm⟩
  let P := Φ.map (mapRingHom (algebraMap F k))
  let P' := Φ'.map (mapRingHom rk)
  let R' := R.map (mapRingHom rk)
  have dP : ∀ s t, (derivative P).evalEval s t = TwistedCurveLocalPoints.ev (algebraMap F k) (derivative Φ) s t := fun s t => by
    unfold TwistedCurveLocalPoints.ev; rw [derivative_map]
  have dP' : ∀ s t, (derivative P').evalEval s t = TwistedCurveLocalPoints.ev rk (derivative Φ') s t := fun s t => by
    unfold TwistedCurveLocalPoints.ev; rw [derivative_map]
  have hP1 : (derivative P).evalEval (algebraMap F k τ) bb ≠ 0 := by
    rw [dP]
    exact fun h => der_ne (hf _ p₀).2 hinj x₀ ((ev_zero _ _ j f hjr _ ha₀ hbb).2 h)
  have h0 : P'.evalEval (algebraMap F k τ) bb' = 0 :=
    (ev_zero (algebraMap E Fb) rk j f hjr' Φ' ha₀ hbb').1 (root_c (hf' _ p₀).2 1)
  have h1 : (derivative P').evalEval (algebraMap F k τ) bb' ≠ 0 := by
    rw [dP']
    exact fun h => der_ne (hf' _ p₀).2 hinj' 1 ((ev_zero _ _ j f hjr' _ ha₀ hbb').2 h)
  have hRk : R'.evalEval (algebraMap F k τ) bb' = bb * (derivative P').evalEval (algebraMap F k τ) bb' := by
    have e := hR _ p₀ 1
    rw [show (((1 : geoImg φ) : Γ) • x₀) = x₀ from one_smul Γ x₀] at e
    have b1 := TwistedCurveLocalPoints.bridge (algebraMap E Fb) rk j f hjr' R ha₀ hbb'
    have b2 := TwistedCurveLocalPoints.bridge (algebraMap E Fb) rk j f hjr' (derivative Φ') ha₀ hbb'
    apply f.injective
    rw [map_mul, dP', ← hbb, ← b2]
    refine Eq.trans b1.symm ?_
    rw [← map_mul]
    exact congrArg j e
  obtain ⟨w, U', hUo, hmem, hbox⟩ := box P P' R' _ bb bb' hP1 h0 h1 hRk
  refine ⟨U', hUo, ⟨bb, hmem, (ev_zero _ _ j f hjr Φ ha₀ hbb).1 (root_c (hf _ p₀).2 x₀), hP1⟩, ?_⟩
  intro a' b' s t hst ha hb
  obtain ⟨e0, e1', e2, e3⟩ := hbox s t hst
  have hd : ev2 (derivative Φ) a' b' ≠ 0 := fun h => e2 (by rw [dP]; exact (ev_zero _ _ j f hjr _ ha hb).1 h)
  refine ⟨hd, fun p' x' hx' => ?_⟩
  have hu : TwistedCurveLocalPoints.ev (j.comp (algebraMap E Fb)) Φ' (j a') (f (w s)) = 0 := by
    rw [hjr', ha, ← TwistedCurveLocalPoints.ev_comp rk f Φ' s (w s)]
    rw [show TwistedCurveLocalPoints.ev rk Φ' s (w s) = 0 from e0, map_zero]
  obtain ⟨δ, hc⟩ := root_lift (algebraMap E Fb) j Φ' a' (fun δ => p'.π (y' δ)) (hf' a' p').2 _ hu
  have hc : j (p'.π (y' δ)) = f (w s) := hc
  have hcE : p'.π (y' δ) ∈ E := (mem_F1 j hj _).2 ⟨w s, hc.symm⟩
  have hdc : ev2 (derivative Φ') a' (p'.π (y' δ)) ≠ 0 := fun h =>
    e1' (by rw [dP']; exact (ev_zero _ _ j f hjr' _ ha hc).1 h)
  have eR := hR a' p' δ
  obtain ⟨c', hc'⟩ : ∃ c' : k, c' = R'.evalEval s (w s) / (derivative P').evalEval s (w s) := ⟨_, rfl⟩
  have hc'1 : R'.evalEval s (w s) = c' * (derivative P').evalEval s (w s) := by
    rw [hc', div_mul_cancel₀ _ e1']
  have hu' : j (p'.π (y ((δ : Γ) • x₀))) = f c' := by
    have b1 := TwistedCurveLocalPoints.bridge (algebraMap E Fb) rk j f hjr' R ha hc
    have b2 := TwistedCurveLocalPoints.bridge (algebraMap E Fb) rk j f hjr' (derivative Φ') ha hc
    have hne : j (ev2 (derivative Φ') a' (p'.π (y' δ))) ≠ 0 := (map_ne_zero j).2 hdc
    apply mul_right_cancel₀ hne
    rw [← map_mul, ← eR]
    refine Eq.trans b1 ?_
    have b3 : j (ev2 (derivative Φ') a' (p'.π (y' δ))) = f ((derivative P').evalEval s (w s)) := by
      rw [dP']; exact b2
    rw [b3, ← map_mul, ← hc'1]
    rfl
  have hΦc : P.evalEval s c' = 0 := (ev_zero _ _ j f hjr Φ ha hu').1 (root_c (hf a' p').2 _)
  have hΦt : P.evalEval s t = 0 :=
    (ev_zero _ _ j f hjr Φ ha hb).1 (by rw [← hx']; exact root_c (hf a' p').2 x')
  have hct := e3 c' hc'1 hΦc hΦt
  have hub : p'.π (y ((δ : Γ) • x₀)) = b' := j.injective (by rw [hu', hct, hb])
  have hxx : (δ : Γ) • x₀ = x' :=
    simple2 (hf a' p').2 _ _ (hub.trans hx'.symm) (by
      show ev2 _ a' (p'.π (y ((δ : Γ) • x₀))) ≠ 0
      rw [hub]; exact hd)
  obtain ⟨h, hh, eh⟩ := ex_geo φ δ δ.2
  refine ⟨h, hh, by rw [eh]; exact hxx, fun σ hσ g₁ g₂ d₁ d₂ => ?_⟩
  have hm : g₁.1 ∈ ArithmeticGaloisGroup E Fb := mem_arithmeticGroup_of_fixes E g₁ fun z hz => by
    rw [decOn_ind p' g₁ _ d₁]; exact apply_eq_of_mem_dj j hj σ hσ z hz
  have e6 : p'.π (y' δ) = p'.π (y' (twE φ p₀ hl hi E ⟨g₁.1, hm⟩ δ)) := by
    rw [hy'.1 ⟨g₁.1, hm⟩ δ]
    show _ = p'.π (g₁.1 (y' δ))
    rw [pi_move p' p' g₁ d₁.1 _ ((hf' a' p').1 δ), decOn_ind p' g₁ _ d₁]
    exact (apply_eq_of_mem_dj j hj σ hσ _ hcE).symm
  have e7 : δ = twE φ p₀ hl hi E ⟨g₁.1, hm⟩ δ := simple2 (hf' a' p').2 _ _ e6 hdc
  have e8 := congrArg Subtype.val e7
  rw [coe_twistedAction₂] at e8
  have e9 : up E ⟨g₁.1, hm⟩ = g₁ := Subtype.ext rfl
  have e10 : ind g₁ = σ := AlgEquiv.ext fun c => decOn_ind p' g₁ _ d₁ c
  rw [e9, e10, rH_eq_of_decOn φ p₀ hl hi g₂ σ d₂, eq_mul_inv_iff_mul_eq] at e8
  rw [eh]
  exact eq_mul_inv_of_mul_eq e8.symm
end MoretBaillyTheory.SimpleRootsOfFibre
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory
open SimpleRootsOfFibre in
theorem moretBaillyPopKrasner_of (mb : MoretBaillyTheory.MoretBaillyPop) (gi : MoretBaillyTheory.T.GeometricIrreducibilityAndFamily) (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (eqv : MoretBaillyTheory.T.EquivariantFibreSeparation) (planeModelEquation_of_statements : MoretBaillyTheory.T.PlaneModelEquation) : MoretBaillyTheory.MoretBaillyPopKrasner := by
  intro F _ _ Fb _ _ _ S _ _ k _ _ _ Ω _ _ j hd hj Γ _ _ X _ _ φ hT htr τ U hUo hτU p₀ x₀ hin hfix
  classical
  haveI : Fintype X := Fintype.ofFinite X
  let act : ArithmeticGaloisGroup F Fb →* Equiv.Perm X := (MulAction.toPermHom Γ X).comp φ
  have c1 : ∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → act g = 1 := by
    obtain ⟨T, hT'⟩ := hT
    refine ⟨T, fun g hg => ?_⟩
    show MulAction.toPermHom Γ X (φ g) = 1
    rw [hT' g hg, map_one]
  have c2 : ∀ x y, ∃ h : ArithmeticGaloisGroup F Fb, act h x = y := fun x y =>
    let ⟨h, _, e⟩ := htr x y
    ⟨h, e⟩
  have c3 : ∀ v (h : ArithmeticGaloisGroup F Fb), DecOn (p₀ v) h.1 Set.univ id → act h = 1 := fun v h hh => by
    show MulAction.toPermHom Γ X (φ h) = 1
    rw [hin v h hh, map_one]
  obtain ⟨y, hy, hinjv⟩ := eqv F Fb X act c1 c2 S (fun v => algebraMap F Fb (τ v)) p₀ c3
  obtain ⟨-, hlift, Φ, hm, hf, hirr, -⟩ := planeModelEquation_of_statements F Fb X act y hy
  have hl : ∀ v (σ : Fb ≃ₐ[F] Fb), ∃ g : ArithmeticGaloisGroup F Fb, DecOn (p₀ v) g.1 Set.univ σ := fun v σ =>
    hlift _ _ σ (σ.commutes _)
  obtain ⟨v₀⟩ : Nonempty S := inferInstance
  have hyinj : Function.Injective y := fun x x' e => hinjv v₀ (congrArg _ e)
  have hI : Irreducible (Φ.map (mapRingHom (algebraMap F Fb))) := hirr ⟨x₀ v₀⟩ hyinj htr
  choose U' hU'o hpt hU' using fun v =>
    local_lem eqv planeModelEquation_of_statements (j v) (hj v) φ hT hy Φ hf (τ v) (p₀ v) (x₀ v) (hinjv v) (hl v) (hin v) (hfix v)
  obtain ⟨a, b, hab, hsp⟩ := mb F Fb S k hd Φ hm (fun v => gi.1 F Fb Φ hm hI (k v))
    (fun v => U' v ∩ {q | q.1 ∈ U v}) (fun v => (hU'o v).inter ((hUo v).preimage continuous_fst))
    (fun v => by
      obtain ⟨bb, h1, e0, e1⟩ := hpt v
      exact ⟨(algebraMap F (k v) (τ v), bb), ⟨h1, hτU v⟩, e0, e1⟩)
  have hconj : ∀ v (σ : Fb ≃ₐ[F] Fb), ∃ s t, (s, t) ∈ U' v ∧ s ∈ U v ∧ j v (σ a) = algebraMap (k v) (Ω v) s ∧
      j v (σ b) = algebraMap (k v) (Ω v) t := fun v σ => by
    obtain ⟨q, hq, e1, e2⟩ := hsp v (Ω v) ((j v).comp (σ : Fb →+* Fb)) (fun x => by
      show j v (σ (algebraMap F Fb x)) = _
      rw [σ.commutes, hj])
    exact ⟨q.1, q.2, hq.1, hq.2, e1, e2⟩
  obtain ⟨N, hfd, hnorm, haN, hbN, hmin⟩ := TwistedCurveLocalPoints.exists_normal (F := F) a b
  haveI : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  haveI : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  obtain ⟨p⟩ := (placeExtension_holds Fb).1 a
  obtain ⟨x, hx⟩ := root_eq (hf a p).2 b hab
  have hN : ∀ v, ∀ z ∈ N, j v z ∈ Set.range (algebraMap (k v) (Ω v)) := fun v z hz => by
    refine hmin (F1 (k := k v) (j v) (hj v)) (fun σ => ?_) hz
    obtain ⟨s, t, -, -, e1, e2⟩ := hconj v σ
    exact ⟨(mem_F1 _ _ _).2 ⟨s, e1.symm⟩, (mem_F1 _ _ _).2 ⟨t, e2.symm⟩⟩
  have hdab : ev2 (derivative Φ) a b ≠ 0 := by
    obtain ⟨s, t, h1, -, e1, e2⟩ := hconj v₀ 1
    exact (hU' v₀ a b s t h1 e1 e2).1
  refine ⟨N, a, p, x, hfd, hnorm, haN, hN, fun v σ => ?_, fun g hg => ?_, fun v g₀ a' p' h => ?_⟩
  · obtain ⟨s, t, -, hs, e1, -⟩ := hconj v σ
    exact ⟨s, hs, e1⟩
  · have e1 : ind g b = b := by
      apply cH_injective
      rw [← ind_spec]
      exact hg.2 b hbN
    have e2 : p.π (y x) = p.π (y (φ g • x)) := by
      have h3 : y (φ g • x) = g.1 (y x) := hy.1 g x
      rw [h3, pi_move p p g hg.1 _ ((hf a p).1 x), hx, e1]
    exact (simple2 (hf a p).2 x _ e2 (by
      show ev2 _ a (p.π (y x)) ≠ 0
      rw [hx]; exact hdab)).symm
  · have ea : ind g₀ a = a' := a_move p p' g₀ h
    obtain ⟨s, t, h1, -, e1, e2⟩ := hconj v (ind g₀)
    obtain ⟨-, hfin⟩ := hU' v a' (ind g₀ b) s t h1 (by rw [← ea]; exact e1) e2
    have e3 : p'.π (y (φ g₀ • x)) = ind g₀ b := by
      have h3 : y (φ g₀ • x) = g₀.1 (y x) := hy.1 g₀ x
      rw [h3, pi_move p p' g₀ h _ ((hf a p).1 x), hx]
    exact hfin p' _ e3
end MoretBaillyTheory
end
end
section
namespace MoretBaillyTheory
theorem moretBaillyPopKrasner_holds : MoretBaillyPopKrasner := moretBaillyPopKrasner_of mb gi placeExtension_holds (eqv placeExtension_holds (dec placeExtension_holds)) (planeModelEquation_of_statements placeExtension_holds (dec placeExtension_holds))
theorem moretBaillyTotallyReal_holds : MoretBaillyTotallyReal := moretBaillyTotallyReal_of moretBaillyPopKrasner_holds localCompletionsExist₂
end MoretBaillyTheory
end
