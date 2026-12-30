import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Main
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepresentationsGL.BorelFunctionalSatake
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V}
def IsBorelFunctional (π : Representation ℂ (Sp n (Fv F v)) V) (t : Fin n → ℂˣ) (L : V →ₗ[ℂ] ℂ) : Prop :=
  (∀ u ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ z, L (π u z) = L z) ∧
    ∀ μ z, L (π (mS (tμ n v μ)) z) = (∏ i, (t i : ℂ) ^ μ i) * (δBh n v μ : ℂ) * L z
theorem IsBorelFunctional.van {t L} (h : IsBorelFunctional π t L) {y : V} (hy : y ∈ fx π (Kv n v)) (e : L y = 0) (g) : L (π g y) = 0 := by
  obtain ⟨x, hx, μ, k, hk, rfl⟩ := iwasawa_decomposition_symplectic_local g
  rw [pi_mul, pi_mul, h.1 x hx, h.2, hy k hk, e, mul_zero]
theorem poly_eq {ι : Type} [Fintype ι] {a b : ι → ℂ} (h : ∀ z, ∏ c, (z - a c) = ∏ c, (z - b c)) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  have k : ∀ a : ι → ℂ, (∏ c, (Polynomial.X - Polynomial.C (a c))).roots = Finset.univ.val.map a := fun a => by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map a), Multiset.map_map]; rfl
  rw [← k, ← k]; congr 1
  exact Polynomial.funext fun z => by simpa [Polynomial.eval_prod] using h z
theorem hecke_eq [NeZero n] (hs : Smooth π) [FiniteDimensional ℂ (fx π (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n))] {ψ} (hψ : OddUnram v ψ)
    {t t' L L'} (h : IsBorelFunctional π t L) (h' : IsBorelFunctional π t' L') {f : V} (hf : f ∈ fx π (Kv n v)) (a : L f ≠ 0) (a' : L' f ≠ 0)
    (one : ∀ y ∈ fx π (Kv n v), L y = 0 → y = 0) :
    Finset.univ.val.map (soEig t) = Finset.univ.val.map (soEig t') := by
  obtain ⟨θ, hθ⟩ := exθ hs
  let act := AddMonoidAlgebra.lift ℂ _ _ θ
  have ad : ∀ μ ν y, θ (.ofAdd (μ + ν)) y = θ (.ofAdd μ) (θ (.ofAdd ν) y) := fun _ _ _ => by rw [ofAdd_add, map_mul]; rfl
  have q0 := qc_ne (v := v)
  have ev : ∀ {t L}, IsBorelFunctional π t L → ∀ x (y : fx π (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n)), L (act x y) = laurentEval t x * L y := fun {t L} h => by
    have d : ∀ μ, Dom μ → ∀ y : fx π (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n), L (θ (.ofAdd μ) y) = χ t (.ofAdd μ) * L y := fun μ d y => by
      rw [hθ μ d, iwahoriTorusOperator_val, map_smul, d.low hs y.2 fun u hu _ z => h.1 u hu z, h.2, δ_eq, smul_eq_mul, _root_.zpow_neg]
      have := zpow_ne_zero (hρ μ) q0
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.coe_prod, Units.val_zpow_eq_zpow_val]
      field_simp
    refine laurentRing_induction_on_monomial (fun μ y => ?_) (fun x y p q z => by simp [p, q, add_mul]) fun c x p z => by simp [p, mul_assoc]
    obtain ⟨k, x, y'⟩ := ((eventually_dominant_add_smul μ 0).and (eventually_dominant_add_smul (n := n) 0 0)).exists
    have e := d _ (show Dom (k • lB n + μ) by simpa only [add_zero, Dom] using x) y
    rw [ad, d _ (show Dom (k • lB n) by simpa only [add_zero, Dom] using y'), ofAdd_add, map_mul, Units.val_mul,
      mul_assoc] at e
    rw [eva_monomial_eq_character, ← mul_left_cancel₀ (Units.ne_zero _) e]; simp only [act, lift_laurentMonomial]
  have fI : f ∈ fx π (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n) := fun k hk => hf k (I_le hk)
  refine poly_eq fun z => ?_
  let x : LA n := ∏ c, (algebraMap ℂ _ z - standardWeightMonomial c)
  have ex : ∀ t, laurentEval t x = ∏ c, (z - soEig t c) := fun t => by simp only [x, map_prod, map_sub, AlgHom.commutes, eva_zz_eq_soEig]; rfl
  have inv : ∀ a b (r : IsSimpleAffineRoot a b 0), (act x ⟨f, fI⟩) ∈ ReflectionFixedSubmodule π r.ne := fun a b r => by
    have H := hecke hs (Λ := 0) (fun _ _ _ => by simp) hψ (θ := fun μ => θ (.ofAdd μ)) ad
      (fun _ => by rw [ofAdd_zero, map_one]; rfl) hθ r
    refine (exists_rankOne_antisymmetry_relation r.ne act 0 (ReflectionFixedSubmodule π r.ne) (by simpa only [act, lift_laurentMonomial] using H.1)
      (fun y hy => ⟨by simpa only [act, lift_laurentMonomial] using (H.2 y hy).1, by simp⟩)).1 x ?_ _ (mem_iff_isIwahoriReflectionFixed.2 ⟨fI, hf _ (S_K _)⟩)
    simp only [x, map_prod, map_sub, AlgHom.commutes]
    refine Fintype.prod_equiv (τ r.ne).optionCongr _ _ fun c => ?_
    rcases c with _ | c
    · simp [standardWeightMonomial]
    · simp [standardWeightMonomial, rA_monomial_eq_monomial_rf, rootReflection_basisVector]
  generalize hy : act x ⟨f, fI⟩ = y at inv
  have yK : y.1 ∈ fx π (Kv n v) := by
    let Γ : Subgroup (Sp n (Fv F v)) := ⟨⟨⟨{g | π g y.1 = y.1}, fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq, pi_mul] at *; rw [hb, ha]⟩, by simp⟩, fun {a} ha => by
        have := pi_inv (π := π) a y.1; rwa [show π a y.1 = y.1 from ha] at this⟩
    exact K_gen (Γ := Γ) y.2 fun a b r => (mem_iff_isIwahoriReflectionFixed.1 (inv a b r)).2
  have e1 := ev h x ⟨f, fI⟩
  have e2 := ev h' x ⟨f, fI⟩
  rw [hy] at e1 e2
  have : y.1 = laurentEval t x • f := sub_eq_zero.1 (one _ (sub_mem yK (Submodule.smul_mem _ _ hf)) (by simp [e1]))
  rw [this, map_smul, smul_eq_mul] at e2
  rw [← ex, ← ex, mul_right_cancel₀ a' e2]
theorem sat_eq [NeZero n] {ψ} (hψ : OddUnram v ψ) {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} (hs : Smooth π) (hi : Irred π)
    {U : V →ₗ[ℂ] (Sp n (Fv F v) → ℂ)} (u1 : Function.Injective U) (u2 : Set.range U = 𝒲) (u3 : ∀ g y, U (π g y) = rt g (U y))
    {y} (hy : y ∈ fx π (Kv n v)) (y0 : y ≠ 0) {t t' L'} (s : Sp.SubFn (Sp.unramifiedPrincipalSeries v t) 𝒲) (h' : IsBorelFunctional π t' L') (l0 : L' ≠ 0) :
    Finset.univ.val.map (soEig t) = Finset.univ.val.map (soEig t') := by
  obtain ⟨A, T, a1, a2, a3, a4⟩ := s
  obtain ⟨r, hr⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 u1)
  have hr : ∀ y, r (U y) = y := LinearMap.congr_fun hr
  have sA : Smooth a2.rep := rep_smooth a2 fun f hf => (a1 hf).1
  let S : A →ₗ[ℂ] V := r ∘ₗ T ∘ₗ A.subtype
  have US : ∀ f, U (S f) = T f.1 := fun f => by
    obtain ⟨z, hz⟩ : T f.1 ∈ Set.range U := u2 ▸ a3 ▸ ⟨_, f.2, rfl⟩
    simp [S, ← hz, hr]
  have eS : ∀ g f, S (a2.rep g f) = π g (S f) := fun g f => u1 (by rw [US, u3, US]; exact a4 g _ f.2)
  obtain ⟨f, -, hf, e⟩ := EqOn.fx (π := a2.rep) (A := ⊤) (T := S) sA (isCompact_integralSp (n := n) (v := v)) (fun g f _ => eS g f)
    inv_top hs hy (by
      obtain ⟨f, hf, e⟩ : U y ∈ A.map T := a3 ▸ (show U y ∈ (𝒲 : Set _) from u2 ▸ ⟨y, rfl⟩)
      exact ⟨⟨f, hf⟩, trivial, u1 ((US _).trans e)⟩)
  let L : A →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ A.subtype
  have Lg : ∀ g f, L (a2.rep g f) = f.1 g := fun g f => congrArg f.1 (one_mul g)
  have h : IsBorelFunctional a2.rep t L := ⟨fun u hu z => by
      have := (a1 z.2).2 u hu 0 1 1 (by simp)
      rw [Lg]; simpa [L, δ_eq, hρ, tμ_zero, diagonalGL_one₃, siegelLevi_one₂] using this, fun μ z => by
      have := (a1 z.2).2 1 (one_mem _) μ 1 1 (by simp)
      rw [Lg]; simpa [L, diagonalGL_one₃] using this⟩
  have one : ∀ y ∈ fx a2.rep (Kv n v), L y = 0 → y = 0 := fun y hy e =>
    Subtype.ext (funext fun g => (Lg g y).symm.trans (h.van hy e g))
  have : FiniteDimensional ℂ (fx a2.rep (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n)) := by
    have := isCompact_iff_compactSpace.1 (isCompact_integralSp (n := n) (v := v))
    have := Subgroup.quotient_finite_of_isOpen ((LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n).subgroupOf (Kv n v)) (I_open.preimage continuous_subtype_val)
    refine FiniteDimensional.of_injective (LinearMap.pi fun c : Kv n v ⧸ (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n).subgroupOf (Kv n v) =>
      L ∘ₗ a2.rep c.out.1 ∘ₗ (fx a2.rep (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n)).subtype) ((injective_iff_map_eq_zero _).2 fun z e =>
        Subtype.ext (Subtype.ext (funext fun g => ?_)))
    obtain ⟨x, hx, μ, k, hk, rfl⟩ := iwasawa_decomposition_symplectic_local g
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul ((LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n).subgroupOf (Kv n v)) ⟨k, hk⟩
    have := congrFun e (QuotientGroup.mk ⟨k, hk⟩)
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, hj, Subgroup.coe_mul, pi_mul, Submodule.subtype_apply] at this
    rw [z.2 j.1.1 j.2] at this
    rw [← Lg, pi_mul, pi_mul, h.1 x hx, h.2, this]; simp
  refine hecke_eq sA hψ h (L' := L' ∘ₗ S) ⟨fun u hu z => by simp [eS, h'.1 u hu], fun μ z => by simp [eS, h'.2]⟩ hf
    (fun e0 => y0 (by rw [← e, one f hf e0, map_zero])) (fun e0 => y0 (irr_zero hi l0 (h'.van hy (e ▸ e0)))) one
end AutomorphicRepresentationsGL.BorelFunctionalSatake
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ}
  {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
abbrev IwahoriFixedVectors (π : Representation ℂ (Sp n (Fv F v)) V) := fx π (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n)
def TT (h : a ≠ b) : Module.End ℂ (IwahoriFixedVectors π) :=
  qc v • LinearMap.codRestrict _ (ej hs I_cpt ∘ₗ π (Sw h 1) ∘ₗ (IwahoriFixedVectors π).subtype) fun _ => ej_mem_fx hs I_cpt _
theorem TT_val (h : a ≠ b) (y : IwahoriFixedVectors π) : (TT hs h y : V) = qc v • ej hs I_cpt (π (Sw h 1) y) := rfl
theorem reflection_torus_translate_fixed (r : IsSimpleAffineRoot a b 0) (h : Dom lam) {y : V} (hy : y ∈ IwahoriFixedVectors π) {l} (hl : l ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n) (h' : Low l)
    (H : wtL lam a - wtL lam b ≤ 1 ∨ l.val b a = 0 ∧ l.val a.swap b.swap = 0) :
    π l (π (Sw r.ne 1 * T v lam) y) = π (Sw r.ne 1 * T v lam) y := by
  obtain ⟨P, p1, p2, p3, p4⟩ := r.PS (v := v) lam
  have N := npos (n := n)
  refine translate_fixed_of_conj_mem_iwahori hy (p1 _ (low_bd hl h' fun i j e => ?_))
  rcases r.τlt e with x | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := h _ _ x; have := indexPosition_bounds (τ r.ne i); have := indexPosition_bounds (τ r.ne j)
    exact .inr (by rw [p3, p3]; nlinarith)
  · exact H.symm.imp And.left fun x => by nlinarith
  · exact H.symm.imp And.right fun x => by rw [p2, p2]; nlinarith
theorem wt0 (i : SymplecticIndex₂ n) : wtL (0 : Fin n → ℤ) i = 0 := by cases i <;> simp [wtL]
theorem T0 : T v (0 : Fin n → ℤ) = 1 := by simpa using T_add (v := v) (μ := (0 : Fin n → ℤ)) (ν := 0)
theorem iwahoriProj_torus_iwahoriProj_reflection (r : IsSimpleAffineRoot a b 0) (h : Dom μ) {y : V} (hy : y ∈ IwahoriFixedVectors π) :
    ej hs I_cpt (π (T v μ) (ej hs I_cpt (π (Sw r.ne 1) y))) = ej hs I_cpt (π (T v μ) (π (Sw r.ne 1) y)) :=
  (h.kn hs).low hs fun l x z => by
    simpa [T0] using reflection_torus_translate_fixed r (lam := 0) (fun _ _ _ => by simp [wt0]) hy x z (.inl (by simp [wt0]))
theorem ST (h : a ≠ b) (μ) : Sw h (1 : Fv F v) * T v μ = T v (rf h μ) * Sw h 1 := (monomial_rootReflectionElement h).T (weight_rootReflection h)
theorem comm0 (r : IsSimpleAffineRoot a b 0) (h : Dom μ) (e : wtL μ a = wtL μ b) (y : IwahoriFixedVectors π) :
    TT hs r.ne (IwahoriTorusOperator hs μ y) = IwahoriTorusOperator hs μ (TT hs r.ne y) := Subtype.ext (by
  have h1 := (r.R v).step hs I_cpt (π (T v μ) y) fun u l => by
    have := T_X (v := v) (μ := μ) r.ne (ϖ v 0 * u)
    rw [e, sub_self, ϖ_zero, one_mul, one_mul] at this
    simp only [IsSimpleAffineRoot.R, ϖ_zero, one_mul]
    rw [← pi_mul, ← this, pi_mul, y.2 _ (by simpa [ϖ_zero] using r.xI l)]
  simp only [IsSimpleAffineRoot.R, ϖ_zero] at h1
  simp only [TT_val, iwahoriTorusOperator_val, map_smul]
  rw [h1, iwahoriProj_torus_iwahoriProj_reflection hs r h y.2, ← pi_mul, ST, rf_eq_self_of_wtL_eq _ e, pi_mul, smul_comm])
theorem star (r : IsSimpleAffineRoot a b 0) (e : 1 ≤ wtL lam a - wtL lam b) {y : V} (hy : y ∈ IwahoriFixedVectors π) :
    qc v • ej hs I_cpt (π (Sw r.ne 1) (ej hs I_cpt (π (T v lam) y))) =
      ej hs I_cpt (π (Sw r.ne 1 * T v lam) y) + (qc v - 1) • ej hs I_cpt (π (T v lam) y) := by
  have h1 := (r.R v).iwahoriProjection_reflection_relation hs I_cpt (π (T v lam) y) fun u l => by
    simp only [IsSimpleAffineRoot.R, ϖ_zero]
    rw [reflection_conj_rootElement _ one_ne_zero]
    refine translate_fixed_of_conj_mem_iwahori hy ((mon_t lam).bd (bd_X (m := 0) _ (mon_t (v := v) lam).sym (by simp [l]) ?_))
    have := r.eq; have := npos (n := n); simp only [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Pg, Equiv.Perm.one_apply]; nlinarith
  simpa only [IsSimpleAffineRoot.R, ϖ_zero, pi_mul] using h1
theorem quad (r : IsSimpleAffineRoot a b 0) (y : IwahoriFixedVectors π) : TT hs r.ne (TT hs r.ne y) = (qc v - 1) • TT hs r.ne y + qc v • y :=
  Subtype.ext (by
    have := (r.R v).iwahoriProjection_reflection_relation hs I_cpt (π (r.R v).s y) fun u e => by
      rw [← pi_mul, inv_mul_cancel_right, pi_mul, y.2 _ ((r.R v).xI u e.le)]
    rw [← pi_mul, y.2 _ (r.R v).ss, ej_eq_self_of_mem_fx hs I_cpt y.2] at this
    simp only [IsSimpleAffineRoot.R, ϖ_zero] at this
    simp only [TT_val, map_smul, Submodule.coe_add, Submodule.coe_smul, this]; module)
theorem TT_fix (h : a ≠ b) {y : IwahoriFixedVectors π} (e : π (Sw h 1) y = y) : TT hs h y = qc v • y :=
  Subtype.ext (by rw [TT_val, e, ej_eq_self_of_mem_fx hs I_cpt y.2]; rfl)
theorem long (r : IsSimpleAffineRoot a a.swap 0) (h : Dom (μ + ev a)) (e : wtL μ a = 0) {y : V} (hy : y ∈ IwahoriFixedVectors π)
    {L : V →ₗ[ℂ] X} (hL : IsIntegralUnipotentInvariant π L) {f : Fv F v → X} {B : X} (f0 : ∀ u, ‖u‖ < 1 → f u = B)
    (f1 : ∀ u, ‖u‖ = 1 → L (π (SymplecticRootElement r.ne (ϖ v 1 * u)⁻¹) (π (T v μ) y)) = f u) :
    qc v • L (ej hs I_cpt (π (Sw r.ne 1 * T v (μ + ev a)) y)) = L (π (Sw r.ne 1 * T v (μ + ev a)) y) - B + ResidueFieldSum f := by
  have N := npos (n := n); have H := nl a; have ab := r.eq
  have e2 : wtL (μ + ev a) a - wtL (μ + ev a) a.swap = 2 := by simp [wt_add, doubledWeight_swap, e, wt_ev]
  have e3 : rf r.ne (μ + ev a) = μ + ev a.swap := funext fun i => by
    rw [rf_apply_eq_sub_weight_mul, e2]; simp only [Pi.add_apply, ev, ε, Sum.swap_swap, or_self]
    split_ifs with x y
    · exact absurd (x.symm.trans y) H.1
    all_goals ring
  let J := LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n ⊓ (spD v n).P (-wtB n)
  have hJ : IsCompact (J : Set (Sp n (Fv F v))) := I_cpt.inter_right ((spD v n).P_closed _)
  have YJ : ∀ u, ‖u‖ ≤ 1 → SymplecticRootElement r.ne.symm (ϖ v 1 * u) ∈ J := fun u l => ⟨bd_X (m := -1) _ indexPosition_swap (by
      rw [norm_mul, nϖ]; exact mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le l) (by omega),
    low_iff.2 fun i j z => by
      rw [rootElement_Xr_val_apply, one_apply_ne (eq_iff_indexPosition_eq.not.2 z.ne'), if_neg, if_neg, add_zero]
      · rintro ⟨rfl, rfl⟩; simp only [Sum.swap_swap] at z; omega
      · rintro ⟨rfl, rfl⟩; omega⟩
  generalize hw : π (Sw r.ne 1 * T v (μ + ev a)) y = w
  have sm : ∀ u, ‖u‖ < 1 → π (SymplecticRootElement r.ne.symm (ϖ v 1 * u)) w = w := fun u l => by
    obtain ⟨P, p1, p2, -, p4⟩ := r.PS (v := v) (μ + ev a)
    rw [← hw]
    refine translate_fixed_of_conj_mem_iwahori hy (p1 _ (bd_X (m := -1 + -1) _ p2 ?_ (by rw [p4, e2]; omega)))
    rw [norm_mul, nϖ, zpow_add₀ (residueCard_ne_zero₄ v)]
    exact mul_le_mul_of_nonneg_left (by simpa using (norm_lt_one_iff _).1 l) (zpow_pos (residueCard_pos₃ v) _).le
  have o := orb hs hJ (fun u => SymplecticRootElement r.ne.symm (ϖ v 1 * u)) (fun _ _ => by rw [mul_add, rootElement_Xr_map_add])
    ((continuous_rootElement_Xr _).comp (continuous_const_mul _)) YJ w sm fun l hl => by
      have d := I_diag hl.1 a
      have d0 : l.val a a ≠ 0 := fun z => by simp [z] at d
      have := ϖ_ne (v := v) 1
      have c : ‖l.val a.swap a / l.val a a / ϖ v 1‖ ≤ 1 := by
        rw [norm_div, norm_div, d, div_one, nϖ, div_le_one (zpow_pos (residueCard_pos₃ v) _)]
        simpa using (mem_I.1 hl.1).2 a.swap a (by omega)
      have hh := mul_mem (YJ _ (by rwa [norm_neg])) hl
      have z : (SymplecticRootElement r.ne.symm (ϖ v 1 * -(l.val a.swap a / l.val a a / ϖ v 1)) * l).val a.swap a = 0 := by
        rw [X_row]; field_simp; ring
      refine ⟨_, c, ?_⟩
      conv_rhs => rw [← hw, ← reflection_torus_translate_fixed r h hy hh.1 (low_iff.1 hh.2) (.inr ⟨z, by simpa using z⟩), hw, ← pi_mul,
        ← mul_assoc, ← rootElement_Xr_map_add, ← mul_add, add_neg_cancel, mul_zero, X_zero, one_mul]
  have e4 : ej hs I_cpt w = ej hs I_cpt (ej hs hJ w) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]; exact ej_eq_zero_of_mem_cv _ _ (cv_mono inf_le_left (ej_sub_mem_cv hs hJ w))
  rw [e4, hL.low hs fun l x z => ej_mem_fx hs hJ w l ⟨x, low_iff.2 z⟩, ← map_smul, o, map_residueSum]
  refine Sm_eq_sub_add_of_eq_on_units (fun u l => by rw [sm u l]) f0 fun u l => ?_
  have u0 : u ≠ 0 := fun z => by simp [z] at l
  have w0 := ϖ_ne (v := v) 1
  have i1 : SymplecticRootElement r.ne.symm (ϖ v 1 * u) * (T v (ev a.swap) * Sw r.ne 1) =
      SymplecticRootElement r.ne (ϖ v 1 * u)⁻¹ * (CorootTorusElement r.ne u⁻¹ * SymplecticRootElement r.ne.symm (-(ϖ v 1 * u⁻¹))) :=
    ((rep_Y r.ne _).mul r.ne ((rep_T r.ne).mul r.ne (rep_S r.ne one_ne_zero))).ext ((rep_X r.ne _).mul r.ne
      ((rep_H r.ne (by simpa using u0)).mul r.ne (rep_Y r.ne _))) (by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring)
  have i2 := T_X (v := v) (μ := μ) r.ne.symm (ϖ v 1 * u)
  have i3 := T_X (v := v) (μ := μ) r.ne (ϖ v 1 * u)⁻¹
  simp only [doubledWeight_swap, e, neg_zero, sub_zero, ϖ_zero, one_mul] at i2 i3
  rw [← f1 u l, ← hw, ← pi_mul, ST, e3, T_add, mul_assoc, ← mul_assoc, ← i2, mul_assoc, i1, ← mul_assoc, i3]
  simp only [pi_mul]
  rw [hy _ (by
    refine bd_X (m := -1) _ indexPosition_swap (by simp [nϖ, l]) (by omega)),
    hy _ ((mon_H r.ne (by simp [l])).bd0 (by simp) _)]
theorem bern {θ : (Fin n → ℤ) → Module.End ℂ (IwahoriFixedVectors π)} (ad : ∀ μ ν y, θ (μ + ν) y = θ μ (θ ν y)) (z0 : ∀ y, θ 0 y = y)
    (hθ : ∀ μ, Dom μ → θ μ = IwahoriTorusOperator hs μ) (r : IsSimpleAffineRoot a b 0) :
    (∀ z, wtL z a = wtL z b → ∀ y, TT hs r.ne (θ z y) = θ z (TT hs r.ne y)) ∧ ∀ y, TT hs r.ne (θ (ev a) y) =
      θ (ev b) (TT hs r.ne y) + (qc v - 1) • θ (ev a) y + if b = a.swap then (qc v - 1) • y else 0 := by
  have cn : ∀ μ y, θ (-μ) (θ μ y) = y := fun μ y => by rw [← ad, neg_add_cancel, z0]
  have inj : ∀ μ, Function.Injective (θ μ) := fun μ => Function.LeftInverse.injective (cn μ)
  have zi : ∀ k : ℕ, wtL (k • ζ r.ne) a = wtL (k • ζ r.ne) b := fun k => by simp only [wt_nsmul, wt_ζ, τ_a, τ_b, add_comm]
  have i0 : ∀ z, Dom z → wtL z a = wtL z b → ∀ y, TT hs r.ne (θ z y) = θ z (TT hs r.ne y) := fun z d e y => by
    rw [hθ z d]; exact comm0 hs r d e y
  have i1 : ∀ z, wtL z a = wtL z b → ∀ y, TT hs r.ne (θ z y) = θ z (TT hs r.ne y) := fun z e y => by
    obtain ⟨k, x, x'⟩ := ((r.dom e.ge).and (r.dom (μ := 0) (by simp [wt0]))).exists
    rw [add_zero] at x'
    refine inj (k • ζ r.ne) ?_
    rw [← i0 _ x' (zi k), ← ad, ← ad, i0 _ x (by rw [wt_add, wt_add, zi, e])]
  refine ⟨i1, ?_⟩
  have H := nl a; have H' := r.ne
  have ea : wtL (ev a) b < wtL (ev a) a := by simp only [wt_ev, if_true, if_neg H'.symm]; split_ifs <;> omega
  have eb : ∀ i, wtL (ev a) (τ r.ne i) = wtL (ev b) i := fun i => by
    simp only [wt_ev, ← (τ r.ne).eq_symm_apply, show (τ r.ne).symm = τ r.ne from rfl, τ_a, τ_swap]
  obtain ⟨k, ⟨d1, d2⟩, d3⟩ := (((r.dom ea.le).and (r.dom (μ := ev a + ev b) (by
    rw [wt_add, wt_add, ← eb, ← eb, τ_a, τ_b, add_comm]))).and (r.dom (μ := 0) (by simp [wt0]))).exists
  rw [add_zero] at d3
  have zk := zi k
  have e1 : rf r.ne (k • ζ r.ne + ev a) = k • ζ r.ne + ev b := wt_inj fun i => by
    rw [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.weight_rootReflection]; simp only [wt_add, eb, wt_nsmul, wt_ζ, τ_τ, add_comm]
  generalize k • ζ r.ne = z at *
  have q0 := qc_ne (v := v)
  suffices S : ∀ y, TT hs r.ne (θ (z + ev a) y) = θ (z + ev b) (TT hs r.ne y) + (qc v - 1) • θ (z + ev a) y +
      if b = a.swap then (qc v - 1) • θ z y else 0 from fun y => inj z (by
    rw [← i1 z zk, ← ad, S, map_add, map_add, map_smul, ← ad, ← ad]; split_ifs <;> simp)
  intro y
  have s := star hs r (lam := z + ev a) (by rw [wt_add, wt_add]; omega) y.2
  have w := r.wt
  have kl := d1.kn hs
  let Y : IwahoriFixedVectors π := ⟨_, ej_mem_fx hs I_cpt (π (Sw r.ne 1 * T v (z + ev a)) y)⟩
  have t1 : TT hs r.ne (θ (z + ev a) y) = qc v ^ hρ (z + ev a) • Y + (qc v - 1) • θ (z + ev a) y := Subtype.ext (by
    simp only [hθ _ d1, TT_val, iwahoriTorusOperator_val, map_smul, Submodule.coe_add, Submodule.coe_smul, Y]
    rw [smul_comm, s]; module)
  rw [t1, add_right_comm]
  congr 1
  have dd : Dom (z + ev a + (z + ev b)) := by rw [add_add_add_comm, add_assoc]; exact d3.add d2
  have t2 := iwahoriProj_torus_iwahoriProj_reflection hs r dd y.2
  refine inj (z + ev a) ?_
  by_cases e : b = a.swap
  · subst e
    rw [if_pos rfl] at w ⊢
    have za : wtL z a = 0 := by rw [doubledWeight_swap] at zk; omega
    have h1 := long hs r d1 za y.2 kl (f := fun _ => _) (fun _ _ => rfl) fun u l => iwahoriAverage_torus_translate hs (bd_X (m := 1) _
      (mon_t (v := v) _).sym (by simp [nϖ, l]) (by
        have := r.eq; have := npos (n := n); simp [Pg, wt_neg, wt_add, doubledWeight_swap, za, wt_ev]; linarith)) _
    rw [map_add, map_smul, map_smul, ← ad, ← ad, hθ _ d1, hθ _ (d1.add d3), hθ _ dd]
    refine Subtype.ext ?_
    simp only [LinearMap.comp_apply, Sm_const_eq_smul] at h1
    rw [ST, e1, pi_mul] at h1
    simp only [Submodule.coe_smul, Submodule.coe_add, iwahoriTorusOperator_val, TT_val, map_smul, t2, Y, ST, e1]
    simp only [T_add (μ := z + ev a), pi_mul, hρ_add, hρ_ev, borelWeight_swap, w, zpow_add₀ q0, zpow_one, _root_.zpow_neg]
    rw [eq_inv_smul_iff₀ q0 |>.2 h1]
    match_scalars <;> field_simp <;> ring
  · rw [if_neg e] at w ⊢
    have le : wtL (z + ev a) a - wtL (z + ev a) b ≤ 1 := by
      simp only [wt_add, wt_ev, if_true, if_neg H'.symm, if_neg e]; omega
    have h1 := kl.low hs fun l x z => reflection_torus_translate_fixed r d1 y.2 x z (.inl le)
    rw [add_zero, map_smul, ← ad, hθ _ d1, hθ _ dd]
    refine Subtype.ext ?_
    simp only [LinearMap.comp_apply] at h1
    rw [ST, e1, pi_mul] at h1
    simp only [Submodule.coe_smul, iwahoriTorusOperator_val, TT_val, map_smul, t2, Y, ST, e1]
    simp only [T_add (μ := z + ev a), pi_mul, hρ_add, hρ_ev, w, zpow_add₀ q0, zpow_one, h1]
    module
theorem TT_sum (r : IsSimpleAffineRoot a b 0) (y : IwahoriFixedVectors π) : (TT hs r.ne y : V) = ResidueFieldSum fun u => π (SymplecticRootElement r.ne u) (π (Sw r.ne 1) y) := by
  let R := r.R v
  have k : ∀ h, R.s * h * R.s⁻¹ ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n → π h (π R.s y) = π R.s y := fun h hh => by
    rw [← pi_mul, show h * R.s = R.s * (R.s⁻¹ * h * R.s) by group, pi_mul, y.2 _ (R.cj hh)]
  have := orb hs I_cpt R.x R.add R.ct R.xI _ (fun u l => k _ (R.sm u l)) fun j hj => by
    obtain ⟨h, u, a, b, c⟩ := R.dec _ (inv_mem hj)
    refine ⟨-u, by simpa using a, ?_⟩
    have x0 : R.x 0 = 1 := by simpa using R.add 0 0
    rw [show j = R.x (-u) * h⁻¹ by
      rw [← inv_inv j, c, _root_.mul_inv_rev, eq_inv_of_mul_eq_one_left (show R.x (-u) * R.x u = 1 by rw [← R.add]; simp [x0])],
      pi_mul, k _ (by simpa [mul_assoc] using inv_mem b)]
  rw [TT_val]; simpa only [R, IsSimpleAffineRoot.R, ϖ_zero, one_mul] using this
end LocalCoefficients.SymplecticLocalCoefficients
end
end
