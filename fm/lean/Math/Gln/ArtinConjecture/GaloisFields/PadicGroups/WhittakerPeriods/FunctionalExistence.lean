import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.LevelSubgroup
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

def opA (L : Lam x n) (ψ : AddChar x.K Circle) (t : x.G n) : U0 t →* Module.End ℂ L.V where
  toFun u := (psH ψ u.1)⁻¹ • L.ρ (cj t u.1)
  map_one' := by
    simp only [OneMemClass.coe_one, map_one, inv_one, one_smul]
    exact L.one
  map_mul' u w := by
    have hu : cj t u.1 ∈ CenterMulIntegralPoints x n := mem_centreCompact_of_mem_integralGL u.2
    have hw : cj t w.1 ∈ CenterMulIntegralPoints x n := mem_centreCompact_of_mem_integralGL w.2
    refine LinearMap.ext fun v => ?_
    simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, LinearMap.smul_apply, map_smul, rho_mul L hu hw,
      smul_smul, mul_inv]
    rw [mul_comm]

theorem twistedConjAction_apply (L : Lam x n) (ψ : AddChar x.K Circle) (t : x.G n) (u : U0 t) (v : L.V) :
    opA L ψ t u v = (psH ψ u.1)⁻¹ • L.ρ (cj t u.1) v := rfl

theorem exists_P (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hL : L.Has e ϖ ψ₀ β)
    (ψ : AddChar x.K Circle) (t : x.G n) {a : L.V} (ha : a ≠ 0)
    (hev : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 t → L.ρ (cj t u) a = psH ψ u • a) :
    ∃ P : Module.Dual ℂ L.V, P a = 1 ∧ ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 t → ∀ v, P (L.ρ (cj t u) v) = psH ψ u * P v := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Module.Dual ℂ L.V, P₀ a = 1 := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ ha
    exact ⟨(f a)⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]⟩
  have hfix : ∀ u : U0 t, opA L ψ t u a = a := fun u => by
    rw [twistedConjAction_apply, hev u.1 u.2, smul_smul, inv_mul_cancel₀ (unipotentCharHom_ne_zero ψ u.1), one_smul]
  have he1 : 1 ≤ e := by omega
  let qm : U0 t → x.G n ⧸ Kg h e he1 := fun u => QuotientGroup.mk (cj t u.1)
  have hfac : ∀ u w : U0 t, qm u = qm w → opA L ψ t u = opA L ψ t w := by
    intro u w huw
    have hk : cj t (u⁻¹ * w : U0 t).1 ∈ Kg h e he1 := by
      have := QuotientGroup.eq.1 huw
      rwa [← map_inv, ← map_mul] at this
    obtain ⟨X, hX⟩ := hk
    have hid : ∀ v, L.ρ (cj t (u⁻¹ * w : U0 t).1) v = v := rho_deep L h he hL hX
    have hone : psH ψ (u⁻¹ * w : U0 t).1 = 1 := by
      have h2 := hev _ (u⁻¹ * w : U0 t).2
      rw [hid a] at h2
      exact (smul_left_injective ℂ ha (by simpa using h2 : (1 : ℂ) • a = _)).symm
    have hA : opA L ψ t (u⁻¹ * w) = 1 := LinearMap.ext fun v => by
      rw [twistedConjAction_apply, hone, hid v, inv_one, one_smul]; rfl
    rw [show w = u * (u⁻¹ * w) by group, map_mul, hA, mul_one]
  have hfinq : (Set.range qm).Finite := by
    haveI := QuotientGroup.discreteTopology (N := Kg (n := n) h e he1) (isOpen_levelSubgroup (n := n) e)
    have hc := (isCompact_integralGL₄ (x := x) (n := n)).image (f := (QuotientGroup.mk : x.G n → x.G n ⧸ Kg h e he1))
      continuous_quotient_mk'
    refine hc.finite_of_discrete.subset ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨_, u.2, rfl⟩
  have hfin : (Set.range (opA L ψ t)).Finite := by
    have hsub : Set.range (opA L ψ t) ⊆ (fun q => opA L ψ t (Function.invFun qm q)) '' Set.range qm := by
      rintro _ ⟨u, rfl⟩
      exact ⟨qm u, ⟨u, rfl⟩, hfac _ _ (Function.invFun_eq ⟨u, rfl⟩)⟩
    exact (hfinq.image _).subset hsub
  let R : Finset (Module.End ℂ L.V) := hfin.toFinset
  have hR : ∀ r, r ∈ R ↔ ∃ u, opA L ψ t u = r := fun r => hfin.mem_toFinset.trans Iff.rfl
  have hne : (R.card : ℂ) ≠ 0 := by
    have : 0 < R.card := Finset.card_pos.2 ⟨opA L ψ t 1, (hR _).2 ⟨1, rfl⟩⟩
    exact_mod_cast this.ne'
  let P : Module.Dual ℂ L.V := (R.card : ℂ)⁻¹ • ∑ r ∈ R, P₀.comp r
  have hPdef : ∀ v, P v = (R.card : ℂ)⁻¹ * ∑ r ∈ R, P₀ (r v) := fun v => by
    simp [P, LinearMap.sum_apply]
  refine ⟨P, ?_, fun u hu v => ?_⟩
  · rw [hPdef, Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun r hr => by
      obtain ⟨w, rfl⟩ := (hR r).1 hr
      rw [hfix w, hP₀]), Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hne]
  · let w : U0 t := ⟨u, hu⟩
    have hinv : P (opA L ψ t w v) = P v := by
      rw [hPdef, hPdef]
      congr 1
      refine Finset.sum_bij' (fun r _ => r * opA L ψ t w) (fun r _ => r * opA L ψ t w⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨z, rfl⟩ := (hR r).1 hr
        exact (hR _).2 ⟨z * w, map_mul _ _ _⟩
      · intro r hr
        obtain ⟨z, rfl⟩ := (hR r).1 hr
        exact (hR _).2 ⟨z * w⁻¹, map_mul _ _ _⟩
      · intro r _; rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      · intro r _; rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      · intro r _; rfl
    rw [twistedConjAction_apply, map_smul, smul_eq_mul] at hinv
    rw [← hinv, mul_inv_cancel_left₀ (unipotentCharHom_ne_zero ψ u)]

theorem exists_whittakerFunctional_of_cosets (L : Lam x n) (hn : 1 ≤ n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → L.V))
    (hmem : ∀ b, T b ∈ cIndSet L) (hT : ∀ g b y, T (σ.π g b) y = T b (y * g))
    (ψ : AddChar x.K Circle) (t : x.G n) (P : Module.Dual ℂ L.V)
    (hP : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 t → ∀ v, P (L.ρ (cj t u) v) = psH ψ u * P v) :
    ∃ Λ : σ.V →ₗ[ℂ] ℂ, IsWhittakerFunctional ψ σ Λ ∧
      ∀ b, (∀ y, T b y ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, y = k * t⁻¹) → Λ b = P (T b t⁻¹) := by
  let φ : σ.V → UnitriangularSubgroup₄ x n → ℂ := fun b u => psH ψ u * P (T b (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1))
  have hinv : ∀ (b : σ.V) (u w : UnitriangularSubgroup₄ x n), w ∈ U0 t → φ b (u * w) = φ b u := by
    intro b u w hw
    have hwi : w⁻¹ ∈ U0 t := inv_mem hw
    have e1 : t⁻¹ * ((u * w)⁻¹ : UnitriangularSubgroup₄ x n).1 = cj t w⁻¹ * (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1) := by
      rw [unipotentConj_apply, _root_.mul_inv_rev, Subgroup.coe_mul]; group
    simp only [φ]
    rw [e1, (hmem b).1 _ (mem_centreCompact_of_mem_integralGL hwi), hP _ hwi, map_mul, ← mul_assoc, mul_assoc (psH ψ u) (psH ψ w), ← map_mul (psH ψ) w,
      mul_inv_cancel, map_one, mul_one]
  let Φ : σ.V → (UnitriangularSubgroup₄ x n ⧸ U0 t) → ℂ := fun b => Quotient.lift (φ b) (fun u w huw => by
    have hm : u⁻¹ * w ∈ U0 t := QuotientGroup.leftRel_apply.1 huw
    calc φ b u = φ b (u * (u⁻¹ * w)) := (hinv b u _ hm).symm
      _ = φ b w := by rw [mul_inv_cancel_left])
  have hmk : ∀ b u, Φ b (QuotientGroup.mk u) = φ b u := fun b u => rfl
  have key : ∀ (u w : UnitriangularSubgroup₄ x n) (k k' c : x.G n), k ∈ CenterMulIntegralPoints x n → k' ∈ CenterMulIntegralPoints x n →
      t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1 = k * c → t⁻¹ * (w⁻¹ : UnitriangularSubgroup₄ x n).1 = k' * c → u⁻¹ * w ∈ U0 t := by
    intro u w k k' c hk hk' hu hw
    have e1 : cj t (u⁻¹ * w) = k * k'⁻¹ := by
      rw [unipotentConj_apply, Subgroup.coe_mul]
      calc t⁻¹ * ((u⁻¹ : UnitriangularSubgroup₄ x n).1 * w.1) * t = (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1) * (t⁻¹ * (w⁻¹ : UnitriangularSubgroup₄ x n).1)⁻¹ := by
            simp only [Subgroup.coe_inv]; group
        _ = k * k'⁻¹ := by rw [hu, hw]; group
    show cj t (u⁻¹ * w) ∈ RamanujanSelberg.KO x.v n
    refine mem_KO_of_mem_ZK_of_det_eq_one hn ?_ (det_unipotentConj t _)
    rw [e1]
    exact centreCompact_mul_mem hk (centreCompact_inv_mem hk')
  have hnz : ∀ b u, φ b u ≠ 0 → T b (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1) ≠ 0 := fun b u h0 h1 => h0 (by
    simp only [φ]; rw [h1, map_zero, mul_zero])
  have hfin : ∀ b, (Function.support (Φ b)).Finite := by
    intro b
    obtain ⟨C, hC⟩ := (hmem b).2.1
    let good : x.G n → Prop := fun c => ∃ u : UnitriangularSubgroup₄ x n, ∃ k ∈ CenterMulIntegralPoints x n, t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1 = k * c
    refine ((C.finite_toSet).image fun c => if hc : good c then (QuotientGroup.mk hc.choose : UnitriangularSubgroup₄ x n ⧸ U0 t)
      else QuotientGroup.mk 1).subset ?_
    intro q hq
    induction q using QuotientGroup.induction_on with
    | _ u =>
      obtain ⟨c, hc, k, hk, hkc⟩ := hC _ (hnz b u hq)
      have hg : good c := ⟨u, k, hk, hkc⟩
      refine ⟨c, hc, ?_⟩
      simp only [dif_pos hg]
      obtain ⟨k', hk', hkc'⟩ := hg.choose_spec
      exact QuotientGroup.eq.2 (key _ _ _ _ _ hk' hk hkc' hkc)
  have hadd : ∀ b c q, Φ (b + c) q = Φ b q + Φ c q := by
    intro b c q
    induction q using QuotientGroup.induction_on with
    | _ u => simp only [hmk, φ, map_add, Pi.add_apply, mul_add]
  have hsmul : ∀ (r : ℂ) b q, Φ (r • b) q = r * Φ b q := by
    intro r b q
    induction q using QuotientGroup.induction_on with
    | _ u => simp only [hmk, φ, map_smul, Pi.smul_apply, smul_eq_mul]; ring
  let Λ : σ.V →ₗ[ℂ] ℂ :=
    { toFun := fun b => ∑ᶠ q, Φ b q
      map_add' := fun b c => by
        rw [finsum_congr (hadd b c), finsum_add_distrib (hfin b) (hfin c)]
      map_smul' := fun r b => by
        show ∑ᶠ q, Φ (r • b) q = r * ∑ᶠ q, Φ b q
        rw [mul_finsum]; exact finsum_congr (hsmul r b) }
  refine ⟨Λ, fun u hu hd b => ?_, fun b hb => ?_⟩
  · let u' : UnitriangularSubgroup₄ x n := ⟨u, hu, hd⟩
    have hsh : ∀ q, Φ (σ.π u b) q = psH ψ u' * Φ b (u'⁻¹ • q) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | _ w =>
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, hmk, hmk]
        simp only [φ]
        rw [hT, mul_assoc t⁻¹, ← mul_assoc (psH ψ u'), ← map_mul, mul_inv_cancel_left]
        congr 4
    show ∑ᶠ q, Φ (σ.π u b) q = _ * ∑ᶠ q, Φ b q
    rw [finsum_congr hsh, ← mul_finsum _ _]
    congr 1
    exact finsum_comp_equiv (MulAction.toPerm u'⁻¹)
  · show ∑ᶠ q, Φ b q = _
    rw [finsum_eq_single _ (QuotientGroup.mk (1 : UnitriangularSubgroup₄ x n))]
    · rw [hmk]; simp [φ]
    · intro q hq
      induction q using QuotientGroup.induction_on with
      | _ u =>
        by_contra h0
        obtain ⟨k, hk, hke⟩ := hb _ (hnz b u h0)
        have := key u 1 k 1 t⁻¹ hk (one_mem (ZKs x n)) hke (by simp)
        exact hq (QuotientGroup.eq.2 this)

end ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup
