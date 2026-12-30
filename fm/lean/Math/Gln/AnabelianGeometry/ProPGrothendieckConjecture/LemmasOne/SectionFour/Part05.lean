import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFour.Part04

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function Filter PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} (E : El P b a ε)
theorem p0_dv {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (m : ℕ) (e : V) : e = l ^ m • (((l : ℚ_[l]) ^ m)⁻¹ • e) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)), one_smul]
theorem p0_van {u : E.toSv.Z →+ R} (hu : p0U E u) (h0 : ∀ e, p0L E e = 0 → u e = 0) (e) : u e = 0 := by
  have key : ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (g : Au l → V →ₗ[ℚ_[l]] V) (L : V →ₗ[ℚ_[l]] ℂ_[l]) (u : V →+ R) (G : V → Prop) (M : ℝ),
      P.IsPeriod₂ g u → (∀ x, Tendsto (fun n => P.Φ^[n] (u x)) atTop (nhds 0)) → (∀ x, G x → ‖u x‖ ≤ M) →
      (∀ σ : Au l, IsIsometryFixingField k σ → ∀ e, L (g σ e) = σ (L e)) → (∀ ν : ℂ_[l], ‖ν‖ ≤ ((l : ℝ) ^ 2)⁻¹ → ∃ x, G x ∧ L x = ν) →
      (∀ e, L e = 0 → u e = 0) → ∀ e, u e = 0 := by
    clear hu h0 e
    clear u
    intro V _ _ g L u G M h1 h2 h3 hg hx0 h0 e
    have alg : ∀ e, IsAlgebraic ℚ_[l] (L e) → u e = 0 := fun e ha => by
      obtain ⟨k', hk, hc⟩ := exists_finiteExtension_mem_of_isAlgebraic k _ ha
      refine hKz l f k ρ R P _ (h1 e).1 ⟨k', fun σ hσ => ?_⟩ (h2 e)
      have hσk := Gk_of_le_of_Gk hk σ hσ
      have z : u (g σ e - e) = 0 := h0 _ (by rw [map_sub, hg σ hσk, hσ.2 _ hc, sub_self])
      rw [map_sub, (h1 e).2.2 σ hσk] at z
      exact sub_eq_zero.1 z
    have hl0 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have bd : ∀ e, ‖u e‖ ≤ M := fun e => by
      obtain ⟨w, hw, -, -⟩ := exists_approx_norm_sub_le_and_norm_le b ((l : ℝ) ^ 2)⁻¹ (by positivity) (L e)
      obtain ⟨x, hx, ex⟩ := hx0 (L e - b.j w) (by rw [← norm_neg, neg_sub]; exact hw)
      have z : u (e - x) = 0 := alg _ (by rw [map_sub, ex, sub_sub_cancel]; exact (b.ok.2.2.2 _).1 ⟨w, rfl⟩)
      rw [map_sub, sub_eq_zero] at z
      rw [z]; exact h3 x hx
    by_contra hne
    have hp : 0 < ‖u e‖ := norm_pos_iff.2 hne
    have hM : 0 < M := hp.trans_le (bd e)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hp hM) (show (l : ℝ)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt))
    have e2 : ‖u e‖ = ‖((l ^ m : ℕ) : ℂ_[l])‖ * ‖u (((l : ℚ_[l]) ^ m)⁻¹ • e)‖ := by
      conv_lhs => rw [p0_dv (l := l) m e, map_nsmul, norm_nsmul_eq_mul P]
    rw [Nat.cast_pow, norm_pow, padicComplex_norm_prime₈] at e2
    have := mul_le_mul_of_nonneg_left (bd (((l : ℚ_[l]) ^ m)⁻¹ • e)) (show 0 ≤ ((l : ℝ)⁻¹) ^ m by positivity)
    rw [lt_div_iff₀ hM] at hm
    linarith
  exact Exists.elim hu.2.2 fun M h3 => @key E.toSv.Z _ E.toSv.md E.V.g (p0L E) u (fun x => E.toSv.at x 0 ∈ E.C.toCe.G ρ) M hu.1 hu.2.1 h3
    (fun σ hσ => p0L_g E hσ) (p0_exp E) h0 e
variable {E} in
theorem p0U_of {r' : ℕ} (S' : Sv P r') (γ : PolarIndex r') {φ : E.toSv.Z →ₗ[ℚ_[l]] S'.Z} (hφ : φ ∈ p0C E.toSv S') (hg : ∀ σ, IsIsometryFixingField k σ → ∀ x, φ (E.V.g σ x) = S'.V.g σ (φ x)) :
    p0U E ((S'.V.lg γ).comp φ.toAddMonoidHom) := by
  have key : ∀ (V W : Type) [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W] (g : Au l → V →ₗ[ℚ_[l]] V) (g' : Au l → W →ₗ[ℚ_[l]] W)
      (w : W →+ R) (ψ : V →ₗ[ℚ_[l]] W), P.IsPeriod₂ g' w → (∀ σ, IsIsometryFixingField k σ → ∀ x, ψ (g σ x) = g' σ (ψ x)) → P.IsPeriod₂ g (w.comp ψ.toAddMonoidHom) := by
    intro V W _ _ _ _ g g' w ψ hw hψ x
    exact ⟨(hw (ψ x)).1, fun c => (congrArg w (ψ.map_smul c x)).trans ((hw (ψ x)).2.1 c),
      fun σ hσ => (congrArg w (hψ σ hσ x)).trans ((hw (ψ x)).2.2 σ hσ)⟩
  exact ⟨@key E.toSv.Z S'.Z _ E.toSv.md _ S'.md E.V.g S'.V.g (S'.V.lg γ) φ (S'.V.pe γ).1 hg, fun x => ((S'.V.pe γ).2 (φ x)).2.2, exists_bound_log_comp_on_ball hφ γ⟩
variable {E} in
theorem p0_e0 {e} (h : p0L E e = 0) : lg0 E.toSv e = 0 := by
  refine Exists.elim ((((hN1 E.K E.C.toCe).2.2 1 zero_le_one).1 _).1 (e.1 0).2) fun x hx => ?_
  have n := hx.2.1
  have ex := hx.2.2.2
  have hh : E.C.h (lg0 E.toSv e) = lg0 E.toSv e := by
    rw [show lg0 E.toSv e = _ from (congrArg E.V.L ex).trans (E.V.md.2.2.1 _ (by simpa [U1] using n))]
    exact splitting_h_h E.C _
  have v := ((E.C.ft _).2.2.2.1 hh).2
  refine hh.symm.trans ?_
  refine (((E.C.sp _).2.2.2.2.1).1 ((E.C.ft _).2.1.2 (funext fun γ => ?_))).1
  by_cases o : γ ∈ E.D.Γ
  · rw [(legendre_parameter_rationality E).2.2.1, Finset.mem_singleton] at o
    rw [o]; exact (((E.V.pe (0, 0)).2 e).2.1).symm.trans h
  · exact v γ o
theorem p0_fin (n1 : ∀ e : Fin 3 → E.toSv.Z, (∀ i, lg0 _ (e i) = 0) → ¬ LinearIndependent ℚ_[l] e) : Module.rank ℚ_[l] (LinearMap.ker (p0L E)) ≤ (2 : ℕ) := by
  have key : ∀ (V : Type) [AddCommMonoid V] [Module ℚ_[l] V] (L : V →ₗ[ℚ_[l]] ℂ_[l]),
      (∀ e : Fin 3 → V, (∀ i, L (e i) = 0) → ¬ LinearIndependent ℚ_[l] e) → Module.rank ℚ_[l] (LinearMap.ker L) ≤ (2 : ℕ) := by
    clear n1
    intro V _ _ L n1
    refine rank_le fun s hs => ?_
    by_contra hc
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
    have q := (t.equivFinOfCardEq ht).symm
    refine n1 (fun i => (q i).1.1) (fun i => LinearMap.mem_ker.1 (q i).1.2) ?_
    have h1 : LinearIndependent ℚ_[l] (fun i : Fin 3 => (q i).1) :=
      hs.comp (fun i => (⟨(q i).1, hts (q i).2⟩ : s)) fun i j h => q.injective (Subtype.ext (show (q i).1 = (q j).1 from congrArg (fun z : {x // x ∈ s} => z.1) h))
    exact h1.map_injOn (LinearMap.ker L).subtype (Submodule.injective_subtype _).injOn
  exact @key E.toSv.Z _ E.toSv.md (p0L E) fun e he => n1 e fun i => p0_e0 (he i)
variable {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B)
include Y in
theorem p0_inj {e : E.toSv.Z} (he : e ≠ 0) : E.V.lg (0, 0) e ≠ 0 := fun h0 => by
  have key : ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (w : V →+ R) (e : V), e ≠ 0 → (∀ c : ℚ_[l], w (c • e) = P.al (algebraMap _ _ c) * w e) → w e = 0 →
      (LinearIndependent ℚ_[l] (fun _ : Fin 1 => LinearMap.toSpanSingleton ℚ_[l] V e) → ∃ J : Finset (Fin 1), Fintype.card (Fin 1) ≤ 2 * J.card ∧
        P.PeriodsIndependent fun _ : J => w.comp (LinearMap.toSpanSingleton ℚ_[l] V e).toAddMonoidHom) → False := by
    clear h0 he
    intro V _ _ w e he hw h0 H
    obtain ⟨J, hc, hLi⟩ := H (LinearIndependent.of_subsingleton 0 fun h => he (by simpa using LinearMap.congr_fun h 1))
    obtain ⟨j, hj⟩ : J.Nonempty := by
      rw [← Finset.card_pos]; rw [Fintype.card_fin] at hc; omega
    have := congrFun (hLi (fun _ => 1) fun x => Finset.sum_eq_zero fun i _ => by
      show P.al 1 * w (x • e) = 0
      rw [hw x, h0, mul_zero, mul_zero]) ⟨j, hj⟩
    exact one_ne_zero this
  have hl := legendre_parameter_rationality E
  exact @key E.toSv.Z _ E.toSv.md (E.V.lg (0, 0)) e he ((E.V.pe (0, 0)).1 e).2.1 h0 fun li =>
    (@hC3 l f _ k ρ R E.K ℚ_[l] (Fin 1) _ E.toSv.nk P E.D E.C E.toSv.md E.V _ ε _ _ _ _ hl.2.2.1 hl.1 hl.2.1 hl.2.2.2 (hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y).1 li).2
end ProPGrothendieck.ProPGrothendieckLemmas
