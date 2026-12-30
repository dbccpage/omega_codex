import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.QuotientAction
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Main
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.PairingAction

namespace ConjugateThetaModels.J

open Matrix Five TorusPolarisation TorusPolarisation.T ThetaAlgebraization AnalyticThetaSeries.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Fld}
  {e : Qb →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem exists_finset_fixes_torsion_points {j : V (Fin g) →+ A} {φ : Five.Fix (e '' M) →* Module.End ℤ A} (h : TorusGaloisAction Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset Qb, ∀ σ : Five.Fix (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : RationalVectorPair (Fin g), n • a ∈ IntegralVectors₂ _ → φ σ (j (re a)) = j (re a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • lat l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [lat]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (mem_Ln_iff_exists_lat.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := mem_Ln_iff_exists_lat.1 (nsmul_re_mem_Ln_iff.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (re a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem TorusGaloisAction.lc [NumberField M] {j : V (Fin g) →+ A} {φ : Five.Fix (e '' M) →* Module.End ℤ A}
    (h : TorusGaloisAction Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : Fld) (_ : NumberField M')
      (Φ : Gal M' →* AddMonoid.End (RationalVectorPair (Fin g) ⧸ IntegralVectors₂ (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ ComplexPlaceModel e Ω c E θ ∧
      Lc E θ Φ ∧ ∀ (γ : Gal M') (σ : Five.Fix (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : RationalVectorPair (Fin g), φ σ (j (re a)) = j (re a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.law
  have k₁ := h.ker.1
  let π : RationalVectorPair (Fin g) →+ A := j.comp (ratToRealAddHom g)
  have hπ : ∀ a, π a = j (re a) := fun _ => rfl
  have sy' : ∀ a b : RationalVectorPair (Fin g), (sym (re a) (re b) : ℂ) = (sy a b : ℚ) := fun a b => by
    simp [sym, sy, re, dotProduct]
  have key : ∀ σ : Five.Fix (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ IntegralVectors₂ _ → φ σ (π b) = π b) →
      ∃ (U : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g)) (d : ℂ), (∀ l ∈ IntegralVectors₂ _, U l ∈ IntegralVectors₂ _) ∧
        (∀ a, K • a ∈ IntegralVectors₂ _ → σ.1 (ThetaSeriesValue Ω (re a)) = d * ThetaSeriesValue Ω (re a)) ∧ ∀ a, n • a ∈ IntegralVectors₂ _ →
          φ σ (π a) = π (U a) ∧ σ.1 (ThetaSeriesValue Ω (re a)) = d * ThetaSeriesValue Ω (re (U a)) ∧
            ∀ b, n • b ∈ IntegralVectors₂ _ → σ.1 (ex (sy a b)) = ex (sy (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, u₂⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := exists_rat_restriction_of_mapsTo_lattice u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ IntegralVectors₂ _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (u₂ _ (nsmul_re_mem_Ln_iff.2 ha)).1]
    have up : ∀ {c : ℕ} {a : RationalVectorPair (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ IntegralVectors₂ _ →
        (n * (2 * K ^ 2)) • a ∈ IntegralVectors₂ _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (u₂ _ (nsmul_re_mem_Ln_iff.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(u₂ _ (nsmul_re_mem_Ln_iff.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        theta_re_map_eq_of_sub_mem_lattice h.sg K0 (fun b hb => ?_) ha]
      refine re_mem_realLattice_iff.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← sy', ← sy', v₁, v₁]
      exact (u₂ _ (nsmul_re_mem_Ln_iff.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (nsmul_re_mem_Ln_iff.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : Five.Fix (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := WAll.exists_den a
      obtain ⟨S, hS⟩ := exists_finset_fixes_torsion_points h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, x2⟩ := dense_isRat.exists_mem_open (isOpen_ne_fun h.sg.hol.continuous
    continuous_const) (Function.ne_iff.1 h.sg.Th_ne)
  obtain ⟨a₀, rfl⟩ := WAll.re_rat x1
  replace x2 : ThetaSeriesValue Ω (re a₀) ≠ 0 := x2
  obtain ⟨n₀, n0, hn⟩ := WAll.exists_den a₀
  choose θ hθ using fun a : RationalVectorPair (Fin g) => mem_range_embedding_of_forall_fixed e (x := ThetaSeriesValue Ω (re a) / ThetaSeriesValue Ω (re a₀)) fun σ hσ => by
    obtain ⟨k, k0, hk⟩ := WAll.exists_den a
    let σ' : Five.Fix (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero k0 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have k1 : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have k2 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 x2 (by rw [k2, c, zero_mul])
    rw [map_div₀, k1, k2, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => mem_range_embedding_of_isAlgebraic e (x := ex t)
    (let _ := e.toAlgebra; (ThetaTorsionValues.ex_alg t).tower_top Qb)
  obtain ⟨S, hS⟩ := exists_finset_fixes_torsion_points h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset Qb) : Set Qb)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : Fld) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset Qb) : Set Qb), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : Gal M' => show ∃ σ : Five.Fix (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := exists_ringAut_extending_embedding e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : Five.Fix (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : Gal M') (N : ℕ), N ≠ 0 → ∃ U, Acts E θ γ.1 N U ∧
      ∀ a : RationalVectorPair (Fin g), N • a ∈ IntegralVectors₂ _ → φ (s γ) (π a) = π (U a) := fun γ N N0 => by
    obtain ⟨U, d, u₁, u₂, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 N0
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 x2 (by rw [u₂ a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, u₂ a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : Gal M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ IntegralVectors₂ _ → a' ∈ IntegralVectors₂ _) := fun γ a => by
    obtain ⟨N, N0, hN⟩ := WAll.exists_den a
    obtain ⟨U, u1, u2⟩ := lw γ N N0
    exact ⟨U a, u2 a hN, u1.1 a⟩
  let α : Gal M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := exists_action_on_quotient_addSubgroup (L := IntegralVectors₂ (Fin g)) π.rangeRestrict
    (fun a ha => re_mem_realLattice_iff.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : RationalVectorPair (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, x2, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ x2]⟩, ⟨fun γ N N0 => (lw γ N N0).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N N0 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, hZ⟩ := exists_finset_fixes_torsion_points h N0
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (hZ _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end ConjugateThetaModels.J
