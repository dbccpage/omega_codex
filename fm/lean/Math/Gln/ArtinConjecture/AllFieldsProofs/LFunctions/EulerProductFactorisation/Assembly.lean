import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.AssemblyStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
open ArtinAllFieldsProofs.Z

namespace ArtinAllFieldsLemmas.EulerProductFactorisation

theorem inv_apply {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {z : ℂ_[p]} (hz : z ∈ Set.range ι) :
    ι (inv ι z) = z :=
  Classical.epsilon_spec (p := fun x : ℂ => ι x = z) hz

theorem two_le_nrm {K : Type} [Field K] [NumberField K] (w : FinitePlaceType K) : 2 ≤ nrm K w := by
  have h0 : nrm K w ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : nrm K w ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem norm_term_le {n : ℕ} (hn : 2 ≤ n) {x s : ℂ} {M : ℝ} (hx : ‖x‖ ≤ (n : ℝ) ^ M) :
    ‖x * (n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-(s.re - M)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re, neg_sub, sub_eq_add_neg,
    Real.rpow_add h0]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg h0.le _)

theorem term_ne_one {n : ℕ} (hn : 2 ≤ n) {x : ℂ} {σ : ℝ} (hσ : 1 < σ) (hx : ‖x‖ ≤ (n : ℝ) ^ (-σ)) :
    x ≠ 1 := by
  intro h
  rw [h, norm_one] at hx
  have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h2 := Real.rpow_lt_one_of_one_lt_of_neg h1 (show -σ < 0 by linarith)
  linarith

theorem natCast_pow_cpow (n f : ℕ) (z : ℂ) : ((n ^ f : ℕ) : ℂ) ^ z = ((n : ℂ) ^ z) ^ f := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem finite_of_card_ne_zero {α : Type} (h : Nat.card α ≠ 0) : Finite α :=
  (Nat.card_ne_zero.mp h).2

theorem finprod_cond_const {α β : Type} [CommMonoid β] (P : α → Prop) [Finite {v // P v}] (a : α → β) (c : β)
    (h : ∀ v, P v → a v = c) : ∏ᶠ (v : α) (_ : P v), a v = c ^ Nat.card {v // P v} := by
  have := Fintype.ofFinite {v // P v}
  rw [← finprod_subtype_eq_finprod_cond P, finprod_eq_prod_of_fintype,
    Finset.prod_congr rfl (fun v _ => h v.1 v.2), Finset.prod_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

def charEquiv {G M : Type} [CommGroup G] [CommGroup M] (H : Subgroup G) :
    (G ⧸ H →* M) ≃ {α : G →* M // ∀ g ∈ H, α g = 1} where
  toFun β := ⟨β.comp (QuotientGroup.mk' H), fun g hg => by
    simp [(QuotientGroup.eq_one_iff g).mpr hg]⟩
  invFun α := QuotientGroup.lift H α.1 (fun g hg => α.2 g hg)
  left_inv β := QuotientGroup.monoidHom_ext H (MonoidHom.ext fun _ => rfl)
  right_inv α := Subtype.ext (MonoidHom.ext fun _ => rfl)

theorem prod_eval {p : ℕ} [Fact p.Prime] (hPoly : B.HeadCharPoly) (A : Type) [CommGroup A] [Finite A] (t : A)
    (c : ℂ_[p]) : ∏ᶠ α : A →* ℂ_[p]ˣ, (1 - (α t : ℂ_[p]) * c) =
      (1 - c ^ orderOf t) ^ (Nat.card A / orderOf t) := by
  obtain ⟨hc, hp⟩ := hPoly p A t
  have := finite_of_card_ne_zero (hc.trans_ne Nat.card_pos.ne')
  have := Fintype.ofFinite (A →* ℂ_[p]ˣ)
  have h := congrArg (Polynomial.eval c) hp
  rw [finprod_eq_prod_of_fintype, Polynomial.eval_prod] at h
  rw [finprod_eq_prod_of_fintype]
  simpa using h

theorem exists_over (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]
    (w : FinitePlaceType K) : ∃ Q : FinitePlaceType K₁, Over K K₁ Q w := by
  have := w.isMaximal
  obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K₁) w.asIdeal
  refine ⟨⟨Q, hQ.isPrime, ?_⟩, hQw.over.symm⟩
  exact Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q

theorem exists_under (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]
    (Q : FinitePlaceType K₁) : ∃ w : FinitePlaceType K, Over K K₁ Q w := by
  have := Q.isPrime
  refine ⟨⟨Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)), inferInstance, ?_⟩, rfl⟩
  exact fun h => Q.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)

theorem cont_mul {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) {χ α : G →* ℂ_[p]ˣ} (hχ : Cont χ) (hα : ∀ g ∈ H, α g = 1) :
    Cont (χ * α) := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  have h1 : Continuous fun g : G => (QuotientGroup.lift H α (fun g hg => hα g hg) (g : G ⧸ H) : ℂ_[p]) :=
    (continuous_of_discreteTopology (f := fun x : G ⧸ H =>
      (QuotientGroup.lift H α (fun g hg => hα g hg) x : ℂ_[p]))).comp continuous_quot_mk
  exact Continuous.mul (f := fun g => (χ g : ℂ_[p])) hχ h1

end ArtinAllFieldsLemmas.EulerProductFactorisation

open ArtinAllFieldsLemmas.EulerProductFactorisation in
set_option maxHeartbeats 400000 in
theorem ArtinAllFieldsProofs.Z.B.headEulerProdJoin_holds : ArtinAllFieldsProofs.Z.B.HeadEulerProdJoin := by
  unfold ArtinAllFieldsProofs.Z.B.HeadEulerProdJoin
  intro hPf hPoly hSpec hOrd hNorm hBound hSum hFib hIdx hTot hLev hCrit
  intro hRec p _ ι E _ _ ιE hStd K _ _ _ K₁ _ _ _ _ _ hAb S hS hU N hN χ k hχ hk
  have hTK : NumberField.IsTotallyComplex K := hTot E hStd.imag K
  have hSf : S.Finite := hS.finite
  obtain ⟨hopen, hcard⟩ := hIdx hRec hPf K K₁ hAb hTK S hSf hU N hN
  set H : Subgroup (Gal K S) := N.toMonoidHom.range with hH
  have hn0 : Module.finrank K K₁ ≠ 0 := Module.finrank_pos.ne'
  have : Finite (Gal K S ⧸ H) := finite_of_card_ne_zero (hcard.trans_ne hn0)
  obtain ⟨hcrit1, -, hcrit⟩ := hCrit p ι E ιE hStd K K₁ S hS N hN χ k hχ hk
  have hS1 := hLev p ι E ιE K K₁ S hS
  have hχ1 : Cont (χ.comp N.toMonoidHom) := Continuous.comp (g := fun g => (χ g : ℂ_[p])) hχ N.continuous_toFun
  obtain ⟨M₁, hM₁⟩ := hBound p ι E ιE hStd K₁ _ hS1 _ _ hχ1 hcrit1
  let J := {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}
  let e : (Gal K S ⧸ H →* ℂ_[p]ˣ) ≃ J := (charEquiv H).trans (Equiv.subtypeEquivRight fun α =>
    ⟨fun h g => h _ ⟨g, rfl⟩, fun h x ⟨g, hg⟩ => hg ▸ h g⟩)
  have : Finite (Gal K S ⧸ H →* ℂ_[p]ˣ) :=
    finite_of_card_ne_zero (((hPoly p (Gal K S ⧸ H) 1).1.trans hcard).trans_ne hn0)
  have : Finite J := Finite.of_equiv _ e
  have hαH : ∀ j : J, ∀ g ∈ H, j.1 g = 1 := fun j x ⟨g, hg⟩ => hg ▸ j.2 g
  have hb := fun j : J => hBound p ι E ιE hStd K S hS (χ * j.1) k (cont_mul H hopen hχ (hαH j)) (hcrit j.1 j.2)
  choose M hM using hb
  obtain ⟨B, hB⟩ := Finite.exists_le M
  choose π hπ using exists_under K K₁
  have huniq : ∀ Q w, Over K K₁ Q w → π Q = w := fun Q w h => HeightOneSpectrum.ext ((hπ Q).symm.trans h)
  let V := {Q : FinitePlaceType K₁ // Q ∉ above K K₁ S}
  let W := {w : FinitePlaceType K // w ∉ S}
  let π' : V → W := fun v => ⟨π v.1, fun h => v.2 ⟨_, h, hπ v.1⟩⟩
  let fe : ∀ w : W, {v : V // π' v = w} ≃ {Q : FinitePlaceType K₁ // Over K K₁ Q w.1} := fun w =>
    { toFun := fun v => ⟨v.1.1, (congrArg Subtype.val v.2) ▸ hπ v.1.1⟩
      invFun := fun Q => ⟨⟨Q.1, fun ⟨w', hw', h'⟩ => w.2 (by
          have h := (huniq _ _ Q.2).symm.trans (huniq _ _ h'); rwa [h])⟩, Subtype.ext (huniq _ _ Q.2)⟩
      left_inv := fun v => rfl
      right_inv := fun Q => rfl }
  have hfin : ∀ w : W, Finite {v : V // π' v = w} := by
    intro w
    obtain ⟨y, hy⟩ := (hSpec p K S w.1 w.2).1
    obtain ⟨Q, hQ⟩ := exists_over K K₁ w.1
    have hgf := (hOrd hRec K K₁ hAb hTK S hSf hU N hN w.1 w.2 y hy Q hQ).2
    have := finite_of_card_ne_zero (left_ne_zero_of_mul (hgf.trans_ne hn0))
    exact Finite.of_equiv _ (fe w).symm
  filter_upwards [(eventually_gt_atTop (max M₁ B + 1)).comap Complex.re] with s hs
  have hs1 : 1 < s.re - M₁ := by linarith [le_max_left M₁ B]
  have hs2 : ∀ j, 1 < s.re - M j := fun j => by linarith [hB j, le_max_right M₁ B]
  have hab : ∀ v : V, ‖inv ι (frob _ (χ.comp N.toMonoidHom) v.1) * (nrm K₁ v.1 : ℂ) ^ (-s)‖ ≤
      (nrm K₁ v.1 : ℝ) ^ (-(s.re - M₁)) := fun v => norm_term_le (two_le_nrm _) (hM₁ v.1 v.2).2
  have hbb : ∀ (j : J) (w : W), ‖inv ι (frob S (χ * j.1) w.1) * (nrm K w.1 : ℂ) ^ (-s)‖ ≤
      (nrm K w.1 : ℝ) ^ (-(s.re - M j)) := fun j w => norm_term_le (two_le_nrm _) (hM j w.1 w.2).2
  have key : ∀ w : W, ∏ᶠ (v : V) (_ : π' v = w),
      (1 - inv ι (frob _ (χ.comp N.toMonoidHom) v.1) * (nrm K₁ v.1 : ℂ) ^ (-s)) =
      ∏ᶠ j : J, (1 - inv ι (frob S (χ * j.1) w.1) * (nrm K w.1 : ℂ) ^ (-s)) := by
    intro w
    have := hfin w
    obtain ⟨⟨y, hy⟩, hfr⟩ := hSpec p K S w.1 w.2
    let t : Gal K S ⧸ H := QuotientGroup.mk (cls K S y)
    let z : ℂ := (nrm K w.1 : ℂ) ^ (-s)
    let c : ℂ_[p] := (χ (cls K S y) : ℂ_[p])
    have ho : ∀ Q, Over K K₁ Q w.1 → orderOf t = Q.asIdeal.inertiaDeg (𝓞 K) ∧
        Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w.1} * Q.asIdeal.inertiaDeg (𝓞 K) = Module.finrank K K₁ :=
      hOrd hRec K K₁ hAb hTK S hSf hU N hN w.1 w.2 y hy
    have hg : Nat.card {v : V // π' v = w} = Nat.card (Gal K S ⧸ H) / orderOf t := by
      obtain ⟨Q, hQ⟩ := exists_over K K₁ w.1
      obtain ⟨h1, h2⟩ := ho Q hQ
      rw [Nat.card_congr (fe w), hcard, ← h2, ← h1, Nat.mul_div_cancel _ (orderOf_pos t)]
    apply ι.injective
    have := Fintype.ofFinite J
    have hL : ∀ v : V, π' v = w →
        ι (1 - inv ι (frob _ (χ.comp N.toMonoidHom) v.1) * (nrm K₁ v.1 : ℂ) ^ (-s)) =
          1 - (c * ι z) ^ orderOf t := by
      intro v hv
      have hQ : Over K K₁ v.1 w.1 := (congrArg Subtype.val hv) ▸ hπ v.1
      obtain ⟨⟨y₁, hy₁⟩, hfr₁⟩ := hSpec p K₁ (above K K₁ S) v.1 v.2
      obtain ⟨hN1, hN2⟩ := hNorm K K₁ S N hN w.1 w.2 v.1 hQ y₁ hy₁ y hy
      rw [map_sub, map_one, map_mul, inv_apply ι (hM₁ v.1 v.2).1, hfr₁ _ y₁ hy₁, hN2, natCast_pow_cpow, map_pow,
        (ho v.1 hQ).1, mul_pow]
      have h3 : (χ.comp N.toMonoidHom) (cls K₁ _ y₁) = χ (cls K S y) ^ v.1.asIdeal.inertiaDeg (𝓞 K) :=
        (congrArg χ hN1).trans (map_pow χ _ _)
      rw [h3, Units.val_pow_eq_pow_val]
    have hR : ∀ j : J, ι (1 - inv ι (frob S (χ * j.1) w.1) * z) = 1 - ((e.symm j) t : ℂ_[p]) * (c * ι z) := by
      intro j
      rw [map_sub, map_one, map_mul, inv_apply ι (hM j w.1 w.2).1, hfr _ y hy]
      have h3 : (e.symm j) t = j.1 (cls K S y) := rfl
      rw [h3, MonoidHom.mul_apply, Units.val_mul]
      ring
    have h1 : ι (∏ᶠ j : J, (1 - inv ι (frob S (χ * j.1) w.1) * z)) =
        ∏ᶠ α : Gal K S ⧸ H →* ℂ_[p]ˣ, (1 - (α t : ℂ_[p]) * (c * ι z)) := by
      rw [finprod_eq_prod_of_fintype, map_prod, Finset.prod_congr rfl (fun j _ => hR j),
        ← finprod_eq_prod_of_fintype]
      exact finprod_comp_equiv e.symm (f := fun α : Gal K S ⧸ H →* ℂ_[p]ˣ => 1 - (α t : ℂ_[p]) * (c * ι z))
    rw [h1, prod_eval hPoly, ← hg, ← finprod_cond_const (fun v => π' v = w) _ _ hL]
    exact MonoidHom.map_finprod_of_injective ι.toMonoidHom ι.injective _ |>.trans
      (finprod_congr fun v => MonoidHom.map_finprod_Prop ι.toMonoidHom _)
  exact hFib W V J π' (fun w => Set.finite_coe_iff.mp (hfin w)) _ _
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hab ((hSum K₁ _ hs1).comp_injective Subtype.val_injective))
    (fun j => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbb j)
      ((hSum K _ (hs2 j)).comp_injective Subtype.val_injective))
    (fun v => term_ne_one (two_le_nrm _) hs1 (hab v)) (fun j w => term_ne_one (two_le_nrm _) (hs2 j) (hbb j w)) key
