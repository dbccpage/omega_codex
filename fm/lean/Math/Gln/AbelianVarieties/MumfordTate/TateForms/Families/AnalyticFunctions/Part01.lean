import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SeriesEvaluation

open MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG
variable {p n : ℕ} [Fact p.Prime]

def AnalyticFunctionsDef3 (p : ℕ) [Fact p.Prime] : Subring (Polynomial ℂ_[p]) where
  carrier := {q | ∀ i, ‖q.coeff i‖ ≤ 1}
  mul_mem' {a b} ha hb i := by
    rw [Polynomial.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
      rw [norm_mul]; exact mul_le_one₀ (ha _) (norm_nonneg _) (hb _)
  one_mem' i := by
    rw [Polynomial.coeff_one]; split_ifs <;> simp
  add_mem' {a b} ha hb i := by
    rw [Polynomial.coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) (hb i))
  zero_mem' i := by simp
  neg_mem' {a} ha i := by rw [Polynomial.coeff_neg, norm_neg]; exact ha i

theorem analyticFunctions_lemma13 (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem analyticFunctions_lemma7 {q : Polynomial ℂ_[p]} (hq : ∀ i, ‖q.coeff i‖ ≤ 1) {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) :
    ‖q.eval c‖ ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ (hq i) (by positivity) (pow_le_one₀ (norm_nonneg _) hc)

theorem analyticFunctions_lemma10 {s : Finset ℕ} {f : ℕ → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1)
    (h : ∏ i ∈ s, f i = 1) {k : ℕ} (hk : k ∈ s) : f k = 1 := by
  refine le_antisymm (h1 k hk) ?_
  rw [← Finset.mul_prod_erase s f hk] at h
  have a1 : ∏ i ∈ s.erase k, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_of_mem_erase hi)) (fun i hi => h1 i (Finset.mem_of_mem_erase hi))
  nlinarith [h0 k hk]

theorem analyticFunctions_lemma8 (M : ℕ) (hM : ‖((M + 1 : ℕ) : ℂ_[p])‖ = 1) :
    ∃ ζ : ℂ_[p], ‖ζ‖ = 1 ∧ ∀ a b, a < b → b ≤ M → ‖ζ ^ a - ζ ^ b‖ = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (M + 1)
  have hn1 : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero M)).1 h
  have hone : ∀ k ∈ Finset.range M, ‖1 - ζ ^ (k + 1)‖ = 1 := by
    intro k hk
    have h := congrArg norm hζ.prod_one_sub_pow_eq_order
    rw [norm_prod, ← Nat.cast_succ, hM] at h
    refine analyticFunctions_lemma10 (f := fun i => ‖1 - ζ ^ (i + 1)‖) (fun i _ => norm_nonneg _) (fun i _ => ?_) h hk
    refine (analyticFunctions_lemma13 _ _).trans (max_le (by simp) ?_)
    rw [norm_pow, hn1, one_pow]
  refine ⟨ζ, hn1, fun a b hab hb => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  have e1 : ζ ^ a - ζ ^ (a + (k + 1)) = ζ ^ a * (1 - ζ ^ (k + 1)) := by ring
  rw [e1, norm_mul, norm_pow, hn1, one_pow, one_mul]
  exact hone k (Finset.mem_range.2 (by omega))

theorem analyticFunctions_lemma4 {q : Polynomial ℂ_[p]} (hq : ∀ i, ‖q.coeff i‖ ≤ 1) (hq1 : ∃ i, ‖q.coeff i‖ = 1)
    {v : ℕ → ℂ_[p]} (hv : ∀ i, ‖v i‖ ≤ 1) {s : Finset ℕ}
    (hvv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖v i - v j‖ = 1) (hs : ∀ k ∈ s, ‖q.eval (v k)‖ < 1) :
    s.card ≤ q.natDegree := by
  classical
  by_contra hlt
  push_neg at hlt
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hinj : Set.InjOn v s := fun i hi j hj hij => by
    by_contra h'
    have := hvv i hi j hj h'
    rw [hij, sub_self, norm_zero] at this
    exact zero_ne_one this
  have hdeg : q.degree < s.card :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt)
  have hq' := Lagrange.eq_interpolate hinj hdeg
  obtain ⟨k0, hk0, hmax⟩ := s.exists_max_image (fun k => ‖q.eval (v k)‖) hne
  have hbasis : ∀ k ∈ s, Lagrange.basis s v k ∈ AnalyticFunctionsDef3 p := fun k hk =>
    Subring.prod_mem _ fun j hj => by
      have hj' : j ∈ s := Finset.mem_of_mem_erase hj
      have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      unfold Lagrange.basisDivisor
      refine Subring.mul_mem _ ?_ (Subring.sub_mem _ ?_ ?_)
      · intro i; rw [Polynomial.coeff_C]; split_ifs <;> simp [norm_inv, hvv k hk j hj' hkj]
      · intro i; rw [Polynomial.coeff_X]; split_ifs <;> simp
      · intro i; rw [Polynomial.coeff_C]; split_ifs <;> simp [hv j]
  obtain ⟨i, hi⟩ := hq1
  have hlt1 : ‖q.coeff i‖ < 1 := by
    rw [hq', Lagrange.interpolate_apply, Polynomial.finset_sum_coeff]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun k hk => ?_) (hs k0 hk0)
    rw [Polynomial.coeff_C_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hbasis k hk i)).trans (hmax k hk)
  linarith

theorem unit_point {J : Type} [Finite J] (P : J → Polynomial ℂ_[p]) (h : ∀ j i, ‖(P j).coeff i‖ ≤ 1) (h1 : ∀ j, ∃ i, ‖(P j).coeff i‖ = 1) :
    ∃ c : ℂ_[p], ‖c‖ ≤ 1 ∧ ∀ j, ‖(P j).eval c‖ = 1 := by
  classical
  haveI := Fintype.ofFinite J
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ j, (P j).natDegree := ⟨_, rfl⟩
  have hp := (Fact.out : p.Prime).one_lt
  have hcop : Nat.Coprime p (p * (D + 1) + 1) := by
    rw [add_comm]; exact (Nat.coprime_add_mul_left_right p 1 (D + 1)).2 (Nat.coprime_one_right p)
  have hM : ‖((p * (D + 1) + 1 : ℕ) : ℂ_[p])‖ = 1 := by
    have h2 := PadicComplex.norm_extends' (p := p) ((p * (D + 1) + 1 : ℕ) : ℚ_[p])
    rw [Padic.norm_natCast_eq_one_iff.2 hcop] at h2
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends]
    simpa using h2
  obtain ⟨ζ, hζ1, hζ⟩ := analyticFunctions_lemma8 (p := p) (p * (D + 1)) hM
  have hfar : ∀ a ∈ Finset.range (p * (D + 1) + 1), ∀ b ∈ Finset.range (p * (D + 1) + 1), a ≠ b →
      ‖ζ ^ a - ζ ^ b‖ = 1 := by
    intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    rcases lt_or_gt_of_ne hab with h2 | h2
    · exact hζ a b h2 (by omega)
    · rw [← norm_neg, neg_sub]; exact hζ b a h2 (by omega)
  let B : J → Finset ℕ := fun j =>
    (Finset.range (p * (D + 1) + 1)).filter fun k => ‖(P j).eval (ζ ^ k)‖ < 1
  have hB : ∀ j, (B j).card ≤ (P j).natDegree := fun j =>
    analyticFunctions_lemma4 (h j) (h1 j) (v := fun k => ζ ^ k) (fun k => by simp [hζ1])
      (fun a ha b hb hab => hfar a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab)
      (fun k hk => (Finset.mem_filter.1 hk).2)
  have hcard : (Finset.univ.biUnion B).card < (Finset.range (p * (D + 1) + 1)).card := by
    rw [Finset.card_range]
    calc (Finset.univ.biUnion B).card ≤ ∑ j, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ j, (P j).natDegree := Finset.sum_le_sum fun j _ => hB j
      _ = D := hD.symm
      _ < p * (D + 1) + 1 := by nlinarith
  obtain ⟨k, hk, hkB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hζk : ‖ζ ^ k‖ ≤ 1 := by simp [hζ1]
  refine ⟨ζ ^ k, hζk, fun j => ?_⟩
  refine le_antisymm (analyticFunctions_lemma7 (h j) hζk) (not_lt.1 fun hlt => hkB ?_)
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨hk, hlt⟩⟩

def AnalyticFunctionsDef4 {S : Type} [CommRing S] (τ : S ≃+* S) : Polynomial S →+* Polynomial S :=
  Polynomial.mapRingHom τ.toRingHom

theorem analyticFunctions_lemma1 {S : Type} [CommRing S] (τ : S ≃+* S) (q : Polynomial S) (i : ℕ) :
    (AnalyticFunctionsDef4 τ q).coeff i = τ (q.coeff i) := by
  simp [AnalyticFunctionsDef4, Polynomial.coeff_map]

theorem analyticFunctions_lemma2 {S : Type} [CommRing S] (σ τ : S ≃+* S) (q : Polynomial S) :
    AnalyticFunctionsDef4 σ (AnalyticFunctionsDef4 τ q) = AnalyticFunctionsDef4 (σ * τ) q := by
  simp only [AnalyticFunctionsDef4, Polynomial.coe_mapRingHom, Polynomial.map_map]
  rfl

theorem analyticFunctions_lemma3 {S : Type} [CommRing S] (q : Polynomial S) : AnalyticFunctionsDef4 (1 : S ≃+* S) q = q := by
  show Polynomial.map (RingHom.id S) q = q
  exact Polynomial.map_id

def AnalyticFunctionsDef2 {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] (u : Polynomial S) :
    Polynomial (Polynomial S) :=
  ∏ τ : G, (Polynomial.X - Polynomial.C (AnalyticFunctionsDef4 τ.1 u))

theorem analyticFunctions_lemma9 {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] (u : Polynomial S)
    (σ : S ≃+* S) (hσ : σ ∈ G) : (AnalyticFunctionsDef2 G u).map (AnalyticFunctionsDef4 σ) = AnalyticFunctionsDef2 G u := by
  simp only [AnalyticFunctionsDef2, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    analyticFunctions_lemma2]
  exact Fintype.prod_equiv (Equiv.mulLeft (⟨σ, hσ⟩ : G)) _ _ fun τ => rfl

theorem analyticFunctions_lemma5 {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] (u : Polynomial S)
    {k i : ℕ} (σ : S ≃+* S) (hσ : σ ∈ G) :
    σ (((AnalyticFunctionsDef2 G u).coeff k).coeff i) = ((AnalyticFunctionsDef2 G u).coeff k).coeff i := by
  have h := congrArg (fun P : Polynomial (Polynomial S) => (P.coeff k).coeff i) (analyticFunctions_lemma9 G u σ hσ)
  simp only [Polynomial.coeff_map, analyticFunctions_lemma1] at h
  exact h

theorem analyticFunctions_lemma11 {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] (u : Polynomial S) :
    (AnalyticFunctionsDef2 G u).eval u = 0 := by
  rw [AnalyticFunctionsDef2, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [analyticFunctions_lemma3])

theorem analyticFunctions_lemma6 {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] [DecidableEq G] (u : Polynomial S) :
    (AnalyticFunctionsDef2 G u).derivative.eval u = ∏ τ ∈ Finset.univ.erase (1 : G), (u - AnalyticFunctionsDef4 τ.1 u) := by
  rw [AnalyticFunctionsDef2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G)), Polynomial.derivative_mul]
  simp [Polynomial.eval_prod, analyticFunctions_lemma3]

def AnalyticFunctionsDef5 {S : Type} [CommRing S] {ι : Type} [Fintype ι] (g : S) (v : ι → S) (e : ι → ℕ) : Polynomial S :=
  Polynomial.C g + ∑ σ, Polynomial.C (v σ) * Polynomial.X ^ (e σ + 1)

theorem analyticFunctions_lemma14 {S : Type} [CommRing S] {ι : Type} [Fintype ι] (g : S) (v : ι → S) (e : ι → ℕ)
    (he : Function.Injective e) (τ : ι) : (AnalyticFunctionsDef5 g v e).coeff (e τ + 1) = v τ := by
  classical
  simp only [AnalyticFunctionsDef5, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [if_neg (Nat.succ_ne_zero _), zero_add, Finset.sum_eq_single τ]
  · simp
  · intro σ _ hσ
    rw [if_neg]
    intro h2
    exact hσ (he (by omega))
  · simp

theorem analyticFunctions_lemma12 {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] [DecidableEq G]
    (T : S →+* MvPowerSeries (Fin n) ℂ_[p]) (ψ : S →+* ℂ_[p]) (hψ : ∀ x, ψ x = constantCoeff (T x))
    (h0 : ∀ f, ‖ψ f‖ ≤ 1) (hG : ∀ f, (∀ σ ∈ G, σ f = f) → T f ∈ IntS p n) (u : Polynomial S)
    {c : ℂ_[p]} (hc : ‖c‖ ≤ 1)
    (hgood : ∀ τ ∈ Finset.univ.erase (1 : G), ‖((u - AnalyticFunctionsDef4 τ.1 u).map ψ).eval c‖ = 1) :
    Polynomial.eval₂RingHom T (C c) u ∈ IntS p n := by
  have hcomp : (constantCoeff : MvPowerSeries (Fin n) ℂ_[p] →+* ℂ_[p]).comp T = ψ :=
    RingHom.ext fun x => (hψ x).symm
  have hΦ : ∀ q : Polynomial S,
      constantCoeff (Polynomial.eval₂RingHom T (C c) q) = (q.map ψ).eval c := by
    intro q
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, constantCoeff_C, hcomp, Polynomial.eval_map]
  have hint : ∀ q : Polynomial S, (∀ i, ∀ σ ∈ G, σ (q.coeff i) = q.coeff i) →
      Polynomial.eval₂RingHom T (C c) q ∈ IntS p n := by
    intro q hq
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hG _ (hq i)) (Subring.pow_mem _ (C_mem_integralSeries hc) _)
  refine hensel_int _ ((AnalyticFunctionsDef2 G u).map (Polynomial.eval₂RingHom T (C c))) (fun k => ?_) ?_ ?_ ?_
  · rw [Polynomial.coeff_map]; exact hint _ fun i σ hσ => analyticFunctions_lemma5 G u σ hσ
  · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, analyticFunctions_lemma11, map_zero]
  · rw [hΦ]; exact analyticFunctions_lemma7 (fun i => by rw [Polynomial.coeff_map]; exact h0 _) hc
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, analyticFunctions_lemma6,
      map_prod (Polynomial.eval₂RingHom T (C c)), map_prod constantCoeff, norm_prod]
    exact Finset.prod_eq_one fun τ hτ => by rw [hΦ]; exact hgood τ hτ

theorem gal_int {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Finite G] (T : S →+* MvPowerSeries (Fin n) ℂ_[p])
    (h0 : ∀ f, ‖constantCoeff (T f)‖ ≤ 1) (hG : ∀ f, (∀ σ ∈ G, σ f = f) → T f ∈ IntS p n)
    (sep : ∀ σ ∈ G, (∀ f, ‖constantCoeff (T (σ f)) - constantCoeff (T f)‖ < 1) → σ = 1) (f : S) : T f ∈ IntS p n := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S →+* ℂ_[p], ∀ x, ψ x = constantCoeff (T x) :=
    ⟨(constantCoeff : MvPowerSeries (Fin n) ℂ_[p] →+* ℂ_[p]).comp T, fun _ => rfl⟩
  have hψ0 : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by rw [hψ]; exact h0 x
  have hsub : ∀ x y, ‖ψ x - ψ y‖ ≤ 1 := fun x y =>
    (analyticFunctions_lemma13 _ _).trans (max_le (hψ0 x) (hψ0 y))
  have hv : ∀ τ : G, τ ≠ 1 → ∃ w, ‖ψ (w - τ.1 w)‖ = 1 := by
    intro τ hτ
    by_contra hne
    push_neg at hne
    have h1 : τ.1 = 1 := sep τ.1 τ.2 fun w => by
      have h2 := lt_of_le_of_ne (by rw [map_sub]; exact hsub _ _) (hne w)
      rw [map_sub, ← norm_neg, neg_sub, hψ, hψ] at h2
      exact h2
    exact hτ (Subtype.ext h1)
  choose! v hv' using hv
  obtain ⟨e, he⟩ : ∃ e : G → ℕ, Function.Injective e :=
    ⟨fun σ => (Fintype.equivFin G σ : ℕ), fun a b h2 => (Fintype.equivFin G).injective (Fin.ext h2)⟩
  let Q : {τ : G // τ ≠ 1} × Bool → Polynomial ℂ_[p] := fun j =>
    ((AnalyticFunctionsDef5 (cond j.2 f 0) v e) - AnalyticFunctionsDef4 j.1.1.1 (AnalyticFunctionsDef5 (cond j.2 f 0) v e)).map ψ
  have hQ : ∀ j i, ‖(Q j).coeff i‖ ≤ 1 := fun j i => by
    simp only [Q, Polynomial.coeff_map, Polynomial.coeff_sub, map_sub, analyticFunctions_lemma1]
    exact hsub _ _
  have hQ1 : ∀ j, ∃ i, ‖(Q j).coeff i‖ = 1 := fun j => ⟨e j.1.1 + 1, by
    simp only [Q, Polynomial.coeff_map, Polynomial.coeff_sub, analyticFunctions_lemma1, analyticFunctions_lemma14 _ v e he]
    exact hv' j.1.1 j.1.2⟩
  obtain ⟨c, hc, hcj⟩ := unit_point Q hQ hQ1
  have step : ∀ b : Bool, Polynomial.eval₂RingHom T (C c) (AnalyticFunctionsDef5 (cond b f 0) v e) ∈ IntS p n :=
    fun b => analyticFunctions_lemma12 G T ψ hψ hψ0 hG _ hc fun τ hτ => hcj (⟨τ, Finset.ne_of_mem_erase hτ⟩, b)
  have hTf : T f = Polynomial.eval₂RingHom T (C c) (AnalyticFunctionsDef5 (cond true f 0) v e) -
      Polynomial.eval₂RingHom T (C c) (AnalyticFunctionsDef5 (cond false f 0) v e) := by
    rw [← map_sub]; simp [AnalyticFunctionsDef5]
  rw [hTf]
  exact Subring.sub_mem _ (step true) (step false)

theorem res_hom {S : Type} [CommRing S] (φ : S →+* ℂ_[p]) (h : ∀ f, ‖φ f‖ ≤ 1) :
    ∃ (F : Type) (_ : Field F) (ρ : S →+* F), ∀ f, ρ f = 0 ↔ ‖φ f‖ < 1 := by
  classical
  let I : Ideal S :=
    { carrier := {f | ‖φ f‖ < 1}
      add_mem' := fun {a b} ha hb => by
        show ‖φ (a + b)‖ < 1
        rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by show ‖φ 0‖ < 1; simp
      smul_mem' := fun c x hx => by
        show ‖φ (c * x)‖ < 1
        rw [map_mul, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h c)) hx }
  have hmem : ∀ x, x ∈ I ↔ ‖φ x‖ < 1 := fun x => Iff.rfl
  haveI hI : I.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, hmem]; simp
    · intro a b hab
      rw [hmem, map_mul, norm_mul] at hab
      rw [hmem, hmem]
      rcases lt_or_ge ‖φ a‖ 1 with ha | ha
      · exact Or.inl ha
      · right; nlinarith [norm_nonneg (φ b)]
  refine ⟨FractionRing (S ⧸ I), inferInstance,
    (algebraMap (S ⧸ I) (FractionRing (S ⧸ I))).comp (Ideal.Quotient.mk I), fun f => ?_⟩
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (S ⧸ I) (FractionRing (S ⧸ I))),
    Ideal.Quotient.eq_zero_iff_mem, hmem]

def AnalyticFunctionsDef1 (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖(1 : ℂ_[p])‖ ≤ 1; simp
  add_mem' {a b} ha hb := by
    show ‖a + b‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by show ‖(0 : ℂ_[p])‖ ≤ 1; simp
  neg_mem' {a} ha := by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

theorem root_uniq (A : Polynomial ℂ_[p]) (hA : ∀ i, ‖A.coeff i‖ ≤ 1) {a a' : ℂ_[p]} (ha : ‖a‖ ≤ 1) (h : ‖a' - a‖ < 1)
    (h0 : A.eval a = 0) (h0' : A.eval a' = 0) (h1 : ‖A.derivative.eval a‖ = 1) : a' = a := by
  classical
  have hc : (↑A.coeffs : Set ℂ_[p]) ⊆ AnalyticFunctionsDef1 p := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hA i
  have hB : (A.toSubring (AnalyticFunctionsDef1 p) hc).map (AnalyticFunctionsDef1 p).subtype = A := Polynomial.map_toSubring A _ hc
  have hev : ∀ (Q : Polynomial (AnalyticFunctionsDef1 p)) (x : AnalyticFunctionsDef1 p),
      ((Q.eval x : AnalyticFunctionsDef1 p) : ℂ_[p]) = (Q.map (AnalyticFunctionsDef1 p).subtype).eval (x : ℂ_[p]) := by
    intro Q x; rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (AnalyticFunctionsDef1 p).subtype x).symm
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (A.toSubring (AnalyticFunctionsDef1 p) hc)
    (⟨a, ha⟩ : AnalyticFunctionsDef1 p) (⟨a' - a, h.le⟩ : AnalyticFunctionsDef1 p)
  have key : A.eval a' = A.eval a + A.derivative.eval a * (a' - a) + (k : ℂ_[p]) * (a' - a) ^ 2 := by
    have h2 := congrArg Subtype.val hk
    have hB' : (Polynomial.derivative (A.toSubring (AnalyticFunctionsDef1 p) hc)).map (AnalyticFunctionsDef1 p).subtype =
        Polynomial.derivative A := by rw [← Polynomial.derivative_map, hB]
    push_cast at h2
    simpa [hev, hB, hB'] using h2
  rw [h0, h0'] at key
  by_contra hne
  have he : a' - a ≠ 0 := sub_ne_zero.2 hne
  have h3 : A.derivative.eval a = -(k : ℂ_[p]) * (a' - a) := by
    apply mul_right_cancel₀ he
    linear_combination -key
  have h4 := congrArg norm h3
  rw [h1, norm_mul, norm_neg] at h4
  have hk1 : ‖(k : ℂ_[p])‖ ≤ 1 := k.2
  nlinarith [norm_nonneg (k : ℂ_[p]), norm_nonneg (a' - a)]

theorem int_norm {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (φ : S →+* ℂ_[p]) (h : ∀ r, ‖φ (algebraMap R S r)‖ ≤ 1)
    {f : S} (hf : IsIntegral R f) : ‖φ f‖ ≤ 1 := by
  classical
  obtain ⟨P, hPm, hPf⟩ := hf
  have hQm : (P.map (φ.comp (algebraMap R S))).Monic := hPm.map _
  have hQ : (P.map (φ.comp (algebraMap R S))).eval (φ f) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hPf, map_zero]
  have hc : ∀ i, ‖(P.map (φ.comp (algebraMap R S))).coeff i‖ ≤ 1 := fun i => by
    rw [Polynomial.coeff_map]; exact h _
  generalize P.map (φ.comp (algebraMap R S)) = Q at hQm hQ hc
  generalize φ f = x at hQ ⊢
  by_contra hx
  push_neg at hx
  rcases Nat.eq_zero_or_pos Q.natDegree with hd | hd
  · rw [hQm.natDegree_eq_zero] at hd
    rw [hd, Polynomial.eval_one] at hQ
    exact one_ne_zero hQ
  obtain ⟨k, hk⟩ : ∃ k, Q.natDegree = k + 1 := ⟨Q.natDegree - 1, by omega⟩
  rw [hQm.as_sum, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finset_sum, hk] at hQ
  have h1 : x ^ (k + 1) = -∑ i ∈ Finset.range (k + 1), Polynomial.eval x (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) :=
    eq_neg_of_add_eq_zero_left hQ
  have h2 : ‖∑ i ∈ Finset.range (k + 1), Polynomial.eval x (Polynomial.C (Q.coeff i) * Polynomial.X ^ i)‖ ≤ ‖x‖ ^ k :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow]
      have hik : i ≤ k := by simp at hi; omega
      calc ‖Q.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ k :=
            mul_le_mul (hc i) (pow_le_pow_right₀ hx.le hik) (by positivity) zero_le_one
        _ = ‖x‖ ^ k := one_mul _
  rw [← norm_neg, ← h1, norm_pow, pow_succ] at h2
  have h3 : ‖x‖ ^ k > 0 := by positivity
  nlinarith

end MumfordTateTateForms.LG
