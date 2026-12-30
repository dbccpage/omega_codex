import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Module
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [AddCommGroup T] [Module ℤ_[p] T]
theorem exists_padicInt_mul_natCast_eq_one₂ {n : ℕ} (h : ¬ p ∣ n) : ∃ u : ℤ_[p], u * n = 1 := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 h))).exists_left_inv
theorem bilin_eq_mul_of_zero_imp_zero (ω ω' : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] ℤ_[p]) {x y : T} (o : ω x y = 1) (h : ∀ a b, ω a b = 0 → ω' a b = 0) (a b : T) : ω' a b = ω' x y * ω a b := by
  have k (a) (o : ω a y = 1) (b) : ω' a b = ω' a y * ω a b := by
    have := h a (b - ω a b • y) (by simp [o])
    simp only [map_sub, map_smul, smul_eq_mul] at this
    linear_combination this
  have u := h (a - ω a y • x) y (by simp [o])
  have v := k (a + (1 - ω a y) • x) (by simp [o]) b
  have w := k x o b
  simp only [map_sub, map_add, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply] at u v
  linear_combination v - (1 - ω a y) * w + (ω a b + (1 - ω a y) * ω x b) * u
section
variable [Module.Finite ℤ_[p] T]
theorem exists_retraction_of_saturated_submodule (L : Submodule ℤ_[p] T) (s : ∀ x, (p : ℤ_[p]) • x ∈ L → x ∈ L) : ∃ π : T →ₗ[ℤ_[p]] T, ∀ x, π x ∈ L ∧ (x ∈ L → π x = x) := by
  have k (n : ℕ) : ∀ x, (p : ℤ_[p]) ^ n • x ∈ L → x ∈ L := n.rec (by simp) fun n i x o => s _ (i _ (by rwa [← mul_smul, ← pow_succ]))
  have : IsTorsionFree ℤ_[p] (T ⧸ L) := .of_smul_eq_zero fun r x o => or_iff_not_imp_left.2 fun n => by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective x
    rw [← map_smul, L.mkQ_apply, Submodule.Quotient.mk_eq_zero, PadicInt.unitCoeff_spec n, mul_smul] at o
    exact (Submodule.Quotient.mk_eq_zero L).2 (k _ _ ((L.smul_mem_iff' (PadicInt.unitCoeff n)).1 o))
  obtain ⟨σ, e⟩ := Module.projective_lifting_property L.mkQ .id L.mkQ_surjective
  refine ⟨.id - σ ∘ₗ L.mkQ, fun x => ⟨(Submodule.Quotient.eq L).1 (LinearMap.congr_fun e (L.mkQ x)).symm, fun o => ?_⟩⟩
  simp [(Submodule.Quotient.mk_eq_zero L).2 o]
variable [Module.Free ℤ_[p] T]
theorem exists_dual_eq_apply_smul (t : T) : ∃ (l : Dual ℤ_[p] T) (s : T), t = l t • s := by
  obtain ⟨r, e⟩ := (IsPrincipalIdealRing.principal (LinearMap.range (Dual.eval ℤ_[p] T t))).principal
  obtain ⟨l, rfl⟩ : r ∈ LinearMap.range (Dual.eval ℤ_[p] T t) := e ▸ Submodule.mem_span_singleton_self r
  let b := Module.finBasis ℤ_[p] T
  choose c h using fun i => Submodule.mem_span_singleton.1 (e.le ⟨b.coord i, rfl⟩)
  refine ⟨l, ∑ i, c i • b i, (b.sum_repr t).symm.trans ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_smul, mul_comm]; exact congrArg (· • _) (h i).symm
variable (Γ : Subgroup (T ≃ₗ[ℤ_[p]] T)) (ω : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] ℤ_[p]) (L : Submodule ℤ_[p] T) (t : T) (χ : Γ → ℤ_[p]) (o : p ≠ 2) (c : ¬ p ∣ Nat.card Γ) (al : ω.IsAlt) (su : Function.Surjective ω.flip)
  (si : ∀ γ x y, ω (γ.1 x) (γ.1 y) = χ γ * ω x y) (st : ∀ γ : Γ, γ.1 t ∈ ℤ_[p] ∙ t ∧ ∀ x ∈ L, γ.1 x ∈ L)
include o c al su si st
theorem exists_equivariant_end_correcting_bilinForm (β : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] ℤ_[p]) (a : β.IsAlt) (s : ∀ γ, ∀ x ∈ L, ∀ y ∈ L, β (γ.1 x) (γ.1 y) = χ γ * β x y) :
    ∃ f : T →ₗ[ℤ_[p]] T, f t = 0 ∧ (∀ (γ : Γ) x, f (γ.1 x) = γ.1 (f x)) ∧ ∀ x ∈ L, ∀ y ∈ L, ω x (f y) + ω (f x) y + β x y = 0 := by
  obtain ⟨l, z, e⟩ := exists_dual_eq_apply_smul (p := p) t
  obtain ⟨u, hu⟩ := exists_padicInt_mul_natCast_eq_one₂ (mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 o)
  obtain ⟨v, hv⟩ := exists_padicInt_mul_natCast_eq_one₂ c
  obtain ⟨σ, k⟩ := Module.projective_lifting_property ω.flip .id su
  replace k (x φ) : ω x (σ φ) = φ x := LinearMap.congr_fun₂ k φ x
  obtain ⟨f, f0, f1⟩ : ∃ f : T →ₗ[ℤ_[p]] T, f t = 0 ∧ ∀ x y, ω x (f y) + ω (f x) y + β x y = 0 := by
    refine ⟨σ ∘ₗ (u • (β - l.smulRight (β z) - (β z).smulRight l)), ?_, fun x y => ?_⟩
    · have : β t = l t • β z := by rw [← map_smul, ← e]
      have b : β z t = 0 := by rw [e, map_smul, a, smul_zero]
      simp [this, b]
    rw [← al.neg y]
    simp only [LinearMap.comp_apply, k, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply, smul_eq_mul, ← a.neg x y]
    push_cast at hu
    linear_combination -β x y * hu
  have := Nat.finite_of_card_ne_zero fun n => c (n ▸ dvd_zero p)
  have := Fintype.ofFinite Γ
  have i (γ : Γ) (x) : γ⁻¹.1 (γ.1 x) = x := γ.1.symm_apply_apply x
  refine ⟨v • ∑ γ : Γ, γ⁻¹.1.toLinearMap ∘ₗ f ∘ₗ γ.1.toLinearMap, ?_, fun δ x => ?_, fun x m y n => ?_⟩ <;> simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, map_sum]
  · rw [Finset.sum_eq_zero, smul_zero]
    intro γ _
    obtain ⟨r, h⟩ := Submodule.mem_span_singleton.1 (st γ).1
    rw [← h, map_smul, f0, smul_zero, map_zero]
  · exact congrArg _ (Fintype.sum_equiv (.mulRight δ) _ _ fun γ => by simp)
  have (γ : Γ) : ω x (γ⁻¹.1 (f (γ.1 y))) + ω (γ⁻¹.1 (f (γ.1 x))) y = -β x y := by
    have h1 := si γ⁻¹ (γ.1 x) (f (γ.1 y))
    have h2 := si γ⁻¹ (f (γ.1 x)) (γ.1 y)
    have h3 := s γ⁻¹ _ ((st γ).2 x m) _ ((st γ).2 y n)
    simp only [i] at h1 h2 h3
    linear_combination h1 + h2 + h3 + χ γ⁻¹ * f1 (γ.1 x) (γ.1 y)
  rw [← smul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun γ _ => this γ, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, smul_eq_mul]
  linear_combination -β x y * hv
theorem exists_equivariant_isotropic_lift [TopologicalSpace T] [T2Space T] [ContinuousAdd T] [ContinuousSMul ℤ_[p] T] (s : ∀ x, (p : ℤ_[p]) • x ∈ L → x ∈ L) (co : Continuous fun z : T × T => ω z.1 z.2) {m : ℕ} (m0 : m ≠ 0)
    (d : ∀ x ∈ L, ∀ y ∈ L, (p : ℤ_[p]) ^ m ∣ ω x y) : ∃ F : T →ₗ[ℤ_[p]] T, F t = 0 ∧ (∀ (γ : Γ) x, F (γ.1 x) = γ.1 (F x)) ∧ ∀ x ∈ L, ∀ y ∈ L, ω (x + (p : ℤ_[p]) ^ m • F x) (y + (p : ℤ_[p]) ^ m • F y) = 0 := by
  obtain ⟨π, hπ⟩ := exists_retraction_of_saturated_submodule L s
  have k (n : ℕ) : ∃ F : T →ₗ[ℤ_[p]] T, F t = 0 ∧ (∀ (γ : Γ) x, F (γ.1 x) = γ.1 (F x)) ∧ ∀ x ∈ L, ∀ y ∈ L, (p : ℤ_[p]) ^ (m + n) ∣ ω (x + (p : ℤ_[p]) ^ m • F x) (y + (p : ℤ_[p]) ^ m • F y) := by
    induction n with
    | zero => exact ⟨0, rfl, by simp, by simpa using d⟩
    | succ n i =>
      obtain ⟨F, a, b, e⟩ := i
      let g := (.id + (p : ℤ_[p]) ^ m • F) ∘ₗ π
      choose β h using fun x y => show (p : ℤ_[p]) ^ (m + n) ∣ ω (g x) (g y) from e _ (hπ x).1 _ (hπ y).1
      have z : (p : ℤ_[p]) ^ (m + n) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
      have gl (x) (u : x ∈ L) : g x = x + (p : ℤ_[p]) ^ m • F x := by simp [g, (hπ x).2 u]
      obtain ⟨f, f0, f1, f2⟩ := exists_equivariant_end_correcting_bilinForm Γ ω L t χ o c al su si st (LinearMap.mk₂ _ β (fun _ _ _ => mul_left_cancel₀ z (by simp [mul_add, ← h])) (fun _ _ _ => mul_left_cancel₀ z (by rw [mul_smul_comm]; simp [← h]))
        (fun _ _ _ => mul_left_cancel₀ z (by simp [mul_add, ← h])) fun _ _ _ => mul_left_cancel₀ z (by rw [mul_smul_comm]; simp [← h])) (fun x => mul_left_cancel₀ z ((h x x).symm.trans ((al _).trans (mul_zero _).symm)))
        fun γ x u y v => mul_left_cancel₀ z (by
          rw [mul_left_comm, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h, ← h, ← si, gl _ ((st γ).2 x u), gl _ ((st γ).2 y v), gl x u, gl y v, b, b, map_add γ.1, map_add γ.1, map_smul γ.1, map_smul γ.1])
      refine ⟨F + (p : ℤ_[p]) ^ n • f, by simp [a, f0], by simp [b, f1], fun x u y v => ?_⟩
      have h1 := h x y
      have h2 := f2 x u y v
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
      rw [gl x u, gl y v] at h1
      refine ⟨p ^ m * (ω (F x) (f y) + ω (f x) (F y) + p ^ n * ω (f x) (f y)), ?_⟩
      simp only [map_add, map_smul, smul_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.mk₂_apply, Nat.succ_eq_add_one] at h1 h2 ⊢
      linear_combination h1 + (p : ℤ_[p]) ^ (m + 1 + n) * h2
  choose F a b e using k
  obtain ⟨r, q, hq⟩ := Module.Finite.exists_fin' ℤ_[p] T
  have : CompactSpace T := ⟨hq.range_eq ▸ isCompact_range q.continuous_on_pi⟩
  have cl (γ : Γ) : Continuous γ.1 := (q.continuous_on_pi.isClosedMap.isQuotientMap q.continuous_on_pi hq).continuous_iff.2 (γ.1.toLinearMap ∘ₗ q).continuous_on_pi
  obtain ⟨G, h⟩ := exists_clusterPt_of_compactSpace (Filter.atTop.map fun n => ⇑(F n))
  have j {u v : (T → T) → T} (cu : Continuous u) (cv : Continuous v) (w : ∀ n, u (F n) = v (F n)) : u G = v G := (isClosed_eq cu cv).mem_of_mapClusterPt h (.of_forall w)
  refine ⟨⟨⟨G, fun x y => j (continuous_apply _) ((continuous_apply x).add (continuous_apply y)) fun n => map_add (F n) x y⟩, fun r x => j (continuous_apply _) ((continuous_apply x).const_smul r) fun n => map_smul (F n) r x⟩,
    j (continuous_apply t) continuous_const a, fun γ x => j (continuous_apply _) ((cl γ).comp (continuous_apply x)) (b · γ x), fun x u y v => B.padicInt_eq_zero_of_forall_pow_dvd₆ fun n => ?_⟩
  obtain ⟨w, e⟩ := ((isCompact_range (continuous_const_mul ((p : ℤ_[p]) ^ n))).isClosed.preimage (co.comp (f := fun G : T → T => (x + (p : ℤ_[p]) ^ m • G x, y + (p : ℤ_[p]) ^ m • G y)) (by fun_prop))).mem_of_mapClusterPt h
    ((Filter.eventually_ge_atTop n).mono fun i l => (((pow_dvd_pow _ (l.trans (Nat.le_add_left i m))).trans (e i x u y v)).imp fun _ => Eq.symm))
  exact ⟨w, e.symm⟩
end
theorem relIndex_eq_relIndex_of_forall_exists {A : Type} [Group A] {H K L : Subgroup A} (l : L ≤ K) (h : ∀ k ∈ K, ∃ x ∈ L, x⁻¹ * k ∈ H) : H.relIndex L = H.relIndex K :=
  Nat.card_eq_of_bijective _ ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE H l).2, fun q => QuotientGroup.induction_on q fun k => let ⟨x, a, b⟩ := h k k.2; ⟨(⟨x, a⟩ : L), QuotientGroup.eq.2 b⟩⟩
theorem not_dvd_index_of_sup_zpowers_eq_top {A : Type} [Group A] (N B : Subgroup A) [n : N.Normal] (κ : A) (g : N ⊔ .zpowers κ = ⊤) {m : ℕ} (a : κ ^ m ∈ B) (b : ¬ p ∣ m) (c : ¬ p ∣ B.relIndex N) : ¬ p ∣ B.index := by
  rw [← Subgroup.relIndex_mul_index (le_sup_right : B ≤ N ⊔ B), hp.out.dvd_mul, ← relIndex_eq_relIndex_of_forall_exists le_sup_left, ← Subgroup.relIndex_top_right, ← relIndex_eq_relIndex_of_forall_exists (le_top : Subgroup.zpowers κ ≤ ⊤)]
  · refine not_or.2 ⟨c, fun o => b (o.trans ?_)⟩
    rw [← Subgroup.range_zpowersHom, ← Subgroup.index_comap]
    refine (Subgroup.index_dvd_of_le (H := (AddSubgroup.zmultiples (m : ℤ)).toSubgroup) ?_).trans (by simp [Int.index_zmultiples])
    rintro _ ⟨k, rfl⟩
    exact Subgroup.mem_sup_right (show κ ^ (k * m) ∈ B by simpa [mul_comm k, zpow_mul] using zpow_mem a k)
  · intro k _
    obtain ⟨x, u, y, v, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (g.ge (Subgroup.mem_top k))
    exact ⟨y, v, Subgroup.mem_sup_left (by simpa [mul_assoc] using n.conj_mem x u y⁻¹)⟩
  intro k o
  obtain ⟨x, u, y, v, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 o
  exact ⟨x, u, by simpa using v⟩
theorem exists_coprime_pow_trivial_on_pGroup_quotients {Q : Type} [Group Q] [TopologicalSpace Q] {g} {a b : Fin g → Q} (sf : IsProPSurfaceGroup p a b) (κ : MulAut Q) (c : Continuous κ) (h : ∀ W : OpenSubgroup Q, ∃ n, ¬ p ∣ n ∧ ∀ y, (κ ^ n) y * y⁻¹ ∈ W) :
    ∃ m, ¬ p ∣ m ∧ ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ t : Q →* G, IsLocallyConstant t → ∀ y, t ((κ ^ m) y) = t y := by
  have : Finite {t : Q →* Multiplicative (ZMod p) // IsLocallyConstant t} := .of_injective (fun t => (t.1 ∘ a, t.1 ∘ b)) fun t u o => Subtype.ext ((sf.2.2 _ (.of_card (n := 1) (by simp)) (u.1 ∘ a) (u.1 ∘ b) (by simp [rel])).unique
    ⟨t.2, Prod.mk.inj o⟩ ⟨u.2, rfl, rfl⟩)
  obtain ⟨m, m0, w⟩ := h ⟨⨅ t : {t : Q →* Multiplicative (ZMod p) // IsLocallyConstant t}, t.1.ker, (congrArg IsOpen Subgroup.coe_iInf).mpr (isOpen_iInter_of_finite fun t => t.2 {1})⟩
  have cp (n : ℕ) : Continuous (κ ^ n :) := n.rec continuous_id fun _ o => o.comp c
  have q {G : Type} [Group G] (t : Q →* G) {x y} (o : x * y⁻¹ ∈ t.ker) : t x = t y := by simpa [mul_inv_eq_one] using o
  refine ⟨m, m0, fun G => ?_⟩
  induction e : Nat.card G using Nat.strong_induction_on generalizing G with | _ r i => ?_
  intro _ _ s t l y
  cases subsingleton_or_nontrivial G
  · exact Subsingleton.elim ..
  have := s.center_nontrivial
  obtain ⟨z, o⟩ := exists_prime_orderOf_dvd_card' p ((s.to_subgroup (.center G)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  have zc : Subgroup.zpowers z.1 ≤ .center G := (Subgroup.zpowers_le ..).2 z.2
  have : (Subgroup.zpowers z.1).Normal := ⟨fun x u d => by rwa [Subgroup.mem_center_iff.1 (zc u), mul_inv_cancel_right]⟩
  have cz : Nat.card (Subgroup.zpowers z.1) = p := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, o]
  have k := i _ (by rw [← e, Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z.1), cz]; exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt) _ rfl (s.to_quotient (.zpowers z.1)) ((QuotientGroup.mk' _).comp t) (l.comp _)
  replace k (y) : (t y)⁻¹ * t ((κ ^ m) y) ∈ Subgroup.zpowers z.1 := QuotientGroup.eq.1 (k y).symm
  let δ : Q →* Subgroup.zpowers z.1 := .mk' (fun y => ⟨_, k y⟩) fun x y => Subtype.ext (by
    change _ * _ = _ * (_ * _)
    rw [← mul_assoc, ← Subgroup.mem_center_iff.1 (zc (k x)), map_mul, map_mul, map_mul, mul_inv_rev]; group)
  have ε := mulEquivOfPrimeCardEq (G' := Multiplicative (ZMod p)) cz (by simp)
  have d (y) : δ ((κ ^ m) y) = δ y := ε.injective (q (ε.toMonoidHom.comp δ) (Subgroup.mem_iInf.1 (w y) ⟨_, (IsLocallyConstant.desc δ Subtype.val (l.inv.mul (l.comp_continuous (cp m))) Subtype.val_injective).comp ε⟩))
  obtain ⟨n, n0, v⟩ := h ⟨t.ker, l {1}⟩
  have f (j : ℕ) : ∀ y, t (((κ ^ n) ^ j) y) = t y := j.rec (fun _ => rfl) fun j i y => by rw [pow_succ, MulAut.mul_apply, i, q t (v y)]
  have u (j : ℕ) : ∀ y, t (((κ ^ m) ^ j) y) = t y * (δ y ^ j).1 := j.rec (by simp) fun j i y => by rw [pow_succ, MulAut.mul_apply, i, d, pow_succ', Subgroup.coe_mul, ← mul_assoc]; simp [δ]
  have := u n y
  rw [pow_right_comm, f, left_eq_mul, OneMemClass.coe_eq_one] at this
  exact (inv_mul_eq_one.1 (congrArg Subtype.val ((pow_eq_one_iff_of_coprime (hp.out.coprime_iff_not_dvd.2 n0)).1 ⟨(congrArg _ cz.symm).trans pow_card_eq_one', this⟩))).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
