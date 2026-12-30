import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Poles
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele

open Matrix Filter Topology NumberField
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechFormalProperties
open Z.K
variable {k : Type} [Field k] [NumberField k]

theorem exists_den {I : Type} (S : Finset I) (v : I → Valuation k NNReal) {x : k} (h : ∀ i ∈ S, v i x ≤ 1) :
    ∃ s : k, IsIntegral ℤ s ∧ IsIntegral ℤ (s * x) ∧ ∀ i ∈ S, v i s = 1 := by
  have le : ∀ i (a : 𝓞 k), v i a ≤ 1 := fun i a =>
    (Valuation.integer.integers (v i)).mem_of_integral a.isIntegral_coe.tower_top
  obtain ⟨P, pr, hP⟩ : ∃ P : I → Ideal (𝓞 k), (∀ i, (P i).IsPrime) ∧ ∀ i a, a ∈ P i ↔ v i a < 1 :=
    ⟨fun i => (IsLocalRing.maximalIdeal (v i).valuationSubring).comap ((algebraMap (𝓞 k) k).codRestrict _ (le i)),
      fun i => Ideal.IsPrime.comap _, fun i a => Valuation.mem_maximalIdeal_iff _ _⟩
  let J : FractionalIdeal (nonZeroDivisors (𝓞 k)) k := 1 + .spanSingleton _ x
  have J1 : (1 : k) ∈ J := (le_sup_left : 1 ≤ J) (FractionalIdeal.one_mem_one _)
  have Jx : x ∈ J := (le_sup_right : _ ≤ J) (FractionalIdeal.mem_spanSingleton_self _ x)
  have J0 : J ≠ 0 := fun e => by simp [e] at J1
  have int : ∀ a ∈ J⁻¹, ∀ b ∈ J, IsIntegral ℤ (a * b) := fun a ha b hb => by
    obtain ⟨c, e⟩ := (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff J0).1 ha b hb)
    exact e ▸ c.isIntegral_coe
  by_contra! H
  obtain ⟨i₀, -⟩ := H 0 isIntegral_zero (by simpa using isIntegral_zero)
  obtain ⟨i, hi, sub⟩ := (Ideal.subset_union_prime (s := S) (f := P) i₀ i₀ (fun i _ _ _ => pr i)
    (I := J⁻¹.coeToSubmodule.comap (Algebra.linearMap (𝓞 k) k))).1 fun a ha => by
      obtain ⟨i, h1, h2⟩ := H a a.isIntegral_coe (int _ ha x Jx)
      exact Set.mem_biUnion h1 ((hP i a).2 ((le i a).lt_of_ne h2))
  have lt : ∀ a ∈ J⁻¹, v i a < 1 := fun a ha =>
    (hP i ⟨a, show IsIntegral ℤ a by simpa using int a ha 1 J1⟩).1 (sub ha)
  have : (1 : k) ∈ (1 + .spanSingleton _ x) * J⁻¹ := (mul_inv_cancel₀ J0).ge (FractionalIdeal.one_mem_one _)
  rw [add_mul, one_mul, FractionalIdeal.mem_add] at this
  obtain ⟨a, ha, _, hb, e⟩ := this
  obtain ⟨b, hb', rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hb
  simpa [e] using (v i).map_add_lt (y := x * b) (lt a ha) (by
    rw [map_mul]; exact (mul_le_of_le_one_left' (h i hi)).trans_lt (lt b hb'))

variable {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n] {N N' : ℕ} {g : GL n k} {y y' : n → k}
  {H H' : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ θ' : (n × X.Φ → ℂ) → ℂ} {U V : ChartCandidate (n × X.Φ)} {s t : List (ChartCandidate (n × X.Φ))}

theorem exists_unit_den {x : k} (h : ∀ σ ∈ X.Φ, ‖X.ι (σ x)‖ ≤ 1) :
    ∃ s : k, IsIntegral ℤ s ∧ IsIntegral ℤ (s * x) ∧ ∀ σ ∈ X.Φ, ‖X.ι (σ s)‖ = 1 :=
  (exists_den X.Φ (fun σ => NormedField.valuation.comap (X.ι.comp σ)) (x := x) h).imp
    fun s h => ⟨h.1, h.2.1, fun σ k => (NNReal.coe_eq_one (r := ‖X.ι (σ s)‖₊)).2 (h.2.2 σ k)⟩

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; simp

theorem ne_of_norm {a : k} (h : ∀ σ ∈ X.Φ, ‖X.ι (σ a)‖ = p ^ N) : a ≠ 0 := by
  rintro rfl
  have : ∀ σ, σ ∉ X.Φ := fun σ k => by simpa [NeZero.ne p] using (h σ k).symm
  exact this _ ((X.type (Classical.arbitrary _)).2 (this _))

theorem eventually_int (h : Dvd X N y) : ∀ᶠ x in tower X n N, IsIntegral ℤ (y ⬝ᵥ x) := by
  refine (eventually_all.2 fun i => ?_).mono fun x (k : ∀ i, IsIntegral ℤ (y i * x i)) => IsIntegral.sum _ fun i _ => k i
  obtain ⟨s, -, h1, h2⟩ := exists_unit_den (X := X) (x := y i / p ^ N) fun σ k => by simpa [norm_p, Z.K.emb] using h (i, ⟨σ, k⟩)
  have s0 : s ≠ 0 := ne_of_norm (N := 0) h2
  have p0 := NeZero.ne (p : k)
  refine mem_iInf_of_mem (s / p ^ N) (mem_iInf_of_mem (fun σ k => by simp [h2 σ k, norm_p]) fun x hx => ?_)
  rw [Set.mem_setOf, show y i * x i = s * (y i / p ^ N) * (x i / (s / p ^ N)) by field_simp]
  exact h1.mul (hx i)

theorem tendsto_tower {A : Matrix n n k} (h : ∀ i j, ∀ σ ∈ X.Φ, ‖X.ι (σ (A i j))‖ * p ^ N ≤ p ^ N') :
    Tendsto (A *ᵥ ·) (tower X n N) (tower X n N') := by
  refine tendsto_iInf.2 fun a => tendsto_iInf.2 fun ha => tendsto_principal.2 (eventually_all.2 fun i => ?_)
  refine (eventually_int (y := a⁻¹ • A i) fun b => ?_).mono fun x k => by rwa [smul_dotProduct, smul_eq_mul, inv_mul_eq_div] at k
  change ‖X.ι (b.2.1 (a⁻¹ * A i b.1))‖ * _ ≤ 1
  simp only [map_mul, map_inv₀, norm_mul, norm_inv, ha _ b.2.2, mul_assoc]
  exact inv_mul_le_one_of_le₀ (h i _ _ b.2.2) (by positivity)

theorem tendsto_aut (hg : IsAut X g) : Tendsto (g.val *ᵥ ·) (tower X n N) (tower X n N) :=
  tendsto_tower fun i j σ h => mul_le_of_le_one_left (by positivity) (by simpa [Z.K.emb] using (hg i).1 (j, ⟨σ, h⟩))

theorem aut_inv (hg : IsAut X g) : IsAut X g⁻¹ := fun i => (hg i).symm

theorem chr_congr (h : Dvd X N (y - y')) : chr y =ᶠ[tower X n N] chr y' := (eventually_int h).mono fun x h => by
  obtain ⟨m, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) h)
  rw [sub_dotProduct, map_sub, eq_sub_iff_add_eq] at e
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by rw [← e]; simp; ring⟩

theorem chr_zero (x : n → k) : chr 0 x = 1 := by simp [chr]

open Classical in
theorem gl_apply (a b) : (X.gl g).val a b = if a.2 = b.2 then a.2.1 (g.val a.1 b.1) else 0 := by
  simp [CMTypeData.gl, blockDiagonal_apply]

theorem gl_emb (x : n → k) : (X.gl g).val *ᵥ Z.K.emb X.Φ x = Z.K.emb X.Φ (g.val *ᵥ x) := by
  ext a; simp [mulVec, dotProduct, gl_apply, Z.K.emb, Fintype.sum_prod_type]

theorem norm_det (hg : IsAut X g) : ‖X.ι (X.gl g).val.det‖ ≤ 1 := by
  change _ ∈ (NormedField.valuation.comap X.ι).integer
  rw [det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => ?_)
  rw [gl_apply]
  split_ifs
  exacts [(mul_one _).ge.trans ((hg (σ i).1).1 (i.1, (σ i).2)), zero_mem _]

theorem theta_one : IsTheta X N (0 : n → k) 0 1 :=
  ⟨fun _ => analyticAt_const, .of_forall fun a => by ext; simp [chr_zero, shift_apply], by simp [normalisedValue]⟩

theorem theta_zero : IsTheta X N y H 0 := ⟨fun _ => analyticAt_const, by simp, by simp [normalisedValue]⟩

theorem theta_mul (h : IsTheta X N y H θ) (h' : IsTheta X N 0 H' θ') : IsTheta X N y (H + H') (θ * θ') :=
  ⟨fun z => (h.1 z).mul (h'.1 z), (h.2.and h'.2).mono fun a e => by rw [shift_mul, e.1, e.2, chr_zero, one_smul, smul_mul_assoc],
    fun x k => by rw [normalisedValue_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.3 x k) (norm_nonneg _) (h'.3 x k)⟩

theorem theta_add (h : IsTheta X N y H θ) (h' : IsTheta X N y H θ') : IsTheta X N y H (θ + θ') :=
  ⟨fun z => (h.1 z).add (h'.1 z), (h.2.and h'.2).mono fun a e => by rw [map_add, e.1, e.2, smul_add],
    fun x k => by rw [normalizedValue_add_apply, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.3 x k) (h'.3 x k))⟩

theorem theta_smul (h : IsTheta X N y H θ) {c : ℂ} (hc : ‖X.ι c‖ ≤ 1) : IsTheta X N y H (c • θ) :=
  ⟨fun z => analyticAt_const.mul (h.1 z), h.2.mono fun a e => by rw [map_smul, e, smul_comm],
    fun x k => by rw [normalisedValue_smul, map_mul, norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (h.3 x k)⟩

theorem theta_pow (h : IsTheta X N 0 H θ) (m : ℕ) : IsTheta X N 0 (m • H) (θ ^ m) := by
  induction m with
  | zero => simpa using theta_one
  | succ m ih => rw [succ_nsmul, pow_succ]; exact theta_mul ih h

theorem theta_den (hs : ∀ U ∈ s, IsChart X N U) : IsTheta X N 0 (s.map Prod.fst).sum (den s) := by
  induction s with
  | nil => exact theta_one
  | cons U s ih => rw [List.forall_mem_cons] at hs; exact theta_mul hs.1.toIsTheta (ih hs.2)

theorem theta_pull (hg : Tendsto (g.val *ᵥ ·) (tower X n N) (tower X n N')) (e : Dvd X N (y ᵥ* g.val - y'))
    (h : IsTheta X N' y H θ) : IsTheta X N y' (pullbackHermitianForm (X.gl g).val H) fun z => θ ((X.gl g).val *ᵥ z) := by
  refine ⟨fun z => analytic_pull (h.1 _), ?_, by rintro _ ⟨x, rfl⟩; rw [normalizedValue_comp_mulVec, gl_emb]; exact h.3 _ ⟨_, rfl⟩⟩
  filter_upwards [hg.eventually h.2, chr_congr e] with a h1 h2
  ext z
  rw [← h2]
  simpa only [shift_apply, herm_pullbackHermitianForm, mulVec_add, gl_emb, Pi.smul_apply, chr, dotProduct_mulVec]
    using congrFun h1 ((X.gl g).val *ᵥ z)

theorem chart_pull (hg : Tendsto (g.val *ᵥ ·) (tower X n N) (tower X n N')) (h : IsChart X N' U) :
    IsChart X N (ChartCandidate.pull (X.gl g) U) := by
  obtain ⟨th, pos, ⟨L, hL, ev⟩, _, ⟨x, rfl⟩, hx⟩ := h
  change IsChart X N (pullbackHermitianForm (X.gl g).val U.1, fun z => U.2 ((X.gl g).val *ᵥ z))
  refine ⟨theta_pull hg (by simp [Dvd]) th, posDef_pullbackHermitianForm (mulVec_injective_of_isUnit (X.gl g).isUnit) pos,
    ⟨_, hg hL, fun a ha b hb => by simpa only [herm_pullbackHermitianForm, gl_emb] using ev _ ha _ hb⟩, _, ⟨g⁻¹.val *ᵥ x, rfl⟩, ?_⟩
  simpa only [normalizedValue_comp_mulVec, gl_emb, mulVec_mulVec, Units.mul_inv, one_mulVec] using hx

theorem ok_of_isChart (h : IsChart X N U) : Ok U.2 :=
  let ⟨x, _, hx⟩ := h.unit; ok_of_analytic_of_ne_zero (x := x) h.analytic fun e => by simp [normalisedValue, e] at hx

variable (X N U) in
abbrev Orig : Prop := IsChart X N U ∧ ‖X.ι (U.2 0)‖ = 1

theorem orig_pull (hg : Tendsto (g.val *ᵥ ·) (tower X n N) (tower X n N')) (h : Orig X N' U) : Orig X N (ChartCandidate.pull (X.gl g) U) :=
  ⟨chart_pull hg h.1, by simpa [ChartCandidate.pull] using h.2⟩

theorem orig_mul (h : Orig X N U) (h' : Orig X N V) : Orig X N (U.1 + V.1, U.2 * V.2) := by
  obtain ⟨L, hL, e⟩ := h.1.even
  obtain ⟨L', hL', e'⟩ := h'.1.even
  refine ⟨⟨theta_mul h.1.1 h'.1.1, h.1.pos.add h'.1.pos, ⟨_, inter_mem hL hL', fun a ha b hb => ?_⟩, 0, ⟨0, map_zero _⟩,
    by simp [normalisedValue, h.2, h'.2]⟩, by simp [h.2, h'.2]⟩
  obtain ⟨m, e⟩ := e a ha.1 b hb.1
  obtain ⟨l, e'⟩ := e' a ha.2 b hb.2
  exact ⟨m + l, by simp [e, e', mul_add]⟩

variable (X n N) in
theorem exists_orig : ∃ U : ChartCandidate (n × X.Φ), Orig X N U := by
  have lv : X.IsLevel (stdLat X.Φ n) := X.isLevel_std
  obtain ⟨H, hH⟩ := X.exists_pol lv.lat lv.tors
  obtain ⟨m, -, h⟩ := X.exists_unit lv.tors hH
  obtain ⟨c, -, hc⟩ := h {0}
  have h0 := (hc 0 (by simp)).2
  have mem : ∀ᶠ x in tower X n 0, Z.K.emb X.Φ x ∈ stdLat X.Φ n :=
    mem_iInf_of_mem 1 (mem_iInf_of_mem (by simp) fun x h => ⟨fun i => ⟨x i, show IsIntegral ℤ _ by simpa using h i⟩, rfl⟩)
  refine ⟨_, orig_pull (N' := 0) (U := (c.H, c.θ)) (g := Units.map (Matrix.scalar n).toMonoidHom (.mk0 ((p : k) ^ N) (NeZero.ne _)))
    (tendsto_tower fun i j σ _ => ?_) ⟨⟨⟨c.int.mem.1, mem.mono fun a h => by rw [chr_zero, one_smul]; exact c.int.mem.2 _ h,
      lv.tors ▸ c.int.le⟩, c.pol.pos, ⟨_, mem, fun a ha b hb => c.pol.even _ ha _ hb⟩, _, ⟨0, rfl⟩, h0⟩, by simpa [normalisedValue] using h0⟩⟩
  change ‖X.ι (σ (if i = j then (p : k) ^ N else 0))‖ * _ ≤ _
  split_ifs <;> simp [norm_p, NeZero.ne p]

theorem sec_mono (hs : ∀ U ∈ s, IsChart X N U) (le : t ⊆ s) : sec X N y t ≤ sec X N y s := by
  obtain ⟨e, H, θ', h1, h2, h3⟩ : ∃ (e : ℕ) (H θ : _), IsTheta X N 0 H θ ∧
      e • (s.map Prod.fst).sum = (t.map Prod.fst).sum + H ∧ den s ^ e = den t * θ := by
    induction t with
    | nil => exact ⟨0, 0, 1, theta_one, by simp, by simp [EisensteinKronecker.den]⟩
    | cons U t ih =>
      rw [List.cons_subset] at le
      obtain ⟨e, H, θ, h1, h2, h3⟩ := ih le.2
      obtain ⟨a, b, rfl⟩ := List.append_of_mem le.1
      refine ⟨e + 1, _, _, theta_mul h1 (theta_den (s := a ++ b) fun V h => hs V (by simp at h ⊢; tauto)), ?_, ?_⟩
      · rw [succ_nsmul, h2]; simp; abel
      · rw [pow_succ, h3]; simp [EisensteinKronecker.den]; ring
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨m, θ, h, rfl⟩
  refine ⟨m * e, θ * θ' ^ m, by rw [mul_smul, h2, smul_add]; exact theta_mul h (theta_pow h1 m),
    Germ.coe_eq.2 ((ok_den_of_forall fun U h => ok_of_isChart (hs U h)).ne.mono fun z k => ?_)⟩
  rw [pow_mul', h3, mul_pow]
  exact (mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul ((congrFun h3 z).symm.trans_ne (pow_ne_zero e k))))).symm

theorem stalk_mono (hs : ∀ U ∈ s, IsChart X N U) (le : t ⊆ s) : stalk X N y t ≤ stalk X N y s :=
  iSup₂_mono fun U h => sec_mono (List.forall_mem_cons.2 ⟨h.1, hs⟩) (List.cons_subset_cons U le)

theorem sec_le_stalk (hs : ∀ U ∈ s, IsChart X N U) : sec X N y s ≤ stalk X N y s :=
  let ⟨U, h⟩ := exists_orig X n N; le_iSup₂_of_le U h (sec_mono (List.forall_mem_cons.2 ⟨h.1, hs⟩) (by simp))

theorem sec_pull (hg : IsAut X g) (e : Dvd X N (y ᵥ* g.val - y')) (s) :
    sec X N y s ≤ (sec X N y' (s.map (ChartCandidate.pull (X.gl g)))).comap (pullHom (X.gl g)) := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨m, θ, h, rfl⟩
  let f : Matrix (n × X.Φ) (n × X.Φ) ℂ →+ _ := .mk' (pullbackHermitianForm (X.gl g).val) fun _ _ => by simp only [pullbackHermitianForm, mul_add, add_mul]
  have h1 : m • ((s.map (ChartCandidate.pull (X.gl g))).map Prod.fst).sum = f (m • (s.map Prod.fst).sum) := by
    rw [map_nsmul, map_list_sum, List.map_map, List.map_map]; rfl
  refine AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨m, (X.gl g).val.det • fun z => θ ((X.gl g).val *ᵥ z), ?_,
    (pull_coe _).trans (congrArg Germ.ofFun (funext fun z => by simp [den_pull, mul_div_assoc]))⟩)
  rw [h1]
  exact theta_smul (theta_pull (tendsto_aut hg) e h) (norm_det hg)

theorem stalk_pull (hg : IsAut X g) (e : Dvd X N (y ᵥ* g.val - y')) (s) :
    stalk X N y s ≤ (stalk X N y' (s.map (ChartCandidate.pull (X.gl g)))).comap (pullHom (X.gl g)) :=
  iSup₂_le fun U h => (sec_pull hg e _).trans (AddSubgroup.comap_mono
    (le_iSup₂_of_le (ChartCandidate.pull (X.gl g) U) (orig_pull (tendsto_aut hg) h) le_rfl))

theorem chartsAvoidingLatticeFilter_basis : (chartsAvoidingLatticeFilter X n N).HasBasis (fun D : ℕ => D ≠ 0) (missing X n N) := by
  have : ∀ a b, missing X n N (a * b) ⊆ missing X n N b := fun a b U h => ⟨h.1, fun x k => h.2 x fun i => by
    simpa [mul_assoc] using (k i).nsmul a⟩
  exact hasBasis_biInf_principal' (fun a ha b hb => ⟨a * b, mul_ne_zero ha hb, mul_comm b a ▸ this b a, this a b⟩) ⟨1, one_ne_zero⟩

theorem tendsto_chartsAvoidingLatticeFilter (hg : Tendsto (g.val *ᵥ ·) (tower X n N) (tower X n N)) :
    Tendsto (ChartCandidate.pull (X.gl g)) (chartsAvoidingLatticeFilter X n N) (chartsAvoidingLatticeFilter X n N) := by
  classical
  obtain ⟨E, h0, hE⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun a : n × n => g.val a.1 a.2)
  have h1 : ∀ i j, IsIntegral ℤ (E.natAbs * g.val i j) := fun i j => by
    have := (hE _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))).zsmul E.sign
    rwa [smul_smul, Int.sign_mul_self, zsmul_eq_mul, Int.cast_natCast] at this
  refine (chartsAvoidingLatticeFilter_basis.tendsto_iff chartsAvoidingLatticeFilter_basis).2 fun D hD => ⟨E.natAbs * D, by positivity, fun U h =>
    ⟨chart_pull hg h.1, fun x k => (congrArg U.2 (gl_emb x)).trans (h.2 _ fun i => ?_)⟩⟩
  simp only [mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
  exact IsIntegral.sum _ fun j _ => by rw [mul_mul_mul_comm]; exact (h1 i j).mul (k j)

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechFormalProperties
