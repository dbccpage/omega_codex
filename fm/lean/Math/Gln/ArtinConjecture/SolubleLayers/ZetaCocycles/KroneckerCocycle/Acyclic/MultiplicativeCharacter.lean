import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.GoodModels
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.BundleSections
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.Liouville
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
open NumberField
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {L L' : Submodule ℤ (n × X.Φ → ℂ)} {w : Pl k} {a : 𝓞 k}

theorem exists_pow_principal {R : Type} [CommRing R] [IsDedekindDomain R] [Finite (ClassGroup R)] {I : Ideal R}
    (h : I ∈ nonZeroDivisors _) : ∃ n ≠ 0, ∃ a, I ^ n = Ideal.span {a} := by
  obtain ⟨n, hn, e⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨I, h⟩)).exists_pow_eq_one
  rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
  exact ⟨n, hn.ne', e.principal⟩

theorem exists_primary (w : Pl k) {m : 𝓞 k} (hm : m ≠ 0) :
    ∃ a : 𝓞 k, a ≠ 0 ∧ (∀ u : Pl k, a ∈ u.asIdeal → u = w) ∧ ∃ b ∉ w.asIdeal, m ∣ a * b := by
  obtain ⟨e, Q, hQ, eq⟩ := WfDvdMonoid.max_power_factor (a₀ := Ideal.span {m}) (by simpa) w.irreducible
  obtain ⟨b, hb, nb⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 hQ)
  have h0 := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero e w.irreducible.ne_zero)
  obtain ⟨n, hn, a, ha⟩ := exists_pow_principal h0
  refine ⟨a, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero h0) (ha.trans (by simp [e])), fun u hu => ?_, b, nb, ?_⟩
  · rw [← Ideal.span_singleton_le_iff_mem, ← ha, ← pow_mul] at hu
    exact IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hu)).symm
  · rw [← Ideal.mem_span_singleton, eq]
    exact Ideal.mul_mem_mul (Ideal.pow_le_self hn (ha.ge (Ideal.mem_span_singleton_self a))) hb

theorem norm_primary (ha : ∀ u : Pl k, a ∈ u.asIdeal → u = w) {σ : k →+* ℂ} (h : ¬ Induces X.ι σ w) : ‖X.ι (σ a)‖ = 1 := by
  obtain ⟨u, hu, -⟩ := existsUnique_induces X.ι σ
  refine le_antisymm ?_ (not_lt.1 fun l => h (ha u ((hu a).2 l) ▸ hu))
  exact (Valuation.integer.integers (val X)).mem_of_integral (a.2.map σ.toIntAlgHom).tower_top

theorem norm_absNorm (a : 𝓞 k) : ‖X.ι (Ideal.absNorm (Ideal.span {a}))‖ = ∏ σ : k →+* ℂ, ‖X.ι (σ a)‖ := by
  have : ∏ σ : k →+* ℂ, σ a = (Algebra.norm ℤ a : ℂ) := by
    rw [← map_intCast (algebraMap ℚ ℂ), Algebra.coe_norm_int, Algebra.norm_eq_prod_embeddings]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom ..) _ _ fun _ => rfl
  rw [← norm_prod, ← map_prod, this, Ideal.absNorm_span_singleton]; simp

theorem not_eigen (hw : w ∈ X.mult) (hc : w ∈ X.conn) (a0 : a ≠ 0) (ha : ∀ u : Pl k, a ∈ u.asIdeal → u = w)
    (c : Chart X.ι (stdLat X.Φ n)) (c0 : 0 ∈ c.tube) {G : (n × X.Φ → ℂ) → ℂ} {ε ζ : ℂ} (ε0 : ε ≠ 0) (ε1 : ‖X.ι ε‖ < 1)
    (hG : c.IsFn fun z => ε⁻¹ * (1 - G z)) (per : ∀ z, ∀ l ∈ stdLat X.Φ n, G (z + l) = G z) (t : n → 𝓞 k)
    (e : ∀ z, G (z + emb X.Φ fun i => (t i : k) / a) = ζ * G z) : ζ = 1 := by
  classical
  have ak : (a : k) ≠ 0 := by simpa
  have : Finite (𝓞 k ⧸ Ideal.span {a}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa)
  have := Fintype.ofFinite (𝓞 k ⧸ Ideal.span {a})
  let q (x : n → 𝓞 k) (i) := Ideal.Quotient.mk (Ideal.span {a}) (x i)
  let r (x : n → 𝓞 k) (i) := (x i : k) / a
  have std (x : n → k) : emb X.Φ x ∈ stdLat X.Φ n ↔ ∀ i, ∃ b : 𝓞 k, b = x i := by
    rw [Classical.skolem]; exact exists_congr fun b => X.emb_injective.eq_iff.trans funext_iff
  have hr (x x') : emb X.Φ (r x - r x') ∈ stdLat X.Φ n ↔ q x = q x' := by
    rw [std, funext_iff]
    refine forall_congr' fun i => ((Ideal.Quotient.eq.trans Ideal.mem_span_singleton').trans (exists_congr fun b => ?_)).symm
    simp only [r, Pi.sub_apply, ← sub_div, eq_div_iff ak]; exact RingOfIntegers.ext_iff
  obtain ⟨o, ho⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective.comp_left).hasRightInverse
  have inj : Function.Injective fun u => r (o u) := fun u u' e => by
    rw [← ho u, ← ho u', ← hr, show r (o u) = _ from e]; simp
  have tor (x) : emb X.Φ ((a : k) • r x) ∈ stdLat X.Φ n := (std _).2 fun i => ⟨x i, (mul_div_cancel₀ _ ak).symm⟩
  have tr := X.norm_trace_le c hG a0 (x := 0) (by simpa) (Finset.univ.map ⟨_, inj⟩)
    (Finset.forall_mem_map.2 fun u _ => ⟨fun w' hw' => ⟨a, fun m => hw' (ha _ m ▸ hc), tor _⟩, tor _⟩) fun y _ hy => by
      choose x hx using (std _).1 hy
      obtain rfl : r x = y := funext fun i => by simp only [r, hx]; exact mul_div_cancel_left₀ _ ak
      refine ⟨r (o (q x)), ⟨by simp, (hr _ _).2 (ho _).symm⟩, fun y ⟨m, e⟩ => ?_⟩
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 m
      rw [(hr _ _).1 e, ho u]; rfl
  by_contra h1
  have s0 : ∑ u, G (emb X.Φ (r (o u))) = 0 := eq_zero_of_mul_eq_self_left h1 <| by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (.addRight (q t)) _ _ fun u => ?_
    rw [← e, ← per (emb X.Φ (r (o _))) _ ((hr (o u + t) (o (u + q t))).2 (by rw [ho _]; exact congrArg (· + q t) (ho u))),
      ← map_add, ← map_add]
    congr 2; ext i; simp [r, add_div]
  have card : ∏ b : n × X.Φ, ‖X.ι (b.2.1 a)‖ = ‖X.ι (Fintype.card (n → 𝓞 k ⧸ Ideal.span {a}))‖ := by
    rw [Fintype.card_fun, Nat.cast_pow, map_pow, norm_pow, ← Nat.card_eq_fintype_card, Fintype.prod_prod_type]
    simp only [Finset.prod_const]
    congr 1
    refine .trans ?_ (norm_absNorm a).symm
    rw [X.Φ.prod_coe_sort fun σ => ‖X.ι (σ a)‖]
    exact Finset.prod_subset (Finset.subset_univ _) fun σ _ h => norm_primary ha (hw σ h)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, zero_add, ← Finset.mul_sum, Finset.sum_sub_distrib, s0, sub_zero,
    Finset.sum_const, Finset.card_map, Finset.card_univ, nsmul_eq_mul, mul_one, card, map_mul, norm_mul, map_inv₀, norm_inv] at tr
  exact tr.not_gt (lt_mul_of_one_lt_left (norm_pos_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)))
    ((one_lt_inv₀ (by simpa)).2 ε1))

theorem far_mult (hL : X.IsLevel L) {y : AddChar L ℂ} (t : Triv y L') (hw : w ∈ X.mult)
    (hy : ∀ b ∉ w.asIdeal, ∃ x h, y ⟨_, hL.smul b x h⟩ ≠ 1) : Far (val X) (pts X n) y 1 := by
  intro c c0 f hf
  by_contra! lt
  rw [map_one] at lt
  have hL' := (tors_of_le hL.lat t.lat t.le).trans hL.tors
  have hS := X.isLevel_std (n := n)
  obtain ⟨m, m0, hm⟩ := hS.lat.exists_nsmul (hS.tors.trans hL'.symm)
  obtain ⟨a, a0, ha, l, l1, u, hu⟩ : ∃ a : 𝓞 k, a ≠ 0 ∧ (∀ u : Pl k, a ∈ u.asIdeal → u = w) ∧
      ∃ l : L, y l ≠ 1 ∧ ∃ u : n → 𝓞 k, m • (emb X.Φ fun i => (u i : k) / a) = l := by
    obtain ⟨d, d0, hd⟩ := hL.lat.exists_nsmul (hL.tors.trans hS.tors.symm)
    obtain ⟨a, a0, ha, b, hb, e, he⟩ := exists_primary w (m := m * d) (by simp [m0, d0])
    obtain ⟨x, hx, n1⟩ := hy b hb
    obtain ⟨u, hu⟩ := hd _ hx
    rw [← map_nsmul] at hu
    refine ⟨a, a0, ha, _, n1, fun i => e * u i, ?_⟩
    rw [← map_nsmul]; refine congrArg (emb X.Φ) (funext fun i => ?_)
    have e1 : (u i : k) = d * x i := by simpa using congrFun (X.emb_injective hu) i
    have e2 : (a : k) * b = m * d * e := by simpa using congrArg (algebraMap _ k) he
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul, ← mul_div_assoc, div_eq_iff (by simpa)]; push_cast
    linear_combination m * e * e1 - x i * e2
  by_cases hc : w ∈ X.conn
  · have nm := sub_mem (c.down t).mem.1 (t.nm hf.1)
    obtain ⟨ε, ε0, ε1, le⟩ : ∃ ε ≠ 0, val X ε < 1 ∧ ∀ x ∈ pts X n, val X ((c.f - f) x) ≤ val X ε := by
      by_cases e : c.f - f = 0
      · exact ⟨p, NeZero.ne _, val_p X, by rw [e]; simp⟩
      obtain ⟨x, hx, -, x0, mx⟩ := (good_cm hL').max (c.down t) (c.down t).pol nm e ⟨0, zero_mem _, c0⟩
      exact ⟨_, x0, lt x hx, mx⟩
    have hh (a b) : herm ((m * m) • c.H) a b = herm c.H (m • a) (m • b) := by
      simp only [herm_nsmul, herm_nsmul_left, herm_nsmul_right, Nat.cast_mul, mul_assoc]
    have pull {f} : f ∈ IntegralThetaSubgroup (val X) (pts X n) L' c.H 1 → (fun z => f (m • z)) ∈ IntegralThetaSubgroup (val X) (pts X n) (stdLat X.Φ n) ((m * m) • c.H) 1 :=
      fun ⟨⟨⟨θ, h, e⟩, per⟩, b⟩ => ⟨⟨⟨fun z => θ (m • z), fun z => (h _).comp ((m • ContinuousLinearMap.id ℂ _).analyticAt z),
        fun z => by simp only [e, normalisedValue, hh]⟩, fun a z => by simp only [hh, smul_add]; exact per ⟨_, hm _ a.2⟩ _⟩,
        fun x hx => b _ (nsmul_mem hx _)⟩
    obtain ⟨θ, hθ, e⟩ := exists_int hS.tors (pull (c.down t).mem)
    obtain ⟨η, hη, e'⟩ := exists_int hS.tors (pull (f := ε⁻¹ • (c.f - f)) ⟨Submodule.smul_mem _ _ nm, fun x hx => by
      simpa using inv_mul_le_one_of_le₀ (le x hx) (by positivity)⟩)
    refine l1 (not_eigen hw hc a0 ha ⟨_, θ, ⟨hS.lat, (c.pol.nsmul (mul_ne_zero m0 m0)).pos, fun a ha b hb => ?_⟩, hθ⟩
      ⟨mem_tors (zero_mem _), ?_⟩ (G := fun z => f (m • z) / c.f (m • z)) ε0 ε1 ⟨1, η, by rwa [one_smul], fun z hz => ?_⟩
      (fun z b hb => ?_) u fun z => ?_)
    · rw [hh]; exact c.pol.even _ (t.le (hm a ha)) _ (t.le (hm b hb))
    · simp only [e, smul_zero, Ch.down, ← coe_val, c0, NNReal.coe_one]
    · have hz : normalisedValue ((m * m) • c.H) θ z ≠ 0 := mt Th.normalizedValue_eq_zero_iff.1 hz
      rw [pow_one, ← normalizedValue_div (θ := η) (H := (m * m) • c.H)]
      simp only [e, e', Ch.down, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hz ⊢
      rw [mul_div_assoc, one_sub_div hz]
    · rw [smul_add, div_period hf.1 c.mem.1 ⟨_, t.le (hm b hb)⟩, t.one _ (hm b hb), one_mul]
    · rw [smul_add, hu, div_period hf.1 c.mem.1]
  · have N1 : val X (Ideal.absNorm (Ideal.span {a})) = 1 := NNReal.coe_eq_one.1 <| (norm_absNorm a).trans <|
      Finset.prod_eq_one fun σ _ => norm_primary ha fun h => hw σ (fun m => hc ⟨σ, m, h⟩) h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {a}))
    generalize Ideal.absNorm (Ideal.span {a}) = N at *
    have yN : y l ^ N = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      refine t.one _ (show N • l.1 ∈ L' from ?_)
      rw [← hu, smul_comm, ← map_nsmul]
      refine hm _ ⟨fun i => b * u i, congrArg (emb X.Φ) (funext fun i => ?_)⟩
      have e : (N : k) = a * b := by simpa using congrArg (algebraMap _ k) hb
      have : (a : k) ≠ 0 := by simpa
      show (b : k) * u i = N • ((u i : k) / a)
      rw [nsmul_eq_mul, e]; field_simp
    have y1 : val X (y l) = 1 := (pow_eq_one_iff_of_nonneg (by positivity) (Nat.cast_ne_zero.1 (v_ne N1))).1 (by rw [← map_pow, yN, map_one])
    obtain ⟨x, hx, le⟩ := far_sub (D := pts X n) l (hL.tors.le (mem_tors l.2)) y1.le c c0 f hf
    have : (N : ℂ) = -∑ i ∈ .range N, (y l ^ i - 1) := by simp [geom_sum_eq l1, yN]
    rw [this, Valuation.map_neg] at N1
    refine N1.not_lt (Valuation.map_sum_lt _ one_ne_zero fun i _ => lt_of_le_of_lt ?_ (le.trans_lt (lt x hx)))
    rw [← geom_sum_mul, map_mul]
    exact mul_le_of_le_one_left' (Valuation.map_sum_le _ fun j _ => by simp [y1])

end ArtinSoluble.Z.K.CechAcyclicity
