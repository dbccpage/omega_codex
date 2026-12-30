import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.ChartRing
noncomputable section
open Filter Topology IsLocalRing
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Model
variable {J : Type} [Fintype J] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)}
  {H H' : Matrix J J ℂ} {θ f f' g G : (J → ℂ) → ℂ} {x y z t : J → ℂ} {m n N : ℕ}
  {v : ℕ → ((J → ℂ) → ℂ) → Res ι}

theorem isInt_shift' (h : IsPol L H) (hm : m ≠ 0) (hN : N ≠ 0) (ht : N • t ∈ L) (hf : IsInt ι L ((N ^ 2 * m) • H) f) :
    IsInt ι L ((N ^ 2 * m) • H) (shift ((N ^ 2 * m) • H) t f) := by
  rw [mul_smul] at hf ⊢; exact isInt_shift (h.nsmul hm) hN ht hf

theorem IsPt.norm (hv : IsPt ι L H v) (h : IsPol L H) (hN : N ≠ 0) : ∃ (Q : Type) (_ : Fintype Q) (t : Q → J → ℂ) (d : ℕ),
    (∃ q, t q ∈ L) ∧ (∀ q, N • t q ∈ L) ∧ ∀ m g, m ≠ 0 → IsInt ι L ((N ^ 2 * m) • H) g →
      ∃ f, IsInt ι L ((N ^ d * m) • H) f ∧ f 0 = ∏ q, normalisedValue ((N ^ 2 * m) • H) g (t q) ∧
        Model.times v N (N ^ d * m) f = ∏ q, v (N ^ 2 * m) (shift ((N ^ 2 * m) • H) (t q) g) := by
  obtain ⟨Q, _, t, ⟨d, hd⟩, h0, ht, K⟩ := exists_norm (ι := ι) h.lat hN
  refine ⟨Q, ‹_›, t, d, h0, ht, fun m g hm hg => ?_⟩
  obtain ⟨f, hf, e⟩ := K _ g (h.nsmul hm) (by rwa [← mul_smul])
  rw [← mul_smul] at hf e
  refine ⟨f, hd ▸ hf, ?_, ?_⟩
  · simpa only [sc, smul_zero, Finset.prod_apply, normalizedValue_eq_shift_zero] using congrFun e 0
  · rw [Model.times, e, mul_left_comm, ← hd]; exact hv.prod (fun q => isInt_shift' h hm hN (ht q) hg) .univ

theorem IsPt.times_ne (hv : IsPt ι L H v) (h : IsPol L H) (hθ : IsInt ι L H θ) (h1 : ∀ m, v m (θ ^ m) = 1) (hN : N ≠ 0) :
    ∃ (d : ℕ) (f : _), IsInt ι L (N ^ d • H) f ∧ Model.times v N (N ^ d) f ≠ 0 := by
  obtain ⟨Q, _, t, d, -, ht, K⟩ := hv.norm h hN
  have I {f} q := isInt_shift (ι := ι) (f := f) h hN (ht q)
  obtain ⟨g, hg, e⟩ := avoid (IsInt ι L (N ^ 2 • H)) (fun q g => v (N ^ 2) (shift (N ^ 2 • H) (t q) g)) isInt_zero
    (fun f g a hf hg => ⟨hf.add (hg.smul a.2), fun q => by
      rw [map_add, map_smul, hv.add (I q hf) ((I q hg).smul a.2), hv.smul a (I q hg)]⟩) fun q => by
      have m : N • -t q ∈ L := by rw [smul_neg]; exact neg_mem (ht q)
      refine ⟨_, isInt_shift h hN m (hθ.pow _), ?_⟩
      rw [shift_add' h hN (ht q) m, (hθ.pow _).mem.2 _ (by simp), h1]; exact one_ne_zero
  have K := K 1 g one_ne_zero
  simp only [mul_one] at K
  obtain ⟨f, hf, -, k⟩ := K hg
  exact ⟨d, f, hf, k ▸ Finset.prod_ne_zero_iff.2 fun q _ => e q⟩

theorem IsPt.preperiodic (hv : IsPt ι L H v) (hL : IsGood ι L) (h : IsPol L H) : ∃ a b : ℕ, a < b ∧ ∀ (k : ℕ) f,
    IsInt ι L ((8 * 2 ^ k) • H) f → Model.times v (2 ^ b) (8 * 2 ^ k) f = Model.times v (2 ^ a) (8 * 2 ^ k) f := by
  obtain ⟨r, u, hu, K⟩ := hL.exists_gens (Res ι) h
  choose Φ e using fun i => K 2 _ (isInt_sc' (hu i) 2)
  obtain ⟨a, b, hab, E⟩ := hL.alg.orbit (fun i => (Φ i).map (algebraMap _ _)) (fun n i => Model.times v (2 ^ n) 8 (u i))
    fun n i => by
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← e i _ (hv.times _)]
      exact congrArg₂ v (by ring) (funext fun z => by simp only [sc, pow_succ', mul_smul])
  refine ⟨a, b, hab, fun k f hf => ?_⟩
  obtain ⟨Φ, e⟩ := K k f hf
  rw [e _ (hv.times _), e _ (hv.times _), E]

theorem IsPt.addition (hv : IsPt ι L H v) (hL : IsGood ι L) (h : IsPol L (m • H)) (hf : IsInt ι L (m • H) f)
    (hf' : IsInt ι L (m • H) f') {A : ℕ}
    (E : ∀ g, IsInt ι L ((2 * m) • H) g → Model.times v (A + N) (2 * m) g = Model.times v A (2 * m) g) :
    Model.times v (2 * A + N) m f * Model.times v N m f' = Model.times v (2 * A) m f * Model.times v 0 m f' := by
  obtain ⟨r, b, c, hb, hc, e⟩ : ∃ (r : ℕ) (b c : Fin r → (J → ℂ) → ℂ), (∀ i, IsInt ι L ((2 * m) • H) (b i)) ∧
      (∀ i, IsInt ι L ((2 * m) • H) (c i)) ∧ ∀ x y, f (x + y) * f' (x + -y) = ∑ i, c i y * b i x := by
    obtain ⟨r, x, b, hx, hb, e⟩ := hL.basis (h.nsmul two_ne_zero)
    rw [mul_smul]
    exact ⟨r, b, _, hb, fun i => isInt_pair h hf hf' (hx i), fun x y =>
      (congrFun (e _ (pair_mem hf.mem hf'.mem y)) x).trans (Finset.sum_apply _ _ _)⟩
  have key N : Model.times v (2 * A + N) m f * Model.times v N m f' =
      ∑ i, Model.times v A (2 * m) (c i) * Model.times v (A + N) (2 * m) (b i) := by
    simp only [Model.times, ← hv.mul (isInt_sc' (hc _) _) (isInt_sc' (hb _) _)]
    rw [← hv.mul (isInt_sc' hf _) (isInt_sc' hf' _), ← hv.sum fun i => isInt_mul (isInt_sc' (hc i) _) (isInt_sc' (hb i) _)]
    refine congrArg₂ v (by ring) (funext fun z => ?_)
    simp only [Finset.sum_apply, Pi.mul_apply, sc, ← e]
    congr 2 <;> module
  exact (key N).trans (Eq.trans (Finset.sum_congr rfl fun i _ => by rw [E _ (hb i)]; rfl) (key 0).symm)

def Sep (L : Submodule ℤ (J → ℂ)) (H : Matrix J J ℂ) (v : ℕ → ((J → ℂ) → ℂ) → Res ι) (t : J → ℂ) (m : ℕ) : Prop :=
  ∃ g, (IsInt ι L (m • H) g ∧ v m g = 0) ∧ ‖ι (normalisedValue (m • H) g t)‖ = 1

theorem IsPt.pad (hv : IsPt ι L H v) (hL : IsGood ι L) (h : IsPol L H) (ht : t ∈ tors L) (k : Sep L H v t m) (le : m ≤ n) :
    Sep L H v t (2 * n) := by
  have key {m n : ℕ} {u} (hu : IsInt ι L (n • H) u) (e : ‖ι (normalisedValue (n • H) u t)‖ = 1) : Sep L H v t m → Sep L H v t (m + n) :=
    fun ⟨g, ⟨hg, h0⟩, h1⟩ => ⟨_, ⟨isInt_mul hg hu, by rw [hv.mul hg hu, h0, zero_mul]⟩, by
      rw [add_smul, normalisedValue_mul, map_mul, norm_mul, h1, e, one_mul]⟩
  induction le with
  | refl => have ⟨g, hg, e⟩ := k; rw [two_mul]; exact key hg.1 e k
  | step _ ih => obtain ⟨u, hu, e⟩ := hL.unit h ht; exact key hu e ih

theorem IsPt.torsion (hv : IsPt ι L H v) (hL : IsGood ι L) (h : IsPol L H) (hθ : IsInt ι L H θ) (h1 : ∀ m, v m (θ ^ m) = 1) :
    ∃ N, N ≠ 0 ∧ ∀ m, ¬ Sep L H (Model.times v N) 0 m := by
  obtain ⟨a, b, hab, E⟩ := hv.preperiodic hL h
  obtain ⟨N, hN, eN⟩ := exists_pos_add_of_lt' (Nat.pow_lt_pow_right one_lt_two hab)
  refine ⟨N, hN.ne', fun m k => ?_⟩
  obtain ⟨j, hj, f, hf, ef⟩ : ∃ j, m ≤ j ∧ ∃ f, IsInt ι L ((2 * (2 * 2 ^ j)) • H) f ∧
      Model.times v (2 * 2 ^ a) (2 * (2 * 2 ^ j)) f ≠ 0 := by
    obtain ⟨d, f, hf, e⟩ := hv.times_ne (N := 2 * 2 ^ a) h hθ h1 (by simp)
    refine ⟨m + (a + 1) * d, by simp, ?_⟩
    rw [show 2 * (2 * 2 ^ (m + (a + 1) * d)) = 4 * 2 ^ m * (2 * 2 ^ a) ^ d by ring]
    exact ⟨_, isInt_pow hf _, by rw [(hv.times _).pow hf]; exact pow_ne_zero _ e⟩
  obtain ⟨g, ⟨hg, h0⟩, eg⟩ := (hv.times N).pad (n := 2 * 2 ^ j) hL h (mem_tors (zero_mem _)) k
    (by have := j.lt_two_pow_self; omega)
  have := hv.addition (A := 2 ^ a) (N := N) hL (h.nsmul (by simp)) hf hg (by
    rw [eN, show 2 * (2 * (2 * 2 ^ j)) = 8 * 2 ^ j by ring]; exact E j)
  have eg : ‖ι (g 0)‖ = 1 := by simpa [normalisedValue] using eg
  rw [h0, mul_zero] at this
  refine mul_ne_zero ef ?_ this.symm
  rwa [Model.times, zero_pow two_ne_zero, zero_mul, show sc 0 g = (⟨_, eg.le⟩ : complexPadicIntegers ι).1 • 1 by ext; simp [sc],
    hv.smul _ isInt_one, hv.one, mul_one, res_ne_zero]

theorem IsPt.exists_tors (hv : IsPt ι L H v) (hL : IsGood ι L) (h : IsPol L H) (hθ : IsInt ι L H θ)
    (h1 : ∀ m, v m (θ ^ m) = 1) : ∃ t ∈ tors L, ∀ m, ¬ Sep L H v t m := by
  classical
  obtain ⟨N, hN, K⟩ := hv.torsion hL h hθ h1
  obtain ⟨Q, _, t, d, ⟨q₀, h0⟩, ht, Nm⟩ := hv.norm h hN
  have T q : t q ∈ tors L := ⟨N, hN, ht q⟩
  by_contra! S
  obtain ⟨m, hm, S⟩ : ∃ m, m ≠ 0 ∧ ∀ q, Sep L H v (t q) (N ^ 2 * m) := by
    choose m hm using fun q => S _ (T q)
    obtain ⟨M, hM⟩ := Finite.exists_le m
    refine ⟨2 * (M + 1), by simp, fun q => ?_⟩
    rw [mul_left_comm]
    exact hv.pad hL h (T q) (hm q) (((hM q).trans M.le_succ).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨g, ⟨hg, eg⟩, e⟩ := avoid (fun g => IsInt ι L ((N ^ 2 * m) • H) g ∧ v (N ^ 2 * m) g = 0)
    (fun q g => if k : IsInt ι L ((N ^ 2 * m) • H) g then algebraMap (complexPadicIntegers ι) (Res ι) ⟨_, k.le _ (T q)⟩ else 0)
    ⟨isInt_zero, by simpa using hv.add (m := N ^ 2 * m) isInt_zero isInt_zero⟩
    (fun f g a hf hg => by
      have I := hf.1.add (hg.1.smul a.2)
      refine ⟨⟨I, by rw [hv.add hf.1 (hg.1.smul a.2), hv.smul a hg.1, hf.2, hg.2, mul_zero, add_zero]⟩, fun q => ?_⟩
      rw [dif_pos I, dif_pos hf.1, dif_pos hg.1, ← map_mul, ← map_add]
      exact congrArg _ (Subtype.ext (normalizedValue_add_apply.trans (congrArg _ (normalisedValue_smul _)))))
    fun q => (S q).imp fun g k => ⟨k.1, by rw [dif_pos k.1.1]; exact res_ne_zero.2 k.2⟩
  simp only [dif_pos hg] at e
  obtain ⟨f, hf, e0, e1⟩ := Nm m g hm hg
  refine K _ ⟨f, ⟨hf, e1.trans (Finset.prod_eq_zero (Finset.mem_univ q₀) (by rwa [hg.mem.2 _ h0]))⟩, ?_⟩
  rw [show normalisedValue _ f 0 = f 0 by simp [normalisedValue], e0, map_prod, norm_prod]
  exact Finset.prod_eq_one fun q _ => res_ne_zero.1 (e q)

theorem IsGood.points (hL : IsGood ι L) (c : Chart ι L) (P : Ideal c.ring) [hP : P.IsMaximal] (h : (p : c.ring) ∈ P) :
    ∃ x : c.gen, x.1 ∈ c.tube ∧ ∀ g : c.ring, g ∈ P ↔ ‖ι (g.1 x)‖ < 1 := by
  have := hL.finiteType c
  obtain ⟨φ, hφ⟩ := exists_hom (ι := ι) P h
  have hv := (isPt_fr c).map φ
  have h1 m : φ (fr c m (c.θ ^ m)) = 1 := by
    rw [show fr c m (c.θ ^ m) = 1 from ring_ext fun z hz => by simp [fr_apply (c.int.pow m), hz], map_one]
  obtain ⟨t, ht, K⟩ := hv.exists_tors hL c.pol c.int h1
  have K {m : ℕ} {f} (hf : IsInt ι L (m • c.H) f) (e : φ (fr c m f) = 0) : ‖ι (normalisedValue (m • c.H) f t)‖ < 1 :=
    (hf.le t ht).lt_of_ne fun k => K m ⟨f, ⟨hf, e⟩, k⟩
  have hx : t ∈ c.tube := by
    refine ⟨ht, (c.int.le t ht).eq_of_not_lt fun k => ?_⟩
    obtain ⟨u, hu, e⟩ := hL.unit c.pol ht
    obtain ⟨a, ha⟩ := res_surj (-φ (fr c 2 u))
    have I := (c.int.pow 2).smul a.2
    have := K (hu.add I) (by rw [hv.add hu I, hv.smul a (c.int.pow 2), h1, ha]; ring)
    have l : ‖ι (normalisedValue (2 • c.H) (a.1 • c.θ ^ 2) t)‖ < 1 := by
      rw [normalisedValue_smul, normalisedValue_pow, map_mul, map_pow, norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_right a.2 (by positivity) (pow_lt_one₀ (norm_nonneg _) k two_ne_zero)
    rw [normalizedValue_add_apply, map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (e.trans_ne l.ne'), e] at this
    exact this.not_ge (le_max_left _ _)
  let x : c.gen := ⟨t, c.tube_subset_gen hx⟩
  suffices P = idealAt x hx from ⟨x, hx, fun g => by rw [this, mem_idealAt]⟩
  refine hP.eq_of_le ((Ideal.ne_top_iff_one _).2 (by simp [mem_idealAt])) fun g hg => ?_
  obtain ⟨m, -, f, hf, rfl⟩ := (exists_fr g).exists
  rw [mem_idealAt, fr_apply hf, norm_frac hx]
  exact K hf ((hφ _).1 hg)

end ArtinSoluble.Z.K.Model
