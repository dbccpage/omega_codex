import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation

noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real
namespace ArtinSoluble.Z.K.Ad
variable {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] {w : Pl k} {P : Set (Pl k)}
variable {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {σ : k →+* ℂ}

theorem norm_nat {m : ℕ} : ‖(m : ℂ_[p])‖ < 1 ↔ p ∣ m := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_lt_one_iff]

variable (ι σ) in
theorem norm_int (a : 𝓞 k) : ‖ι (σ a)‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral 
    (a.isIntegral_coe.map_of_comp_eq (Int.castRingHom _) (ι.comp σ) (RingHom.ext_int _ _))

theorem existsUnique_induces (ι : ℂ →+* ℂ_[p]) (σ : k →+* ℂ) : ∃! w, Induces ι σ w := by
  let I : Ideal (𝓞 k) :=
    { carrier := {x | ‖ι (σ x)‖ < 1}, zero_mem' := by simp
      add_mem' := fun a b => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a.out b.out)
      smul_mem' := fun a _ h => by simpa using mul_lt_one_of_nonneg_of_lt_one_right (norm_int ι σ a) (norm_nonneg _) h.out }
  have m : ∀ x, x ∈ I ↔ ‖ι (σ x)‖ < 1 := fun _ => .rfl
  refine ⟨⟨I, ⟨I.ne_top_iff_one.2 (by simp [m]), ?_⟩, (Submodule.ne_bot_iff I).2 ⟨p, by simp [m, norm_nat], NeZero.ne _⟩⟩, m,
    fun w h => HeightOneSpectrum.ext (Ideal.ext h)⟩
  simp only [m, RingOfIntegers.val, map_mul, norm_mul]
  intro x y; contrapose!; exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2

theorem norm_unit (h : Induces ι σ w) {a : 𝓞 k} (m : a ∉ w.asIdeal) : ‖ι (σ a)‖ = 1 := (norm_int ι σ a).eq_of_not_lt (mt (h a).2 m)

theorem exists_induces (ι : ℂ →+* ℂ_[p]) (w : Pl k) : (∃ σ, Induces ι σ w) ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  refine ⟨fun ⟨σ, h⟩ => (h _).2 (by simp [norm_nat]), fun h => ?_⟩
  choose v hv using fun σ : k →+* ℂ => (existsUnique_induces ι σ).exists
  have σ₀ : k →+* ℂ := Classical.ofNonempty
  obtain ⟨σ, -, le⟩ := (Ideal.subset_union_prime (s := .univ) (I := w.asIdeal) σ₀ σ₀ fun σ _ _ _ => (v σ).isPrime).1 fun x hx => by
    by_contra c
    have one : ‖ι (algebraMap ℚ ℂ (Algebra.norm ℚ (x : k)))‖ = 1 := by
      rw [Algebra.norm_eq_prod_embeddings, map_prod, norm_prod]
      exact Finset.prod_eq_one fun σ _ => norm_unit (hv σ) fun m => c (mem_biUnion (by simp) m)
    have cop : p.Coprime (Ideal.span {x}).absNorm := hp.1.coprime_iff_not_dvd.2 fun d => (norm_nat.2 d).ne <| by
      rw [Ideal.absNorm_span_singleton, norm_natAbs]; rwa [← Algebra.coe_norm_int, map_intCast, map_intCast] at one
    obtain ⟨a, b, e⟩ := cop.cast (R := 𝓞 k)
    exact w.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ a h)
      (Ideal.mul_mem_left _ b ((Ideal.span_singleton_le_iff_mem _).2 hx (Ideal.absNorm_mem _))))
  exact ⟨σ, HeightOneSpectrum.ext (w.isMaximal.eq_of_le (v σ).isPrime.ne_top le) ▸ hv σ⟩

theorem le_iff_of_one {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (f : F →+* ℂ_[p])
    (h : ∀ x, ‖f x‖ ≤ 1 ↔ v x ≤ 1) : ∀ x y, ‖f x‖ ≤ ‖f y‖ ↔ v x ≤ v y :=
  (Valuation.isEquiv_iff_val_le_one (v := NormedField.valuation.comap f) (v' := v)).2 (h _)

theorem norm_le_one (h : Induces ι σ w) (x : k) : ‖ι (σ x)‖ ≤ 1 ↔ w.valuation k x ≤ 1 := by
  have : ∀ x : k, w.valuation k x ≤ 1 → ∃ a : 𝓞 k, ‖ι (σ a)‖ = ‖ι (σ x)‖ ∧ w.valuation k a ≤ w.valuation k x := fun x le => by
    obtain ⟨a, d, e : x * (d.1 : k) = a⟩ := w.exists_primeCompl_mul_eq_of_integer x le
    refine ⟨a, ?_⟩
    simp only [← e, map_mul, norm_mul, norm_unit h d.2, mul_one, true_and]
    exact mul_le_of_le_one_right' (w.valuation_le_one _)
  refine ⟨fun le => not_lt.1 fun lt => ?_, fun le => (this x le).elim fun a e => e.1 ▸ norm_int ι σ a⟩
  have x0 : x ≠ 0 := by rintro rfl; simp at lt
  rw [Valuation.one_lt_val_iff _ x0] at lt
  obtain ⟨a, e, l⟩ := this _ lt.le
  have := (h a).1 ((w.valuation_lt_one_iff_mem (K := k) a).1 (l.trans_lt lt))
  rw [e, map_inv₀, map_inv₀, norm_inv, inv_lt_one₀ (by simpa)] at this
  exact this.not_ge le

theorem exists_extend {F K : Type} [Field F] [NormedField K] (i : F →+* K) (d : DenseRange i) (f : F →+* ℂ_[p])
    (h : ∀ r > 0, ∃ s > 0, ∀ x, ‖i x‖ < s → ‖f x‖ < r) : ∃ e : K →+* ℂ_[p], Continuous e ∧ ∀ x, e (i x) = f x := by
  let _ := NormedField.induced F K i i.injective
  have u : IsUniformInducing i := ⟨rfl⟩
  have c : UniformContinuous f := Metric.uniformContinuous_iff.2 fun r hr => (h r hr).imp fun s h => ⟨h.1, fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact h.2 _⟩
  exact ⟨IsDenseInducing.extendRingHom u d c, (uniformContinuous_uniformly_extend u d c).continuous, uniformly_extend_of_ind u d c⟩

theorem padicEmb_spec (h : Induces ι σ w) :
    ∃ e : w.adicCompletion k →+* ℂ_[p], Continuous e ∧ (∀ x : k, e (algebraMap k _ x) = ι (σ x)) ∧
      (∀ x y, ‖e x‖ ≤ ‖e y‖ ↔ Valued.v x ≤ Valued.v y) ∧ ∀ x : Af k, padicEmb ι σ x = e (x w) := by
  have d := w.denseRange_algebraMap k
  obtain ⟨e, c, he⟩ := exists_extend _ d (ι.comp σ) fun r hr => by
    obtain ⟨j, lt⟩ := exists_pow_lt_of_lt_one hr (norm_nat.2 (dvd_refl p))
    exact ⟨‖algebraMap k (w.adicCompletion k) (p ^ j)‖, norm_pos_iff.2 ((map_ne_zero _).2 (NeZero.ne _)), fun x l =>
      ((le_iff_of_one _ (ι.comp σ) (norm_le_one h) x _).2 ((v_alg x).symm.trans_le (v_le.2 l.le))).trans_lt (by simpa using lt)⟩
  have a : IsClopen {x | ‖e x‖ ≤ 1} := by
    simp only [← mem_closedBall_zero_iff]; exact (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).preimage c
  have b := isClopen_v w one_ne_zero
  rw [map_one] at b
  have i : ∀ x : k, ‖e (algebraMap _ _ x)‖ ≤ 1 ↔ Valued.v (algebraMap _ (w.adicCompletion k) x) ≤ 1 := fun x => by
    rw [he, v_alg]; exact norm_le_one h x
  refine ⟨e, c, he, le_iff_of_one _ e fun x =>
    ⟨fun l => of_dense d a.2 b.1 (fun x => (i x).1) l, fun l => of_dense d b.2 a.1 (fun x => (i x).2) l⟩, fun x => ?_⟩
  have : ((𝓝 x).comap (algebraMap k (Af k))).NeBot := comap_neBot fun _ => denseRange_algebraMap.mem_nhds
  exact Tendsto.limUnder_eq ((((c.comp (continuous_ev w)).tendsto x).comp tendsto_comap).congr he)

theorem continuous_padicEmb (ι : ℂ →+* ℂ_[p]) (σ : k →+* ℂ) : Continuous (padicEmb ι σ) := by
  obtain ⟨w, h, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, c, -, -, he⟩ := padicEmb_spec h
  exact (c.comp (continuous_ev w)).congr fun x => (he x).symm

theorem isCompact_inter (P : Set (Pl k)) (x : n → Af k) (m : k) {S C : Set (n → Af k)} (c : IsCompact C) (cl : IsClosed S)
    (h : ∀ y ∈ S, y ∈ box Pᶜ x m ∧ idem P • y ∈ C) : IsCompact S :=
  (c.add (isCompact_box (x - idem P • x) m)).of_isClosed_subset cl fun y hy => ⟨_, (h y hy).2, y - idem P • y, mem_box.2 fun i w _ => by
    by_cases hw : w ∈ P
    · simp [val_eq, ev_idem, hw]
    · simpa [val_eq, ev_idem, hw] using mem_box.1 (h y hy).1 i w hw, add_sub_cancel _ _⟩

theorem continuous_test (X : CMTypeData k p) (x : n → Af k) {m : ℕ} (hm : m ≠ 0) (e : n → (k →+* ℂ) → ℕ) :
    Continuous (X.test x m e) ∧ HasCompactSupport (X.test x m e) := by
  have c := (isClopen_box X.mixedᶜ x (Nat.cast_ne_zero.2 hm)).inter (isClopen_box X.mixed 0 one_ne_zero)
  refine ⟨c.continuous_indicator (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun σ _ =>
    ((continuous_padicEmb _ σ).comp (continuous_apply i)).pow _), .intro
    (isCompact_inter X.mixed x m (isCompact_box 0 1) c.1 fun y h => ⟨h.1, mem_box.2 fun i w _ => ?_⟩) fun _ h => indicator_of_notMem h _⟩
  by_cases hw : w ∈ X.mixed
  · simpa [val_eq, ev_idem, hw] using mem_box.1 h.2 i w hw
  · simp [val_eq, ev_idem, hw]

end ArtinSoluble.Z.K.Ad
