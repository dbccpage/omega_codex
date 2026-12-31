import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation

noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real
namespace ArtinSoluble.Z.K.Ad
variable {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] {w : Pl k} {P : Set (Pl k)}
variable {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {L L' : Submodule ℤ (n × X.Φ → ℂ)}
open scoped ComplexOrder
open ComplexEmbedding (conjugate)

theorem trace_eq (x : k) : (Algebra.trace ℚ k x : ℝ) = 2 * ∑ σ ∈ X.Φ, (σ x).re := by
  classical
  have a := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x))
  have b : ∑ σ ∈ X.Φᶜ, (σ x).re = ∑ σ ∈ X.Φ, (σ x).re :=
    Finset.sum_bijective _ (ComplexEmbedding.involutive_conjugate k).bijective (by simp [X.type]) (by simp)
  rw [← Function.Bijective.sum_comp (e := fun σ : k →+* ℂ => σ.toRatAlgHom) ⟨fun _ _ e => congrArg AlgHom.toRingHom e, fun σ => ⟨σ, rfl⟩⟩,
    Complex.re_sum, ← X.Φ.sum_add_sum_compl] at a
  simpa [two_mul, b] using a

theorem finrank_eq : Module.finrank ℚ k = 2 * X.Φ.card := by
  have := trace_eq X (algebraMap ℚ k 1)
  rw [Algebra.trace_algebraMap] at this
  exact Nat.cast_injective (R := ℝ) (by simpa using this)

theorem emb_injective : Function.Injective (emb X.Φ (n := n)) := fun x y e => by
  obtain ⟨σ, h⟩ := Finset.card_pos.1 (Nat.pos_of_mul_pos_left (finrank_eq X ▸ Module.finrank_pos : 0 < 2 * X.Φ.card))
  exact funext fun i => σ.injective (congrFun e (i, ⟨σ, h⟩))

theorem mem_std {x : n → k} : emb X.Φ x ∈ stdLat X.Φ n ↔ diag x ∈ box univ 0 1 := by
  rw [mem_box_one]
  refine ⟨fun ⟨a, e⟩ i => ?_, fun h => ?_⟩
  · obtain rfl := emb_injective X e; exact alg_mem (a i)
  · choose a e using fun i => of_alg_mem (h i)
    exact ⟨a, congrArg (emb X.Φ) (funext e)⟩

theorem isLat_std : IsLat (stdLat X.Φ n) := by
  have d : DiscreteTopology (stdLat X.Φ n) := DiscreteTopology.of_forall_le_norm one_pos <| by
    rintro ⟨_, a, rfl⟩ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (show a ≠ 0 by rintro rfl; exact ne (Subtype.ext (map_zero _)))
    obtain ⟨σ, le⟩ := exists_conjugate_one_le_norm hi
    have l := fun σ h => norm_le_pi_norm (emb X.Φ fun i => (a i : k)) (i, ⟨σ, h⟩)
    by_cases h : σ ∈ X.Φ
    exacts [le.trans (l σ h), le.trans ((Complex.norm_conj _).symm.trans_le (l _ ((X.type σ).2 h)))]
  refine ⟨d, Submodule.eq_top_of_finrank_eq ((Real.finrank_eq_int_finrank_of_discrete (by rwa [Submodule.span_eq])).trans ?_)⟩
  rw [Set.finrank, Submodule.span_eq]
  refine (LinearMap.finrank_range_of_inj (f := ((emb X.Φ).comp ((algebraMap (𝓞 k) k).toAddMonoidHom.compLeft n)).toIntLinearMap)
    ((emb_injective X).comp RingOfIntegers.coe_injective.comp_left)).trans ?_
  simp [Module.finrank_pi_fintype, RingOfIntegers.rank, finrank_eq X]; ring

theorem tors_eq (h : ∀ z ∈ L, z ∈ X.M n) {U} (hU : U ∈ 𝓝 0) (f : (n → k) →+ n → Af k) (l : ∀ x, f x ∈ U → emb X.Φ x ∈ L) :
    tors L = X.M n := by
  refine subset_antisymm (fun z ⟨m, m0, hz⟩ => (h _ hz).elim fun x e => ⟨(m : ℚ)⁻¹ • x, ?_⟩) (range_subset_iff.2 fun x =>
    (absorb (isCompact_singleton (x := f x)) hU).imp fun m h => ⟨h.1, map_nsmul (emb X.Φ) m x ▸ l _ (map_nsmul f m x ▸ h.2 _ rfl)⟩)
  rw [map_rat_smul, e, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]

theorem box_one_mem : box univ (0 : n → Af k) 1 ∈ 𝓝 0 := (isClopen_box _ _ one_ne_zero).2.mem_nhds (mem_box_self _ _)

theorem isLevel_std : X.IsLevel (stdLat X.Φ n) :=
  ⟨isLat_std X, tors_eq X (fun _ ⟨_, e⟩ => ⟨_, e⟩) box_one_mem diag fun _ => (mem_std X).2, fun a x => by
    simp only [mem_std, mem_box_one, diag_apply, Pi.smul_apply, smul_eq_mul, map_mul]; exact fun h i => mul_mem (alg_mem a) (h i)⟩

theorem exists_smul_le (h : IsLat L) (e : tors L = tors L') : ∃ m : ℕ, m ≠ 0 ∧ ∀ z ∈ L, m • z ∈ L' := by
  have := h.discrete
  obtain ⟨s, rfl⟩ : L.FG := Module.Finite.iff_fg.1 inferInstance
  choose! m m0 hm using fun z (hz : z ∈ s) => (e.le ⟨1, one_ne_zero, by simpa using Submodule.subset_span hz⟩ : z ∈ tors L')
  refine ⟨_, Finset.prod_ne_zero_iff.2 m0, (Submodule.span_le (p := L'.comap ((∏ z ∈ s, m z) • .id))).2 fun z hz => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem m hz
  rw [e, mul_nsmul]; exact nsmul_mem (S := L') (hm z hz) c

theorem exists_im_pos : ∃ y : 𝓞 k, ∀ σ ∈ X.Φ, 0 < (σ y).im := by
  obtain ⟨_, s⟩ := isLat_std X (n := Unit)
  have : IsZLattice ℝ (stdLat X.Φ Unit) := ⟨s⟩
  let b := (Module.Free.chooseBasis ℤ (stdLat X.Φ Unit)).ofZLatticeBasis ℝ
  let z : Unit × X.Φ → ℂ := fun _ => ⟨0, ∑ i, ‖b i‖ + 1⟩
  obtain ⟨y, e⟩ := (Module.Basis.ofZLatticeBasis_span ..).le (ZSpan.floor b z).2
  refine ⟨y (), fun σ h => ?_⟩
  have := (Complex.im_le_norm _).trans ((norm_le_pi_norm _ ((), ⟨σ, h⟩)).trans (ZSpan.norm_fract_le b z))
  rw [ZSpan.fract, ← e] at this
  change ∑ i, ‖b i‖ + 1 - (σ (y ())).im ≤ _ at this
  linarith

theorem exists_pol (hl : IsLat L) (hL : tors L = X.M n) : ∃ H, IsPol L H := by
  classical
  obtain ⟨y, hy⟩ := exists_im_pos X
  obtain ⟨m, m0, h⟩ := exists_smul_le X hl (hL.trans (isLevel_std X).tors.symm)
  have := X.isCM
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 k → 𝓞 k, ∀ (σ : k →+* ℂ) a, σ (algebraMap _ k (c a)) = star (σ (algebraMap _ k a)) :=
    ⟨IsCMField.ringOfIntegersComplexConj k, fun σ a => IsCMField.complexEmbedding_complexConj k σ a⟩
  refine ⟨diagonal fun a => ((8 * m * m * (a.2.1 y).im : ℝ) : ℂ), hl,
    .diagonal fun a => Complex.zero_lt_real.2 (mul_pos (by positivity) (hy _ a.2.2)), fun a ha b hb => ?_⟩
  obtain ⟨u, eu⟩ := h a ha
  obtain ⟨v, ev⟩ := h b hb
  refine ⟨∑ i, Algebra.trace ℤ _ ((c y - y) * u i * c (v i)), ?_⟩
  rw [herm, dotProduct, Complex.im_sum, Fintype.sum_prod_type, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_intCast, Algebra.coe_trace_int, trace_eq X, ← X.Φ.sum_coe_sort, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have eu : σ.1 (algebraMap _ k (u i)) = m • a (i, σ) := congrFun eu (i, σ)
  have ev : σ.1 (algebraMap _ k (v i)) = m • b (i, σ) := congrFun ev (i, σ)
  simp [mulVec_diagonal, RingOfIntegers.val, hc, eu, ev]; ring

theorem co_eq (x : n → k) : X.co x = X.b⁻¹ • diag x := rfl

theorem co_smul (a : 𝓞 k) (x : n → k) : X.co ((a : k) • x) = a • X.co x := funext fun i =>
  (congrArg (X.b⁻¹.val * ·) ((algebraMap k _).map_mul a (x i))).trans (mul_left_comm ..)

theorem exists_smul_mem {U : Set (n → Af k)} (hU : U ∈ 𝓝 0) {u : n → Af k} (h : ∀ i, ev w (u i) = 0) : ∃ a ∉ w.asIdeal, a • u ∈ U := by
  obtain ⟨m, m0, s⟩ := (hasBasis_box 0).mem_iff.1 hU
  refine (away (w := w) (x := fun i => algebraMap k _ (m : k)⁻¹ * u i) (by simp [val_eq, h])).imp fun a h =>
    ⟨h.1, s ((mem_box_univ (Nat.cast_ne_zero.2 m0)).2 fun i => ?_)⟩
  rw [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq, mul_left_comm]; exact h.2 i

theorem local_iff (S : Submodule (𝓞 k) (n → Af k)) (ho : IsOpen (S : Set (n → Af k))) (P : Set (Pl k)) (y) :
    (∀ w ∉ P, ∃ a ∉ w.asIdeal, a • y ∈ S) ↔ ∃ z ∈ S, y - z ∈ zeroAt Pᶜ := by
  have key : ∀ {w : Pl k} {y z : n → Af k}, (∃ a ∉ w.asIdeal, a • z ∈ S) → (∀ i, ev w ((y - z) i) = 0) → ∃ a ∉ w.asIdeal, a • y ∈ S := by
    rintro w y z ⟨a, ha, m⟩ h
    obtain ⟨b, hb, l⟩ := exists_smul_mem (ho.mem_nhds S.zero_mem) h
    exact ⟨a * b, w.isPrime.mul_notMem ha hb, by convert add_mem (S.smul_mem b m) (S.smul_mem a l) using 1; module⟩
  refine ⟨fun h => ⟨idem Pᶜ • y, of_local S fun w => ?_, fun i w (hw : w ∉ P) => show ev w ((y - idem Pᶜ • y) i) = 0 by simp [ev_idem, hw]⟩,
    fun ⟨z, m, h⟩ w hw => key ⟨1, w.isPrime.one_notMem, S.smul_mem _ m⟩ (h · w hw)⟩
  by_cases hw : w ∈ P
  exacts [exists_smul_mem (ho.mem_nhds S.zero_mem) (by simp [ev_idem, hw]), key (h w hw) (by simp [ev_idem, hw])]

theorem exists_level (S : Submodule (𝓞 k) (n → Af k)) (hc : IsCompact (S : Set (n → Af k)))
    (ho : IsOpen (S : Set (n → Af k))) : ∃ L, X.IsLevel L ∧ (∀ x, emb X.Φ x ∈ L ↔ X.co x ∈ S) ∧
      ∀ x, X.IsConn L x ↔ ∃ z ∈ S, X.co x - z ∈ zeroAt X.connᶜ := by
  obtain ⟨L, r, mem⟩ : ∃ L : Submodule ℤ (n × X.Φ → ℂ), (∀ z ∈ L, z ∈ X.M n) ∧ ∀ x, emb X.Φ x ∈ L ↔ X.co x ∈ S :=
    ⟨((S.toAddSubgroup.comap X.co).map (emb X.Φ)).toIntSubmodule, fun _ ⟨x, h⟩ => ⟨x, h.2⟩, fun _ => (emb_injective X).mem_set_image⟩
  have nh := ho.mem_nhds S.zero_mem
  refine ⟨L, ⟨⟨?_, ?_⟩, tors_eq X r nh X.co fun x => (mem x).2, fun a x => ?_⟩, mem, fun x => ?_⟩
  · obtain ⟨m, m0, h⟩ := absorb (hc.image (continuous_const_smul X.b)) box_one_mem
    have s : ∀ z ∈ L, m • z ∈ stdLat X.Φ n := fun z hz => by
      obtain ⟨x, rfl⟩ := r z hz
      rw [← map_nsmul, mem_std, map_nsmul]; exact h _ ⟨_, (mem x).1 hz, smul_inv_smul X.b (diag x)⟩
    have := (isLat_std X (n := n)).discrete
    exact .of_continuous_injective (β := stdLat X.Φ n) ((continuous_nsmul m).subtype_map s) (Subtype.map_injective _ (smul_right_injective _ m0))
  · obtain ⟨m, m0, h⟩ := absorb ((isCompact_box 0 1).image (continuous_const_smul X.b⁻¹)) nh
    refine top_unique ((isLat_std X).span.ge.trans (Submodule.span_le.2 fun z hz =>
      (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 m0)).1 (Submodule.subset_span (?_ : _ ∈ L))))
    obtain ⟨x, rfl⟩ : z ∈ X.M n := hz.elim fun _ e => ⟨_, e⟩
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, mem, map_nsmul]; exact h _ ⟨_, (mem_std X).1 hz, rfl⟩
  · rw [mem, mem, co_smul]; exact S.smul_mem a
  · simp only [CMTypeData.IsConn, mem, co_smul]; exact local_iff S ho _ _

theorem lat_mem_nhds (hL : tors L = X.M n) : {x | emb X.Φ x ∈ L} ∈ (𝓝 0).comap (X.co (n := n)) := by
  obtain ⟨m, m0, h⟩ := exists_smul_le X (isLat_std X) ((isLevel_std X).tors.trans hL.symm)
  refine ⟨_, mem_map.1 ((continuous_const_smul X.b).tendsto' 0 0 (smul_zero _) ((hasBasis_box 0).mem_of_mem m0)), fun x hx => ?_⟩
  rw [mem_preimage, mem_preimage, co_eq, smul_inv_smul, mem_box_univ (Nat.cast_ne_zero.2 m0)] at hx
  rw [mem_setOf, show x = m • fun i => (m : k)⁻¹ * x i from funext fun i => by simp [m0], map_nsmul]
  exact h _ ((mem_std X).2 (mem_box_one.2 (by simpa using hx)))

end ArtinSoluble.Z.K.Ad
