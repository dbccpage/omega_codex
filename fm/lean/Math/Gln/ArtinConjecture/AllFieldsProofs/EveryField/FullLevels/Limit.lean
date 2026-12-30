import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal

section Lim

variable {R : Type} [CommRing R]

def lim_π (I : Ideal R) (n : ℕ) : Mat n R →ₐ[R] Mat n (R ⧸ I) := (Ideal.Quotient.mkₐ R I).mapMatrix

theorem lim_π_apply {I : Ideal R} {n : ℕ} (a : Mat n R) (i k : Fin (n + 1)) :
    lim_π I n a i k = Ideal.Quotient.mk I (a i k) := rfl

theorem lim_π_eq_iff {I : Ideal R} {n : ℕ} {a b : Mat n R} :
    lim_π I n a = lim_π I n b ↔ ∀ i k, a i k - b i k ∈ I := by
  simp [← Matrix.ext_iff, lim_π_apply, Ideal.Quotient.eq]

theorem lim_π_transpose {I : Ideal R} {n : ℕ} (a : Mat n R) : lim_π I n a.transpose = (lim_π I n a).transpose := rfl

theorem lim_π_eq_zero_iff {I : Ideal R} {n : ℕ} {a : Mat n R} :
    lim_π I n a = 0 ↔ a ∈ I • (⊤ : Submodule R (Mat n R)) := by
  constructor
  · intro h
    have h' : ∀ i k, a i k ∈ I := fun i k => by
      have := lim_π_eq_iff.1 (h.trans (map_zero (lim_π I n)).symm) i k
      simpa using this
    rw [Matrix.matrix_eq_sum_single a]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
    have e : Matrix.single i k (a i k) = a i k • Matrix.single i k (1 : R) := by simp [Matrix.smul_single]
    rw [e]; exact Submodule.smul_mem_smul (h' i k) Submodule.mem_top
  · intro h
    induction h using Submodule.smul_induction_on' with
    | smul r hr m hm =>
      ext i k; simp [lim_π_apply, Ideal.Quotient.eq_zero_iff_mem.2 hr]
    | add x hx y hy hx' hy' => rw [map_add, hx', hy', add_zero]

theorem lim_π_eq_iff_sub {I : Ideal R} {n : ℕ} {a b : Mat n R} :
    lim_π I n a = lim_π I n b ↔ a - b ∈ I • (⊤ : Submodule R (Mat n R)) := by
  rw [← lim_π_eq_zero_iff, map_sub, sub_eq_zero]

theorem lim_π_mono {I I' : Ideal R} (h : I ≤ I') {n : ℕ} {a b : Mat n R} (e : lim_π I n a = lim_π I n b) :
    lim_π I' n a = lim_π I' n b := lim_π_eq_iff.2 fun i k => h (lim_π_eq_iff.1 e i k)

theorem lim_π_inv {I : Ideal R} [IsLocalRing R] (hI : I ≤ IsLocalRing.maximalIdeal R) {n : ℕ} (a : Mat n R) :
    lim_π I n a⁻¹ = (lim_π I n a)⁻¹ := by
  have hinv : Ideal.Quotient.mk I (Ring.inverse a.det) = Ring.inverse (Ideal.Quotient.mk I a.det) := by
    by_cases h : IsUnit a.det
    · obtain ⟨u, e⟩ := h
      rw [← e, Ring.inverse_unit]
      exact (Ring.inverse_unit (Units.map (Ideal.Quotient.mk I).toMonoidHom u)).symm
    · rw [Ring.inverse_non_unit _ h, map_zero, Ring.inverse_non_unit]
      intro h'
      apply h
      by_contra h
      obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.1 h'
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at ht
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2
        (by simpa using Submodule.sub_mem _ (Ideal.mul_mem_right t _ ((IsLocalRing.mem_maximalIdeal _).2 h)) (hI ht)))
  have hd : (lim_π I n a).det = Ideal.Quotient.mk I a.det := ((Ideal.Quotient.mk I).map_det a).symm
  have hadj : (lim_π I n a).adjugate = lim_π I n a.adjugate := ((Ideal.Quotient.mk I).map_adjugate a).symm
  rw [Matrix.inv_def, Matrix.inv_def, hd, hadj, ← hinv]
  ext i k
  simp [lim_π_apply, Matrix.smul_apply]

theorem lim_π_smul_adjoin {I c : Ideal R} {n : ℕ} {a b : Mat n R} (h : lim_π I n a = lim_π I n b) {e : Mat n R}
    (he : e ∈ c • (Algebra.adjoin R {a}).toSubmodule) :
    ∃ f ∈ c • (Algebra.adjoin R {b}).toSubmodule, lim_π I n f = lim_π I n e := by
  have key : ∀ y : Mat n R, (c • (Algebra.adjoin R {y}).toSubmodule).map (lim_π I n).toLinearMap =
      c • (Algebra.adjoin R {lim_π I n y}).toSubmodule := fun y => by
    rw [Submodule.map_smul'', ← Subalgebra.map_toSubmodule, AlgHom.map_adjoin, Set.image_singleton]
  have : lim_π I n e ∈ (c • (Algebra.adjoin R {b}).toSubmodule).map (lim_π I n).toLinearMap := by
    rw [key, ← h, ← key]; exact Submodule.mem_map_of_mem he
  obtain ⟨f, hf, hfe⟩ := Submodule.mem_map.1 this
  exact ⟨f, hf, hfe⟩

theorem lim_cong_π {I : Ideal R} {n : ℕ} {J : Submodule R (Mat n R)} (hJ : J ≤ I • ⊤) {a b : Mat n R}
    (h : Cong J a b) : lim_π I n a = lim_π I n b := by
  obtain ⟨e, he, rfl⟩ := h
  rw [map_mul, map_add, map_one, lim_π_eq_zero_iff.2 (hJ he), add_zero, one_mul]

theorem lim_cong_bot {n : ℕ} {a b : Mat n R} (h : a = b) : Cong (⊥ : Submodule R (Mat n R)) a b :=
  ⟨0, Submodule.zero_mem _, by simp [h]⟩

variable [IsLocalRing R]

theorem lim_res_iff {n : ℕ} {y : Mat n R} : IsResiduallyTrivial y ↔ lim_π (IsLocalRing.maximalIdeal R) n y = 1 := by
  rw [← map_one (lim_π (IsLocalRing.maximalIdeal R) n), lim_π_eq_iff]
  simp [IsResiduallyTrivial, Matrix.sub_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem lim_res_isUnit {n : ℕ} {y : Mat n R} (h : IsResiduallyTrivial y) : IsUnit y.det := by
  by_contra h'
  have hd : (lim_π (IsLocalRing.maximalIdeal R) n y).det = Ideal.Quotient.mk _ y.det :=
    ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).map_det y).symm
  rw [lim_res_iff.1 h, Matrix.det_one, Ideal.Quotient.eq_zero_iff_mem.2 ((IsLocalRing.mem_maximalIdeal _).2 h')] at hd
  have : (1 : R) ∈ IsLocalRing.maximalIdeal R := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one]; exact hd)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem lim_closed [IsNoetherianRing R] {n : ℕ} (N : Submodule R (Mat n R)) {a : Mat n R}
    (h : ∀ i : ℕ, ∃ b ∈ N, lim_π (IsLocalRing.maximalIdeal R ^ i) n b = lim_π (IsLocalRing.maximalIdeal R ^ i) n a) :
    a ∈ N := by
  have h0 : N.mkQ a ∈ (⨅ i : ℕ, IsLocalRing.maximalIdeal R ^ i • ⊤ : Submodule R (Mat n R ⧸ N)) := by
    refine Submodule.mem_iInf _ |>.2 fun i => ?_
    obtain ⟨b, hb, e⟩ := h i
    have h1 := Submodule.mem_map_of_mem (f := N.mkQ) (lim_π_eq_iff_sub.1 e.symm)
    rw [map_sub, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
      (Submodule.Quotient.mk_eq_zero N).2 hb |> fun e : N.mkQ b = 0 => e, sub_zero] at h1
    exact h1
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at h0
  exact (Submodule.Quotient.mk_eq_zero N).1 h0

theorem lim_eq [IsNoetherianRing R] {n : ℕ} {a b : Mat n R}
    (h : ∀ i : ℕ, lim_π (IsLocalRing.maximalIdeal R ^ i) n a = lim_π (IsLocalRing.maximalIdeal R ^ i) n b) : a = b :=
  sub_eq_zero.1 ((Submodule.mem_bot R).1 (lim_closed ⊥ fun i => ⟨0, Submodule.zero_mem _, by simp [h i]⟩))

theorem lim_exists [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {n : ℕ} (f : ℕ → Mat n R)
    (h : ∀ i, lim_π (IsLocalRing.maximalIdeal R ^ i) n (f (i + 1)) = lim_π (IsLocalRing.maximalIdeal R ^ i) n (f i)) :
    ∃ a, ∀ i, lim_π (IsLocalRing.maximalIdeal R ^ i) n a = lim_π (IsLocalRing.maximalIdeal R ^ i) n (f i) := by
  have h' : ∀ {m k}, m ≤ k → lim_π (IsLocalRing.maximalIdeal R ^ m) n (f k) = lim_π (IsLocalRing.maximalIdeal R ^ m) n (f m) := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => rfl
    | succ k hmk ih => exact (lim_π_mono (Ideal.pow_le_pow_right hmk) (h k)).trans ih
  have : ∀ r c, ∃ L : R, ∀ i : ℕ, f i r c ≡ L [SMOD (IsLocalRing.maximalIdeal R ^ i • ⊤ : Submodule R R)] := by
    intro r c
    refine IsPrecomplete.prec (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal R) R) (f := fun i => f i r c) ?_
    intro m k hmk
    rw [SModEq.sub_mem]
    simpa using lim_π_eq_iff.1 (h' hmk).symm r c
  choose L hL using this
  refine ⟨Matrix.of L, fun i => (lim_π_eq_iff.2 fun r c => ?_).symm⟩
  have := hL r c i
  rw [SModEq.sub_mem] at this
  simpa using this

variable {n : ℕ} (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R)

omit [IsLocalRing R] in
theorem lim_mul_mem {a b : Mat n R} (ha : a ∈ 𝔟 • 𝒜.toSubmodule) (hb : b ∈ 𝔟 • 𝒜.toSubmodule) :
    a * b ∈ 𝔟 • 𝒜.toSubmodule := by
  induction ha using Submodule.smul_induction_on' with
  | smul r hr m hm =>
    rw [smul_mul_assoc]
    refine Submodule.smul_mem_smul hr ?_
    have hb' : b ∈ 𝒜.toSubmodule := (Submodule.smul_le_right : 𝔟 • 𝒜.toSubmodule ≤ 𝒜.toSubmodule) hb
    exact 𝒜.mul_mem hm hb'
  | add x hx y hy hx' hy' => rw [add_mul]; exact Submodule.add_mem _ hx' hy'

omit [IsLocalRing R] in
theorem lim_cong_trans {a b c : Mat n R} (h₁ : Cong (𝔟 • 𝒜.toSubmodule) a b) (h₂ : Cong (𝔟 • 𝒜.toSubmodule) b c) :
    Cong (𝔟 • 𝒜.toSubmodule) a c := by
  obtain ⟨e, he, rfl⟩ := h₁
  obtain ⟨f, hf, rfl⟩ := h₂
  exact ⟨e + f + e * f, Submodule.add_mem _ (Submodule.add_mem _ he hf) (lim_mul_mem 𝒜 𝔟 he hf), by noncomm_ring⟩

end Lim

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}
theorem exists_limit {Z : Set (Place p)} {R : Type} [CommRing R] [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R)
    (𝔠 : Place p → Ideal R) (h𝔠 : ∀ w, 𝔟 ≤ 𝔠 w) (c : 𝔾 p → Mat n R) {σ : Type} [Finite σ] (v : σ → Place p)
    (x : ℕ → 𝔾 p → Mat n R) (e : ℕ → σ → Mat n R)
    (hx : ∀ i, IsOrdSol D Z 𝒜 (IsLocalRing.maximalIdeal R) 𝔠 ((IsLocalRing.maximalIdeal R ^ i * 𝔟) • 𝒜.toSubmodule)
      ((IsLocalRing.maximalIdeal R ^ i * 𝔟) • 𝒜.toSubmodule) c (x i) v (e i))
    (hstep : ∀ i, ∀ g ∈ D.k, Cong ((IsLocalRing.maximalIdeal R ^ i * 𝔟) • 𝒜.toSubmodule) (x (i + 1) g) (x i g))
    (he : ∀ i j, e (i + 1) j - e i j ∈ (IsLocalRing.maximalIdeal R ^ i * 𝔟) • 𝒜.toSubmodule)
    (he₀ : ∀ j, e 0 j ∈ 𝔟 • 𝒜.toSubmodule) :
    ∃ (x' : 𝔾 p → Mat n R) (e' : σ → Mat n R), IsPar D Z 𝔠 ⊥ x' ∧
      (∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (x' g) (x 0 g)) ∧ (∀ j, e' j ∈ 𝔟 • 𝒜.toSubmodule) ∧
      (∀ j, ∀ g ∈ (v j).D, g ∈ D.k → x' g * (1 + e' j) = (1 + e' j) * c g) ∧
      ∀ j, ∀ g ∈ (complexConjugation p • v j).D, g ∈ D.k → x' g * ((1 + e' j).transpose)⁻¹ = ((1 + e' j).transpose)⁻¹ * c g := by
  set A := 𝔟 • 𝒜.toSubmodule with hA
  have hJt : ∀ i, (IsLocalRing.maximalIdeal R ^ i * 𝔟) • 𝒜.toSubmodule ≤ IsLocalRing.maximalIdeal R ^ i • (⊤ : Submodule R (Mat n R)) := fun i =>
    Submodule.smul_mono Ideal.mul_le_left le_top
  have hJA : ∀ i, (IsLocalRing.maximalIdeal R ^ i * 𝔟) • 𝒜.toSubmodule ≤ A := fun i => Submodule.smul_mono Ideal.mul_le_right le_rfl
  have hlim : ∀ g, ∃ a, g ∈ D.k → ∀ i, lim_π (IsLocalRing.maximalIdeal R ^ i) n a = lim_π (IsLocalRing.maximalIdeal R ^ i) n (x i g) := fun g => by
    by_cases hg : g ∈ D.k
    · obtain ⟨a, ha⟩ := lim_exists (fun i => x i g) fun i => lim_cong_π (hJt i) (hstep i g hg)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose x' hx' using hlim
  have helim : ∀ j, ∃ a, ∀ i, lim_π (IsLocalRing.maximalIdeal R ^ i) n a = lim_π (IsLocalRing.maximalIdeal R ^ i) n (e i j) := fun j =>
    lim_exists (fun i => e i j) fun i => lim_π_eq_iff_sub.2 (hJt i (he i j))
  choose e' he' using helim
  have hc : complexConjugation p * complexConjugation p = 1 := complexConjugation_sq₂
  have hconj : ∀ g ∈ D.k, complexConjugation p * g * complexConjugation p ∈ D.k := fun g hg => by
    have := D.galois_k.conj_mem (complexConjugation p) D.c_mem g hg
    rwa [inv_eq_of_mul_eq_one_right hc] at this
  have res1 : ∀ g ∈ D.k, IsResiduallyTrivial (x' g) := fun g hg => lim_res_iff.2 <| by
    have := hx' g hg 1
    rw [pow_one] at this
    rw [this]; exact lim_res_iff.1 ((hx 1).res g hg)
  have hbase : ∀ g ∈ D.k, ∀ i, Cong A (x i g) (x 0 g) := fun g hg i => by
    induction i with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ i ih =>
      obtain ⟨d, hd, hde⟩ := hstep i g hg
      exact lim_cong_trans 𝒜 𝔟 ⟨d, hJA i hd, hde⟩ ih
  have hebase : ∀ j i, e i j ∈ A := fun j i => by
    induction i with
    | zero => exact he₀ j
    | succ i ih => simpa using Submodule.add_mem _ (hJA i (he i j)) ih
  refine ⟨x', e', ⟨?_, res1, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun k t => ?_⟩
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    obtain ⟨N, -, -, hN⟩ := (hx k).cont
    have hev := hN k t
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hev
    filter_upwards [hev] with t' ht'
    rw [← lim_π_eq_iff_sub, hx' _ t'.2 k, hx' _ t.2 k, lim_π_eq_iff_sub]
    exact Submodule.smul_mono le_rfl le_top ht'
  · intro g hg h hh
    refine lim_cong_bot (lim_eq fun i => ?_)
    rw [map_mul, hx' _ (mul_mem hg hh) i, hx' g hg i, hx' h hh i, ← map_mul]
    exact lim_cong_π (hJt i) ((hx i).mul g hg h hh)
  · intro g hg
    refine lim_cong_bot (lim_eq fun i => ?_)
    rw [map_mul, lim_π_transpose, hx' _ (hconj g hg) i, hx' g hg i, ← lim_π_transpose, ← map_mul]
    exact lim_cong_π (hJt i) ((hx i).pol g hg)
  · intro w hw g hg hgk
    refine lim_cong_bot (lim_eq fun i => ?_)
    rw [hx' g hgk i]
    exact lim_cong_π (hJt i) ((hx i).unr w hw g hg hgk)
  · intro q hq hk
    have hτ : q.τ ∈ D.k := hk.isTau.1.2
    have hφ : q.φ ∈ D.k := hk.isFrob.1
    refine ⟨x' q.τ - 1, lim_closed _ fun i => ?_, lim_cong_bot (by abel)⟩
    obtain ⟨a, ha, hae⟩ := (hx i).chart q hq hk
    obtain ⟨f, hf, hfe⟩ := lim_π_smul_adjoin (hx' q.φ hφ i).symm ha
    refine ⟨f, hf, ?_⟩
    rw [hfe, map_sub, hx' q.τ hτ i, lim_cong_π (hJt i) hae, map_add, add_sub_cancel_left]
  · intro g hg
    have hu := lim_res_isUnit ((hx 0).res g hg)
    refine ⟨x' g * (x 0 g)⁻¹ - 1, lim_closed _ fun i => ?_, ?_⟩
    · obtain ⟨d, hd, hde⟩ := hbase g hg i
      refine ⟨d, hd, ?_⟩
      rw [map_sub, map_mul, hx' g hg i, ← map_mul, ← map_sub, hde, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
        Matrix.mul_one, add_sub_cancel_left]
    · rw [add_sub_cancel, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  · exact fun j => lim_closed _ fun i => ⟨e i j, hebase j i, (he' j i).symm⟩
  · intro j g hg hgk
    refine lim_eq fun i => ?_
    simp only [map_mul, map_add, map_one, hx' g hgk i, he' j i]
    simpa only [map_mul, map_add, map_one] using lim_cong_π (hJt i) ((hx i).frame j g hg hgk)
  · intro j g hg hgk
    refine lim_eq fun i => ?_
    refine lim_π_mono (I := IsLocalRing.maximalIdeal R ^ (i + 1)) (Ideal.pow_le_pow_right (Nat.le_succ i)) ?_
    have hI : IsLocalRing.maximalIdeal R ^ (i + 1) ≤ IsLocalRing.maximalIdeal R := Ideal.pow_le_self (Nat.succ_ne_zero i)
    simp only [map_mul, lim_π_inv hI, lim_π_transpose, map_add, map_one, hx' g hgk (i + 1), he' j (i + 1)]
    simpa only [map_mul, lim_π_inv hI, lim_π_transpose, map_add, map_one] using
      lim_cong_π (hJt (i + 1)) ((hx (i + 1)).frame' j g hg hgk)

end ArtinAllFieldsProofs.EventuallyFullOrder
