import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Nakayama

open MonoidAlgebra Submodule

theorem mem_of_isNilpotent {A : Type*} [Ring A] (B : AddSubmonoid A) (hB : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B)
    {J : Ideal A} (hJ : IsNilpotent J) (h : ∀ a, ∃ b ∈ B, a - b ∈ J * J) (a : A) : a ∈ B := by
  have step (n : ℕ) : ∀ a ∈ J ^ n, ∃ b ∈ B, a - b ∈ J ^ n * J := by
    induction n with
    | zero =>
      refine fun a _ => (h a).imp fun b hb => ⟨hb.1, Ideal.mul_mono_left ?_ hb.2⟩
      simp [Submodule.pow_zero]
    | succ n ih =>
      rw [Submodule.pow_succ]
      refine fun a ha => Submodule.mul_induction_on ha (fun x hx y hy => ?_) ?_
      · obtain ⟨b, hb, e⟩ := ih x hx
        obtain ⟨c, hc, e'⟩ := h y
        have hb' : b ∈ J ^ n := by
          simpa using sub_mem hx (Ideal.pow_le_pow_right n.le_succ ((Submodule.pow_succ J).ge e))
        refine ⟨_, hB b hb c hc, ?_⟩
        rw [show x * y - b * c = (x - b) * y + b * (y - c) by noncomm_ring]
        exact add_mem (Ideal.mul_mem_mul e hy) (mul_assoc (J ^ n) J J ▸ Ideal.mul_mem_mul hb' e')
      · rintro x y ⟨b, hb, e⟩ ⟨c, hc, e'⟩
        exact ⟨_, add_mem hb hc, add_sub_add_comm x y b c ▸ add_mem e e'⟩
  have key (n : ℕ) : ∃ b ∈ B, a - b ∈ J ^ n := by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp [Submodule.pow_zero]⟩
    | succ n ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨c, hc, e⟩ := step n _ e
      exact ⟨_, add_mem hb hc, by rwa [← sub_sub, Submodule.pow_succ]⟩
  obtain ⟨n, hn⟩ := hJ
  simpa [hn, sub_eq_zero] using key n

variable {p : ℕ} [Fact p.Prime] {k Δ κ ι R : Type} [Field k] [Group Δ] [Fintype κ] [CommRing R]

theorem mem_of_mapDomain_eq_zero {I : Ideal k[Δ]} (hI : ∀ x y, (of k Δ x - 1) * (of k Δ y - 1) ∈ I) {a : k[Δ]}
    (ha : mapDomainAlgHom k k Abelianization.of a = 0) : a ∈ I := by
  let q := (I.restrictScalars k).mkQ
  let f : Δ →* Multiplicative (k[Δ] ⧸ I.restrictScalars k) :=
    .mk' (fun x => .ofAdd (q (of k Δ x - 1))) fun x y => by
      rw [← ofAdd_add, ← map_add]
      refine congrArg _ ((Submodule.Quotient.eq _).2 ?_)
      rw [restrictScalars_mem, map_mul]
      convert hI x y using 1
      noncomm_ring
  have : (basis _ k).constr k (fun y => (Abelianization.lift f y).toAdd + q 1) ∘ₗ
      (mapDomainAlgHom k k Abelianization.of).toLinearMap = q := (basis Δ k).ext fun x => by
    rw [LinearMap.comp_apply, show (mapDomainAlgHom k k Abelianization.of).toLinearMap (basis Δ k x) =
      basis _ k (Abelianization.of x) by simp, Module.Basis.constr_basis]
    simp [f]
  have : q a = 0 := by rw [← this, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ha, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).1 this

variable [Finite Δ]

theorem sub_one_mem_jacobson [CharP k p] (hΔ : IsPGroup p Δ) (x : Δ) :
    of k Δ x - 1 ∈ Ring.jacobson k[Δ] := by
  let q := Ideal.Quotient.mkₐ k (Ring.jacobson k[Δ])
  suffices h : ∀ n, ∀ x ∈ Subgroup.upperCentralSeries Δ n, q (of k Δ x) = 1 by
    obtain ⟨n, hn⟩ := hΔ.isNilpotent.nilpotent
    exact Ideal.Quotient.eq.1 (h n x (hn.ge trivial))
  intro n
  induction n with
  | zero => exact fun x (hx : x = 1) => by rw [hx, map_one, map_one]
  | succ n ih =>
    intro x hx
    have hc (a) : Commute (q (of k Δ x)) (q a) := by
      induction a using MonoidAlgebra.induction_on with
      | of y =>
        have : q (of k Δ (x * y * x⁻¹ * y⁻¹)) = 1 := ih _ (Subgroup.mem_upperCentralSeries_succ_iff.1 hx y)
        rw [Commute, SemiconjBy, ← one_mul (q (of k Δ y) * _), ← this]
        simp only [← map_mul]
        group
      | add a b ha hb => exact map_add q a b ▸ ha.add_right hb
      | smul r a ha => exact map_smul q r a ▸ ha.smul_right r
    have : CharP k[Δ] p := charP_of_injective_algebraMap (algebraMap k _).injective p
    have hn : IsNilpotent (of k Δ x - 1) := (hΔ x).elim fun j hj => ⟨p ^ j, by
      rw [sub_pow_char_pow_of_commute _ _ (.one_right _), ← map_pow, hj, map_one, one_pow, sub_self]⟩
    replace hn := hn.map q
    rw [map_sub, map_one] at hn
    rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.jacobson_bot.trans (Ring.jacobson_quotient_jacobson k[Δ]),
      Ideal.mem_jacobson_iff]
    refine (Ideal.Quotient.mkₐ_surjective k _).forall.2 fun a => ?_
    obtain ⟨z, hz⟩ := (((hc a).sub_left (.one_left _)).symm.isNilpotent_mul_left hn).isUnit_add_one.exists_left_inv
    exact ⟨z, by rwa [Ideal.mem_bot, sub_eq_zero, mul_assoc, ← mul_add_one]⟩

theorem span_eq_top [CharP k p] (hΔ : IsPGroup p Δ) {M : ι → Matrix κ κ k[Δ]}
    (hM : ∀ i j, M i * M j ∈ span k (Set.range M))
    (h : span k (Set.range fun i => (M i).map (mapDomainAlgHom k k Abelianization.of)) = ⊤) :
    span k (Set.range M) = ⊤ := by
  classical
  have := IsArtinianRing.of_finite k (Matrix κ κ k[Δ])
  let J := (⊥ : Ideal (Matrix κ κ k[Δ])).jacobson
  have hJ (x : Δ) : Matrix.scalar κ (of k Δ x - 1) ∈ J := by
    have := Ideal.matrix_jacobson_le (n := κ) (⊥ : Ideal k[Δ])
    rw [Ideal.matrix_bot, Ideal.jacobson_bot] at this
    refine this fun i j => ?_
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    exacts [sub_one_mem_jacobson hΔ x, zero_mem _]
  refine eq_top_iff'.2 <| mem_of_isNilpotent (span k (Set.range M)).toAddSubmonoid (J := J)
    (mul_le.1 ((span_mul_span k _ _).trans_le (span_le.2 ?_))) IsArtinianRing.isNilpotent_jacobson_bot fun X => ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hM i j
  let f := ((mapDomainAlgHom k k (Abelianization.of (G := Δ))).mapMatrix (m := κ)).toLinearMap
  obtain ⟨Y, hY, e⟩ : f X ∈ (span k (Set.range M)).map f := by
    rw [map_span, ← Set.range_comp]
    exact h.ge trivial
  refine ⟨Y, hY, ?_⟩
  replace e : f (X - Y) = 0 := by rw [map_sub, e, sub_self]
  generalize X - Y = Z at e
  rw [Z.matrix_eq_sum_single]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [show Matrix.single i j (Z i j) = Matrix.single i j 1 * Matrix.scalar κ (Z i j) from
    Matrix.ext fun _ _ => by simp [Matrix.single_apply]]
  refine Ideal.mul_mem_left _ _ (mem_of_mapDomain_eq_zero (I := (J * J).comap (Matrix.scalar κ))
    (fun x y => ?_) congr($e i j))
  rw [Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_mul (hJ x) (hJ y)

theorem exists_smul_mem_span {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module k W]
    (φ : R →+* k) (b : Module.Basis κ R V) (b' : Module.Basis κ k W) {v : ι → V} {w : ι → W}
    (hw : ∀ i l, b'.repr (w i) l = φ (b.repr (v i) l)) (h : span k (Set.range w) = ⊤) :
    ∃ a, φ a ≠ 0 ∧ ∀ x : V, a • x ∈ span R (Set.range v) := by
  classical
  let c := Module.Basis.ofSpan h.ge
  choose i hi using fun l => Module.Basis.ofSpan_subset h.ge ⟨(c.indexEquiv b').symm l, rfl⟩
  refine ⟨(b.toMatrix (v ∘ i)).det, ?_, fun x => ?_⟩
  · convert (b'.isUnit_det (c.reindex (c.indexEquiv b'))).ne_zero
    rw [φ.map_det, b'.det_apply]
    exact congrArg _ (Matrix.ext fun l m => (hw _ _).symm.trans (by rw [hi, b'.toMatrix_apply, c.reindex_apply]))
  · have : (b.toMatrix (v ∘ i)).det • x = ∑ l, (b.toMatrix (v ∘ i)).cramer (b.repr x) l • v (i l) :=
      b.ext_elem fun l => by
        simpa [Matrix.mulVec, dotProduct, b.toMatrix_apply, mul_comm] using
          (congrFun ((b.toMatrix (v ∘ i)).mulVec_cramer (b.repr x)) l).symm
    exact this ▸ sum_mem fun l _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)

theorem exists_conductor (hΔ : IsPGroup p Δ) {M : ι → Matrix κ κ R[Δ]} {s : R}
    (hM : ∀ i j, ∃ (a : R) (l : ι), M i * M j = a • M l)
    (h : ∀ (k : Type) [Field k] [CharP k p] (φ : R →+* k), φ s ≠ 0 → span k (Set.range fun i =>
      ((M i).map (mapDomainAlgHom R R Abelianization.of)).map (mapRingHom _ φ)) = ⊤) :
    ∃ (n : ℕ) (b : R), ∀ X, (s ^ n + b * p) • X ∈ span R (Set.range M) := by
  classical
  have := Fintype.ofFinite Δ
  obtain ⟨n, hn⟩ : s ∈ (Ideal.span {(p : R)} ⊔ (span R (Set.range M)).colon .univ).radical := by
    rw [Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.2 fun q ⟨hle, _⟩ => by_contra fun hs => ?_
    obtain ⟨k, _, φ, hφ⟩ : ∃ (k : Type) (_ : Field k) (φ : R →+* k), ∀ a, φ a = 0 ↔ a ∈ q :=
      ⟨q.ResidueField, _, _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
    have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2
      (map_natCast φ p ▸ (hφ _).2 (hle (mem_sup_left (Ideal.subset_span rfl))))
    have hspan : span k (Set.range fun i => (M i).map (mapRingHom _ φ)) = ⊤ := by
      refine span_eq_top hΔ (fun i j => ?_) ?_
      · obtain ⟨a, l, e⟩ := hM i j
        rw [← Matrix.map_mul, e, show (a • M l).map (mapRingHom _ φ) = φ a • (M l).map (mapRingHom _ φ) by
          ext; simp]
        exact smul_mem _ _ (subset_span ⟨l, rfl⟩)
      · convert h k φ (mt (hφ s).1 hs) using 4 with i
        exact Matrix.ext fun l m => congr($(mapRingHom_comp_mapDomainRingHom φ Abelianization.of) (M i l m)).symm
    obtain ⟨a, ha, hX⟩ := exists_smul_mem_span φ ((basis Δ R).matrix κ κ) ((basis Δ k).matrix κ κ) (v := M)
      (fun i l => by simp [Module.Basis.matrix, basis]) hspan
    exact ha ((hφ a).2 (hle (mem_sup_right (mem_colon.2 fun X _ => hX X))))
  obtain ⟨b, a, ha, e⟩ := Ideal.mem_span_singleton_sup.1 hn
  exact ⟨n, -b, fun X => (by linear_combination e : a = s ^ n + -b * p) ▸ mem_colon.1 ha X trivial⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Nakayama
