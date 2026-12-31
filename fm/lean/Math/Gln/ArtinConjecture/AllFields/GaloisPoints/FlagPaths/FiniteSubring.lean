import Gln.ArtinConjecture.AllFields.GaloisPoints.FlagPaths.PointLift
noncomputable section
namespace ArtinAllFields.Gal.FlagPaths
open ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O A R : Type} [CommRing O] [CommRing A] [CommRing R]

theorem exists_path [IsLocalRing O] (θ : O[X] →+* R) (h : ∀ a ∈ maximalIdeal O, θ (C a) = 0) {σ : O[X]} (h0 : X ∣ σ) (h1 : θ σ = 1) {u : Mat n O} (hu : IsUnit u) :
    ∃ j d, IsUnit j ∧ IsUnit d ∧ MatrixCongruent₃ X j 1 ∧ θ.mapMatrix j * θ.mapMatrix (C.mapMatrix u) = θ.mapMatrix (.diagonal d) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ResidueField O →+* R, ∀ a, κ (residue O a) = θ (C a) := ⟨Ideal.Quotient.lift _ (θ.comp C) h, fun _ => rfl⟩
  rw [show θ.mapMatrix (C.mapMatrix u) = κ.mapMatrix ((residue O).mapMatrix u) from Matrix.ext fun _ _ => (hκ _).symm]
  simp only [cg_iff]
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun M : Mat n _ => ∃ j d, IsUnit j ∧ IsUnit d ∧ (md X).mapMatrix j = (md X).mapMatrix 1 ∧
    θ.mapMatrix j * κ.mapMatrix M = θ.mapMatrix (.diagonal d)) _ ((Matrix.isUnit_iff_isUnit_det _).1 (hu.map _)).ne_zero (fun d ne => ?_) (fun ⟨i, l, ne, c⟩ => ?_) ?_
  · obtain ⟨d, rfl⟩ := residue_surjective.comp_left d
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at ne
    exact ⟨1, C ∘ d, isUnit_one, Pi.isUnit_iff.2 fun i => ((residue_ne_zero_iff_isUnit _).1 (ne i (by simp))).map C, rfl, by simp [hκ]⟩
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) c : f.mapMatrix (Matrix.transvection i l c) = Matrix.transvection i l (f c) := by
      rw [Matrix.transvection, map_add]; simp [Matrix.transvection]
    refine ⟨Matrix.transvection i l (-C c * σ), 1, by simp [Matrix.isUnit_iff_isUnit_det, ne], isUnit_one, ?_, ?_⟩
    · rw [m, (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (h0.mul_left _)]; simp
    · rw [Matrix.TransvectionStruct.toMatrix_mk, m, m, Matrix.transvection_mul_transvection_same _ _ ne]; simp [hκ, h1]
  · rintro M N - - ⟨j, d, a, b, c, e⟩ ⟨j', d', a', b', c', e'⟩
    obtain ⟨D, hD⟩ := Matrix.isUnit_diagonal.2 b
    refine ⟨D * j' * D⁻¹.1 * j, d * d', ((D.isUnit.mul a').mul D⁻¹.isUnit).mul a, b.mul b', ?_, ?_⟩
    · rw [map_mul, map_mul, map_mul, c, c']; simp only [← map_mul, mul_one, Units.mul_inv]
    · rw [map_mul, map_mul κ.mapMatrix, ← mul_assoc, mul_assoc _ (θ.mapMatrix j), e, ← hD, ← map_mul, Units.inv_mul_cancel_right, map_mul, mul_assoc, e',
        ← map_mul, hD, Matrix.diagonal_mul_diagonal]; rfl

theorem exists_path' [IsLocalRing O] {u : Mat n O} (hu : IsUnit u) {sd} {o : Mat n O[X]} (ho : IsUni sd o) : ∃ j d, IsUnit j ∧ IsUnit d ∧ MatrixCongruent₃ X j 1 ∧
    ∀ {A : Type} [CommRing A] (φ : O[X] →+* A), (∀ a ∈ maximalIdeal O, φ (X - 1) ^ (n + 1) ∣ φ (C a)) →
      MatrixCongruent₃ (φ (X - 1) ^ (n + 1)) (φ.mapMatrix (j * C.mapMatrix u)) (toMat (fun _ => φ (X - 1)) (o.map φ) * .diagonal (φ ∘ d)) := by
  let θ := Ideal.Quotient.mk (Ideal.span {(X - 1) ^ (n + 1)} ⊔ (maximalIdeal O).map C)
  obtain ⟨σ, h0, h1⟩ : ∃ σ, X ∣ σ ∧ θ σ = 1 := ⟨1 - (-1) ^ (n + 1) * (X - 1) ^ (n + 1), by simp [X_dvd_iff, coeff_zero_eq_eval_zero, ← mul_pow], by
    rw [map_sub, map_mul, show θ ((X - 1) ^ _) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span rfl))]; simp⟩
  obtain ⟨j, d, a, b, c, e⟩ := exists_path θ (fun a h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h))) h0 h1 hu
  obtain ⟨k, uk, k0, k1⟩ : ∃ k, IsUni sd k ∧ MatrixCongruent₃ X k 1 ∧ k.map θ = o.map θ := ⟨1 + σ • (o - 1),
    ⟨add_mem (tri_diag _) (Submodule.smul_mem _ _ (sub_mem ho.1 (tri_diag _))), by simp [ho.2]⟩, fun _ _ => by simp [h0.mul_right], by ext; simp [h1]⟩
  refine ⟨toMat (fun _ => X - 1) k * j, d, ((uni_unit uk _).map (Ot.mat _)).mul a, b, ?_, fun φ h => ?_⟩
  · rw [cg_iff, map_mul, cg_iff.1 c]; simp [map_toMat, k0.eq (f := md X) (by simp)]
  have : θ.mapMatrix (toMat (fun _ => X - 1) k * j * C.mapMatrix u) = θ.mapMatrix (toMat (fun _ => X - 1) o * .diagonal d) := by
    simp only [map_mul, mul_assoc, e]; simp only [RingHom.mapMatrix_apply, map_toMat, k1]
  rw [show toMat _ (o.map φ) * .diagonal (φ ∘ d) = φ.mapMatrix (toMat (fun _ => X - 1) o * .diagonal d) by
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_toMat, Matrix.diagonal_map φ.map_zero]; rfl]
  intro i l
  have le : Ideal.span {(X - 1) ^ (n + 1)} ⊔ (maximalIdeal O).map C ≤ (Ideal.span {φ (X - 1) ^ (n + 1)}).comap φ :=
    sup_le (by simp [Ideal.mem_span_singleton]) (Ideal.map_le_iff_le_comap.2 fun a m => Ideal.mem_span_singleton.2 (h a m))
  exact (Ideal.mem_span_singleton.1 (le (Ideal.Quotient.eq.1 (congrFun₂ this i l)))).trans (map_sub φ _ _).dvd

variable (p A) in
theorem finite_quot [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {q : A} {k} (h : q ∣ p ^ k) : Finite (A ⧸ Ideal.span {q}) := by
  have : Finite (ℤ_[p] ⧸ RingHom.ker (PadicInt.toZModPow (p := p) k)) := .of_injective _ (RingHom.kerLift_injective _)
  let f := Ideal.quotientMap (I := RingHom.ker (PadicInt.toZModPow k)) (Ideal.span {q}) (algebraMap ℤ_[p] A)
    (by simpa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] using h)
  have : f.Finite := .of_comp_finite (f := Ideal.Quotient.mk _) ((RingHom.finite_algebraMap (A := ℤ_[p]) (B := A ⧸ Ideal.span {q})).2 inferInstance)
  let _ := f.toAlgebra
  have := RingHom.finite_algebraMap.1 this
  exact Module.finite_of_finite (ℤ_[p] ⧸ RingHom.ker (PadicInt.toZModPow (p := p) k))

theorem nil_max (R : Type) [CommRing R] [IsLocalRing R] [Finite R] : IsNilpotent (maximalIdeal R) :=
  (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 isArtinian_of_finite
theorem isCompleteNoetherianLocal_of_finite₂ (R : Type) [CommRing R] [IsLocalRing R] [Finite R] : IsCNL R := have : IsArtinianRing R := isArtinian_of_finite; {}
theorem pow_le_ker [IsLocalRing A] [IsLocalRing R] [Finite R] (f : A →+* R) [IsLocalHom f] : ∃ m, maximalIdeal A ^ m ≤ RingHom.ker f :=
  (nil_max R).imp fun m e => Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow]; exact (Ideal.pow_right_mono (map_maximalIdeal_le f) m).trans e.le)
theorem local_quot [IsLocalRing A] {q} (h : q ∈ maximalIdeal A) : IsLocalRing (A ⧸ Ideal.span {q}) ∧ IsLocalHom (md q) :=
  have := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top h)
  ⟨.of_surjective' _ Ideal.Quotient.mk_surjective, .of_surjective _ Ideal.Quotient.mk_surjective⟩
theorem local_hom [IsLocalRing A] [Finite A] [Nontrivial R] (f : A →+* R) : IsLocalHom f := ⟨fun a u => by_contra fun c =>
  (IsNilpotent.map (r := a) ((nil_max A).imp fun m e => e.le (Ideal.pow_mem_pow c m)) f).not_isUnit u⟩

variable (O) in
theorem exists_subring [IsLocalRing O] [Finite O] [Algebra O A] [Nontrivial A] {s : Set A} (fin : s.Finite) :
    ∃ B : Subalgebra O A, Finite B ∧ IsLocalRing B ∧ ∀ a ∈ s, IsNilpotent a → a ∈ B := by
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := O) (fin.sep IsNilpotent) fun a ⟨_, k, e⟩ => ⟨X ^ k, monic_X_pow k, by simpa using e⟩
  refine ⟨Algebra.adjoin O {a ∈ s | IsNilpotent a}, Module.finite_of_finite O, .of_isUnit_or_isUnit_one_sub_self fun b => ?_, fun a m h => Algebra.subset_adjoin ⟨m, h⟩⟩
  obtain ⟨c, e⟩ := Algebra.adjoin_le (S := Subalgebra.comap (Ideal.Quotient.mkₐ O (nilradical A)) ⊥) (s := {a ∈ s | IsNilpotent a})
    (fun a h => ⟨0, (map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.2 h.2).symm⟩) b.2
  have h : IsNilpotent (algebraMap O _ c - b) := (Ideal.Quotient.eq.1 e).imp fun _ e => Subtype.ext e
  refine (isUnit_or_isUnit_one_sub_self c).imp (fun u => ?_) fun u => ?_
  · simpa using h.neg.isUnit_add_left_of_commute (u.map (algebraMap O _)) (.all _ _)
  · simpa using h.isUnit_add_left_of_commute (u.map (algebraMap O _)) (.all _ _)

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem exists_root {q : O} (hq : q ∈ maximalIdeal O) {s : Set (O ⧸ Ideal.span {q})[X]} (fin : s.Finite) (n : ℕ) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (φ : O[X] →+* A) (ι : _ →+* A ⧸ Ideal.span {φ (C q)}), (φ.comp C).Finite ∧
      φ (X - 1) ∈ maximalIdeal A ∧ φ (X - 1) ∈ nonZeroDivisors A ∧ (∀ a ∈ maximalIdeal O, φ (X - 1) ^ n ∣ φ (C a)) ∧
      (∀ f, ι (mapRingHom (md q) f) = md _ (φ f)) ∧ ∀ f ∈ s, ι f = 0 → f = 0 := by
  obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨d, hd⟩ := (fin.image natDegree).bddAbove
  have := (local_quot hq).1
  obtain ⟨Q, mo, dg, e⟩ : ∃ Q : O[X], Q.Monic ∧ Q.natDegree = n + d + 1 ∧ AdjoinRoot.mk Q (X - 1) ^ (n + d + 1) = algebraMap O _ ϖ :=
    ⟨_, (monic_X_pow_sub_C ϖ (n + d).succ_ne_zero).comp_X_sub_C 1, by rw [natDegree_comp, natDegree_X_pow_sub_C, natDegree_X_sub_C, mul_one],
      (map_pow _ _ _).symm.trans (AdjoinRoot.mk_eq_mk.2 (by simp))⟩
  have fi := mo.finite_adjoinRoot; have := mo.free_adjoinRoot
  have : Nontrivial (AdjoinRoot Q) := AdjoinRoot.nontrivial _ (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
  have K (M : Ideal (AdjoinRoot Q)) (h : M.IsMaximal) f : AdjoinRoot.mk Q f ∈ M ↔ f.eval 1 ∈ maximalIdeal O := by
    have c := eq_maximalIdeal (Ideal.IsMaximal.under O M)
    obtain ⟨g, k⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := 1)
    conv_lhs => rw [eq_add_of_sub_eq k, map_add, map_mul, C_1]
    rw [Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ (h.isPrime.mem_of_pow_mem _ (Set.mem_of_eq_of_mem (s := M) e (c.ge ir.1)))), ← c]; rfl
  have : IsLocalRing (AdjoinRoot Q) := .of_unique_max_ideal ((Ideal.exists_maximal _).imp fun M h =>
    ⟨h, fun N k => Ideal.ext (AdjoinRoot.mk_surjective.forall.2 fun f => by rw [K M h, K N k])⟩)
  obtain ⟨ι, hι⟩ : ∃ ι : _ →+* _ ⧸ Ideal.span {AdjoinRoot.mk Q (C q)}, ι.comp (mapRingHom (md q)) = (md _).comp (AdjoinRoot.mk Q) :=
    ⟨eval₂RingHom (Ideal.quotientMap _ ((AdjoinRoot.mk Q).comp C) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span rfl))) (md _ (AdjoinRoot.mk Q X)),
      by ext <;> simp only [RingHom.comp_apply, coe_mapRingHom, map_C, map_X, coe_eval₂RingHom, eval₂_C, eval₂_X]; rfl⟩
  refine ⟨_, _, this, AdjoinRoot.mk Q, ι, RingHom.finite_algebraMap.2 fi, (K _ inferInstance _).2 (by simp), ?_,
    fun a m => ((pow_dvd_pow _ (by omega)).trans e.dvd).trans (map_dvd (algebraMap O _) (Ideal.mem_span_singleton.1 (ir.maximalIdeal_eq.le m))),
    RingHom.congr_fun hι, fun f m z => ?_⟩
  · exact mem_nonZeroDivisors_iff_left.2 fun a z => (smul_eq_zero.1 (by rw [Algebra.smul_def, ← e, pow_succ, mul_assoc, z, mul_zero])).resolve_left ir.ne_zero
  refine by_contra fun ne => (mo.map (md q)).not_dvd_of_natDegree_lt ne (by have := hd ⟨f, m, rfl⟩; rw [mo.natDegree_map]; omega) ?_
  obtain ⟨f, rfl⟩ := map_surjective (md q) Ideal.Quotient.mk_surjective f
  obtain ⟨g, k⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((RingHom.congr_fun hι f).symm.trans z)
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective g
  simpa using Polynomial.map_dvd (md q) (AdjoinRoot.mk_eq_mk.1 (k.trans (map_mul ..).symm))

theorem kills_tors [CharZero O] (hp : (p : O) ∈ maximalIdeal O) {D : Subgroup (𝔾 p)} (χ : D →* O) (h : ∀ g, (p : O) * p ∣ χ g - 1) (hc : IsCont O χ) {g}
    (o : IsOfFinOrder (toCl D Set.univ g)) : χ g = 1 := by
  have K g (hg : g ∈ clKer D Set.univ) : χ g = 1 := sub_eq_zero.1 <| eq_zero_of_mem_pow (maximalIdeal O) fun n => by
    obtain ⟨N, -, -, c⟩ := hc
    rw [ringJacobson_eq_maximalIdeal] at c
    let f := ((Ideal.Quotient.mk (maximalIdeal O ^ n)).toMonoidHom.comp χ).toHomUnits
    have k x : x ∈ f.ker ↔ χ x - 1 ∈ maximalIdeal O ^ n := Units.ext_iff.trans (Ideal.Quotient.eq (y := 1))
    refine (k _).1 (Subgroup.mem_sInf.1 hg _ ⟨Subgroup.isOpen_of_mem_nhds _ ((c n 1).mono fun g a => (k g).2 (χ.map_one ▸ (Ideal.mul_le_inf a).1)),
      Abelianization.commutator_subset_ker f, ⟨n, fun x => (k _).2 ?_⟩, by simp⟩)
    simpa using Ideal.pow_le_pow_right n.le_succ (SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp (SModEq.sub_mem.2 (Ideal.mem_of_dvd _ (dvd_of_mul_left_dvd (h x)) hp)) n))
  obtain ⟨k, k0, e⟩ := o.exists_pow_eq_one
  replace e := K (g ^ k) ((QuotientGroup.eq_one_iff _).1 e)
  induction k using induction_on_primes with
  | zero => cases k0
  | one => simpa using e
  | prime_mul l k pr ih =>
    refine ih (Nat.pos_of_mul_pos_left k0) (sub_eq_zero.1 ?_)
    rw [pow_mul', map_pow, ← sub_eq_zero, ← geom_sum_mul, mul_eq_zero] at e
    refine e.resolve_left fun e => hp ?_
    have o := mod_eq_iff_dvd_sub.2 (h (g ^ k))
    generalize χ (g ^ k) = x at e o
    have d : (p : O) * p ∣ l := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (by simpa [o] using congr(md (p * p : O) $e))
    obtain rfl | ne := eq_or_ne p l
    · exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (NeZero.ne (p : O))).1 (by rwa [mul_one]))
    · exact ((Nat.coprime_primes Fact.out pr).2 ne).cast.isUnit_of_dvd (dvd_of_mul_left_dvd d)

end ArtinAllFields.Gal.FlagPaths
