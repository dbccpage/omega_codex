import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Faltings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Adelic
open Matrix Forms.Siegel Forms.Siegel.Galois

open AbelianUniformBounds (ProfiniteIntegerRing FixingAutomorphisms)

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable (p) in
def rationalise : Matrix n n ℤ_[p] →ₐ[ℤ_[p]] Matrix n n ℚ_[p] := (Algebra.ofId ℤ_[p] ℚ_[p]).mapMatrix

theorem rationalise_injective : Function.Injective (rationalise p (n := n)) :=
  Matrix.map_injective Subtype.val_injective

theorem exists_rationalise_eq (M : Matrix n n ℚ_[p]) :
    ∃ (c : ℤ_[p]) (M' : Matrix n n ℤ_[p]), c ≠ 0 ∧ rationalise p M' = c • M := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p])
    fun i : n × n => M i.1 i.2
  choose M' hM' using hc
  exact ⟨c, of fun i j => M' (i, j), nonZeroDivisors.coe_ne_zero c, Matrix.ext fun i j => hM' (i, j)⟩

theorem rationalise_mem_span {E : Set (Matrix n n ℤ)} {M : Matrix n n ℤ_[p]}
    (h : M ∈ Submodule.span ℤ_[p] (ofInt ℤ_[p] '' E)) :
    rationalise p M ∈ Submodule.span ℚ_[p] (ofInt ℚ_[p] '' E) := by
  have := Submodule.apply_mem_span_image_of_mem_span (rationalise p).toLinearMap h
  rw [Set.image_image] at this
  exact Submodule.span_subset_span ℤ_[p] ℚ_[p] _ this

variable {k : IntermediateField ℚ ℂ} {τ : Matrix n n ℂ} {ρ : FixingAutomorphisms k →* Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing}
  {c : FixingAutomorphisms k →* FixingAutomorphisms k} (lat : AbelianUniformBounds.LatticeUniformBounds) (hk : FiniteDimensional ℚ k) (hc : AbelianUniformBounds.IsBar c)
  (h : ∀ σ, IsConjugate σ.1 τ τ (ρ σ))
include lat hk hc h

theorem mem_span_of_commute {M : Matrix (n ⊕ n) (n ⊕ n) ℚ_[p]}
    (hM : ∀ σ, Commute M (rationalise p ((ρ σ).map (toPadic p)))) :
    M ∈ Submodule.span ℚ_[p] (ofInt ℚ_[p] '' {A | IsHom τ τ A}) := by
  obtain ⟨d, φ, hd, hφ⟩ := exists_rationalise_eq M
  obtain ⟨N, hN, key⟩ := exists_hom_congr h h lat hk hc
  rw [← Submodule.smul_mem_iff _ (PadicInt.coe_ne_zero.2 hd), show (d : ℚ_[p]) • M = _ from hφ.symm]
  refine rationalise_mem_span <| mem_span_of_congr hN fun j B hB =>
    key _ (pow_pos hp.out.pos j) B fun σ => ?_
  have comm : Commute φ ((ρ σ).map (toPadic p)) :=
    .of_map rationalise_injective (hφ ▸ (hM σ).smul_left d)
  have : Congr (p ^ j) ((ofInt ProfiniteIntegerRing B * ρ σ).map (toPadic p)) ((ρ σ * ofInt ProfiniteIntegerRing B).map (toPadic p)) := by
    rw [Matrix.map_mul, Matrix.map_mul, ofInt_map]
    exact (hB.mul (.refl _)).trans (comm.eq ▸ (Congr.refl _).mul hB.symm)
  exact fun a b => dvd_of_dvd_toPadic (by rw [map_sub]; exact this a b)

theorem exists_image_torsion : ∃ N : ℕ, N ≠ 0 ∧ ∀ (m : ℕ+) (H : AddSubgroup (n ⊕ n → ZMod m)),
    (∀ σ, ∀ x ∈ H, (ρ σ).map (residue m) *ᵥ x ∈ H) → ∃ A, IsHom τ τ A ∧
      (∀ x, ofInt (ZMod m) A *ᵥ x ∈ H) ∧ ∀ x ∈ H, ∃ y, ofInt (ZMod m) A *ᵥ y = N • x := by
  obtain ⟨R, hR, -⟩ := AbelianUniformBounds.P.num.2.2 (Fintype.card n)
  obtain ⟨X, hX⟩ : ∃ X, AbelianUniformBounds.Sub (tateModule τ ρ) X := ⟨_, (lat _ _ _ _ _ _ R k _ c _ (by simp; omega)
    (by simp; omega) hR hk hc (tateModule_good h) (tateModule_good h) (tateModule_hom_conj_stable h h)
    (tateModule_hom_conj_stable h h)).sub⟩
  refine ⟨_, X.factorial_ne_zero, fun m H hH => ?_⟩
  obtain ⟨N, A, hA, hN, hX, h₁, h₂⟩ := hX m H hH
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hN hX
  simp only [hd, mul_smul]
  exact ⟨A, isHom_iff.1 hA.1, h₁, fun x hx => h₂ _ (H.nsmul_mem hx d)⟩

theorem exists_image_integral {P Q : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (hP : Q * P = 0)
    (hQ : ∀ σ x, Q *ᵥ x = 0 → Q *ᵥ (ρ σ).map (toPadic p) *ᵥ x = 0) : ∃ N : ℕ, N ≠ 0 ∧
    ∃ u ∈ Submodule.span ℤ_[p] (ofInt ℤ_[p] '' {A | IsHom τ τ A}), ∃ R, Q * u = 0 ∧ u * R = N • P := by
  obtain ⟨N, hN, key⟩ := exists_image_torsion lat hk hc h
  set D := Submodule.span ℤ_[p] (ofInt ℤ_[p] '' {A | IsHom τ τ A})
  have : CompactSpace (Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) := Pi.compactSpace
  have closed : IsClosed ((fun x => (Q * x.1, x.1 * x.2)) '' (D : Set _) ×ˢ
      (Set.univ : Set (Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]))) :=
    (((Submodule.isCompact_of_fg (IsNoetherian.noetherian D)).prod isCompact_univ).image
      (by fun_prop)).isClosed
  refine (closed.closure_subset (a := (0, N • P)) ?_).elim fun x hx =>
    ⟨N, hN, x.1, hx.1.1, x.2, Prod.ext_iff.1 hx.2⟩
  refine (mem_closure_iff_nhds_basis ((hasBasis_congr _).prod_nhds (hasBasis_congr _))).2 fun j _ => ?_
  obtain ⟨m, f, hf, hm⟩ : ∃ (m : ℕ+) (f : ℤ_[p] →+* ZMod m), f.comp (toPadic p) = residue m ∧
      ∀ x, f x = 0 → ((p ^ (j.1 + j.2) : ℕ) : ℤ_[p]) ∣ x :=
    ⟨⟨p ^ (j.1 + j.2), pow_pos hp.out.pos _⟩, PadicInt.toZModPow _, PadicInt.lift_spec _ _, fun x hx => by
      rwa [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]⟩
  have congr {A B : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (h : A.map f = B.map f) :
      Congr (p ^ (j.1 + j.2)) A B := fun a b =>
    hm _ ((map_sub ..).trans (sub_eq_zero.2 congr($h a b)))
  have map (A : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (x) : f ∘ (A *ᵥ x) = A.map f *ᵥ f ∘ x :=
    funext (f.map_mulVec A x)
  obtain ⟨A, hA, h₁, h₂⟩ := key m
      ((LinearMap.ker Q.mulVecLin).toAddSubgroup.map (f.toAddMonoidHom.compLeft _)) <| by
    rintro σ _ ⟨x, hx, rfl⟩
    exact ⟨_, hQ σ x hx, (map _ _).trans (by rw [← hf]; rfl)⟩
  choose y hy using fun b => h₂ _ ⟨(P · b), funext fun a => congr($hP a b), rfl⟩
  choose R hR using fun a b => ZMod.ringHom_surjective f (y b a)
  refine ⟨_, ⟨(ofInt _ A, of R), ⟨Submodule.subset_span ⟨A, hA, rfl⟩, trivial⟩, rfl⟩,
    (congr ?_).of_dvd (pow_dvd_pow p (by omega)), (congr ?_).of_dvd (pow_dvd_pow p (by omega))⟩
  · refine ext_iff_mulVec.2 fun z => ?_
    obtain ⟨x, hx : Q *ᵥ x = 0, hz : f ∘ x = _⟩ := h₁ z
    rw [Matrix.map_mul, ofInt_map, ← mulVec_mulVec, ← hz, ← map, hx]
    simp
  · ext a b
    rw [map_apply (M := N • P), Matrix.smul_apply]
    simpa [mul_apply, mulVec, dotProduct, hR] using congrFun (hy b) a

theorem exists_image {P : Matrix (n ⊕ n) (n ⊕ n) ℚ_[p]} (hP : (1 - P) * P = 0)
    (stable : ∀ σ, (1 - P) * rationalise p ((ρ σ).map (toPadic p)) * P = 0) :
    ∃ u ∈ Submodule.span ℚ_[p] (ofInt ℚ_[p] '' {A | IsHom τ τ A}), ∃ R, P * u = u ∧ u * R = P := by
  obtain ⟨d, P', hd, hP'⟩ := exists_rationalise_eq P
  have hQ : rationalise p (d • 1 - P') = d • (1 - P) := by simp [hP', smul_sub]
  obtain ⟨N, hN, u, hu, R, h₁, h₂⟩ := exists_image_integral lat hk hc h (P := P') (Q := d • 1 - P')
      (rationalise_injective (by rw [map_mul, hQ]; simp [hP', hP])) fun σ x hx => by
    have : (d • 1 - P') * (ρ σ).map (toPadic p) * P' = 0 :=
      rationalise_injective (by rw [map_mul, map_mul, hQ]; simp [hP', stable])
    rw [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hx
    rw [← smul_eq_zero_iff_right hd, ← mulVec_smul, ← mulVec_smul, hx, mulVec_mulVec, mulVec_mulVec,
      this, zero_mulVec]
  replace hd := PadicInt.coe_ne_zero.2 hd
  refine ⟨_, rationalise_mem_span hu, (N * d : ℚ_[p])⁻¹ • rationalise p R, ?_, ?_⟩
  · have := congrArg (rationalise p) h₁
    rw [map_mul, hQ, map_zero, smul_mul_assoc, sub_mul, one_mul] at this
    exact (sub_eq_zero.1 ((smul_eq_zero_iff_right hd).1 this)).symm
  · rw [mul_smul_comm, ← map_mul, h₂, map_nsmul, hP',
      inv_smul_eq_iff₀ (mul_ne_zero (Nat.cast_ne_zero.2 hN) hd), mul_smul, Nat.cast_smul_eq_nsmul]
    rfl

end MainClauses.AnabelianReciprocity.ProP.Motives.Adelic
