import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries

noncomputable section

namespace ArtinSoluble

open IsLocalRing

variable {p : ℕ} {ι A B C G H : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

namespace Iwasawa

theorem isNilpotent_of_push [IsFiniteZpModule p G] [IsFiniteZpModule p H] [CharP A p] (φ : G →ₜ* H) (hφ : ∀ g, φ g = 1 → IsOfFinOrder g)
    {x : Iwasawa A G} (h : push A φ x = 0) : IsNilpotent x := by
  refine (augIdeal_le (I := nilradical _)).2 (fun g hg => ?_) ((ker_push φ).le h)
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (hφ g hg)
  exact sub_one_mem_radical_of_pow (n := n) (IsFiniteZpModule.prime G) (by simp) (by rw [← map_pow, hn]; simp)

theorem mem_nonZeroDivisors_of_not_isNilpotent [IsFiniteZpModule p G] [CharP A p] [IsDomain A] {x : Iwasawa A G}
    (h : ¬ IsNilpotent x) : x ∈ nonZeroDivisors _ := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  obtain ⟨B, _, _, _, F, hF⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : CharP B p)
      (F : Iwasawa A G →+* Iwasawa B (CommGroup.torsion G)), Function.Injective F :=
    let E := (pushEquiv A (e.trans ⟨MulEquiv.prodComm, continuous_swap, continuous_swap⟩)).trans (prodEquiv A _ _)
    ⟨Iwasawa A (Multiplicative (Fin n → ℤ_[p])), _, inferInstance, inferInstance, E.toAlgHom.toRingHom, E.injective⟩
  refine mem_nonZeroDivisors_of_injective hF ?_
  rw [← IsNilpotent.map_iff hF] at h
  generalize F x = y at h
  have hn : IsNilpotent (algebraMap B _ (aug B _ y) - y) :=
    isNilpotent_of_push (1 : CommGroup.torsion G →ₜ* G) (fun g _ => isOfFinOrder_of_finite g)
      ((ker_push _).ge (by simp [← ker_aug]))
  have ha := algebraMap_mem_nonZeroDivisors (G := CommGroup.torsion G)
    (mem_nonZeroDivisors_of_ne_zero (x := aug B _ y) fun h0 => h (by simpa [h0] using hn))
  obtain ⟨k, hk⟩ := hn
  obtain ⟨z, hz⟩ := sub_dvd_pow_sub_pow (algebraMap B _ (aug B _ y)) (algebraMap B _ (aug B _ y) - y) k
  rw [hk, sub_zero, sub_sub_cancel] at hz
  exact (mul_mem_nonZeroDivisors.1 (hz ▸ pow_mem ha k)).1

variable (A) in
theorem charP_residueField (hp : p.Prime) [IsLocalRing A] [PComplete p A] : CharP (ResidueField A) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast _ p).symm.trans ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A)))

def IsPrimitive [IsLocalRing A] (θ : Iwasawa A G) : Prop := ¬ IsNilpotent (mapCoeff G (residue A) θ)

section Weierstrass

variable [IsFiniteZpModule p G] [IsLocalRing A] [PComplete p A] {θ θ' : Iwasawa A G}
include p

set_option linter.unusedSectionVars false

theorem isPrimitive_iff [IsFiniteZpModule p H] [IsMulTorsionFree H] (φ : G →ₜ* H) (hφ : ∀ g, φ g = 1 → IsOfFinOrder g) :
    IsPrimitive θ ↔ mapCoeff H (residue A) (push A φ θ) ≠ 0 := by
  have := charP_residueField A (IsFiniteZpModule.prime G)
  rw [← push_mapCoeff]
  exact Iff.not ⟨fun h => (h.map _).eq_zero, isNilpotent_of_push φ hφ⟩

theorem IsPrimitive.of_push (φ : G →ₜ* H) (h : IsPrimitive (push A φ θ)) : IsPrimitive θ :=
  fun hn => h (push_mapCoeff φ (residue A) θ ▸ hn.map _)

theorem isPrimitive_iff_exists [Fact p.Prime] :
    IsPrimitive θ ↔ ∃ π : G →ₜ* Multiplicative ℤ_[p], mapCoeff _ (residue A) (push A π θ) ≠ 0 := by
  have := charP_residueField A (IsFiniteZpModule.prime G)
  refine ⟨fun h => ?_, fun ⟨π, h⟩ => .of_push π fun hn => h hn.eq_zero⟩
  obtain ⟨n, q, -, -, hq⟩ := IsFiniteZpModule.exists_torus (p := p) G
  obtain ⟨π, hπ⟩ := exists_push_ne_zero (p := p) ((isPrimitive_iff q fun g => (hq g).2).1 h)
  exact ⟨π.comp q, by rwa [push_mapCoeff, push_push] at hπ⟩

theorem IsPrimitive.of_map_ne_zero [IsNoetherianRing A] [IsReduced B] (F : Iwasawa A G →+* B)
    (hF : ∀ a ∈ maximalIdeal A, F (algebraMap A _ a) = 0) (h : F θ ≠ 0) : IsPrimitive θ := by
  rintro ⟨n, hn⟩
  rw [← map_pow, ← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue] at hn
  exact h (IsNilpotent.eq_zero ⟨n, (map_pow F θ n).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker F)).2 hF hn)⟩)

theorem isPrimitive_mul : IsPrimitive (θ * θ') ↔ IsPrimitive θ ∧ IsPrimitive θ' := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  have := charP_residueField A (IsFiniteZpModule.prime G)
  obtain ⟨n, q, -, -, hq⟩ := IsFiniteZpModule.exists_torus (p := p) G
  simp only [isPrimitive_iff q fun g => (hq g).2, map_mul, mul_ne_zero_iff]

theorem IsPrimitive.of_isUnit (h : IsUnit θ) : IsPrimitive θ := (h.map _).not_isNilpotent

theorem isPrimitive_mapCoeff [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    IsPrimitive (mapCoeff G f θ) ↔ IsPrimitive θ := by
  rw [IsPrimitive, IsPrimitive, ← IsNilpotent.map_iff (mapCoeff_injective (G := G) (ResidueField.map f).injective),
    mapCoeff_mapCoeff, mapCoeff_mapCoeff, ResidueField.map_comp_residue]

theorem isPrimitive_aeval {g : G} (hg : ¬ IsOfFinOrder g) {P : Polynomial A} (hP : P.map (residue A) ≠ 0) :
    IsPrimitive (Polynomial.aeval (of A g) P) := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  have := charP_residueField A (IsFiniteZpModule.prime G)
  obtain ⟨n, q, -, -, hq⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have h : mapCoeff _ (residue A) (push A q (Polynomial.aeval (of A g) P)) =
      Polynomial.aeval (of (ResidueField A) (q g)) (P.map (residue A)) := by
    clear hP
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
    | monomial k a => simp
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hP 1
  rw [isPrimitive_iff q fun g => (hq g).2, h, hQ, map_mul, map_pow]
  refine mul_ne_zero (pow_ne_zero _ fun h0 => hg ((hq g).2 (of_injective (A := ResidueField A) ?_))) fun h0 => hd ?_
  · simpa [sub_eq_zero] using h0
  · have := congrArg (aug _ _) h0
    rw [← Polynomial.aeval_algHom_apply] at this
    exact Polynomial.dvd_iff_isRoot.2 (by simpa using this)

theorem IsPrimitive.residue_mem_nonZeroDivisors (hθ : IsPrimitive θ) : mapCoeff G (residue A) θ ∈ nonZeroDivisors _ :=
  have := charP_residueField A (IsFiniteZpModule.prime G)
  mem_nonZeroDivisors_of_not_isNilpotent hθ

theorem IsPrimitive.associated_of_dvd (hθ : IsPrimitive θ) (h : θ ∣ θ')
    (h' : mapCoeff G (residue A) θ' ∣ mapCoeff G (residue A) θ) : Associated θ θ' := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine associated_mul_unit_right _ _ (isUnit_of_map_unit (mapCoeff G (residue A)) u (isUnit_iff_exists_inv.2 ⟨v, ?_⟩))
  rw [← mul_cancel_left_mem_nonZeroDivisors hθ.residue_mem_nonZeroDivisors, ← mul_assoc, ← map_mul, ← hv, mul_one]

variable [IsAdicComplete (maximalIdeal A) A]

theorem IsPrimitive.mem_nonZeroDivisors (hθ : IsPrimitive θ) : θ ∈ nonZeroDivisors _ :=
  Remainder.mem_nonZeroDivisors hθ.residue_mem_nonZeroDivisors

theorem IsPrimitive.associated_of_forall (hθ : IsPrimitive θ) {B : ι → Type} [∀ i, CommRing (B i)]
    [∀ i, IsLocalRing (B i)] [∀ i, IsAdicComplete (maximalIdeal (B i)) (B i)] (f : ∀ i, A →+* B i)
    [∀ i, IsLocalHom (f i)] (hf : ∀ a, (∀ i, f i a = 0) → a = 0) {x : Iwasawa A G}
    (h : ∀ i, Associated (mapCoeff G (f i) θ) (mapCoeff G (f i) x)) : Associated θ x := by
  let _ := fun i => (f i).toAlgebra
  have : ∀ i, IsHausdorff (maximalIdeal A) (B i) := fun i =>
    IsHausdorff.of_map (S := B i) (J := maximalIdeal _) (map_maximalIdeal_le (f i))
  have hd := Remainder.dvd_of_forall hθ.residue_mem_nonZeroDivisors (fun i => Algebra.linearMap A (B i)) hf (x := x)
    (fun i => mapCoeff G (f i) x) (fun i => coeff_proj_mapCoeff _ _) fun i => (h i).dvd
  rw [Algebra.algebraMap_self, mapCoeff_id] at hd
  obtain ⟨u, rfl⟩ := hd
  obtain ⟨i, -⟩ := not_forall.1 (mt (hf 1) one_ne_zero)
  obtain ⟨v, hv⟩ := h i
  have hn : mapCoeff G (f i) θ ∈ nonZeroDivisors _ := Remainder.mapCoeff_mem_nonZeroDivisors (B i) hθ.residue_mem_nonZeroDivisors
  rw [map_mul, mul_cancel_left_mem_nonZeroDivisors hn] at hv
  exact associated_mul_unit_right _ _ (isUnit_of_map_unit (mapCoeff G (f i)) u ⟨v, hv⟩)

open scoped Remainder in
theorem IsPrimitive.exists_retraction (hθ : IsPrimitive θ) : ∃ q : Iwasawa A G →ₗ[A] Iwasawa A G, ∀ x, q (θ * x) = x := by
  obtain ⟨S, hS⟩ := RemainderLinear.exists_section (Remainder.conv θ) (Remainder.residual hθ.residue_mem_nonZeroDivisors)
  obtain ⟨e, he⟩ : ∃ e : Iwasawa A G ≃ₗ[A] (TensorProduct ℤ A (LocallyConstant G ℤ) →ₗ[A] A), ∀ x, e x = Remainder.form A x :=
    ⟨.ofBijective ⟨⟨Remainder.form A, fun x y => by ext; simp [← Kernel.int_apply]⟩,
      fun a x => by ext; simp [← Kernel.int_apply]⟩ (Remainder.form_bijective A), fun _ => rfl⟩
  have hb : Function.Bijective (Remainder.conv θ ∘ₗ S).dualMap := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => LinearMap.ext fun x => ?_, fun f => ?_⟩
    · exact RemainderLinear.eq_zero_of_fixed hS (Z := Set.univ) (fun _ _ => trivial) f
        (fun y _ => by simpa using LinearMap.congr_fun hf y) x trivial
    · obtain ⟨q, hq⟩ := RemainderLinear.exists_geom hS f
      exact ⟨q, LinearMap.ext fun x => by simpa using hq x⟩
  refine ⟨(e.trans (.ofBijective _ hb)).symm.toLinearMap ∘ₗ S.dualMap ∘ₗ e.toLinearMap, fun x => (LinearEquiv.symm_apply_eq _).2 ?_⟩
  change e (θ * x) ∘ₗ S = (e x ∘ₗ Remainder.conv θ) ∘ₗ S
  rw [he, he, Remainder.form_conv, Algebra.algebraMap_self, mapCoeff_id]

variable [IsNoetherianRing A]

theorem IsPrimitive.mapCoeff_mem_nonZeroDivisors (hθ : IsPrimitive θ) (f : A →+* B) (J : Ideal B) [IsAdicComplete J B]
    (hf : ∀ a ∈ maximalIdeal A, f a ∈ J.radical) : mapCoeff G f θ ∈ nonZeroDivisors _ :=
  let _ := f.toAlgebra
  have := Remainder.isHausdorff_of_radical (A := A) J hf
  Remainder.mapCoeff_mem_nonZeroDivisors B hθ.residue_mem_nonZeroDivisors

theorem IsPrimitive.exists_remainder (hθ : IsPrimitive θ) (x : Iwasawa A G) :
    ∃ r, θ ∣ x - r ∧ ∀ (B : Type) [CommRing B] (f : A →+* B) (J : Ideal B) [IsAdicComplete J B],
      (∀ a ∈ maximalIdeal A, f a ∈ J.radical) → mapCoeff G f θ ∣ mapCoeff G f x → mapCoeff G f r = 0 := by
  obtain ⟨r, h, h'⟩ := Remainder.exists_remainder hθ.residue_mem_nonZeroDivisors x
  exact ⟨r, h, fun B _ f J _ => h' B f J⟩

theorem IsPrimitive.dvd_of_mapCoeff_dvd (hθ : IsPrimitive θ) (f : A →+* B) (J : Ideal B) [IsAdicComplete J B]
    (hf : ∀ a ∈ maximalIdeal A, f a ∈ J.radical) (hinj : Function.Injective f) {x : Iwasawa A G}
    (h : mapCoeff G f θ ∣ mapCoeff G f x) : θ ∣ x := by
  obtain ⟨r, h1, h2⟩ := hθ.exists_remainder x
  rwa [(map_eq_zero_iff _ (mapCoeff_injective hinj)).1 (h2 B f J hf h), sub_zero] at h1

theorem IsPrimitive.dvd_of_forall_mapAdd (hθ : IsPrimitive θ) (f : A →+* B) (J : Ideal B) [IsAdicComplete J B]
    (hf : ∀ a ∈ maximalIdeal A, f a ∈ J.radical) (ℓ : ι → B →+ A) (hlin : ∀ i a b, ℓ i (f a * b) = a * ℓ i b)
    (hsep : ∀ b, (∀ i, ℓ i b = 0) → b = 0) {x : Iwasawa B G} (h : ∀ i, θ ∣ mapAdd G (ℓ i) x) :
    mapCoeff G f θ ∣ x := by
  let _ := f.toAlgebra
  have : IsAdicComplete (maximalIdeal A) B := (IsAdicComplete.map_algebraMap_iff (S := B) _ _).1
    (Adic.isAdicComplete_of_le_radical (I := J) (Ideal.map_le_iff_le_comap.2 hf) (Ideal.FG.map (IsNoetherian.noetherian _) _))
  exact Remainder.dvd_of_forall hθ.residue_mem_nonZeroDivisors (C := fun _ => A) (fun i => ⟨(ℓ i).toAddHom, hlin i⟩) hsep
    (fun i => mapAdd G (ℓ i) x) (fun i => coeff_proj_mapAdd _ _) (by simpa using h)

end Weierstrass
end Iwasawa
end ArtinSoluble
