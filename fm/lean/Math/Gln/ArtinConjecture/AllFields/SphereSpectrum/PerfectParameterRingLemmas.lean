import Mathlib
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Point
open MonoidAlgebra Function TensorProduct

theorem exists_point {A B κ : Type} [CommRing A] [CommRing B] [Field κ] (φ : A →+* B) (r : B → A)
    (add : ∀ b b', r (b + b') = r b + r b') (mul : ∀ a b, r (φ a * b) = a * r b) (one : r 1 = 1) (x : A →+* κ) :
    ∃ (κ' : Type) (_ : Field κ') (_ : IsAlgClosed κ') (b : κ →+* κ') (y : B →+* κ'), ∀ a, y (φ a) = b (x a) := by
  let := φ.toAlgebra
  let := x.toAlgebra
  let ρ : B →ₗ[A] A := ⟨⟨r, add⟩, mul⟩
  have : Nontrivial (κ ⊗[A] B) := nontrivial_of_ne (1 ⊗ₜ 1) 0 fun e => by
    simpa [ρ, one] using congrArg (fun z => TensorProduct.rid A κ (ρ.lTensor κ z)) e
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal (κ ⊗[A] B)
  let := Ideal.Quotient.field 𝔪
  let f := (algebraMap _ (AlgebraicClosure (_ ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  exact ⟨_, inferInstance, inferInstance, f.comp Algebra.TensorProduct.includeLeftRingHom,
    f.comp Algebra.TensorProduct.includeRight.toRingHom, fun a => congrArg f (Algebra.TensorProduct.includeRight.commutes a)⟩

variable {k D E G Z : Type} [Field k] [CommGroup D] [CommGroup E] [CommGroup G] [CommGroup Z] {p : ℕ}

variable (k) in
theorem exists_retraction {j : D →* E} (inj : Injective j) : ∃ r : MonoidAlgebra k E →ₗ[k] MonoidAlgebra k D,
    r 1 = 1 ∧ ∀ a b, r (mapDomainRingHom k j a * b) = a * r b := by
  obtain ⟨r, hr⟩ : ∃ r : MonoidAlgebra k E →ₗ[k] MonoidAlgebra k D, ∀ e c, r (single e c) = c • extend j (of k D) 0 e :=
    ⟨(MonoidAlgebra.basis E k).constr k (extend j (of k D) 0), fun e c => by
      rw [show single e c = c • MonoidAlgebra.basis E k e by simp, map_smul, Module.Basis.constr_basis]⟩
  refine ⟨r, by rw [one_def, hr, ← j.map_one, inj.extend_apply, map_one, one_smul], fun a b => ?_⟩
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' h h' => simp only [map_add, add_mul, h, h']
  | single d c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' h h' => simp only [map_add, mul_add, h, h']
    | single e c' =>
      rw [mapDomainRingHom_apply, mapDomain_single, single_mul_single, hr, hr]
      by_cases h : ∃ d, j d = e
      · obtain ⟨d', rfl⟩ := h
        rw [← map_mul, inj.extend_apply, inj.extend_apply]; simp
      · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ fun ⟨d', e⟩ => h ⟨d⁻¹ * d', by simp [e]⟩]; simp

theorem exists_pushout {ι : Z →* G} (inj : Injective ι) (root : ∀ g, ∃ (n : ℕ) (z : Z), g ^ p ^ n = ι z) (pg : IsPGroup p D) (t : Z →* D) :
    ∃ (E : Type) (_ : CommGroup E) (j : D →* E) (f : G →* E), IsPGroup p E ∧ Injective j ∧ ∀ z, f (ι z) = j (t z) := by
  let π := QuotientGroup.mk' (ι⁻¹.prod t).range
  let j := π.comp (.inr _ _)
  let f := π.comp (.inl _ _)
  have e z : f (ι z) = j (t z) := QuotientGroup.eq.2 ⟨z, by simp⟩
  refine ⟨_, inferInstance, j, f, fun x => ?_, (injective_iff_map_eq_one _).2 fun d h => ?_, e⟩
  · obtain ⟨g, d, rfl⟩ : ∃ g d, f g * j d = x := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact ⟨x.1, x.2, (map_mul π _ _).symm.trans (congrArg π (by simp))⟩
    obtain ⟨n, z, h⟩ := root g
    obtain ⟨m, h'⟩ := pg (t z * d ^ p ^ n)
    exact ⟨n + m, by rw [pow_add, pow_mul, mul_pow, ← map_pow, h, e, ← map_pow, ← map_mul, ← map_pow, h', map_one]⟩
  · obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).1 h
    obtain rfl : z = 1 := inj (by simpa using congrArg Prod.fst hz)
    simpa using congrArg Prod.snd hz.symm

variable [hp : Fact p.Prime]

variable (p) in
theorem exists_roots (s : ℕ) : ∃ (G : Type) (_ : CommGroup G) (ι : Multiplicative (Fin s → ℤ) →* G), Injective ι ∧
    Bijective (fun g : G => g ^ p) ∧ ∀ g, ∃ (n : ℕ) (z : _), g ^ p ^ n = ι z := by
  let R := Localization.Away (p : ℤ)
  have inj := IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (Int.natCast_ne_zero.2 hp.out.ne_zero))
  refine ⟨Multiplicative (Fin s → R), inferInstance, ((algebraMap ℤ R).toAddMonoidHom.compLeft _).toMultiplicative,
    inj.comp_left, ?_, fun g => ?_⟩
  · have := (IsLocalization.Away.algebraMap_isUnit (S := R) (p : ℤ)).smul_bijective (β := Fin s → R)
    simp only [map_natCast, Nat.cast_smul_eq_nsmul] at this
    exact this
  · obtain ⟨⟨_, n, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : ℤ)) g.toAdd
    choose z hz using h
    exact ⟨n, .ofAdd z, Multiplicative.toAdd.injective (funext fun j => by
      simpa using ((hz j).trans (Algebra.smul_def _ _)).symm)⟩

theorem perfect_localization {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    [CharP S p] (h : Bijective fun x : R => x ^ p) : PerfectRing S p := by
  have : IsReduced S := isReduced_localizationPreserves M S
    ((isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun x e => h.1 (e.trans (zero_pow hp.out.ne_zero).symm))
  refine .ofSurjective _ _ fun x => ?_
  obtain ⟨⟨a, m⟩, e⟩ := IsLocalization.surj M x
  obtain ⟨a, rfl⟩ := h.2 a
  obtain ⟨b, hb⟩ := h.2 m
  have u := IsLocalization.map_units S m
  simp only [← hb, map_pow] at e u
  obtain ⟨y, hy⟩ := ((isUnit_pow_iff hp.out.ne_zero).1 u).dvd (a := algebraMap R S a)
  exact ⟨y, u.mul_right_cancel (by rw [e, hy, frobenius_def]; ring)⟩

variable [CharP k p]

theorem isUnit_map (pg : IsPGroup p E) (f : G →* E) {x : MonoidAlgebra k G} (hx : MonoidAlgebra.lift k k G 1 x ≠ 0) :
    IsUnit (mapDomainRingHom k f x) := by
  have : CharP (MonoidAlgebra k E) p := charP_of_injective_algebraMap' k p
  suffices h : IsNilpotent (mapDomainRingHom k f x - algebraMap k _ (MonoidAlgebra.lift k k G 1 x)) by
    simpa only [sub_add_cancel] using h.isUnit_add_right_of_commute (hx.isUnit.map (algebraMap k _)) (.all _ _)
  clear hx
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b h h' => simpa only [map_add, add_sub_add_comm] using (Commute.all _ _).isNilpotent_add h h'
  | single g c =>
    obtain ⟨n, hn⟩ := pg (f g)
    have : IsNilpotent (of k E (f g) - 1) := ⟨p ^ n, by rw [sub_pow_char_pow, ← map_pow, hn, map_one, one_pow, sub_self]⟩
    simpa [smul_sub, one_def] using this.smul c

variable (k) in
theorem exists_perfect [PerfectRing k p] (bij : Bijective fun g : G => g ^ p) :
    ∃ (P : Type) (_ : CommRing P) (_ : IsLocalRing P) (_ : CharP P p) (_ : PerfectRing P p) (a : k →+* P) (u : G →* P),
      ∀ (E : Type) [CommGroup E], IsPGroup p E → ∀ f : G →* E, ∃ φ : P →+* MonoidAlgebra k E,
        (∀ c, φ (a c) = single 1 c) ∧ ∀ g, φ (u g) = single (f g) 1 := by
  let 𝔪 := RingHom.ker (MonoidAlgebra.lift k k G 1)
  have : 𝔪.IsPrime := RingHom.ker_isPrime _
  let P := Localization.AtPrime 𝔪
  have : CharP (MonoidAlgebra k G) p := charP_of_injective_algebraMap' k p
  have ch : CharP P p := charP_of_injective_algebraMap' k p
  let e := (mapDomainRingEquiv k (MulEquiv.ofBijective (powMonoidHom p) bij)).trans (mapRingEquiv G (frobeniusEquiv k p))
  have he : (fun x : MonoidAlgebra k G => x ^ p) = e := funext fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [hp.out.ne_zero]
    | add a b h h' => rw [add_pow_char, h, h', map_add]
    | single g c => simp [e, frobenius_def]; rfl
  refine ⟨P, inferInstance, inferInstance, ch, perfect_localization 𝔪.primeCompl (he ▸ e.bijective),
    (algebraMap (MonoidAlgebra k G) P).comp singleOneRingHom, (algebraMap _ P).toMonoidHom.comp (of k G), fun E _ pg f =>
    ⟨IsLocalization.lift (M := 𝔪.primeCompl) (g := mapDomainRingHom k f) fun x => isUnit_map pg f x.2, ?_, ?_⟩⟩ <;> simp

end ArtinAllFields.SphereSpectrum.Point
