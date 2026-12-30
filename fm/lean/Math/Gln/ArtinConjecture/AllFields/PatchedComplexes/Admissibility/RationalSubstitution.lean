import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
namespace ArtinAllFields.CyclicPatchedModules.AdicRationalitySubstitution
open IsLocalRing Ideal.Quotient
variable {p r : ℕ} [Fact p.Prime] {B Y : Type} [CommRing B] [CommRing Y]

variable (p r) in
abbrev P := MvPowerSeries (Fin r) ℤ_[p]

variable (p r) in
theorem etale : PEtale p (MvPolynomial.eval₂Hom (Int.castRingHom (P p r)) MvPowerSeries.X) := fun R S _ _ π su nil hp a b e => by
  obtain ⟨c, ⟨-, hc⟩, un⟩ := PEtale.padicInt p R S π su nil hp (Int.castRingHom R) (b.comp MvPowerSeries.C) (Subsingleton.elim ..)
  obtain ⟨g, ⟨h, k⟩, un'⟩ := PEtale.mvPowerSeries p ℤ_[p] (Fin r) R S π su nil hp (MvPolynomial.eval₂Hom c fun i => a (.X i)) b
    (MvPolynomial.ringHom_ext (fun x => by simpa using congr($hc.symm x)) fun i => by simpa using congr($e (.X i)))
  refine ⟨g, ⟨MvPolynomial.ringHom_ext (by simp) fun i => by simpa using congr($h (.X i)), k⟩, ?_⟩
  rintro g' ⟨rfl, rfl⟩
  obtain rfl := un (g'.comp MvPowerSeries.C) ⟨Subsingleton.elim .., rfl⟩
  exact un' _ ⟨MvPolynomial.ringHom_ext (by simp) (by simp), rfl⟩

theorem ext' (I : Ideal Y) [IsHausdorff I Y] (hp : (p : Y) ∈ I) {u v : P p r →+* Y} (e : ∀ k, u (.X k) = v (.X k)) (c : ∀ x, u x - v x ∈ I) : u = v :=
  (etale p r).ext I (I.le_radical hp) (MvPolynomial.ringHom_ext (by simp) (by simpa using e)) c

theorem congr_mod [IsLocalRing Y] [IsNoetherianRing Y] (hp : (p : Y) ∈ maximalIdeal Y) {I : Ideal Y} (u v : P p r →+* Y) (e : ∀ k, u (.X k) - v (.X k) ∈ I)
    (c : ∀ x, u x - v x ∈ maximalIdeal Y) (x) : u x - v x ∈ I := by
  rcases eq_or_ne I ⊤ with rfl | ne
  · trivial
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective
  exact Ideal.Quotient.eq.1 (RingHom.congr_fun (ext' (maximalIdeal _) (map_nonunit (Ideal.Quotient.mk I) _ hp) (u := (Ideal.Quotient.mk I).comp u) (v := (Ideal.Quotient.mk I).comp v)
    (fun k => Ideal.Quotient.eq.2 (e k)) fun x => map_nonunit (Ideal.Quotient.mk I) _ (c x)) x)

theorem exists_lift [ArtinSoluble.CA.IsCNL B] (g : B →+* Y) {I : Ideal Y} (ne : I ≠ ⊤) (hp : (p : Y) ∈ I) (φ : P p r →+* Y) (im : ∀ x, ∃ b, φ x - g b ∈ I) (b : Fin r → B)
    (hb : ∀ k, φ (.X k) - g (b k) ∈ I) : ∃ u : P p r →+* B, (∀ k, u (.X k) = b k) ∧ ∀ x, φ x - g (u x) ∈ I := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  obtain ⟨C, _, _, π, v, su, z, h⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Nontrivial C) (π : B →+* C) (v : P p r →+* C), Function.Surjective π ∧ (p : C) = 0 ∧
      ∀ x b, v x = π b ↔ φ x - g b ∈ I :=
    ⟨((Ideal.Quotient.mk I).comp g).range, inferInstance, inferInstance, RingHom.rangeRestrict _,
      ((Ideal.Quotient.mk I).comp φ).codRestrict _ fun x => (im x).imp fun _ h => (Ideal.Quotient.eq.2 h).symm, RingHom.rangeRestrict_surjective _,
      Subtype.ext (eq_zero_iff_mem.2 hp), fun _ _ => Subtype.ext_iff.trans Ideal.Quotient.eq⟩
  simp only [← h] at hb ⊢
  have := IsLocalRing.of_surjective' π su
  have := IsLocalHom.of_surjective π su
  have := isNoetherianRing_of_surjective _ _ π su
  have : IsAdicComplete (RingHom.ker ((residue C).comp π)) B := by rw [← RingHom.comap_ker, ker_residue, maximalIdeal_comap]; infer_instance
  obtain ⟨u, ⟨e, k⟩, -⟩ := (etale p r).lift ((residue C).comp π) (residue_surjective.comp su) (by rw [← map_natCast (residue C), z, map_zero]; exact .zero)
    (MvPolynomial.eval₂Hom (Int.castRingHom B) b) ((residue C).comp v) (MvPolynomial.ringHom_ext (by simp) (by simp [hb]))
  replace e (i) : u (.X i) = b i := by simpa using congr($e (.X i))
  exact ⟨u, e, RingHom.congr_fun (ext' (v := π.comp u) (maximalIdeal C) (by simp [z]) (by simp [hb, e]) fun x => Ideal.Quotient.eq.1 congr($k.symm x))⟩

theorem exists_frac (M : Submonoid B) {K : Ideal B} (hp : (p : B) ∈ K) (u : P p r →+* B) (d : Fin r → M) (b : Fin r → B) (h : ∀ k, d k * u (.X k) - b k ∈ K) (m : ℕ) (x) :
    ∃ d' ∈ M, ∃ b', ∀ {Y : Type} [CommRing Y] (g : B →+* Y) (φ : P p r →+* Y) (I N : Ideal Y), K ≤ I.comap g → I ^ (m + 1) ≤ N → (∀ d ∈ M, ∀ y, g d * y ∈ N → y ∈ N) →
      (∀ x, φ x - g (u x) ∈ I) → (∀ k, g (d k) * φ (.X k) - g (b k) ∈ N) → g d' * φ x - g b' ∈ N := by
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : CommRing L) (_ : Algebra B L), IsLocalization M L := ⟨Localization M, inferInstance, inferInstance, inferInstance⟩
  let J := K.map (algebraMap B L)
  have le : J ^ (m + 1) ≤ J := J.pow_le_self m.succ_ne_zero
  obtain ⟨v, ⟨e, k⟩, -⟩ := etale p r _ _ (factor le) (factor_surjective le) ⟨m + 1, by rw [factor_ker, ← Ideal.map_pow _ J, Ideal.map_quotient_self]; rfl⟩
    ⟨m + 1, eq_zero_iff_mem.2 (J.pow_mem_pow (x := p) (by simpa using K.mem_map_of_mem (algebraMap B L) hp) _)⟩
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun k => Ideal.Quotient.mk _ (IsLocalization.mk' L (b k) (d k))) ((Ideal.Quotient.mk J).comp ((algebraMap B L).comp u))
    (MvPolynomial.ringHom_ext (by simp) fun k => by
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', factor_mk, Ideal.Quotient.eq]
      exact (J.unit_mul_mem_iff_mem (IsLocalization.map_units L (d k))).1 (by simpa [mul_sub] using K.mem_map_of_mem (algebraMap B L) (h k)))
  obtain ⟨⟨b', d'⟩, hx⟩ := (mk_surjective.comp (IsLocalization.mk'_surjective (S := L) M)) (v x)
  refine ⟨d', d'.2, b', fun {Y} _ g φ I N hK hN reg c hv => ?_⟩
  obtain ⟨Z, _, t, ker, un⟩ : ∃ (Z : Type) (_ : CommRing Z) (t : Y →+* Z), (∀ y, y ∈ N ↔ t y = 0) ∧ ∀ d : M, IsUnit (t.comp g d) :=
    ⟨FractionRing (Y ⧸ N), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk N), fun _ => ((IsFractionRing.to_map_eq_zero_iff (R := Y ⧸ N)).trans eq_zero_iff_mem).symm,
      fun d => IsLocalization.map_units (M := nonZeroDivisors (Y ⧸ N)) _
        ⟨_, mem_nonZeroDivisors_iff_left.2 (mk_surjective.forall.2 fun y z => eq_zero_iff_mem.2 (reg d d.2 y (eq_zero_iff_mem.1 z)))⟩⟩
  have nil : I.map t ^ (m + 1) = ⊥ := by rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]; exact fun y h => (ker y).1 (hN h)
  have hJ : J ≤ (I.map t).comap (IsLocalization.lift (S := L) un) := Ideal.map_le_iff_le_comap.2 fun b h => by simpa using I.mem_map_of_mem t (hK h)
  let w := Ideal.Quotient.lift (J ^ (m + 1)) (IsLocalization.lift un) fun y h => nil.le (Ideal.le_comap_pow _ _ (Ideal.pow_right_mono hJ _ h))
  have iff (y b) (d : M) : g d * y - g b ∈ N ↔ t y = w (Ideal.Quotient.mk _ (IsLocalization.mk' L b d)) := by
    rw [ker, map_sub, map_mul, sub_eq_zero, eq_comm, eq_comm (a := t y)]
    exact (IsLocalization.lift_mk'_spec un ..).symm
  have : IsHausdorff (I.map t) Z := ⟨fun x h => by simpa [nil] using h (m + 1)⟩
  refine (iff ..).2 ((RingHom.congr_fun (ext' (I.map t) (by simpa using I.mem_map_of_mem t (hK hp)) (u := t.comp φ) (v := w.comp v)
    (fun i => ((iff ..).1 (hv i)).trans (congrArg w (by simpa using congr($e.symm (.X i))))) fun x => ?_) x).trans (congrArg w hx.symm))
  obtain ⟨y, hy⟩ := mk_surjective (v x)
  replace k := congr($k x)
  simp only [RingHom.comp_apply, ← hy, factor_mk, Ideal.Quotient.eq] at k
  simpa [← hy, w] using! sub_mem (I.mem_map_of_mem t (c x)) (Ideal.mem_comap.1 (hJ k))

end ArtinAllFields.CyclicPatchedModules.AdicRationalitySubstitution
