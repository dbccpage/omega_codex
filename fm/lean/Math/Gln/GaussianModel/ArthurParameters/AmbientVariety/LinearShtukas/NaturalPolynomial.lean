import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.HomogeneousPolynomials

namespace ArthurParameters.Ambient.Poly

open MvPolynomial

variable {k A V : Type} [Field k] [Infinite k] [CommRing A] [Algebra k A] [Fintype V] [DecidableEq V] [Nontrivial V] {D : ℕ}

theorem exists_natural (Rel : ∀ (S : Type) [CommRing S] [Algebra k S], (A →ₐ[k] S) → (V → S) → S → Prop)
    (total : ∀ (S : Type) [CommRing S] [Algebra k S] a v i, IsUnit (v i) → ∃ r, Rel S a v r)
    (nat : ∀ (S T : Type) [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] (b : S →ₐ[k] T) a v r, Rel S a v r → Rel T (b.comp a) (b ∘ v) (b r))
    (scale : ∀ (S : Type) [CommRing S] [Algebra k S] (c : S) a v r r', IsUnit c → Rel S a v r → Rel S a (c • v) r' → r' = c ^ D * r) :
    ∃ P : MvPolynomial V A, P.IsHomogeneous D ∧ ∀ v r, Rel A (.id _ _) v r → Ideal.span (.range v) = ⊤ → eval v P = r := by
  have (i : V) : ∃ (e : ℕ) (P : MvPolynomial V A), ∀ (S : Type) [CommRing S] [Algebra k S] (f : MvPolynomial V A →ₐ[k] S) r,
      Rel S (f.comp (IsScalarTower.toAlgHom ..)) (f ∘ X) r → IsUnit (f (X i)) → r * f (X i) ^ e = f P := by
    let j := IsScalarTower.toAlgHom k (MvPolynomial V A) (Localization.Away (X i : MvPolynomial V A))
    obtain ⟨ρ, h⟩ := total _ (j.comp (IsScalarTower.toAlgHom ..)) (j ∘ X) i (IsLocalization.Away.algebraMap_isUnit _)
    obtain ⟨e, P, k : ρ * j _ ^ e = j P⟩ := IsLocalization.Away.surj (X i : MvPolynomial V A) ρ
    refine ⟨e, P, fun S _ _ f r h' u => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, AlgHom.comp g j = f := ⟨IsLocalization.Away.liftAlgHom _ u, AlgHom.ext fun _ => IsLocalization.lift_eq _ _⟩
    rw [scale S 1 _ _ _ r isUnit_one (nat _ _ g _ _ _ h) (by rwa [one_smul])]; simpa using congr(g $k)
  choose e P key using this
  let j := IsScalarTower.toAlgHom k (MvPolynomial V A) (FractionRing (MvPolynomial V A))
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have u (i : V) : IsUnit (j (X i)) := IsLocalization.map_units _ (⟨_, isRegular_X.mem_nonZeroDivisors⟩ : nonZeroDivisors _)
  obtain ⟨a, b, n⟩ := exists_pair_ne V
  obtain ⟨ρ, h⟩ := total _ (j.comp (IsScalarTower.toAlgHom ..)) (j ∘ X) a (u a)
  have gen (i : V) := key i _ j ρ h (u i)
  obtain ⟨Q, rfl⟩ : ∃ Q, j Q = ρ := by
    have : P a * X b ^ e b = P b * X a ^ e a := inj (by simp only [map_mul, map_pow, ← gen]; ring)
    obtain ⟨Q, k⟩ : X a ^ e a ∣ P a := by
      rw [X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]; ext α
      by_cases l : Finsupp.single a (e a) ≤ α
      · exact coeff_modMonomial_of_le _ l
      rw [coeff_modMonomial_of_not_le _ l]; rw [Finsupp.single_le_iff] at l
      simpa [X_pow_eq_monomial, coeff_mul_monomial', n, l] using congr(($this).coeff (α + .single b (e b)))
    exact ⟨Q, ((u a).pow (e a)).mul_right_cancel (by rw [gen, k, map_mul, map_pow, mul_comm])⟩
  replace key (i : V) (S : Type) [CommRing S] [Algebra k S] (f : MvPolynomial V A →ₐ[k] S) (r h) (u : IsUnit (f (X i))) : r = f Q :=
    (u.pow (e i)).mul_right_cancel (by rw [key i S f r h u, ← inj (a₁ := Q * X i ^ e i) (a₂ := P i) (by simp only [map_mul, map_pow, gen]), map_mul, map_pow])
  refine ⟨Q, fun α ne => by_contra fun n => ?_, fun v r h top => sub_eq_zero.1 ?_⟩
  · obtain ⟨c, z, n⟩ := exists_pow_ne k n
    let f := j.comp ((aeval (R := A) fun i : V => C (algebraMap k A c) * X i).restrictScalars k)
    have p : f ∘ X = algebraMap k (FractionRing (MvPolynomial V A)) c • (j ∘ X) := by ext; simp [f, ← j.commutes]
    have q : f.comp (IsScalarTower.toAlgHom k A _) = j.comp (IsScalarTower.toAlgHom ..) := by ext; simp [f]
    replace u : IsUnit ((f ∘ X) a) := p ▸ (z.isUnit.map _).mul (u a)
    obtain ⟨r, h'⟩ := total _ (f.comp (IsScalarTower.toAlgHom ..)) _ a u
    have := (key a _ f r h' u).symm.trans (scale _ _ _ _ _ r (z.isUnit.map _) h (q ▸ p ▸ h'))
    rw [← map_pow, ← Algebra.smul_def, ← map_smul] at this
    replace := (coeff_scale (fun _ => algebraMap k A c) Q α).symm.trans congr(($(inj this)).coeff α)
    rw [Finset.prod_pow_eq_pow_sum, ← map_pow, ← Algebra.smul_def, coeff_smul] at this
    exact n (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using smul_left_injective k ne this)
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ top _ ?_
  rintro ⟨_, i, rfl⟩
  let l := IsScalarTower.toAlgHom k A (Localization.Away (v i))
  have := key i _ (l.comp ((aeval (R := A) v).restrictScalars k)) (l r) (by convert nat _ _ l _ _ _ h <;> ext <;> simp)
    (by simpa [l] using IsLocalization.Away.algebraMap_isUnit (v i))
  simpa [mul_sub, sub_eq_zero] using IsLocalization.Away.exists_of_eq (v i) this.symm

end ArthurParameters.Ambient.Poly
