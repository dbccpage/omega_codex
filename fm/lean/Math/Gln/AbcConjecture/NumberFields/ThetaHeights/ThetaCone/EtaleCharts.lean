module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.TranscendenceDegree
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Etale
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ConeCharts

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

abbrev quot : Type := MvPolynomial P.Index ℤ ⧸ P.ideal

theorem mem_ideal_iff (G : MvPolynomial P.Index ℤ) : G ∈ P.ideal ↔ aeval P.allGen G = 0 :=
  RingHom.mem_ker

private theorem aeval_mem_adjoin (G : MvPolynomial P.Index ℤ) {S : Set (BaseField g)}
    (hS : Set.range P.allGen ⊆ S) : aeval P.allGen G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem algebraMap_mem_adjoin {F : BaseRing g} (hF : F ∈ modularRing g M) {S : Set (BaseField g)}
    (hS : Set.range P.allGen ⊆ S) : algebraMap (BaseRing g) (BaseField g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.exists_aeval_eq hF
  have h := P.aeval_mem_adjoin G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : BaseField g) * algebraMap (BaseRing g) (BaseField g) F) =
      algebraMap (BaseRing g) (BaseField g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (BaseField g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem det_updateCol_mem (f : Frame g M) (i : BaseIndex g) {F : BaseRing g}
    (hF : F ∈ modularRing g M) {S : Set (BaseField g)} (hS : Set.range P.allGen ⊆ S) :
    ((Matrix.of fun a j : BaseIndex g => jacobianDerivation a (P.allGen (Sum.inl (f j)))).updateCol i
      fun a => jacobianDerivation a (algebraMap (BaseRing g) (BaseField g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : BaseIndex g => jacobianDerivation a (P.allGen (Sum.inl (f j)))).updateCol i
      (fun a => jacobianDerivation a (algebraMap (BaseRing g) (BaseField g) F)) =
      Matrix.of fun a j => jacobianDerivation a (algebraMap (BaseRing g) (BaseField g)
        (Function.update (fun s => thetaNull M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, allGen]
  rw [heq, det_jacobianDerivation]
  exact P.algebraMap_mem_adjoin (modularJacobian_mem_modularRing hF f i) hS

private theorem injective_of_not_mem {c : ℕ} (W : Frame g M → MvPolynomial P.Index ℤ)
    (hW : ∀ f, aeval P.allGen (W f) = c * algebraMap (BaseRing g) (BaseField g) (frameForm M f))
    {f : Frame g M} (hf : W f ∉ P.ideal) : Function.Injective f := by
  intro i j hij
  by_contra hne
  apply hf
  rw [mem_ideal_iff, hW]
  have h := det_jacobianDerivation (fun s => thetaNull M (f s))
  rw [Matrix.det_zero_of_column_eq hne (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : BaseField g) * algebraMap (BaseRing g) (BaseField g) (modularJacobian fun s => thetaNull M (f s)) = 0
  rw [← h, mul_zero]

private theorem etale_of_subsingleton {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem exists_eqn_transport {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem exists_charts (hfin : ModularFinite g M) (htr : ModularTranscendence g M)
    (hrad : TransversalRadical g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.Index ℤ)
    (hWh : ∀ f, (W f).IsWeightedHomogeneous P.weight (frameDegree g))
    (hW : ∀ f, aeval P.allGen (W f) = c * algebraMap (BaseRing g) (BaseField g) (frameForm M f))
    (D : (Fin g → Characteristic g M) → MvPolynomial P.Index ℤ)
    (hDh : ∀ E, (D E).IsWeightedHomogeneous P.weight (g + 2))
    (hD : ∀ E, aeval P.allGen (D E) = c * algebraMap (BaseRing g) (BaseField g) (gradientForm M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.Index ℤ)
    (hchh : ∀ k, (ch k).IsWeightedHomogeneous P.weight (4 ^ g))
    (hch : ∀ k, ∃ n : (Characteristic g 2 → Characteristic g M) → ℤ,
      (∀ σ, n σ ≠ 0 → IsParityTransversal σ) ∧
        aeval P.allGen (ch k) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n)) :
    ∃ (a : ℤ) (m : ℕ) (chart : Fin m → Fin r × Frame g M × (Fin g → Characteristic g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((chart α).2.1 i) : P.Index))ᶜ : Finset P.Index) →
        MvPolynomial P.Index ℤ)
      (Δ : Fin m → MvPolynomial P.Index ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.ideal) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.weight e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((chart α).2.1 i) : P.Index))ᶜ : Finset P.Index) =>
          pderiv (j : P.Index) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.ideal, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (chart α).2.1 ∉ P.ideal ∧ D (chart α).2.2 ∉ P.ideal ∧
        C a * (ch (chart α).1 * D (chart α).2.2 * W (chart α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.ideal ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : BaseIndex g => algebraMap P.quot
          (Localization.Away (Ideal.Quotient.mk P.ideal (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.ideal (X (Sum.inl (f i)))) :
        MvPolynomial (BaseIndex g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.ideal (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → Characteristic g M) → MvPolynomial P.Index ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → Characteristic g M) // t x ∉ P.ideal}
  have hWΦ : ∀ l : Φ, W l.1.2.1 ∉ P.ideal := fun l h => l.2 (P.ideal.mul_mem_left _ h)
  have hDΦ : ∀ l : Φ, D l.1.2.2 ∉ P.ideal := fun l h =>
    l.2 (P.ideal.mul_mem_right (W l.1.2.1) (P.ideal.mul_mem_left (ch l.1.1) h))
  let fr : Φ → BaseIndex g ↪ P.Index := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.injective_of_not_mem W hW (hWΦ l))⟩
  have hval : ∀ l : Φ, aeval P.allGen (t l.1) ≠ 0 := fun l h => l.2 ((P.mem_ideal_iff _).2 h)
  let t' : Φ → BaseField g := fun l => (aeval P.allGen (t l.1))⁻¹
  have ht' : ∀ l, aeval P.allGen (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (hval l)
  let S : Φ → Set (BaseField g) := fun l => insert (t' l) (Set.range P.allGen)
  have hsub : ∀ l, Set.range P.allGen ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → BaseField g := fun l =>
    (c : BaseField g) * aeval P.allGen (ch l.1.1) * aeval P.allGen (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.aeval_mem_adjoin _ (hsub l)))
      (P.aeval_mem_adjoin _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hmat : ∀ l : Φ, (Matrix.of fun a j => jacobianDerivation a (P.allGen (fr l j))) =
      Matrix.of fun a j : BaseIndex g => jacobianDerivation a (P.allGen (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have hdet : ∀ l, w l * (Matrix.of fun a j => jacobianDerivation a (P.allGen (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : BaseIndex g => jacobianDerivation a (P.allGen (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => jacobianDerivation a
          (algebraMap (BaseRing g) (BaseField g) ((fun s => thetaNull M (l.1.2.1 s)) j)) := by
      ext a j; simp [allGen]
    rw [hmat, hm, det_jacobianDerivation]
    have hf : algebraMap (BaseRing g) (BaseField g) (modularJacobian fun s => thetaNull M (l.1.2.1 s)) =
        algebraMap (BaseRing g) (BaseField g) (frameForm M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.allGen (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.allGen (D l.1.2.2) * aeval P.allGen (W l.1.2.1) * t' l) *
        aeval P.allGen (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.aeval_mem_adjoin _ (hsub l)) (P.aeval_mem_adjoin _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => jacobianDerivation a (P.allGen (fr l j))).updateCol i
      fun a => jacobianDerivation a (P.allGen v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [hmat]
    rcases v with b | y
    · exact P.det_updateCol_mem l.1.2.1 i (thetaNull_mem_modularRing M b) (hsub l)
    · obtain ⟨nn, hnn, hchk⟩ := hch l.1.1
      obtain ⟨hfield, hint⟩ := P.aeval_mem_modularField (X (Sum.inr y))
      rw [aeval_X] at hfield hint
      obtain ⟨m, hm⟩ := exists_mul_pow_chiCombinationForm_mem hfin htr hrad hnn hfield hint
      obtain ⟨F, hF, hFeq⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M nn) with hχdef
      have hF' : algebraMap (BaseRing g) (BaseField g) F = P.allGen (Sum.inr y) * χ ^ m := by
        rw [← hFeq]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply hval l
        simp only [t, map_mul, hchk, h0, zero_mul]
      have hχS : χ ∈ Algebra.adjoin ℚ (S l) := hchk ▸ P.aeval_mem_adjoin _ (hsub l)
      have hχinv : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := hchk ▸ hinv l
      have hχm : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => jacobianDerivation a (P.allGen (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => jacobianDerivation a (algebraMap (BaseRing g) (BaseField g) F)) +
          (-(χ⁻¹ ^ m * ((m : BaseField g) * P.allGen (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => jacobianDerivation a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(jacobianDerivation a (P.allGen (Sum.inr y)))) * hχm
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem hχinv m) (P.det_updateCol_mem _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem hχinv m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem hχS _))))
          (P.det_updateCol_mem _ i (chiCombinationForm_mem_modularRing M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, heqn, hhom, hdetΔ, hspan, hdvd, hrad', het⟩ :=
    SmoothFamily.exists_cone_charts (K := ℚ) (H := BaseField g) (ι := BaseIndex g) P.weight P.allGen
      P.ideal P.mem_ideal_iff (fun G hG m => P.weightedHomogeneousComponent_mem_ideal hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((hchh l.1.1).mul (hDh l.1.2.2)).mul (hWh l.1.2.1)⟩) t' ht'
      (fun _ a => jacobianDerivation a) w hw hdet hs (P.trdeg_le htr)
  have htransport : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.Index))ᶜ :
      Finset P.Index) → MvPolynomial P.Index ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.Index))ᶜ :
        Finset P.Index) => pderiv (j : P.Index) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.Index) =>
        pderiv (j : P.Index) (eqn α i)).det :=
    fun α => exists_eqn_transport (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose eqn' hrange hdet' using htransport
  refine ⟨a, n, fun α => (frame α).1, eqn', Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : eqn' α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact heqn α j
  · intro α
    rw [hdet' α]
    exact hdetΔ α
  · intro α G hG
    rw [hrange α]
    exact hspan α G hG
  · intro α
    exact ⟨hWΦ _, hDΦ _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.ideal
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.ideal.mul_mem_left _ hx))
    · exact hrad' ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.ideal
    · have h0 : Ideal.Quotient.mk P.ideal (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.ideal.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.ideal (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.ideal (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact etale_of_subsingleton _
    · exact het ⟨(k, f, E), hx⟩

end ThetaPresentation

end AbcNumberFields.ThetaHeights
