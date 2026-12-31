import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.Stalk
open IsLocalRing ArtinSoluble CA

variable {p : ℕ} {A B S S' K : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing S'] [Field K]

theorem complete_ker [IsCNL S] (r : S →+* K) : IsAdicComplete (RingHom.ker r) S :=
  isAdicComplete_of_le (le_maximalIdeal (RingHom.ker_ne_top r)) (IsNoetherian.noetherian _)

theorem lift [IsCNL S] [CharP K p] {f : A →+* B} (h : PEtale p f) {r : S →+* K} (su : Function.Surjective r) (a : A →+* S)
    (b : B →+* K) (e : b.comp f = r.comp a) : ∃! x : B →+* S, x.comp f = a ∧ r.comp x = b :=
  have := complete_ker r
  h.lift r su (by simp) a b e

theorem unique [IsCNL S] [IsCNL S'] [CharP K p] {f : A →+* S} {f' : A →+* S'} {r : S →+* K} {r' : S' →+* K} (h : PEtale p f)
    (h' : PEtale p f') (su : Function.Surjective r) (su' : Function.Surjective r') (e : r.comp f = r'.comp f') :
    ∃ g : S ≃+* S', (g : S →+* S').comp f = f' ∧ r'.comp g = r := by
  obtain ⟨g, ⟨a, b⟩, -⟩ := lift h su' f' r e
  obtain ⟨g', ⟨a', b'⟩, -⟩ := lift h' su f r' e.symm
  exact ⟨.ofRingHom g g'
    ((lift h' su' f' r' rfl).unique ⟨by rw [RingHom.comp_assoc, a', a], by rw [← RingHom.comp_assoc, b, b']⟩ ⟨rfl, rfl⟩)
    ((lift h su f r rfl).unique ⟨by rw [RingHom.comp_assoc, a, a'], by rw [← RingHom.comp_assoc, b', b]⟩ ⟨rfl, rfl⟩), a, b⟩

theorem exists_surjective [IsCNL A] [IsCNL S] (g : A →+* S) (r : S →+* K) (su : Function.Surjective (r.comp g)) {σ : Type} [Finite σ]
    (y : σ → S) (hy : ∀ i, r (y i) = 0) (le : maximalIdeal S ≤ (maximalIdeal A).map g ⊔ .span (.range y)) :
    ∃ φ : MvPowerSeries σ A →+* S, Function.Surjective φ ∧ (∀ a, φ (.C a) = g a) ∧ (∀ i, φ (.X i) = y i) ∧
      r.comp φ = (r.comp g).comp MvPowerSeries.constantCoeff := by
  have := complete_ker r
  obtain ⟨φ, hC, hX⟩ : ∃ φ : MvPowerSeries σ A →+* S, (∀ a, φ (.C a) = g a) ∧ ∀ i, φ (.X i) = y i := by
    let := g.toAlgebra
    obtain ⟨φ, h⟩ := exists_eval (R := A) (RingHom.ker r) y hy
    exact ⟨φ, φ.commutes, h⟩
  have e : r.comp φ = (r.comp g).comp MvPowerSeries.constantCoeff :=
    Iwasawa.Adic.series_ext ⊥ (by simp [hX, hy]) (by simp [MvPowerSeries.algebraMap_apply, hC]) (by simp [hX, hy])
  have su' : Function.Surjective (r.comp φ) := fun k => (su k).elim fun a h => ⟨.C a, by simpa [hC] using h⟩
  have k := ker_eq_maximalIdeal r (.of_comp (g := g) su)
  have m : (RingHom.ker (r.comp φ)).map φ = RingHom.ker r := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 le_rfl) (k.le.trans (le.trans (sup_le ?_ ?_)))
    · rw [← ker_eq_maximalIdeal _ su, Ideal.map_le_iff_le_comap]
      intro a h
      rw [Ideal.mem_comap, ← hC]
      exact Ideal.mem_map_of_mem _ (by simpa [hC] using h)
    · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      rw [← hX]
      exact Ideal.mem_map_of_mem _ (by simp [hX, hy])
  have : IsCNL (MvPowerSeries σ A) := {}
  have := complete_ker (r.comp φ)
  refine ⟨φ, surjective_of_mk_map_comp_surjective (I := RingHom.ker (r.comp φ)) φ (haus := by rw [m]; infer_instance) ?_, hC, hX, e⟩
  rw [m]
  rintro ⟨s⟩
  exact (su' (r s)).imp fun a h => Ideal.Quotient.eq.2 ((RingHom.sub_mem_ker_iff r).2 h)

open MvPolynomial in
theorem etale_poly {f : A →+* B} (h : PEtale p f) {σ : Type} (c : σ → B) :
    PEtale p (eval₂Hom (C.comp f) fun i => C (c i) + X i) := by
  intro R S _ _ π su nil pn a b e
  have eC (x) : b (C (f x)) = π (a (C x)) := by simpa using congr($e (C x))
  have eX (i) : b (C (c i)) + b (X i) = π (a (X i)) := by simpa using congr($e (X i))
  obtain ⟨g, ⟨h₁, h₂⟩, u⟩ := h R S π su nil pn (a.comp C) (b.comp C) (RingHom.ext eC)
  simp only [RingHom.ext_iff, RingHom.comp_apply] at h₁ h₂
  refine ⟨eval₂Hom g fun i => a (X i) - g (c i), ⟨ringHom_ext (by simp [h₁]) (by simp), ringHom_ext (by simp [h₂]) (by simp [h₂, ← eX])⟩, ?_⟩
  rintro G ⟨rfl, rfl⟩
  obtain rfl := u (G.comp C) ⟨RingHom.ext (by simp), rfl⟩
  exact ringHom_ext (by simp) (by simp)

open MonoidAlgebra in
theorem patch_twist (h : PEtale p (Int.castRingHom B)) {Γ : Type} [CommGroup Γ] (χ : Γ →* B) :
    IsPatch p ((algebraMap B (MonoidAlgebra B Γ)).toMonoidHom.comp χ * of B Γ) := by
  intro R S _ _ π su nil pn a b e
  have ex {B T : Type} [CommRing B] [CommRing T] {F G : MonoidAlgebra B Γ →+* T} (h : F.comp (algebraMap B _) = G.comp (algebraMap B _))
      (k : ∀ g, F (of B Γ g) = G (of B Γ g)) : F = G := ringHom_ext (fun b => congr($h b)) k
  have ex' {T : Type} [CommRing T] {F G : MonoidAlgebra B Γ →+* T} (h : F.comp (algebraMap B _) = G.comp (algebraMap B _))
      (k : ∀ g, F (algebraMap B _ (χ g) * of B Γ g) = G (algebraMap B _ (χ g) * of B Γ g)) : F = G := ex h fun g => by
    refine (((Group.isUnit g).map χ).map (F.comp (algebraMap B _))).mul_left_cancel (((map_mul F _ _).symm.trans (k g)).trans ?_)
    rw [h]; exact map_mul G _ _
  have L (g) := lift_of (R := ℤ) ((algebraMap B (MonoidAlgebra B Γ)).toMonoidHom.comp χ * of B Γ) g
  obtain ⟨w, ⟨-, h₂⟩, u⟩ := h R S π su nil pn (Int.castRingHom R) (b.comp (algebraMap B _)) (RingHom.ext_int _ _)
  obtain ⟨F, rfl, hF⟩ : ∃ F : MonoidAlgebra B Γ →+* R, F.comp (algebraMap B _) = w ∧
      ∀ g, F (algebraMap B _ (χ g) * of B Γ g) = a (of ℤ Γ g) := by
    let := w.toAlgebra
    refine ⟨MonoidAlgebra.lift B R Γ (w.toMonoidHom.comp (χ.comp invMonoidHom) * a.toMonoidHom.comp (of ℤ Γ)),
      AlgHom.comp_algebraMap _, fun g => ?_⟩
    rw [RingHom.coe_coe, map_mul, AlgHom.commutes, lift_of]
    change w (χ g) * (w (χ g⁻¹) * a _) = _
    rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mul]
  refine ⟨F, ⟨ex (RingHom.ext_int _ _) fun g => (congrArg F (L g)).trans (hF g), ex' h₂ fun g =>
    (congrArg π (hF g)).trans (congr($e (of ℤ Γ g)).symm.trans (congrArg b (L g)))⟩, ?_⟩
  rintro G ⟨rfl, rfl⟩
  exact ex' (u _ ⟨RingHom.ext_int _ _, rfl⟩) fun g => ((hF g).trans (congrArg G (L g))).symm

variable [Fact p.Prime]

theorem etale_series [IsNoetherianRing B] [FFinite p B] {f : A →+* B} (h : PEtale p f) {σ : Type} [Finite σ] (c : σ → B) :
    PEtale p (MvPolynomial.eval₂Hom (MvPowerSeries.C.comp f) fun i => .C (c i) + .X i) := by
  convert (PEtale.mvPowerSeries p B σ).comp (etale_poly h c)
  exact MvPolynomial.ringHom_ext (by simp) (by simp)

theorem etale_map [IsNoetherianRing A] [FFinite p A] [IsNoetherianRing B] [FFinite p B] {f : A →+* B} (h : PEtale p f) (σ : Type)
    [Finite σ] : PEtale p (MvPowerSeries.map (σ := σ) f) := by
  refine PEtale.of_comp ?_ (PEtale.mvPowerSeries p A σ)
  convert etale_series h (0 : σ → B)
  exact MvPolynomial.ringHom_ext (by simp) (by simp)

variable (p) in
theorem isFFinite [IsCNL S] [FFinite p K] {r : S →+* K} (su : Function.Surjective r) : FFinite p S :=
  have := complete_ker r
  .of_complete (RingHom.ker r) (.of_surjective (RingHom.quotientKerEquivOfSurjective su).symm.toRingHom (RingEquiv.surjective _))

variable (p K) in
theorem wittVector_isCompleteNoetherianLocal [CharP K p] [PerfectRing K p] : IsCNL (WittVector p K) :=
  { isAdicComplete := by rw [(WittVector.irreducible (k := K) p).maximalIdeal_eq]; infer_instance }

end ArtinAllFields.Stalk
