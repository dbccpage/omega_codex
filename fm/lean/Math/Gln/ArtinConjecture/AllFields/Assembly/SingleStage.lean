import Gln.ArtinConjecture.AllFields.Assembly.Induction.CoefficientModules
import Gln.ArtinConjecture.AllFields.Assembly.Chart
import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.Main
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}

theorem stage {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (hA : CompactOpen S A) (J : Type) [Fintype J] (k g : ℕ) :
    ∃ c g' : ℕ, 0 < c ∧ ∀ (Λ : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ], IsNilpotent (p : Λ) → ∃ b : ℕ,
      ∀ (I : Ideal Λ) (χ₀ : Chars K N Λ) (T : MvPolynomial (Pl K × Fin N) Λ) (w : J ↪ Pl K) (ϖ : ∀ j, (Fv K (w j))ˣ)
        (e : ∀ j, Loc.units (Fv K (w j)) →* Polynomial Λ), I ≠ ⊤ →
      (∀ i ≤ N * (S.card + Fintype.card J), Small I _ ((χ₀.on S A).op Λ T) (k + i) g) →
      (∀ j, w j ∉ S ∧ (∀ x ∈ T.vars, x.1 ≠ w j) ∧ p ^ b ∣ Ideal.absNorm (w j).asIdeal - 1 ∧ Loc.IsUniformizer (ϖ j) ∧
        ∀ u i, (e j u - 1).coeff i ∈ I) →
      ∃ f, Distinguished I g' f ∧ ∀ (Λ' : Type) [CommRing Λ'] (π : Λ →+* Λ') (χ : Chars K N Λ'),
        (∀ v ∈ S, ∀ i, ∀ u ∈ A v, χ v i u = π (χ₀ v i u)) →
        (∀ j i (u : Loc.units (Fv K (w j))), χ (w j) i u = (e j u).eval₂ π (χ (w j) i (ϖ j))) →
        Null ((χ.on (S ∪ Finset.univ.map w) fun _ => ⊤).op Λ'
          ((MvPolynomial.C (c * ∏ j, disc fun i => χ (w j) i (ϖ j)) * MvPolynomial.map π (Polynomial.aeval T f)) ^ c))
          (k + N * (S.card + Fintype.card J)) := by
  obtain ⟨m, hm⟩ : ∃ m, ∏ v ∈ S, (A v).relIndex (Loc.units (Fv K v)) ^ N = m := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ Finset.prod_pos fun v h => pow_pos (Nat.pos_of_ne_zero (StageAnnihilator.relIndex_units (hA v h).2)) _
  refine ⟨m * 2 ^ (N * (S.card + Fintype.card J)), g * (N * (S.card + Fintype.card J) + 1), by positivity, fun Λ _ _ _ nil => ?_⟩
  obtain ⟨a, pa, ha⟩ := StageAnnihilator.exists_exponent nil
  refine ⟨a + a, fun I χ₀ T w ϖ e hI small h => ?_⟩
  choose hS hT dv hϖ he using h
  have two : IsUnit (2 : Λ) := by
    obtain ⟨r, rfl⟩ := hp.odd_of_ne_two odd
    exact (by simpa using nil.isUnit_sub_one : IsUnit (2 : Λ) ∧ IsUnit (r : Λ)).1
  obtain ⟨A', a1, a2⟩ := StageAnnihilator.SchwartzModule₂.exists_extend (β := fun v => Subgroup (Fv K v)ˣ) w (fun j => Loc.powUnits _ (p ^ a)) A
  obtain ⟨χ, c1, c2⟩ := StageAnnihilator.SchwartzModule₂.exists_extend (β := fun v => Fin N → (Fv K v)ˣ →* Λ) w (fun _ => 1) χ₀
  choose ϖ₀ h₀ using Loc.exists_isUniformizer (K := K)
  obtain ⟨ϖ', u1, u2⟩ := StageAnnihilator.SchwartzModule₂.exists_extend (β := fun v => (Fv K v)ˣ) w ϖ ϖ₀
  obtain ⟨e', e1, e2⟩ := StageAnnihilator.SchwartzModule₂.exists_extend (β := fun v => Loc.units (Fv K v) →* Polynomial Λ) w e fun _ => 1
  have card : (S ∪ Finset.univ.map w).card = S.card + Fintype.card J := by
    rw [Finset.card_union_of_disjoint (by simpa [Finset.disjoint_right] using hS), Finset.card_map, Finset.card_univ]
  have H : StageAnnihilator.Deep (S ∪ Finset.univ.map w) A' S A χ χ₀ w := by
    refine ⟨⟨Finset.subset_union_left, fun v p q => ?_, fun v p => ?_⟩, by simp, fun j => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, w j = v := by simpa [q] using p
      exact ⟨⟨j, rfl⟩, c1 j⟩
    · have n : v ∉ Set.range w := fun ⟨j, e⟩ => hS j (e ▸ p)
      exact ⟨n, a2 v n, c2 v n⟩
    · rw [a1]; exact Loc.isDeep_powUnits (w j) (by rw [← pow_add]; exact dv j) pa
  have all (v) : Loc.IsUniformizer (ϖ' v) ∧ ∀ u : Loc.units (Fv K v), e' v u - 1 ∈ I.map Polynomial.C ∧ (u.1 ∈ A' v → e' v u = 1) := by
    obtain ⟨j, rfl⟩ | n := em (v ∈ Set.range w)
    · rw [u1, e1, a1]
      refine ⟨hϖ j, fun u => ⟨Ideal.mem_map_C_iff.2 (he j u), fun q => ?_⟩⟩
      obtain ⟨y, hy, q⟩ := Loc.mem_powUnits.1 q
      rw [show u = (⟨y, hy⟩ : Loc.units (Fv K (w j))) ^ p ^ a from Subtype.ext q.symm, map_pow]
      exact ha I hI _ (Ideal.mem_map_C_iff.2 (he j _))
    · rw [u2 v n, e2 v n]; exact ⟨h₀ v, by simp⟩
  rw [← card] at small ⊢
  obtain ⟨f, hf, null⟩ := H.stage hA two hI (T := T) (fun x hx ⟨j, e⟩ => hT j x hx e.symm) (fun v => (all v).1) (e := e')
    (fun v u => ((all v).2 u).1) (fun v u => ((all v).2 u).2) small
  simp only [u1, e1, hm] at null
  refine ⟨f, hf, fun Λ' _ π χ' old new => StageAnnihilator.null_of_dvd (null Λ' π χ' old new) ?_⟩
  conv_rhs => rw [MvPolynomial.C_mul, mul_assoc, mul_pow, map_natCast]
  exact mul_dvd_mul (dvd_pow (Nat.cast_dvd_cast (dvd_mul_right _ _)) (by positivity)) (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ m0))
end ArtinAllFields.Top
