import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open IsLocalRing

open _root_.ArtinAllFields.OperatorCalculus in
theorem ScalarKoszulComplex.choose_le_genEig {L κ : Type} [Field L] {c : ℕ} {r : Fin c → L} (z : ∀ i, r i = 0) {j} {Y Z : ArtinAllFields.OperatorCalculus.Cx L} {ι : kosLine r j ⟶ Y} {π} (e : Htpy (ι ≫ π) (𝟙 _))
    {t : κ → L} {T : κ → (Y ⟶ Y)} (h : ∀ a, Htpy (ι ≫ T a) (t a • ι) ∧ Htpy (T a ≫ π) (t a • π)) {q : Z ⟶ Y} (he : IsHomotopyEquivalence q) {U} (car : Carries q U T) {b : ℤ → ℕ}
    (fin : ∀ i, RankAt (.id L) (𝟙 Z) i (b i)) (k : ℕ) : c.choose k ≤ Module.finrank L (genEig Z U t (j - k)) := by
  obtain ⟨ι, π, e, h⟩ := Ret.trans (t := fun a => t a • 𝟙 _) ⟨ι, π, e, fun a => by simpa [Htpy] using (h a).imp_left (Nonempty.map Homotopy.symm)⟩
    (retract_and_retract_of_homotopyEquivalence he fun a => ⟨.ofEq (car a)⟩).2
  have := finite_homology (fin (j - k))
  have le := rank_le_genEig e (fun a => (h a).1) (j - k)
  rw [kosLine_eq, funext z, List.map_const', ← Module.finrank_eq_rank L (genEig ..)] at le
  simpa using Nat.cast_le.1 ((choose_le_rank ..).trans le)

variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {W B : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)] [∀ j, Module.Finite W (R j)] (𝒪 : OrdTh E W) [IsLocalRing A] [IsNoetherianRing A]
  [CommRing B] [ArtinSoluble.CA.IsCNL B] {y : Datum (N + 1) (StageRingProduct R) S} {x : StageRingProduct R →+* A} {δ : ArtinAllFields.Pt (OO W) (S.Tor (N + 1)) A} {f : A →+* B}
  (large : S.Large) (ok : y.Ok) (nb : y.Numbered) (l : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ)
include large ok nb l un

theorem Num.exists_summand (seed : S.IsSeedPt (δ.map f).centre) (tf : tors (OO W) _ ≤ RingHom.ker (δ.map f)) :
    ∃ r : Fin (codim (N + 1) S) → B, Ideal.span (Set.range r) = 𝒪.Th.sheet (δ.map f) ∧
    ∀ (C : Type) [CommRing C] [IsLocalRing C] (g : B →+* C) x', x' = (g.comp f).comp x → IsUnit (p * x' y.disc) →
      S.IsInterior (((δ.map f).map g).map (residue C)).chr → ∀ 𝒜, 𝒜 = ⊥ ∨ 𝒜 = ⊤ →
      ∃ (ι : kosLine (g ∘ r) (top (N + 1) D.K) ⟶ D.patchedFlagComplex x' 𝒜 y) (π : _ ⟶ _), ArtinAllFields.OperatorCalculus.Htpy (ι ≫ π) (𝟙 _) ∧ ∀ v ∉ S.primes, ∀ k,
        ArtinAllFields.OperatorCalculus.Htpy (ι ≫ D.patchedOperatorEnd x' 𝒜 (D.hecke _ S R v k) y) (g ((𝒪.Th.hecke (δ.map f) v).coeff k) • ι) ∧
        ArtinAllFields.OperatorCalculus.Htpy (D.patchedOperatorEnd x' 𝒜 (D.hecke _ S R v k) y ≫ π) (g ((𝒪.Th.hecke (δ.map f) v).coeff k) • π) := by
  obtain ⟨r, sp, h⟩ := ScalarKoszulComplex.ret_sheet 𝒪.real large (fun 𝒮 _ => ScalarKoszulComplex.real_comm 𝒪.κ 𝒮) seed tf
  refine ⟨r, sp, ?_⟩
  rintro C _ _ g _ rfl u int 𝒜 h𝒜
  obtain ⟨𝒮, su, e⟩ : ∃ 𝒮 : Set (S.Fam (N + 1)), S.IsSupport 𝒮 ∧ (𝒜 = D.supp 𝒮 ∨ 𝒮 = .univ ∧ 𝒜 = ⊤) := by
    obtain rfl | rfl := h𝒜
    exacts [⟨∅, fun _ _ _ => id, .inl (by ext; simp [Num.supp])⟩, ⟨.univ, fun _ _ _ => id, .inr ⟨rfl, rfl⟩⟩]
  obtain ⟨L, -, he⟩ := (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec.lift e ok l un
  obtain ⟨_, fin⟩ := (D.betti_and_perf_ocx ok (factorsThroughGerm_of_isLim l) h𝒜 nb).1
  have k := ScalarKoszulComplex.ret_patch L f g fin (isUnit_of_mul_isUnit_right u) _ fun a : {w // w ∉ S} × ℕ => he (F.prime a.1) (mt S.prime_mem_primes.1 a.1.2) a.2
  obtain ⟨ι, π, e, c⟩ := (h C g (isUnit_of_mul_isUnit_left u) int L.C 𝒮 su).trans k
  rw [show top (N + 1) D.K = CyclicPatchedModules.topDeg F (N + 1) by rw [top, D.deg_eq]; rfl]
  refine ⟨ι, π, e, fun v n k => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, F.prime w = v := ⟨_, F.prime_place v⟩
  have c := c (⟨w, mt S.prime_mem_primes.2 n⟩, k)
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at c
  exact ⟨⟨c.1.some.symm⟩, c.2⟩

theorem Num.choose_le {L : Type} [Field L] [CharZero L] (on : 𝒪.Th.IsPointOfSheet (δ.map f)) (g : B →+* L) (disc : g (f (x y.disc)) ≠ 0)
    (int : S.IsInterior ((δ.map f).map g).chr) {𝒜} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (k : ℕ) : (codim (N + 1) S).choose k ≤
    Module.finrank L (D.heckePart .univ (D.sop 𝒜 ((g.comp f).comp x) y) (fun v => (𝒪.Th.hecke (δ.map f) v).map g) (top (N + 1) D.K - k)) := by
  obtain ⟨r, sp, h⟩ := D.exists_summand 𝒪 large ok nb l un on.near.seed
    (Ideal.le_comap_of_map_le (le_sup_right.trans ((𝒪.real.partI.le_sheet large on.near).trans on.eq_bot.le)))
  obtain ⟨ι, π, e, c⟩ := h L g _ rfl (mul_ne_zero (NeZero.ne (p : L)) disc).isUnit
    (fun I k => int I ⟨k.1, fun a m => Units.ext ((residue L).injective (congrArg Units.val (k.2 a m)))⟩) 𝒜 h𝒜
  have ae := (factorsThroughGerm_of_isLim l).comp (g.comp f)
  obtain ⟨q, n, car, is⟩ := D.compare_ord ok ae h𝒜 nb
  obtain ⟨_, fin⟩ := Num.IsFin.betti (D := D) .ord ok ae h𝒜
  rw [Num.heckePart, funext fun a : (.univ \ S.primes : Set F.Prime) × ℕ => Polynomial.coeff_map (p := 𝒪.Th.hecke (δ.map f) a.1) g a.2]
  exact ScalarKoszulComplex.choose_le_genEig (fun i => (congrArg g (Ideal.span_eq_bot.1 (sp.trans on.eq_bot) _ ⟨i, rfl⟩)).trans (map_zero g)) e
    (fun a : (.univ \ S.primes : Set F.Prime) × ℕ => c a.1 a.1.2.2 a.2) (is.isHomotopyEquivalence_of_isog_of_isUnit (disc.isUnit.pow n)) (fun _ => car _) (fin.rankAt (by simp)) k

end ArtinAllFields.EF.Sh
