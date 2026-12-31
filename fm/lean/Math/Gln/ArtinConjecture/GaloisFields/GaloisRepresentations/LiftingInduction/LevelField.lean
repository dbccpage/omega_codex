import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.AdjointAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.AdjointCocycleLevel
variable {p : ℕ} [Fact p.Prime]

lemma sqrt_fix {δ s : Qb} {F : Fld} (ok : Ok δ s F) (g : G) : g δ = δ ∨ g δ = -δ := by
  obtain ⟨d, _, hd⟩ := ok.im
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  rw [← map_pow, hd, map_neg, map_ratCast]

lemma gal_mem {K : Fld} {g : G} (h : g ∈ Gal K) {x : Qb} (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x hx

lemma gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := IntermediateField.fixingSubgroup_antitone h

lemma generator_mem_adjoinField (δ : Qb) (F : Fld) : δ ∈ kF δ F :=
  (le_sup_right : IntermediateField.adjoin ℚ {δ} ≤ kF δ F) (IntermediateField.mem_adjoin_simple_self ℚ δ)

lemma adjoinField_le_compositumField (δ s : Qb) (F : Fld) : kF δ F ≤ compositumField δ s F :=
  sup_le_sup_left (IntermediateField.adjoin.mono ℚ _ _ (by simp)) F

lemma zeta_mem (n : ℕ) {z : Qb} (hz : z ^ n = 1) : z ∈ AutomorphyLiftingStatement.cyc n :=
  IntermediateField.subset_adjoin ℚ _ hz

lemma cyclotomicMod_eq_one (m : ℕ) {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) : epm p m g = 1 := by
  unfold epm
  rw [cyclotomicCharacter.toZModPow]
  symm
  refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
  have hz : (t : Qb) ^ p ^ m = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
  have e : g (t : Qb) = (t : Qb) := gal_mem hg (zeta_mem _ hz)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (t : Qb) = 1 := by simpa using hz
    simp [this]
  · have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, pow_one]
    exact e

lemma exists_mem_prime {P : Ideal Zb} (hP : P.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∈ P :=
  exists_prime_under P

lemma norm_modEq {F : Fld} {P : Ideal Zb} {φ : G} (m : ℕ) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (hφ : CharactersWithLocalConditions.IsFrob F P φ) (hc : φ ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) : DworkFamily.St.qN F P ≡ 1 [MOD p ^ m] := by
  obtain ⟨l, hl, h⟩ := exists_mem_prime hP
  have hpp : p.Prime := Fact.out
  have hcop : (p ^ m).Coprime l := ((Nat.coprime_primes hpp hl).2 (by rintro rfl; exact hp h)).pow_left m
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ m)
  have e := LocalLiftingRing.B.pow_fix hP hl h hcop hζ.pow_eq_one hφ.2
  rw [gal_mem hc (zeta_mem _ hζ.pow_eq_one)] at e
  have e' : ζ ^ DworkFamily.St.qN F P = ζ ^ 1 := by rw [pow_one]; exact e.symm
  have := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 e'
  rwa [← hζ.eq_orderOf] at this

lemma loc_fix {X : Type} [AddCommGroup X] {F : Fld} (hF : FiniteDimensional ℚ F) {P : Ideal Zb}
    (hP : P.IsMaximal) {φ : G} (hφ : CharactersWithLocalConditions.IsFrob F P φ⁻¹) {a : G → X →+ X}
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (N : Fld) (hN : FiniteDimensional ℚ N) (hu : ∀ u ∈ Gal N ⊓ Gal F, ∀ x, a u x = x)
    (hI : ∀ u ∈ Ine P ⊓ Gal F, ∀ x, a u x = x) {x : X} (hx : a φ x = x) :
    ∀ g ∈ loc F P, a g x = x := by
  intro g hg
  obtain ⟨k, σ, u, hσ, hul, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hF hP hφ N hN g hg
  have hiF : φ⁻¹ ∈ Gal F := hφ.1
  have hφF : φ ∈ Gal F := by simpa using inv_mem hiF
  have hi : a φ⁻¹ x = x := by
    conv_lhs => rw [← hx]
    rw [← hm _ hiF _ hφF, inv_mul_cancel, h1]
  have hk : ∀ k : ℕ, a (φ⁻¹ ^ k) x = x := by
    intro k
    induction k with
    | zero => rw [pow_zero, h1]
    | succ k ih => rw [pow_succ, hm _ (pow_mem hiF k) _ hiF, hi, ih]
  rw [hm _ (mul_mem hσ.2 (pow_mem hiF k)) _ hul.2, hu u ⟨huN, hul.2⟩, hm _ hσ.2 _ (pow_mem hiF k), hk,
    hI σ hσ]

section lvl
variable {A : Type} [CommRing A] {δ s : Qb} {F : Fld} {ρ : Rep p A}

lemma finiteDimensional_levelField {δ s : Qb} {F : Fld} (ok : Ok δ s F) : FiniteDimensional ℚ (kF δ F) := by
  have := ok.tr.1
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  exact IntermediateField.finiteDimensional_sup _ _

lemma small (ok : Ok δ s F) (hc : IsCompleteNoetherianLocal₅ p A) (hl : IsLift δ s F ρ) (hfin : (ρ '' (Gal F : Set G)).Finite) :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ kF δ F ≤ L ∧ ∀ g ∈ Gal L, ρ g = 1 := by
  have : IsAdicComplete (Ring.jacobson A) A := hc.isAdicComplete₂
  have sep : ∀ X : GL (Fin p) A, ∀ᶠ j : ℕ in Filter.atTop,
      (∀ a b, (X.val - 1) a b ∈ Ring.jacobson A ^ j) → X = 1 := by
    intro X
    by_cases hX : X = 1
    · exact Filter.Eventually.of_forall fun _ _ => hX
    obtain ⟨a, b, hab⟩ : ∃ a b, (X.val - 1) a b ≠ 0 := by
      by_contra h
      push Not at h
      refine hX (Units.ext (sub_eq_zero.1 ?_))
      ext a b
      exact h a b
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (X.val - 1) a b ∉ Ring.jacobson A ^ j := by
      by_contra h
      push Not at h
      refine hab (IsHausdorff.haus' (I := Ring.jacobson A) _ fun j => ?_)
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact h j
    filter_upwards [Filter.eventually_ge_atTop j] with i hi h
    exact absurd (Ideal.pow_le_pow_right hi (h a b)) hj
  obtain ⟨j, hj⟩ := (hfin.eventually_all.2 fun X _ => sep X).exists
  obtain ⟨U, hU, h⟩ := hl.cont j
  obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hU
  have := finiteDimensional_levelField ok
  refine ⟨L ⊔ kF δ F, IntermediateField.finiteDimensional_sup _ _, le_sup_right, fun g hg => ?_⟩
  have hgF : g ∈ Gal F := gal_anti ((le_sup_left : F ≤ kF δ F).trans le_sup_right) hg
  exact hj (ρ g) ⟨g, hgF, rfl⟩ (h g (hLU (gal_anti (le_sup_left : L ≤ L ⊔ kF δ F) hg)) hgF)

lemma level (ok : Ok δ s F) (hc : IsCompleteNoetherianLocal₅ p A) (hl : IsLift δ s F ρ) (hfin : (ρ '' (Gal F : Set G)).Finite)
    (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) ρ) :
    ∃ N : Fld, Lev F (fun P => (p : Zb) ∈ P) N ∧ ∀ g ∈ Gal N, ρ g = 1 ∧ g δ = δ := by
  obtain ⟨L, hL, hkL, hL1⟩ := small ok hc hl hfin
  have hr := hl.hom
  let K : Subgroup G :=
    { carrier := {g | g ∈ Gal F ∧ ρ g = 1 ∧ g δ = δ}
      one_mem' := ⟨(Gal F).one_mem, twistedHom_apply_one hr, rfl⟩
      mul_mem' := fun {a b} ha hb => ⟨(Gal F).mul_mem ha.1 hb.1,
        by rw [ghom_mul_right_of_eq_one hr ha.1 hb.1 hb.2.1, ha.2.1], by
          show a (b δ) = δ
          rw [hb.2.2, ha.2.2]⟩
      inv_mem' := fun {a} ha => ⟨(Gal F).inv_mem ha.1, by
        have e := ghom_mul_right_of_eq_one hr ((Gal F).inv_mem ha.1) ha.1 ha.2.1
        rw [inv_mul_cancel, twistedHom_apply_one hr] at e
        exact e.symm, by
        show a.symm δ = δ
        conv_lhs => rw [← ha.2.2]
        exact a.symm_apply_apply δ⟩ }
  have hLK : Gal L ≤ K := fun g hg =>
    ⟨gal_anti ((le_sup_left : F ≤ kF δ F).trans hkL) hg, hL1 g hg, gal_mem hg (hkL (generator_mem_adjoinField δ F))⟩
  have ho : IsOpen (K : Set G) := Subgroup.isOpen_mono hLK (IntermediateField.fixingSubgroup_isOpen L)
  have hgal : Gal (IntermediateField.fixedField K) = K :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨K, K.isClosed_of_isOpen ho⟩
  refine ⟨IntermediateField.fixedField K, ⟨?_, ⟨?_, ?_⟩, fun P hP hPp g hg => ?_⟩, fun g hg => ?_⟩
  · refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
    show IsOpen ((Gal (IntermediateField.fixedField K) : Subgroup G) : Set G)
    rw [hgal]
    exact ho
  · exact (IntermediateField.le_iff_le _ _).2 fun g hg => hg.1
  · intro g hg h hh
    rw [hgal] at hh ⊢
    have hgh : g * h ∈ Gal F := mul_mem hg hh.1
    refine ⟨mul_mem hgh (inv_mem hg), ?_, ?_⟩
    · rw [hr _ hgh _ (inv_mem hg), ghom_mul_right_of_eq_one hr hg hh.1 hh.2.1]
      have e : chi δ (g * h) = chi δ g := by
        simp [chi, AlgEquiv.mul_apply, hh.2.2]
      rw [e, ← hr _ hg _ (inv_mem hg), mul_inv_cancel, twistedHom_apply_one hr]
    · have hδ := sqrt_fix ok (g⁻¹)
      have e2 : g (g⁻¹ δ) = δ := g.apply_symm_apply δ
      show g (h (g⁻¹ δ)) = δ
      rcases hδ with a | a <;> rw [a] at e2 ⊢ <;> simp [hh.2.2] <;> simpa using e2
  · rw [hgal]
    exact ⟨hg.2, hu P hP hPp g hg⟩
  · rw [hgal] at hg
    exact hg.2

end lvl
end ArtinGaloisProofs.AdjointCocycleLevel
