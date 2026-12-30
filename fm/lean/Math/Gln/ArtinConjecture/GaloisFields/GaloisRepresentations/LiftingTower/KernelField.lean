import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.ImageUnderFieldExtension

variable {A : Type} [CommRing A] {p : ℕ}

lemma chi_eq {x : Qb} {a a' : AbsGaloisRat} (h : a x = a' x) : chi x a = chi x a' := by
  simp only [chi, h]

lemma th_one (u : ℤˣ) : th u (1 : GL (Fin p) A) = 1 := by
  unfold th
  split
  · rfl
  · ext : 1
    simp [inverseTranspose₆]

lemma r_one {δ : Qb} {H : Subgroup AbsGaloisRat} {r : AbsGaloisRat → GL (Fin p) A} (h : IsTwistedGroupHom (chi δ) H r) : r 1 = 1 := by
  have e := h 1 H.one_mem 1 H.one_mem
  have h1 : chi δ (1 : AbsGaloisRat) = 1 := if_pos rfl
  rw [mul_one, h1, th, if_pos rfl] at e
  exact left_eq_mul.1 e

def Same (δ s : Qb) (r : AbsGaloisRat → GL (Fin p) A) (g g' : AbsGaloisRat) : Prop := r g = r g' ∧ g δ = g' δ ∧ g s = g' s

variable {δ s : Qb} {F : Fld} {r : AbsGaloisRat → GL (Fin p) A} {qd qs : ℚ}

lemma Same.mul (hd : δ ^ 2 = (qd : Qb)) (hs : s ^ 2 = (qs : Qb)) (h : IsTwistedGroupHom (chi δ) (Gal F) r)
    {a a' b b' : AbsGaloisRat} (ha : a ∈ Gal F) (ha' : a' ∈ Gal F) (hb : b ∈ Gal F) (hb' : b' ∈ Gal F)
    (h1 : Same δ s r a a') (h2 : Same δ s r b b') : Same δ s r (a * b) (a' * b') :=
  ⟨by rw [h a ha b hb, h a' ha' b' hb', h1.1, h2.1, chi_eq h1.2.1],
    mul_fix hd h1.2.1 h2.2.1, mul_fix hs h1.2.2 h2.2.2⟩

lemma Same.inv (hd : δ ^ 2 = (qd : Qb)) (hs : s ^ 2 = (qs : Qb)) (h : IsTwistedGroupHom (chi δ) (Gal F) r)
    {a a' : AbsGaloisRat} (ha : a ∈ Gal F) (ha' : a' ∈ Gal F) (h1 : Same δ s r a a') : Same δ s r a⁻¹ a'⁻¹ := by
  refine ⟨?_, by rw [inv_fix hd, inv_fix hd, h1.2.1], by rw [inv_fix hs, inv_fix hs, h1.2.2]⟩
  have e : ∀ x ∈ Gal F, r x⁻¹ = (th (chi δ x) (r x))⁻¹ := by
    intro x hx
    have e := h x⁻¹ (inv_mem hx) x hx
    rw [inv_mul_cancel, r_one h, chi_eq (a := x⁻¹) (a' := x) (inv_fix hd x)] at e
    exact eq_inv_of_mul_eq_one_left e.symm
  rw [e a ha, e a' ha', chi_eq h1.2.1, h1.1]

def sameImageSubgroup (hd : δ ^ 2 = (qd : Qb)) (hs : s ^ 2 = (qs : Qb)) (h : IsTwistedGroupHom (chi δ) (Gal F) r)
    (F₁ F₂ : Fld) (h1 : F ≤ F₁) (h2 : F₁ ≤ F₂) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal F₁ ∧ ∃ g' ∈ Gal F₂, Same δ s r g g'}
  mul_mem' := by
    rintro a b ⟨ha, a', ha', ea⟩ ⟨hb, b', hb', eb⟩
    exact ⟨mul_mem ha hb, a' * b', mul_mem ha' hb', Same.mul hd hs h (Gal_anti h1 ha)
      (Gal_anti (h1.trans h2) ha') (Gal_anti h1 hb) (Gal_anti (h1.trans h2) hb') ea eb⟩
  one_mem' := ⟨one_mem _, 1, one_mem _, rfl, rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨ha, a', ha', ea⟩
    exact ⟨inv_mem ha, a'⁻¹, inv_mem ha',
      Same.inv hd hs h (Gal_anti h1 ha) (Gal_anti (h1.trans h2) ha') ea⟩

lemma step_same {T T' B : Finset ℕ} {Fs F₁ F₂ : Fld} (hd : δ ^ 2 = (qd : Qb)) (hs : s ^ 2 = (qs : Qb))
    (h : IsTwistedGroupHom (chi δ) (Gal F) r) (hu : UnrOff δ F (fun P => (p : Zb) ∈ P ∨ ∃ l ∈ B, (l : Zb) ∈ P) r)
    (hp : p.Prime) (hB : ∀ l ∈ B, l.Prime) (hk : compositumField δ s F ≤ Fs ⊔ F₁) (h1 : F ≤ F₁)
    (hst : Step p T (insert p (T' ∪ B)) (Fs ⊔ F₁) F₁ F₂) :
    ∀ g ∈ Gal F₁, ∃ g' ∈ Gal F₂, Same δ s r g g' := by
  obtain ⟨⟨h2, hfd, -, -, ⟨l₀, hl₀, hdeg⟩, -, -⟩, -, l, ⟨hl, -, hl', hur⟩, P, ⟨hP, hlP⟩, σ, hσ, x, hx, hσx⟩ := hst
  obtain ⟨hlp, hlT, hlB⟩ : l ≠ p ∧ l ∉ T' ∧ l ∉ B := by simpa using hl'
  have hcop : ∀ q : ℕ, q.Prime → l ≠ q → (q : Zb) ∉ P := by
    intro q hq hne hqP
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hq).2 hne)
    have h1P : (1 : Zb) ∈ P := by
      have e : ((a : Zb) * (l : Zb) + (b : Zb) * (q : Zb)) = 1 := by exact_mod_cast hab
      exact e ▸ add_mem (Ideal.mul_mem_left _ _ hlP) (Ideal.mul_mem_left _ _ hqP)
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 h1P)
  obtain ⟨hσr, hσd⟩ := hu P hP (by
    rintro (hh | ⟨q, hq, hqP⟩)
    · exact hcop p hp hlp hh
    · exact hcop q (hB q hq) (fun e => hlB (e ▸ hq)) hqP) σ ⟨hσ.1, Gal_anti h1 hσ.2⟩
  have hs' : s ∈ (Fs ⊔ F₁) ⊔ cyc p :=
    le_sup_left (b := cyc p) (hk (le_sup_right (a := F) (IntermediateField.subset_adjoin ℚ _ (by simp))))
  have hσs : σ s = s := by simpa using hur P hP hlP σ hσ.1 1 s hs'
  let M := sameImageSubgroup hd hs h F₁ F₂ h1 h2
  have hM : M = Gal F₁ :=
    eq_top_of_prime h2 hl₀ hdeg M (fun g hg => ⟨Gal_anti h2 hg, g, hg, rfl, rfl, rfl⟩) (fun g hg => hg.1)
      (σ := σ) ⟨hσ.2, 1, one_mem _, by rw [hσr, r_one h], hσd, hσs⟩ (fun hh => hσx (mem_Gal.1 hh x hx))
  exact fun g hg => (show g ∈ M from hM ▸ hg).2

lemma exists_kernel [IsHausdorff (Ring.jacobson A) A] (hc : LocalLiftingRing.Cont (Gal F) (Ring.jacobson A) r)
    {S : Set (GL (Fin p) A)} (hS : S.Finite) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ (∀ g : AbsGaloisRat, ∀ h ∈ Gal E, g * h * g⁻¹ ∈ Gal E) ∧
      ∀ g ∈ Gal E ⊓ Gal F, r g ∈ S → r g = 1 := by
  have hU : ∀ X ∈ S, ∃ U ∈ nhds (1 : AbsGaloisRat), ∀ g ∈ U, g ∈ Gal F → r g = X → X = 1 := by
    intro X _
    by_cases hX : X = 1
    · exact ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ => hX⟩
    obtain ⟨i, j, hij⟩ : ∃ i j, (X.val - 1) i j ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hX (Units.ext (sub_eq_zero.1 (Matrix.ext hh)))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (X.val - 1) i j ∉ Ring.jacobson A ^ N := by
      by_contra hh
      push Not at hh
      exact hij (IsHausdorff.haus' (I := Ring.jacobson A) _ fun n => by
        rw [smul_eq_mul, Ideal.mul_top, SModEq.zero]; exact hh n)
    obtain ⟨U, hU, hU'⟩ := hc N
    exact ⟨U, hU, fun g hg hgF e => absurd (e ▸ hU' g hg hgF i j) hN⟩
  choose U hU1 hU2 using hU
  have hnh : (⋂ X : S, U X.1 X.2) ∈ nhds (1 : AbsGaloisRat) := by
    have : Finite S := hS
    exact Filter.iInter_mem.2 fun X => hU1 _ _
  have : Normal ℚ Qb := CharactersWithLocalConditions.instGal.to_normal
  obtain ⟨E, hfd, hn, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qb _).1 hnh
  refine ⟨E, hfd, ?_, fun g hg hgS => ?_⟩
  · intro g k hk
    refine mem_Gal.2 fun x hx => ?_
    have hgx : g⁻¹ x ∈ E :=
      (IntermediateField.normal_iff_forall_map_le'.1 hn g⁻¹) ⟨x, hx, rfl⟩
    show g (k (g⁻¹ x)) = x
    rw [mem_Gal.1 hk _ hgx]
    exact g.apply_symm_apply x
  · exact hU2 _ hgS g (Set.mem_iInter.1 (hE hg.1) ⟨_, hgS⟩) hg.2 rfl

end ArtinGaloisProofs.ImageUnderFieldExtension

namespace ArtinGalois.AutomorphyLiftingGlobalData
open ArtinGaloisProofs.ImageUnderFieldExtension

theorem ramificationRemovalReduction_holds : RamificationRemovalReduction := by
  intro hB21 p hfp δ s T T' B Fs F A _ r h7 hok hA hT hB hdis hFs hk hl hu hfin
  obtain ⟨d, -, hd⟩ := hok.im
  obtain ⟨qs, -, hs⟩ := hok.re
  have hd' : δ ^ 2 = (((-d : ℚ)) : Qb) := by rw [hd]; push_cast; rfl
  have : IsHausdorff (Ring.jacobson A) A := hA.isAdicComplete₂.toIsHausdorff
  have hFfd : FiniteDimensional ℚ F := hok.tr.1
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ := exists_reps F B (fun l hl => (hB l hl).pos) p
  have hE : ∀ P ∈ Z, ∃ E : Fld, FiniteDimensional ℚ E ∧ (∀ g : AbsGaloisRat, ∀ h ∈ Gal E, g * h * g⁻¹ ∈ Gal E) ∧
      ∀ g ∈ Gal E ⊓ Gal F, g ∈ Ine P → r g = 1 := by
    intro P hP
    obtain ⟨E, h1, h2, h3⟩ := exists_kernel hl.cont (hfin P (hZ1 P hP).1 (hZ1 P hP).2.1).1
    exact ⟨E, h1, h2, fun g hg hgI => h3 g hg ⟨g, ⟨hgI, hg.2⟩, rfl⟩⟩
  choose E hE1 hE2 hE3 using hE
  let H : Ideal Zb → Subgroup AbsGaloisRat := fun P => if h : P ∈ Z then DecompositionGroupAt P ⊓ Gal F ⊓ Gal (E P h) else ⊥
  have hT2 : ∀ P ∈ Z, P.IsMaximal ∧ ∀ l ∈ T, (l : Zb) ∉ P := by
    intro P hP
    obtain ⟨hm, -, q, hq, hqP⟩ := hZ1 P hP
    refine ⟨hm, fun l hl hlP => hm.ne_top ((Ideal.eq_top_iff_one P).2 ?_)⟩
    have hne : l ≠ q := fun e => Finset.disjoint_left.1 hdis hq (e ▸ hl)
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hT l hl) (hB q hq)).2 hne)
    have e : ((a : Zb) * (l : Zb) + (b : Zb) * (q : Zb)) = 1 := by exact_mod_cast hab
    exact e ▸ add_mem (Ideal.mul_mem_left _ _ hlP) (Ideal.mul_mem_left _ _ hqP)
  obtain ⟨m, t, ht, htop⟩ := (hB21 p T (insert p (T' ∪ B)) Fs hT hFs F hFfd (totReal_of_totallyReal hok.tr) Z hT2 hZ2).2 H
    (fun P hP => by
      simp only [H, dif_pos hP]
      refine ⟨inf_le_left, ⟨F ⊔ E P hP, ?_, ?_⟩, ?_⟩
      · have := hE1 P hP
        exact IntermediateField.finiteDimensional_sup F (E P hP)
      · exact le_inf (inf_le_inf_left _ (Gal_anti le_sup_left)) (inf_le_right.trans (Gal_anti le_sup_right))
      · intro g hg h hh
        exact ⟨(DecompositionGroupAt P ⊓ Gal F).mul_mem ((DecompositionGroupAt P ⊓ Gal F).mul_mem hg hh.1) ((DecompositionGroupAt P ⊓ Gal F).inv_mem hg),
          hE2 P hP g h hh.2⟩)
  have key : ∀ i, i ≤ m → F ≤ t i ∧ AutomorphyLiftingStatement.TR (t i) ∧ ∀ g ∈ Gal F, ∃ g' ∈ Gal (t i), Same δ s r g g' := by
    intro i
    induction i with
    | zero => intro _; rw [ht.1]; exact ⟨le_rfl, hok.tr, fun g hg => ⟨g, hg, rfl, rfl, rfl⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, -, h3⟩ := ih (Nat.le_of_lt hi)
      have hst := ht.2 i hi
      refine ⟨h1.trans hst.1.1, totallyReal_of_totReal hst.1.2.1 hst.1.2.2.2.1, fun g hg => ?_⟩
      obtain ⟨g', hg', e⟩ := h3 g hg
      obtain ⟨g'', hg'', e'⟩ := step_same hd' hs hl.hom hu hfp.out hB
        (hk.trans (sup_le_sup_left h1 _)) h1 hst g' hg'
      exact ⟨g'', hg'', e.1.trans e'.1, e.2.1.trans e'.2.1, e.2.2.trans e'.2.2⟩
  obtain ⟨hFt, htr, hsame⟩ := key m le_rfl
  refine ⟨m, t, ⟨ht.1, fun i hi => ?_⟩, ⟨htr, hok.im, hok.re, ?_⟩, ?_, ?_⟩
  · obtain ⟨h1, h2, l, ⟨ha, hb, hc, hd⟩, h3⟩ := ht.2 i hi
    exact ⟨h1, h2, l, ⟨ha, hb, fun hh => hc (by simp [hh]), hd⟩, h3⟩
  · intro hst
    refine hok.out (CharactersWithLocalConditions.mem_of_fixed (k := F) fun g hg => ?_)
    obtain ⟨g', hg', e⟩ := hsame g hg
    exact e.2.2.trans (mem_Gal.1 hg' s hst)
  · intro P hP hpP g hg
    have hgF : g ∈ Gal F := Gal_anti hFt hg.2
    by_cases hb : ∃ l ∈ B, (l : Zb) ∈ P
    swap
    · exact hu P hP (fun h => h.elim hpP hb) g ⟨hg.1, hgF⟩
    obtain ⟨P₀, hP₀, hsame⟩ := hZ3 P hP hpP hb
    have := (hZ1 P₀ hP₀).1
    obtain ⟨σ, hσ, rfl⟩ := trans_primes F P₀ P hsame
    have hgd : g δ = δ := (hfin _ hP hpP).2 g ⟨hg.1, hgF⟩
    refine ⟨?_, hgd⟩
    have hh := htop P₀ hP₀ σ hσ g ⟨Ine_le_Dec _ hg.1, hg.2⟩
    simp only [H, dif_pos hP₀] at hh
    have hI := mem_Ine_conj hg.1
    have hr : r (σ⁻¹ * g * σ) = 1 := hE3 P₀ hP₀ _ ⟨hh.2, hh.1.2⟩ hI
    have hdh : (σ⁻¹ * g * σ) δ = δ := ((hfin P₀ (hZ1 P₀ hP₀).1 (hZ1 P₀ hP₀).2.1).2 _ ⟨hI, hh.1.2⟩)
    have e1 : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
    have e2 : chi δ (σ * (σ⁻¹ * g * σ)) = chi δ σ := chi_eq (congrArg σ hdh)
    rw [e1, hl.hom _ (mul_mem hσ hh.1.2) _ (inv_mem hσ), e2, hl.hom _ hσ _ hh.1.2, hr, th_one, mul_one,
      ← hl.hom _ hσ _ (inv_mem hσ), mul_inv_cancel, r_one hl.hom]
  · intro g hg
    obtain ⟨hgF, hgd⟩ := mem_gal_and_fixes_of_mem_gal_adjoin hg
    obtain ⟨g', hg', e⟩ := hsame g hgF
    exact ⟨g', mem_gal_adjoin_of_fixes hg' (e.2.1.symm.trans hgd), e.1.symm⟩

end ArtinGalois.AutomorphyLiftingGlobalData
