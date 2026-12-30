import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CharacterPartDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimitiveIdempotent.IdempotentSplitting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.ComplexEndomorphismFinite
open CategoryTheory IsLocalRing ArtinAllFields.OperatorCalculus ArtinAllFields.OperatorCalculus.Mod Polynomial ArtinAllFields.EF.RankInduction₂.Ex

variable {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B]

theorem exists_bounded {Ω : Type*} [Monoid Ω] (X : OrdinaryComplexParts B Ω) (fin : X.IsFin) : ∃ (P : Cx B) (S : Finset ℤ),
    (∀ i, Module.Free B (P.X i) ∧ Module.Finite B (P.X i)) ∧ (∀ i ∉ S, Subsingleton (P.X i)) ∧ Nonempty (HomotopyEquiv P X.X) := by
  obtain ⟨u, hu, r, hb⟩ := fin.perf
  obtain ⟨P, ff, -, he⟩ := hb.exists_minimal hu fin.bd
  refine ⟨P, r.support, fun i => ⟨(ff i).1, (ff i).2.1⟩, fun i hi => ?_, he⟩
  have := (ff i).1
  have := (ff i).2.1
  have h0 : Module.finrank B (P.X i) = 0 := Nat.le_zero.1 ((ff i).2.2.trans (by simpa using hi))
  have : IsEmpty (Module.Free.ChooseBasisIndex B (P.X i)) := by
    rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_chooseBasisIndex]; exact h0
  exact (Module.Free.chooseBasis B (P.X i)).repr.toEquiv.subsingleton

omit [ArtinSoluble.CA.IsCNL B] in
theorem span_mul_mem {A : Type*} [Ring A] [Algebra B A] {s : Set A} (hs : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) {x y : A}
    (hx : x ∈ Submodule.span B s) (hy : y ∈ Submodule.span B s) : x * y ∈ Submodule.span B s := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hs a ha b hb

omit [ArtinSoluble.CA.IsCNL B] in
theorem aeval_mem {A : Type*} [Ring A] [Algebra B A] {E : Submodule B A} (one : (1 : A) ∈ E)
    (mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E) {x : A} (hx : x ∈ E) (p : B[X]) : aeval x p ∈ E := by
  have pw (n : ℕ) : x ^ n ∈ E := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ]; exact mul _ ih _ hx
  rw [aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (pw i)

theorem exists_prim' {Ω : Type*} {α : Type} [Monoid Ω] [Finite α] (X : α → OrdinaryComplexParts B Ω) (fin : ∀ a, (X a).IsFin)
    {𝔐 : Submonoid Ω} {θ : Ω → B} (one : residue B (θ 1) = 1)
    (mul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, residue B (θ (T * T')) = residue B (θ T) * residue B (θ T')) :
    ∃ e, Unital 𝔐 θ e ∧ ∀ a, (X a).Prim 𝔐 θ e := by
  choose P S hff hz he using fun a => exists_bounded (X a) (fin a)
  have : ∀ a i, Module.Free B ((P a).X i) := fun a i => (hff a i).1
  have : ∀ a i, Module.Finite B ((P a).X i) := fun a i => (hff a i).2
  have : ∀ a, Module.Finite B (P a ⟶ P a) := fun a => finite_end (P a) (S a) (hz a)
  have : ∀ a, Module.Finite B (HomotopyEnd (X a).X) := fun a => finite_ho (he a).some
  have : Module.Finite B (ResidueField B) :=
    Module.Finite.of_surjective (Algebra.linearMap B (ResidueField B)) residue_surjective
  let A := ResidueField B × ((a : α) → HomotopyEnd (X a).X)
  have : Module.Finite B A := inferInstance
  choose F hF using fun a => (fin a).hom
  let ψ : Ω → A := fun T => (residue B (θ T), fun a => cl ((X a).op T))
  let lin : (Ω →₀ B) →ₗ[B] A := Finsupp.linearCombination B ψ
  have L1 (z : Ω →₀ B) : (lin z).1 = residue B (Finsupp.linearCombination B θ z) := by
    have e1 := Finsupp.apply_linearCombination B (LinearMap.fst B (ResidueField B) ((a : α) → HomotopyEnd (X a).X)) ψ z
    have e2 := Finsupp.apply_linearCombination B (Algebra.linearMap B (ResidueField B)) θ z
    show (LinearMap.fst B (ResidueField B) ((a : α) → HomotopyEnd (X a).X)) (lin z) =
      (Algebra.linearMap B (ResidueField B)) ((Finsupp.linearCombination B θ) z)
    rw [e1, e2]
    rfl
  have L2 (z : Ω →₀ B) (a : α) : (lin z).2 a = cl ((X a).act z) := by
    have e1 := Finsupp.apply_linearCombination B (LinearMap.proj a ∘ₗ LinearMap.snd B (ResidueField B) ((a : α) → HomotopyEnd (X a).X)) ψ z
    have e2 := Finsupp.apply_linearCombination B (clHom (Z := (X a).X)).toLinearMap (X a).op z
    show (LinearMap.proj a ∘ₗ LinearMap.snd B (ResidueField B) ((a : α) → HomotopyEnd (X a).X)) (lin z) =
      (clHom (Z := (X a).X)).toLinearMap (Finsupp.linearCombination B (X a).op z)
    rw [e1, e2]
    rfl
  let E := Submodule.span B (ψ '' (𝔐 : Set Ω))
  have ψ1 : ψ 1 = 1 := by
    refine Prod.ext one (funext fun a => ?_)
    change cl ((X a).op 1) = 1
    rw [← hF a, map_one]
    exact map_one (clHom (Z := (X a).X))
  have ψmul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, ψ (T * T') = ψ T * ψ T' := by
    intro T hT T' hT'
    refine Prod.ext (mul T hT T' hT') (funext fun a => ?_)
    change cl ((X a).op (T * T')) = cl ((X a).op T) * cl ((X a).op T')
    rw [← hF a, map_mul]
    exact map_mul (clHom (Z := (X a).X)) _ _
  have E1 : (1 : A) ∈ E := ψ1 ▸ Submodule.subset_span ⟨1, 𝔐.one_mem, rfl⟩
  have Emul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E := fun x hx y hy =>
    span_mul_mem (s := ψ '' (𝔐 : Set Ω)) (fun _ ⟨T, hT, e⟩ _ ⟨T', hT', e'⟩ => ⟨T * T', 𝔐.mul_mem hT hT', by rw [← e, ← e', ψmul T hT T' hT']⟩) hx hy
  have : IsNoetherian B A := inferInstance
  let idem : Set A := {e | e ∈ E ∧ e * e = e ∧ e.1 = 1}
  let N : A → Submodule B A := fun e => E.map (LinearMap.mulLeft B (1 - e))
  obtain ⟨_, ⟨e, ⟨heE, hee, he1⟩, rfl⟩, mx⟩ :=
    set_has_maximal_iff_noetherian.2 this (N '' idem) ⟨N 1, 1, ⟨E1, mul_one 1, rfl⟩, rfl⟩
  have minimal : ∀ f ∈ idem, e * f = f → f * e = f → f = e := by
    rintro f ⟨hfE, hff, hf1⟩ ef fe
    have le : N e ≤ N f := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨(1 - e) * y, ?_, ?_⟩
      · rw [sub_mul, one_mul]; exact E.sub_mem hy (Emul _ heE _ hy)
      · change (1 - f) * ((1 - e) * y) = (1 - e) * y
        rw [← mul_assoc]
        congr 1
        rw [sub_mul, one_mul, mul_sub, mul_one, fe]; abel
    have eq : N f = N e := (eq_of_le_of_not_lt le (mx _ ⟨f, ⟨hfE, hff, hf1⟩, rfl⟩)).symm
    have : 1 - f ∈ N e := eq ▸ ⟨1, E1, by simp⟩
    obtain ⟨y, -, hy⟩ := this
    have := congrArg (e * ·) hy
    simp only [LinearMap.mulLeft_apply] at this
    rw [← mul_assoc, mul_sub, mul_one, hee, sub_self, zero_mul, mul_sub, mul_one, ef] at this
    exact (sub_eq_zero.1 this.symm).symm
  obtain ⟨c, hc, hce⟩ := (Finsupp.mem_span_image_iff_linearCombination B).1 heE
  have hce' : lin c = e := hce
  refine ⟨c, ⟨fun T hT => (Finsupp.mem_supported _ _).1 hc hT, (residue_ne_zero_iff_isUnit _).1 (by rw [← L1, hce', he1]; exact one_ne_zero)⟩,
    fun a => ?_⟩
  have Ea : cl ((X a).act c) = e.2 a := by rw [← L2, hce']
  have hidem : Htpy ((X a).act c ≫ (X a).act c) ((X a).act c) := by
    rw [htpy_iff, CategoryTheory.Functor.map_comp]
    change cl ((X a).act c) * cl ((X a).act c) = cl ((X a).act c)
    rw [Ea]; exact congrFun (congrArg Prod.snd hee) a
  obtain ⟨Q, ι, π, ffQ, mQ, ιπ, πι⟩ := exists_part (S a) (hz a) (he a).some ((X a).act c) hidem
  refine ⟨⟨Q, ι, π, ffQ, mQ, ιπ, πι⟩, fun z hz => ?_⟩
  have hζ : lin z ∈ E := (Finsupp.mem_span_image_iff_linearCombination B).2 ⟨z, (Finsupp.mem_supported _ _).2 (fun T hT => hz.supp T hT), rfl⟩
  set ζ := lin z with hζdef
  set x := e * ζ * e with hxdef
  have hxE : x ∈ E := Emul _ (Emul _ heE _ hζ) _ heE
  obtain ⟨q, hu, hj⟩ := exists_fitting_quasi_inverse (B := B) x
  set u := aeval x q with hudef
  have cux : Commute u x := by simpa [u] using ((Polynomial.commute_X q).map (aeval x)).symm
  have ex : e * x = x := by simp only [x, ← mul_assoc, hee]
  have xe : x * e = x := by simp only [x, mul_assoc, hee]
  set f := u * x with hfdef
  have hfE : f ∈ E := by
    have : f = aeval x (q * Polynomial.X) := by simp [f, u]
    rw [this]; exact aeval_mem E1 Emul hxE _
  have hff : f * f = f := by
    simp only [f]
    rw [mul_assoc, ← mul_assoc x u x, ← cux.eq, mul_assoc u x x, ← mul_assoc u u (x * x), ← mul_assoc (u * u) x x, hu]
  have ef : e * f = f := by simp only [f]; rw [cux.eq, ← mul_assoc, ex]
  have fe : f * e = f := by simp only [f]; rw [mul_assoc, xe]
  have χx : x.1 = residue B (Finsupp.linearCombination B θ z) := by
    change e.1 * ζ.1 * e.1 = _
    rw [he1, one_mul, mul_one]; exact L1 z
  have χx0 : x.1 ≠ 0 := by rw [χx]; exact (residue_ne_zero_iff_isUnit _).2 hz.unit
  have hf1 : f.1 = 1 := by
    have i : f.1 * f.1 = f.1 := by rw [← Prod.fst_mul, hff]
    by_contra h
    have h0 : f.1 = 0 := by
      have : f.1 * (f.1 - 1) = 0 := by rw [mul_sub, mul_one, i, sub_self]
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h)
    obtain ⟨b, hb⟩ := residue_surjective (x.1)⁻¹
    have k : RingHom.fst (ResidueField B) ((a : α) → HomotopyEnd (X a).X) (1 - aeval x (C b) * (x * (1 - u * x))) = 0 := by
      rw [map_sub, map_one, map_mul, map_mul, map_sub, map_one, aeval_C]
      change 1 - residue B b * (x.1 * (1 - f.1)) = 0
      rw [h0, sub_zero, mul_one, hb, inv_mul_cancel₀ χx0, sub_self]
    exact not_isUnit_zero (k ▸ (hj (C b)).map (RingHom.fst (ResidueField B) ((a : α) → HomotopyEnd (X a).X)))
  have fe_eq : f = e := minimal f ⟨hfE, hff, hf1⟩ ef fe
  have ux : u * x = e := fe_eq
  have xu : x * u = e := by rw [← cux.eq]; exact fe_eq
  let I' := (ho B).map ι
  let P' := (ho B).map π
  let E' := (ho B).map ((X a).act c)
  let Z' := (ho B).map ((X a).act z)
  let U' : (ho B).obj (X a).X ⟶ (ho B).obj (X a).X := u.2 a
  let X' : (ho B).obj (X a).X ⟶ (ho B).obj (X a).X := x.2 a
  have hE : e.2 a = E' := Ea.symm
  have hZ : ζ.2 a = Z' := L2 z a
  have px : X' = E' ≫ Z' ≫ E' := by
    change e.2 a * ζ.2 a * e.2 a = _
    rw [hE, hZ]; rfl
  have xu' : X' ≫ U' = E' := by
    have := congrFun (congrArg Prod.snd ux) a
    rw [← hE]; exact this
  have ux' : U' ≫ X' = E' := by
    have := congrFun (congrArg Prod.snd xu) a
    rw [← hE]; exact this
  have h1 : I' ≫ P' = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, htpy_iff.1 ιπ, CategoryTheory.Functor.map_id]
  have h2 : P' ≫ I' = E' := by rw [← CategoryTheory.Functor.map_comp]; exact htpy_iff.1 πι
  have Ie : I' ≫ E' = I' := by rw [← h2, ← Category.assoc, h1, Category.id_comp]
  have eP : E' ≫ P' = P' := by rw [← h2, Category.assoc, h1, Category.comp_id]
  have iso : IsIso ((ho B).map (ι ≫ (X a).act z ≫ π)) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    refine ⟨⟨I' ≫ U' ≫ P', ?_, ?_⟩⟩
    · simp only [Category.assoc]
      rw [reassoc_of% h2]
      have : I' ≫ Z' ≫ E' = I' ≫ X' := by rw [px]; simp only [← Category.assoc, Ie]
      rw [reassoc_of% this, reassoc_of% xu', eP, h1]
    · simp only [Category.assoc]
      rw [reassoc_of% h2]
      have : E' ≫ Z' ≫ P' = X' ≫ P' := by rw [px]; simp only [Category.assoc, eP]
      rw [this, reassoc_of% ux', eP, h1]
  have : ∀ i, Module.Free B (Q.X i) := fun i => (ffQ i).2
  have : ∀ i, Module.Finite B (Q.X i) := fun i => (ffQ i).1
  obtain ⟨e', he'⟩ := equiv_iff.2 iso
  change IsIso (ι ≫ (X a).act z ≫ π)
  rw [← he']
  exact isIso_of_minimal mQ mQ _ ((tens (residue B)).F.mapHomotopyEquiv e').quasiIso_hom

end ArtinAllFieldsProofs.ComplexEndomorphismFinite
