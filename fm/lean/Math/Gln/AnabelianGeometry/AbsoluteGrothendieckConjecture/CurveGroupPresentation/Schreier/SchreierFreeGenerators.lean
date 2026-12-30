import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Schreier.SchreierCocycle

namespace AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
noncomputable section
open Classical

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {X : Type} [MulAction F X] {U : Subgroup F} {b : X} {t : X → F}

theorem sc_free [CompactSpace F] [Finite X] {ι : Type} [Fintype ι] {e : ι → F} (he : FreeOn Finset.univ e)
    (hb : ∀ f : F, f • b = b ↔ f ∈ U) (ht : ∀ x : X, t x • b = x) (h1 : t b = 1) (hU : IsOpen (U : Set F))
    (A : Finset (X × ι)) (h0 : ∀ a : X × ι, a ∉ A → sc_k hb ht (e a.2) a.1 = 1)
    (hs : ∀ S : Set X, b ∈ S → (∀ a : X × ι, a ∉ A → (a.1 ∈ S ↔ (e a.2)⁻¹ • a.1 ∈ S)) → ∀ x : X, x ∈ S) :
    FreeOn A fun a : X × ι => sc_k hb ht (e a.2) a.1 := by
  intro P _ _ a
  obtain ⟨c, hc, hm, hi⟩ := exists_schreierCocycle_of_free he (sc_lc_pt U hU b hb fun y : X => ⟨t y, ht y⟩)
    fun (i : ι) (x : X) => if (x, i) ∈ A then a (x, i) else 1
  have c1 : ∀ x : X, c 1 x = 1 := fun x : X => by
    have h := hm 1 1 x
    rw [mul_one, inv_one, one_smul] at h
    exact left_eq_mul.mp h
  let φ : U →* P := MonoidHom.mk' (fun u : U => c u b) fun u v : U => by
    have h5 : (u : F)⁻¹ • b = b := (hb _).2 (U.inv_mem u.2)
    simp only [Subgroup.coe_mul]
    rw [hm, h5]
  have hφ : IsLocallyConstant φ := (hc.comp_continuous continuous_subtype_val).comp fun z : X → P => z b
  have ci : ∀ x : X, c (t x)⁻¹ b = (c (t x) x)⁻¹ := fun x : X => by
    have h := hm (t x)⁻¹ (t x) b
    rw [inv_mul_cancel, c1, inv_inv, ht] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have key : ∀ (f : F) (x : X), φ (sc_k hb ht f x) = (c (t x) x)⁻¹ * c f x * c (t (f⁻¹ • x)) (f⁻¹ • x) := by
    intro f x
    change c ((t x)⁻¹ * f * t (f⁻¹ • x)) b = _
    rw [hm, hm, ci, mul_inv_rev, inv_inv, mul_smul, ht]
  have hd : ∀ x : X, c (t x) x = 1 := by
    refine hs {x : X | c (t x) x = 1} (by simp only [Set.mem_setOf_eq, h1, c1]) ?_
    rintro ⟨x, i⟩ ha
    have h := key (e i) x
    rw [h0 (x, i) ha, map_one, hi] at h
    simp only [if_neg ha, mul_one] at h
    simp only [Set.mem_setOf_eq]
    rw [inv_mul_eq_one.mp h.symm]
  have hA : ∀ z ∈ A, φ (sc_k hb ht (e z.2) z.1) = a z := by
    rintro ⟨x, i⟩ hz
    rw [key, hd, hd, hi]
    simp only [if_pos hz, inv_one, one_mul, mul_one]
  refine ⟨φ, ⟨hφ, hA⟩, ?_⟩
  rintro ψ ⟨hψ, hB⟩
  refine sc_uniq he hb ht h1 hU ψ φ hψ hφ fun i x => ?_
  by_cases hz : (x, i) ∈ A
  · exact (hB (x, i) hz).trans (hA (x, i) hz).symm
  · rw [h0 (x, i) hz, map_one, map_one]

theorem sc_conn [CompactSpace F] [Fintype X] {ι : Type} [Fintype ι] {e : ι → F} (he : FreeOn Finset.univ e)
    (hb : ∀ f : F, f • b = b ↔ f ∈ U) (htr : ∀ x : X, ∃ f : F, f • b = x) (hU : IsOpen (U : Set F))
    (A : Finset X) (hA : b ∈ A) (h : ∀ z : ι × X, z.2 ∈ A ↔ (e z.1)⁻¹ • z.2 ∈ A) : A = Finset.univ := by
  let V : Subgroup F :=
    { carrier := {f : F | ∀ x : X, x ∈ A ↔ f • x ∈ A}
      one_mem' := fun x : X => by rw [one_smul]
      mul_mem' := fun {f g : F} hf hg (x : X) => by rw [mul_smul, ← hf, ← hg]
      inv_mem' := fun {f : F} hf (x : X) => by rw [hf (f⁻¹ • x), smul_inv_smul] }
  have hV : IsOpen (V : Set F) := by
    have h2 : (V : Set F) = ⋂ x : X, (fun f : F => f • x) ⁻¹' {y : X | x ∈ A ↔ y ∈ A} := by
      ext f
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
      rfl
    rw [h2]
    exact isOpen_iInter_of_finite fun x : X => sc_lc_pt U hU b hb htr x _
  refine Finset.eq_univ_of_forall fun x : X => ?_
  obtain ⟨f, rfl⟩ := htr x
  exact (sc_dense he V hV (fun i : ι => V.inv_mem_iff.mp fun y : X => h (i, y)) f b).1 hA

end
end AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
