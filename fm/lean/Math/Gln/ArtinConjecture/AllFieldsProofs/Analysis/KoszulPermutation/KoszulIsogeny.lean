import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.BernsteinRelations
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulRescaling
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulEndomorphisms
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.HeckePermutation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation.PermJoinTri
open CategoryTheory ArtinSoluble.L ArtinSoluble.L.Loc _root_.ArtinAllFields.EF.An _root_.ArtinAllFields.EF.Sh

theorem one_smul_map {R G : Type} [CommRing R] [Group G] {A B : Rep.{0} R G} (r : R) (f : A ⟶ B) :
    one.map (r • f) = r • one.map f := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : i = 0
  · subst h
    simp [HomologicalComplex.single_map_f_self]
  · apply Limits.IsZero.eq_of_src
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ h

theorem kosOf_U {ι : Type} {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (C : CochainComplex 𝒞 ℤ) (U : ι → (C ⟶ C))
    (h : ∀ i j, U i ≫ U j = U j ≫ U i) : (Kos.of C U).U = U := if_pos h

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {V : Places p K} {R : Type} [CommRing R]
  {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)}

theorem op_comm_of (h : V.Good M) (hA : ∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g) (e : ℕ) (x : V.ι → Fin N → R)
    (T : V.ind M ⟶ V.ind M) (hT : ∀ a, T ≫ hX V M a = hX V M a ≫ T) (a : V.ι × Fin N) :
    T ≫ V.op M e x a = V.op M e x a ≫ T := by
  have hT' : ∀ a {Z} (g : V.ind M ⟶ Z), T ≫ hX V M a ≫ g = hX V M a ≫ T ≫ g := fun a _ g => by
    rw [← Category.assoc, hT, Category.assoc]
  obtain ⟨u, j⟩ := a
  suffices ∀ n : ℕ, ∀ j : Fin N, N - 1 - j.1 = n → T ≫ V.op M e x (u, j) = V.op M e x (u, j) ≫ T from this _ j rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have := j.isLt
    rw [op_last h hA e x u j (by omega)]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_nsmul,
      Preadditive.nsmul_comp, hT, Category.id_comp, Category.comp_id]
  | succ n ih =>
    intro j hj
    have hj' : j.1 + 1 < N := by omega
    have e1 := ih ⟨j.1 + 1, hj'⟩ (by simp only; omega)
    rw [op_succ h hA e x u j ⟨j.1 + 1, hj'⟩ rfl]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
      Linear.smul_comp, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Category.comp_id, Category.assoc,
      hT, hT', e1]

omit [NeZero N] in
theorem prod_dvd (b : ℕ) (y : V.ι → Fin N → R) (hy : ∀ u i, y u i ∣ (p : R) ^ b) :
    (∏ a : V.ι × Fin N, ∏ i ∈ Finset.Ioi a.2, y a.1 i) ∣ (p : R) ^ (b * (Fintype.card V.ι * N * N)) := by
  calc _ ∣ ∏ _a : V.ι × Fin N, ((p : R) ^ b) ^ N :=
        Finset.prod_dvd_prod_of_dvd _ _ fun a _ => (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hy _ _).trans (by
          rw [Finset.prod_const]; exact pow_dvd_pow _ ((Finset.card_le_univ _).trans (by simp)))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_mul, ← pow_mul]; ring_nf

variable (V) in
theorem tri_gen (h : V.Good M) (hA : ∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g) (e b : ℕ)
    (y : V.ι → Fin N → R) (hy : ∀ u i, y u i ∣ p ^ b) :
    ∃ (F : V.test M e y ⟶ kos.obj (Kos.of (one.obj (V.ind M)) fun a => one.map (p ^ e • hX V M a - y a.1 a.2 • 𝟙 _)))
      (G : kos.obj (Kos.of (one.obj (V.ind M)) fun a => one.map (p ^ e • hX V M a - y a.1 a.2 • 𝟙 _)) ⟶ V.test M e y) (d : R),
      d ∣ (p : R) ^ (b * (Fintype.card V.ι * N * N)) ∧ F ≫ G = d • 𝟙 _ ∧ G ≫ F = d • 𝟙 _ := by
  let g0 : V.ι × Fin N → (V.ind M ⟶ V.ind M) := fun a => p ^ e • hX V M a - y a.1 a.2 • 𝟙 _
  have hcommutantComm : ∀ T : V.ind M ⟶ V.ind M, (∀ a, T ≫ hX V M a = hX V M a ≫ T) → ∀ a, T ≫ g0 a = g0 a ≫ T := by
    intro T hT a
    simp only [g0, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_nsmul,
      Preadditive.nsmul_comp, Category.id_comp, Category.comp_id, hT]
  have hXc : ∀ b a, hX V M b ≫ hX V M a = hX V M a ≫ hX V M b := fun b a => hX_comp_comm h hA b a
  have hXs : ∀ i a, (p ^ e • hX V M i) ≫ hX V M a = hX V M a ≫ (p ^ e • hX V M i) := fun i a => by
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, hXc]
  have opc : ∀ a b, V.op M e y a ≫ hX V M b = hX V M b ≫ V.op M e y a := fun a b =>
    (op_comm_of h hA e y (hX V M b) (hXc b) a).symm
  obtain ⟨F, G, hFG, hGF⟩ := kos_triangle (one.obj (V.ind M)) (fun a => one.map (V.op M e y a)) (fun a => one.map (g0 a))
    (fun a => ∏ i ∈ Finset.Ioi a.2, y a.1 i) (fun a => a.2.1)
    (fun a => if h' : a.2.1 + 1 < N then {(a.1, ⟨a.2.1 + 1, h'⟩)} else ∅)
    (fun a _ => one.map (p ^ e • hX V M a))
    (fun a b => by rw [← Functor.map_comp, ← Functor.map_comp, h.op_comm])
    (fun a b => by rw [← Functor.map_comp, ← Functor.map_comp, hcommutantComm _ (fun c => (hcommutantComm (hX V M c) (hXc c) a).symm)])
    (fun a b => by rw [← Functor.map_comp, ← Functor.map_comp, hcommutantComm _ (opc a)])
    (fun i k a => by rw [← Functor.map_comp, ← Functor.map_comp, op_comm_of h hA e y _ (hXs i)])
    (fun i k a => by rw [← Functor.map_comp, ← Functor.map_comp, hcommutantComm _ (hXs i)])
    (by
      rintro ⟨u, i⟩ k hk
      dsimp only at hk ⊢
      split_ifs at hk with hi
      · rw [Finset.mem_singleton] at hk; subst hk; simp only; omega
      · simp at hk)
    (by
      rintro ⟨u, i⟩
      dsimp only
      by_cases hi : i.1 + 1 < N
      · rw [dif_pos hi, Finset.sum_singleton, op_succ h hA e y u i ⟨i.1 + 1, hi⟩ rfl, Functor.map_add, Functor.map_comp,
          one_smul_map, add_comm]
      · rw [dif_neg hi, Finset.sum_empty, add_zero]
        have hl : i.1 + 1 = N := by have := i.isLt; omega
        have : Finset.Ioi i = ∅ := by
          ext t; have := t.isLt; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_iff_val_le_val]; omega
        rw [op_last h hA e y u i hl, this, Finset.prod_empty, one_smul])
  exact ⟨F, G, _, prod_dvd b y hy, hFG, hGF⟩

variable (V) in
theorem step_triangle (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ) (b : ℕ) (R : Type) [CommRing R] (nil : IsNilpotent (p : R))
    (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (y : V.ι → Fin N → R) (hy : ∀ u i, y u i ∣ p ^ b) :
    ∃ (F : V.test (V.alg 𝒱 k j) e y ⟶ kos.obj (Kos.of (one.obj (V.ind (V.alg 𝒱 k j)))
        fun a => one.map (p ^ e • hX V (V.alg 𝒱 k j) a - y a.1 a.2 • 𝟙 _)))
      (G : kos.obj (Kos.of (one.obj (V.ind (V.alg 𝒱 k j))) fun a => one.map (p ^ e • hX V (V.alg 𝒱 k j) a - y a.1 a.2 • 𝟙 _)) ⟶
        V.test (V.alg 𝒱 k j) e y) (d : R),
      d ∣ (p : R) ^ (b * (Fintype.card V.ι * N * N)) ∧ F ≫ G = d • 𝟙 _ ∧ G ≫ F = d • 𝟙 _ :=
  tri_gen V (V.good_alg 𝒱 k j nil) (V.isAct_alg 𝒱 k j) e b y hy

end ArtinAllFieldsProofs.KoszulPermutation.PermJoinTri
