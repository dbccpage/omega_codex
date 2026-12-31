import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulIsogeny
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation.PermJoinCore
open CategoryTheory ArtinSoluble.L ArtinSoluble.L.Loc _root_.ArtinAllFields.EF.An _root_.ArtinAllFields.EF.Sh ArtinAllFieldsProofs.KoszulPermutation.PermJoinTri

section Abstract
variable {R : Type} [CommRing R] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞]

theorem q_sandwich {X Y : CochainComplex 𝒞 ℤ} (F : X ⟶ Y) (H : Y ⟶ Y) (G : Y ⟶ X) (d l : R) (hH : Homotopy H (l • 𝟙 _))
    (hFG : F ≫ G = d • 𝟙 _) :
    (HomotopyCategory.quotient 𝒞 (ComplexShape.up ℤ)).map (F ≫ H ≫ G) = (l * d) • 𝟙 _ := by
  rw [Functor.map_comp, Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ hH, Functor.map_smul, CategoryTheory.Functor.map_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, ← Functor.map_comp, hFG, Functor.map_smul, CategoryTheory.Functor.map_id, smul_smul]

theorem q_isog {X Y : CochainComplex 𝒞 ℤ} (f : X ⟶ Y) (g : Y ⟶ X) (α β w : R) (c : ℕ)
    (hfg : (HomotopyCategory.quotient 𝒞 (ComplexShape.up ℤ)).map (f ≫ g) = α • 𝟙 _)
    (hgf : (HomotopyCategory.quotient 𝒞 (ComplexShape.up ℤ)).map (g ≫ f) = β • 𝟙 _) (hw : (c : R) = w * (α * β)) :
    Nonempty (Homotopy (f ≫ (w • (g ≫ f ≫ g))) (c • 𝟙 _)) ∧ Nonempty (Homotopy ((w • (g ≫ f ≫ g)) ≫ f) (c • 𝟙 _)) := by
  have hc : ∀ Z : CochainComplex 𝒞 ℤ, (HomotopyCategory.quotient 𝒞 (ComplexShape.up ℤ)).map (c • 𝟙 Z) = (w * (α * β)) • 𝟙 _ :=
    fun Z => by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, ← hw, Nat.cast_smul_eq_nsmul]
  refine ⟨⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  · rw [hc, Linear.comp_smul, Functor.map_smul, show f ≫ g ≫ f ≫ g = f ≫ (g ≫ f) ≫ g by simp only [Category.assoc],
      Functor.map_comp, Functor.map_comp, hgf, Linear.smul_comp, Category.id_comp, Linear.comp_smul, ← Functor.map_comp, hfg,
      smul_smul, smul_smul]
    congr 1; ring
  · rw [hc, Linear.smul_comp, Functor.map_smul, show (g ≫ f ≫ g) ≫ f = g ≫ (f ≫ g) ≫ f by simp only [Category.assoc],
      Functor.map_comp, Functor.map_comp, hfg, Linear.smul_comp, Category.id_comp, Linear.comp_smul, ← Functor.map_comp, hgf,
      smul_smul, smul_smul]
    congr 1; ring

omit [Linear R 𝒞] in
theorem one_map_sq {G : Type} [Group G] {A B : Rep.{0} R G} (f : A ⟶ A) (T : A ⟶ B) (g : B ⟶ B) (h : f ≫ T = T ≫ g) :
    one.map f ≫ one.map T = one.map T ≫ one.map g := by
  rw [← Functor.map_comp, h, Functor.map_comp]

theorem koszul_reindex_operators {ι : Type} (A : Kos ι 𝒞) (σ : ι ≃ ι) : (Kos.of A.C (A.U ∘ σ)).U = A.U ∘ σ :=
  kosOf_U _ _ fun _ _ => A.comm _ _

end Abstract

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K]

section Ops
variable {V : Places p K} {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)}

omit [NeZero N] in
theorem comm_g2 (T : V.ind M ⟶ V.ind M) (e : ℕ) (a b : V.ι × Fin N) (r : R) (hT : T ≫ hX V M b = hX V M a ≫ T) :
    T ≫ (p ^ e • hX V M b - r • 𝟙 _) = (p ^ e • hX V M a - r • 𝟙 _) ≫ T := by
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_nsmul,
    Preadditive.nsmul_comp, Category.id_comp, Category.comp_id, hT]

theorem gcomm (h : V.Good M) (hA : ∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g) (e : ℕ) (y : V.ι × Fin N → R)
    (i j : V.ι × Fin N) :
    one.map (p ^ e • hX V M i - y i • 𝟙 _) ≫ one.map (p ^ e • hX V M j - y j • 𝟙 _) =
      one.map (p ^ e • hX V M j - y j • 𝟙 _) ≫ one.map (p ^ e • hX V M i - y i • 𝟙 _) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact comm_g2 _ e j j (y j) (comm_g2 (hX V M j) e i i (y i) (hX_comp_comm h hA j i)).symm

variable (V M) in
def gen (e : ℕ) (y : V.ι × Fin N → R) :=
  Kos.of (one.obj (V.ind M)) fun a => one.map (p ^ e • hX V M a - y a • 𝟙 _)

theorem gen_U (h : V.Good M) (hA : ∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g) (e : ℕ) (y : V.ι × Fin N → R) :
    (gen V M e y).U = fun a => one.map (p ^ e • hX V M a - y a • 𝟙 _) := kosOf_U _ _ (gcomm h hA e y)

end Ops

variable (V : Places p K) in
theorem perm_core (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ) (b : ℕ) : ∃ c : ℕ, ∀ (R : Type) [CommRing R], IsNilpotent (p : R) →
    ∀ (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (x : V.ι → Fin N → R),
    (∀ u i, x u i ∣ p ^ b) → (∀ u i i', i ≠ i' → V.q u * x u i - x u i' ∣ p ^ b) → ∀ π : V.ι → Equiv.Perm (Fin N),
    ∃ (f : V.test (V.alg 𝒱 k j) e (fun u => x u ∘ π u) ⟶ V.test (V.alg 𝒱 k j) e x)
      (g : V.test (V.alg 𝒱 k j) e x ⟶ V.test (V.alg 𝒱 k j) e (fun u => x u ∘ π u)),
      Nonempty (Homotopy (f ≫ g) ((p ^ c : ℕ) • 𝟙 _)) ∧ Nonempty (Homotopy (g ≫ f) ((p ^ c : ℕ) • 𝟙 _)) := by
  choose m hm using fun π : V.ι → Equiv.Perm (Fin N) => exists_intertwine (V := V) π
  refine ⟨2 * (2 * (b * (Fintype.card V.ι * N * N)) + Finset.univ.sup m * b), ?_⟩
  intro R _ nil j x hx hq π
  have h := V.good_alg 𝒱 k j nil
  have hA := V.isAct_alg 𝒱 k j
  obtain ⟨T, T', hTT, hcomm, hl⟩ := hm π R (V.alg 𝒱 k j) h hA
  have T1 : ∃ (F : V.test (V.alg 𝒱 k j) e (fun u => x u ∘ π u) ⟶ kos.obj (gen V (V.alg 𝒱 k j) e fun a => x a.1 (π a.1 a.2)))
      (G : kos.obj (gen V (V.alg 𝒱 k j) e fun a => x a.1 (π a.1 a.2)) ⟶ V.test (V.alg 𝒱 k j) e (fun u => x u ∘ π u)) (d : R),
      d ∣ (p : R) ^ (b * (Fintype.card V.ι * N * N)) ∧ F ≫ G = d • 𝟙 _ ∧ G ≫ F = d • 𝟙 _ :=
    tri_gen V h hA e b (fun u => x u ∘ π u) (fun u i => hx u (π u i))
  have T2 : ∃ (F : V.test (V.alg 𝒱 k j) e x ⟶ kos.obj (gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2))
      (G : kos.obj (gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2) ⟶ V.test (V.alg 𝒱 k j) e x) (d : R),
      d ∣ (p : R) ^ (b * (Fintype.card V.ι * N * N)) ∧ F ≫ G = d • 𝟙 _ ∧ G ≫ F = d • 𝟙 _ :=
    tri_gen V h hA e b x hx
  obtain ⟨F1, G1, d1, hd1, hFG1, hGF1⟩ := T1
  obtain ⟨F2, G2, d2, hd2, hFG2, hGF2⟩ := T2
  obtain ⟨l, s, hl1, hs, hl2⟩ := hl e b (fun u => x u ∘ π u) fun u i i' hii' => hq u (π u i) (π u i') ((π u).injective.ne hii')
  obtain ⟨l', s', hl1', hs', hl2'⟩ := hl e b x hq
  let σ : V.ι × Fin N ≃ V.ι × Fin N := Equiv.prodShear (Equiv.refl V.ι) π
  obtain ⟨I⟩ := kos_reindex (gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2) σ
  let kT' : gen V (V.alg 𝒱 k j) e (fun a => x a.1 (π a.1 a.2)) ⟶
      Kos.of (gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2).C ((gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2).U ∘ σ) :=
    ⟨one.map T', fun a => by
      rw [koszul_reindex_operators, Function.comp_apply, gen_U h hA, gen_U h hA]
      beta_reduce
      exact one_map_sq _ _ _ (comm_g2 T' e a (σ a) (x a.1 (π a.1 a.2)) (hTT a.1 a.2).2).symm⟩
  let kT : Kos.of (gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2).C ((gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2).U ∘ σ) ⟶
      gen V (V.alg 𝒱 k j) e (fun a => x a.1 (π a.1 a.2)) :=
    ⟨one.map (p ^ (m π * e) • T), fun a => by
      rw [koszul_reindex_operators, Function.comp_apply, gen_U h hA, gen_U h hA]
      beta_reduce
      refine one_map_sq _ _ _ (comm_g2 _ e (σ a) a (x a.1 (π a.1 a.2)) ?_).symm
      rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, (hTT a.1 a.2).1]
      rfl⟩
  obtain ⟨H1⟩ := kos_htpy_smul (gen V (V.alg 𝒱 k j) e fun a => x a.1 (π a.1 a.2)) (kT' ≫ kT) l
    (fun a => ⟨one.map (s a), fun i => by
      rw [gen_U h hA]
      beta_reduce
      exact one_map_sq _ _ _ (comm_g2 (s a) e i i _ (hs a i)).symm⟩) (by
      show one.map T' ≫ one.map (p ^ (m π * e) • T) = _
      simp only [congrFun (gen_U h hA e fun a => x a.1 (π a.1 a.2))]
      rw [← Functor.map_comp, Preadditive.comp_nsmul, ← hcomm, hl2, Functor.map_add, one_smul_map, CategoryTheory.Functor.map_id,
        Functor.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Functor.map_comp]
      rfl)
  obtain ⟨H2⟩ := kos_htpy_smul (Kos.of (gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2).C ((gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2).U ∘ σ))
    (kT ≫ kT') l'
    (fun a => ⟨one.map (s' (σ a)), fun i => by
      rw [koszul_reindex_operators, Function.comp_apply, gen_U h hA]
      beta_reduce
      exact one_map_sq _ _ _ (comm_g2 (s' (σ a)) e (σ i) (σ i) _ (hs' (σ a) (σ i))).symm⟩) (by
      show one.map (p ^ (m π * e) • T) ≫ one.map T' = _
      simp only [congrFun (koszul_reindex_operators (gen V (V.alg 𝒱 k j) e fun a => x a.1 a.2) σ), Function.comp_apply,
        congrFun (gen_U h hA e fun a => x a.1 a.2)]
      rw [← Functor.map_comp, Preadditive.nsmul_comp, hl2', Functor.map_add, one_smul_map, CategoryTheory.Functor.map_id,
        Functor.map_sum]
      refine congrArg₂ (· + ·) rfl ?_
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Functor.map_comp]
      rfl)
  have hα : d2 * (l * d1) ∣ (p : R) ^ (2 * (b * (Fintype.card V.ι * N * N)) + Finset.univ.sup m * b) := by
    refine (mul_dvd_mul hd2 (mul_dvd_mul hl1 hd1)).trans ?_
    rw [← pow_add, ← pow_add]
    refine pow_dvd_pow _ ?_
    have := Nat.mul_le_mul_right b (Finset.le_sup (f := m) (Finset.mem_univ π))
    generalize Finset.univ.sup m = S at this ⊢
    generalize b * (Fintype.card V.ι * N * N) = L
    omega
  have hβ : d1 * (l' * d2) ∣ (p : R) ^ (2 * (b * (Fintype.card V.ι * N * N)) + Finset.univ.sup m * b) := by
    refine (mul_dvd_mul hd1 (mul_dvd_mul hl1' hd2)).trans ?_
    rw [← pow_add, ← pow_add]
    refine pow_dvd_pow _ ?_
    have := Nat.mul_le_mul_right b (Finset.le_sup (f := m) (Finset.mem_univ π))
    generalize Finset.univ.sup m = S at this ⊢
    generalize b * (Fintype.card V.ι * N * N) = L
    omega
  obtain ⟨w, hw⟩ := mul_dvd_mul hα hβ
  refine ⟨F1 ≫ kos.map kT' ≫ I.hom ≫ G2, w • ((F2 ≫ I.inv ≫ kos.map kT ≫ G1) ≫ (F1 ≫ kos.map kT' ≫ I.hom ≫ G2) ≫
    (F2 ≫ I.inv ≫ kos.map kT ≫ G1)), q_isog _ _ (d2 * (l * d1)) (d1 * (l' * d2)) w _ ?_ ?_ ?_⟩
  · rw [show (F1 ≫ kos.map kT' ≫ I.hom ≫ G2) ≫ F2 ≫ I.inv ≫ kos.map kT ≫ G1 = d2 • (F1 ≫ kos.map (kT' ≫ kT) ≫ G1) by
        simp only [Category.assoc, reassoc_of% hGF2, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_assoc,
          Functor.map_comp],
      Functor.map_smul, q_sandwich F1 _ G1 d1 l H1 hFG1, smul_smul]
  · rw [show (F2 ≫ I.inv ≫ kos.map kT ≫ G1) ≫ F1 ≫ kos.map kT' ≫ I.hom ≫ G2 =
        d1 • ((F2 ≫ I.inv) ≫ kos.map (kT ≫ kT') ≫ (I.hom ≫ G2)) by
        simp only [Category.assoc, reassoc_of% hGF1, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.map_comp],
      Functor.map_smul, q_sandwich _ _ _ d2 l' H2 (by simp only [Category.assoc, Iso.inv_hom_id_assoc, hFG2]), smul_smul]
  · push_cast
    rw [two_mul, pow_add, hw]
    ring

end ArtinAllFieldsProofs.KoszulPermutation.PermJoinCore
