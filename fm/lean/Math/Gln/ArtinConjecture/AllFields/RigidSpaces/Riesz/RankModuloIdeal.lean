import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
namespace ArtinAllFields.OperatorCalculus.RieszCalculus
open CategoryTheory Polynomial

variable {A R : Type} [CommRing A] [CommRing R] {𝔞 𝔟 : Ideal A} {M N P : ModuleCat.{0} A} {r r' : ℕ}

theorem comp_mem {u : M ⟶ N} {v : N ⟶ P} (hu : u ∈ 𝔞 • (⊤ : Submodule A (M ⟶ N))) (hv : v ∈ 𝔟 • (⊤ : Submodule A (N ⟶ P))) :
    u ≫ v ∈ (𝔞 * 𝔟) • (⊤ : Submodule A (M ⟶ P)) := by
  refine Submodule.smul_induction_on hu (fun a ha u _ => ?_) fun _ _ h k => by rw [Preadditive.add_comp]; exact add_mem h k
  refine Submodule.smul_induction_on hv (fun b hb v _ => ?_) fun _ _ h k => by rw [Preadditive.comp_add]; exact add_mem h k
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  exact Submodule.smul_mem_smul (Ideal.mul_mem_mul ha hb) trivial

def HasRankModuloIdeal (𝔞 : Ideal A) (r : ℕ) (g : M ⟶ N) : Prop :=
  ∃ (s : M ⟶ .of A (Fin r → A)) (t : ModuleCat.of A (Fin r → A) ⟶ N), g - s ≫ t ∈ 𝔞 • (⊤ : Submodule A (M ⟶ N))

namespace HasRankModuloIdeal
variable {g g' : M ⟶ N}

theorem of_mem (h : g ∈ 𝔞 • (⊤ : Submodule A (M ⟶ N))) : HasRankModuloIdeal 𝔞 r g := ⟨0, 0, by simpa using h⟩

theorem zero : HasRankModuloIdeal 𝔞 r (0 : M ⟶ N) := of_mem (zero_mem _)

theorem of_eq (h : HasRankModuloIdeal 𝔞 r g) (e : g = g') : HasRankModuloIdeal 𝔞 r g' := e ▸ h

theorem le (h : HasRankModuloIdeal 𝔞 r g) (e : 𝔞 ≤ 𝔟) : HasRankModuloIdeal 𝔟 r g := h.imp fun _ => .imp fun _ k => Submodule.smul_mono_left e k

theorem add (h : HasRankModuloIdeal 𝔞 r g) (h' : HasRankModuloIdeal 𝔞 r' g') : HasRankModuloIdeal 𝔞 (r + r') (g + g') := by
  obtain ⟨s, t, h⟩ := h
  obtain ⟨s', t', h'⟩ := h'
  have e : (Fin (r + r') → A) ≃ₗ[A] (Fin r → A) × (Fin r' → A) :=
    (LinearEquiv.funCongrLeft A A finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ A A)
  refine ⟨ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ s.hom.prod s'.hom), ModuleCat.ofHom (t.hom.coprod t'.hom ∘ₗ e.toLinearMap), ?_⟩
  convert add_mem h h' using 1
  ext m
  simp
  abel

theorem mono (h : HasRankModuloIdeal 𝔞 r g) (e : r ≤ r') : HasRankModuloIdeal 𝔞 r' g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
  simpa using h.add (zero (r := k))

theorem pre (h : HasRankModuloIdeal 𝔞 r g) (k : P ⟶ M) : HasRankModuloIdeal 𝔞 r (k ≫ g) := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨k ≫ s, t, by simpa using comp_mem (𝔞 := ⊤) (u := k) (by simp) h⟩

theorem post (h : HasRankModuloIdeal 𝔞 r g) (k : N ⟶ P) : HasRankModuloIdeal 𝔞 r (g ≫ k) := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨s, t ≫ k, by simpa using comp_mem (𝔟 := ⊤) (v := k) h (by simp)⟩

theorem smul (h : HasRankModuloIdeal 𝔞 r g) (a : A) : HasRankModuloIdeal 𝔞 r (a • g) := h.post (a • 𝟙 _)

theorem neg (h : HasRankModuloIdeal 𝔞 r g) : HasRankModuloIdeal 𝔞 r (-g) := by simpa using h.smul (-1)

theorem sub (h : HasRankModuloIdeal 𝔞 r g) (h' : HasRankModuloIdeal 𝔞 r' g') : HasRankModuloIdeal 𝔞 (r + r') (g - g') := sub_eq_add_neg g g' ▸ h.add h'.neg

theorem split (h : HasRankModuloIdeal 𝔞 r g) : ∃ F, HasRankModuloIdeal ⊥ r F ∧ HasRankModuloIdeal 𝔞 0 (g - F) :=
  let ⟨s, t, h⟩ := h; ⟨s ≫ t, ⟨s, t, by simp⟩, of_mem h⟩

theorem comp (h : HasRankModuloIdeal 𝔞 r g) {k : N ⟶ P} (h' : HasRankModuloIdeal 𝔟 r' k) : HasRankModuloIdeal (𝔞 * 𝔟) (r + r') (g ≫ k) := by
  obtain ⟨s, t, h⟩ := h
  obtain ⟨s', t', h'⟩ := h'
  have a : HasRankModuloIdeal (𝔞 * 𝔟) r (s ≫ t) := ⟨s, t, by simp⟩
  have b : HasRankModuloIdeal (𝔞 * 𝔟) r' (s' ≫ t') := ⟨s', t', by simp⟩
  refine (((a.post k).add (b.pre (g - s ≫ t))).add (of_mem (r := 0) (comp_mem h h'))).of_eq ?_
  simp only [Preadditive.sub_comp, Preadditive.comp_sub]
  abel

theorem fg (h : HasRankModuloIdeal 𝔞 r g) : ∃ 𝔟 : Ideal A, 𝔟.FG ∧ 𝔟 ≤ 𝔞 ∧ HasRankModuloIdeal 𝔟 r g := by
  obtain ⟨s, t, h⟩ := h
  suffices ∃ 𝔟 : Ideal A, 𝔟.FG ∧ 𝔟 ≤ 𝔞 ∧ g - s ≫ t ∈ 𝔟 • (⊤ : Submodule A (M ⟶ N)) from
    this.imp fun _ k => ⟨k.1, k.2.1, s, t, k.2.2⟩
  refine Submodule.smul_induction_on h (fun a ha u _ => ⟨.span {a}, Submodule.fg_span_singleton a, by simpa using ha,
    Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) trivial⟩) ?_
  rintro _ _ ⟨I, a, b, c⟩ ⟨J, a', b', c'⟩
  exact ⟨I ⊔ J, Submodule.FG.sup a a', sup_le b b',
    add_mem (Submodule.smul_mono_left le_sup_left c) (Submodule.smul_mono_left le_sup_right c')⟩

theorem monic [Nontrivial A] {G : End M} (h : HasRankModuloIdeal 𝔞 r G) : ∃ Q : A[X], Q.Monic ∧ Q.natDegree = r + 1 ∧ HasRankModuloIdeal 𝔞 0 (aeval G Q : End M) := by
  obtain ⟨s, t, h⟩ := h
  have h : HasRankModuloIdeal 𝔞 0 (G.asHom - s ≫ t) := of_mem h
  have key : ∀ q : A[X], HasRankModuloIdeal 𝔞 0 ((aeval G (q * X)).asHom - s ≫ ModuleCat.ofHom (aeval (t ≫ s).hom q) ≫ t) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      refine (h.smul a).of_eq ?_
      rw [map_mul, aeval_C, aeval_X, aeval_C]
      ext m
      change a • (G.hom m - t.hom (s.hom m)) = a • G.hom m - t.hom (a • s.hom m)
      simp [smul_sub]
    | add p q a b =>
      refine (a.add b).of_eq ?_
      rw [add_mul, map_add, map_add, ModuleCat.ofHom_add, Preadditive.add_comp, Preadditive.comp_add, sub_add_sub_comm]
    | monomial n a k =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = q at k
      refine ((k.pre G).add (h.post (s ≫ ModuleCat.ofHom (aeval (t ≫ s).hom q) ≫ t))).of_eq ?_
      rw [Preadditive.comp_sub, Preadditive.sub_comp, sub_add_sub_cancel]
      simp only [map_mul, aeval_X]; rfl
  refine ⟨(t ≫ s).hom.charpoly * X, (LinearMap.charpoly_monic _).mul monic_X, ?_, (key (t ≫ s).hom.charpoly).of_eq ?_⟩
  · rw [natDegree_mul_X (LinearMap.charpoly_monic _).ne_zero, LinearMap.charpoly_natDegree]; simp
  · rw [LinearMap.aeval_self_charpoly]; simp

theorem fitting {G : End M} (h : HasRankModuloIdeal 𝔞 r G) (ne : 𝔞 ≠ ⊤) :
    ∃ (n : ℕ) (Q : A[X]), Q.coeff 0 ∉ 𝔞 ∧ HasRankModuloIdeal 𝔞 0 (aeval G (X ^ n * Q) : End M) := by
  have one : 1 ∉ 𝔞 := (Ideal.ne_top_iff_one _).1 ne
  have : Nontrivial A := ⟨0, 1, fun e => one (e ▸ zero_mem _)⟩
  obtain ⟨Q, m, -, k⟩ := h.monic
  suffices ∀ (d n : ℕ) (Q : A[X]), Q.coeff d ∉ 𝔞 → HasRankModuloIdeal 𝔞 0 (aeval G (X ^ n * Q) : End M) →
      ∃ (n : ℕ) (Q : A[X]), Q.coeff 0 ∉ 𝔞 ∧ HasRankModuloIdeal 𝔞 0 (aeval G (X ^ n * Q) : End M) from
    this Q.natDegree 0 Q (by rwa [m.coeff_natDegree]) (by rwa [pow_zero, one_mul])
  intro d
  induction d with
  | zero => exact fun n Q a b => ⟨n, Q, a, b⟩
  | succ d ih =>
    intro n Q a b
    by_cases c : Q.coeff 0 ∈ 𝔞
    swap; · exact ⟨n, Q, c, b⟩
    refine ih (n + 1) Q.divX (by rwa [coeff_divX]) ?_
    rw [show X ^ (n + 1) * Q.divX = X ^ n * Q - Q.coeff 0 • X ^ n by
      rw [smul_eq_C_mul]; linear_combination X ^ n * Q.X_mul_divX_add, map_sub, map_smul]
    exact b.sub (of_mem (r := 0) (Submodule.smul_mem_smul c trivial))

end HasRankModuloIdeal

variable {W Y Y' : Cx A} {i : ℤ}

def CongruentModHomotopy (f : Y ⟶ Y') (F : Y.X i ⟶ Y'.X i) : Prop :=
  ∃ (a : Y.X i ⟶ Y'.X (i - 1)) (b : Y.X (i + 1) ⟶ Y'.X i), f.f i - a ≫ Y'.d _ _ - Y.d _ _ ≫ b = F

namespace CongruentModHomotopy
variable {f g : Y ⟶ Y'} {F G : Y.X i ⟶ Y'.X i}

theorem refl (f : Y ⟶ Y') : CongruentModHomotopy f (f.f i) := ⟨0, 0, by simp⟩

theorem add (h : CongruentModHomotopy f F) (k : CongruentModHomotopy g G) : CongruentModHomotopy (f + g) (F + G) := by
  obtain ⟨a, b, rfl⟩ := h
  obtain ⟨a', b', rfl⟩ := k
  exact ⟨a + a', b + b', by simp; abel⟩

theorem comp (h : CongruentModHomotopy f F) {g : Y' ⟶ W} {G : Y'.X i ⟶ W.X i} (k : CongruentModHomotopy g G) : CongruentModHomotopy (f ≫ g) (F ≫ G) := by
  obtain ⟨a, b, rfl⟩ := h
  obtain ⟨a', b', e⟩ := k
  refine ⟨f.f i ≫ a' + a ≫ g.f _ - a ≫ Y'.d _ _ ≫ a', f.f _ ≫ b' + b ≫ G, ?_⟩
  subst e
  simp
  abel

theorem aeval {z : End Y} {G : End (Y.X i)} (h : CongruentModHomotopy z G) (q : A[X]) : CongruentModHomotopy (aeval z q : End Y) (aeval G q : End (Y.X i)) := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact refl _
  | add p q a b => rw [map_add, map_add]; exact a.add b
  | monomial n a k =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X]
    exact h.comp k

end CongruentModHomotopy

def HasRankModIdealHomotopy (𝔞 : Ideal A) (r : ℕ) (f : Y ⟶ Y') (i : ℤ) : Prop := ∃ F : Y.X i ⟶ Y'.X i, CongruentModHomotopy f F ∧ HasRankModuloIdeal 𝔞 r F

variable {f g : Y ⟶ Y'}

theorem hasRankModIdealHomotopy_iff {i₀ i₁ : ℤ} (h₀ : i₀ = i - 1) (h₁ : i₁ = i + 1) :
    HasRankModIdealHomotopy 𝔞 r f i ↔ ∃ (a : Y.X i ⟶ Y'.X i₀) (b : Y.X i₁ ⟶ Y'.X i), HasRankModuloIdeal 𝔞 r (f.f i - a ≫ Y'.d _ _ - Y.d _ _ ≫ b) := by
  subst h₀ h₁
  exact ⟨fun ⟨_, ⟨a, b, e⟩, h⟩ => ⟨a, b, e ▸ h⟩, fun ⟨a, b, h⟩ => ⟨_, ⟨a, b, rfl⟩, h⟩⟩

theorem rankAt_iff {x : A →+* R} : RankAt x f i r ↔ ∃ h, IsUnit (x h) ∧ HasRankModIdealHomotopy (RingHom.ker x) r (h • f) i := by
  simp only [hasRankModIdealHomotopy_iff rfl rfl]; rfl

namespace HasRankModIdealHomotopy

theorem of_eq (h : HasRankModIdealHomotopy 𝔞 r f i) (e : f = g) : HasRankModIdealHomotopy 𝔞 r g i := e ▸ h

theorem hasRankModIdealHomotopy_of_rankModIdeal (h : HasRankModuloIdeal 𝔞 r (f.f i)) : HasRankModIdealHomotopy 𝔞 r f i := ⟨_, .refl f, h⟩

theorem le (h : HasRankModIdealHomotopy 𝔞 r f i) (e : 𝔞 ≤ 𝔟) : HasRankModIdealHomotopy 𝔟 r f i := h.imp fun _ k => ⟨k.1, k.2.le e⟩

theorem mono (h : HasRankModIdealHomotopy 𝔞 r f i) (e : r ≤ r') : HasRankModIdealHomotopy 𝔞 r' f i := h.imp fun _ k => ⟨k.1, k.2.mono e⟩

theorem add : HasRankModIdealHomotopy 𝔞 r f i → HasRankModIdealHomotopy 𝔞 r' g i → HasRankModIdealHomotopy 𝔞 (r + r') (f + g) i := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.add a', b.add b'⟩

theorem comp {g : Y' ⟶ W} : HasRankModIdealHomotopy 𝔞 r f i → HasRankModIdealHomotopy 𝔟 r' g i → HasRankModIdealHomotopy (𝔞 * 𝔟) (r + r') (f ≫ g) i :=
  fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.comp a', b.comp b'⟩

theorem pre (h : HasRankModIdealHomotopy 𝔞 r f i) (k : W ⟶ Y) : HasRankModIdealHomotopy 𝔞 r (k ≫ f) i := let ⟨_, a, b⟩ := h; ⟨_, (CongruentModHomotopy.refl k).comp a, b.pre _⟩

theorem post (h : HasRankModIdealHomotopy 𝔞 r f i) (k : Y' ⟶ W) : HasRankModIdealHomotopy 𝔞 r (f ≫ k) i := let ⟨_, a, b⟩ := h; ⟨_, a.comp (.refl k), b.post _⟩

theorem smul (h : HasRankModIdealHomotopy 𝔞 r f i) (a : A) : HasRankModIdealHomotopy 𝔞 r (a • f) i :=
  (h.post (a • 𝟙 _)).of_eq (by rw [Linear.comp_smul, Category.comp_id])

theorem fg (h : HasRankModIdealHomotopy 𝔞 r f i) : ∃ 𝔟 : Ideal A, 𝔟.FG ∧ 𝔟 ≤ 𝔞 ∧ HasRankModIdealHomotopy 𝔟 r f i :=
  let ⟨_, a, b⟩ := h; b.fg.imp fun _ k => ⟨k.1, k.2.1, _, a, k.2.2⟩

theorem top : HasRankModIdealHomotopy ⊤ r f i := hasRankModIdealHomotopy_of_rankModIdeal (.of_mem (by simp))

theorem pow {z : End Y} (h : HasRankModIdealHomotopy 𝔞 r z i) (n : ℕ) : HasRankModIdealHomotopy (𝔞 ^ n) (r * n) (z ^ n : End Y) i := by
  induction n with
  | zero => exact top.le (by simp)
  | succ n ih => rw [pow_succ, pow_succ']; exact ih.comp h

theorem dvd {z : End Y} {p q : A[X]} (h : HasRankModIdealHomotopy 𝔞 r (aeval z p : End Y) i) (e : p ∣ q) : HasRankModIdealHomotopy 𝔞 r (aeval z q : End Y) i := by
  obtain ⟨k, rfl⟩ := e
  rw [map_mul]; exact h.pre _

theorem of_htpy (h : Htpy f g) : HasRankModIdealHomotopy 𝔞 0 (f - g) i := by
  obtain ⟨h⟩ := h
  refine ⟨0, ⟨h.hom _ _, h.hom _ _, ?_⟩, .zero⟩
  rw [HomologicalComplex.sub_f_apply, h.comm i, dNext_eq _ (i' := i + 1) (by simp), prevD_eq _ (j' := i - 1) (by simp)]
  abel

theorem shift (k : ℤ) : HasRankModIdealHomotopy 𝔞 r ((shiftFunctor (Cx A) k).map f) i ↔ HasRankModIdealHomotopy 𝔞 r f (i + k) := by
  rw [hasRankModIdealHomotopy_iff rfl rfl, hasRankModIdealHomotopy_iff (i₀ := i - 1 + k) (i₁ := i + 1 + k) (by omega) (by omega)]
  suffices (∃ (a : Y.X (i + k) ⟶ Y'.X (i - 1 + k)) (b : Y.X (i + 1 + k) ⟶ Y'.X (i + k)),
    HasRankModuloIdeal 𝔞 r (f.f (i + k) - a ≫ (k.negOnePow • Y'.d _ _) - (k.negOnePow • Y.d _ _) ≫ b)) ↔
    ∃ (a : Y.X (i + k) ⟶ Y'.X (i - 1 + k)) (b : Y.X (i + 1 + k) ⟶ Y'.X (i + k)), HasRankModuloIdeal 𝔞 r (f.f (i + k) - a ≫ Y'.d _ _ - Y.d _ _ ≫ b) from this
  constructor <;> exact fun ⟨a, b, h⟩ => ⟨k.negOnePow • a, k.negOnePow • b, by simpa [smul_smul] using h⟩

end HasRankModIdealHomotopy

theorem exists_fibre (g : Y ⟶ Y') (i : ℤ) : ∃ (K : Cx A) (k : K ⟶ Y) (l : ∀ n, Y.X n ⟶ K.X n) (u : Y'.X (i - 1) ⟶ K.X i)
    (v : Y'.X i ⟶ K.X (i + 1)), Htpy (k ≫ g) 0 ∧ l i ≫ k.f i = 𝟙 _ ∧ u ≫ k.f i = 0 ∧
    l i ≫ K.d _ _ = Y.d _ _ ≫ l _ + g.f i ≫ v ∧ u ≫ K.d _ _ = -(Y'.d _ _ ≫ v) := by
  obtain ⟨T, T0, TT, Td, dT⟩ : ∃ T : ∀ n m, Y'.X n ⟶ Y'.X m, (∀ n m, n ≠ m → T n m = 0) ∧ (∀ n m, n = m → T n m ≫ T m n = 𝟙 _) ∧
      (∀ n m k, n = m → T n m ≫ Y'.d m k = Y'.d n k) ∧ ∀ n m k, n = m → Y'.d k n ≫ T n m = Y'.d k m :=
    ⟨fun n m => if h : n = m then eqToHom (by rw [h]) else 0, fun _ _ h => dif_neg h, by simp, by rintro _ _ _ rfl; simp,
      by rintro _ _ _ rfl; simp⟩
  open Limits in
  let K : Cx A :=
    { X n := Y.X n ⊞ Y'.X (n - 1)
      d n m := biprod.lift (biprod.fst ≫ Y.d n m) (biprod.fst ≫ g.f n ≫ T _ _ - biprod.snd ≫ Y'.d _ _)
      shape n m h := by
        have h' : n + 1 ≠ m := h
        apply biprod.hom_ext <;> simp [Y.shape n m h, T0 n (m - 1) (by omega), Y'.shape (n - 1) (m - 1) (by simp; omega)]
      d_comp_d' n m k (h : n + 1 = m) (h' : m + 1 = k) := by
        apply biprod.hom_ext
        · simp
        · simp only [Category.assoc, biprod.lift_snd, Preadditive.comp_sub, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
            Preadditive.sub_comp]
          rw [← g.comm_assoc, dT _ _ _ (by omega), Td _ _ _ (by omega)]; simp }
  open Limits in
  refine ⟨K, ⟨fun _ => biprod.fst, by simp [K]⟩, fun _ => biprod.inl, biprod.inr, T _ _ ≫ biprod.inr,
    ⟨⟨fun n m => biprod.snd ≫ T _ _, fun n m (h : m + 1 ≠ n) => by simp [T0 (n - 1) m (by omega)], fun n => ?_⟩⟩,
    biprod.inl_fst, biprod.inr_fst, ?_, ?_⟩
  · rw [dNext_eq _ (i' := n + 1) (by simp), prevD_eq _ (j' := n - 1) (by simp)]
    simp [K, TT, Td, dT]
  · apply Limits.biprod.hom_ext <;> simp [K]
  · apply Limits.biprod.hom_ext <;> simp [K, dT]

theorem HasRankModIdealHomotopy.ghost {Y₀ W' : Cx A} {f : Y₀ ⟶ Y} {α : W ⟶ Y} {β : Y ⟶ W'}
    (w : ∀ (K : Cx A) (k : K ⟶ Y), Htpy (k ≫ g) 0 → ∃ l : K ⟶ Y₀, Htpy k (l ≫ f)) (h : HasRankModIdealHomotopy 𝔞 r (α ≫ g) i) (h' : HasRankModIdealHomotopy 𝔞 r' (f ≫ β) i) :
    HasRankModIdealHomotopy 𝔞 (r + r') (α ≫ β) i := by
  obtain ⟨K, k, l, u, v, e, lk, uk, ld, ud⟩ := exists_fibre g i
  obtain ⟨m, e⟩ := w K k e
  replace h' : HasRankModIdealHomotopy 𝔞 r' (k ≫ β) i := ((h'.pre m).add ((of_htpy e).post β)).of_eq (by simp)
  rw [hasRankModIdealHomotopy_iff rfl rfl] at h h' ⊢
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', h'⟩ := h'
  refine ⟨(α.f i ≫ l i + a ≫ u) ≫ a', (α.f _ ≫ l _ + b ≫ v) ≫ b', ((h.post (v ≫ b')).add (h'.pre (α.f i ≫ l i + a ≫ u))).of_eq ?_⟩
  simp [reassoc_of% lk, reassoc_of% uk, reassoc_of% ld, reassoc_of% ud]
  abel

end ArtinAllFields.OperatorCalculus.RieszCalculus
