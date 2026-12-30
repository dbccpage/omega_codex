import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.RankModuloIdeal
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section

namespace ArtinAllFieldsProofs.RankAtLift
open CategoryTheory CategoryTheory.Limits ArtinAllFields.OperatorCalculus.RieszCalculus

variable {A : Type} [CommRing A]

theorem key {X₀ X₁ X₂ X₃ : ModuleCat.{0} A}
    (P : X₀ ⟶ X₁) (N : X₁ ⟶ X₂) (M : X₂ ⟶ X₃) (PN : P ≫ N = 0) (NM : N ≫ M = 0) (S : A)
    (u₀ y₀ Φ₀ : X₁ ⟶ X₁) (u₁ y₁ Φ₁ : X₂ ⟶ X₂) (H0 : X₁ ⟶ X₀) (K : X₂ ⟶ X₁) (H2 : X₃ ⟶ X₂)
    (R0 : S • u₀ = H0 ≫ P + N ≫ K + Φ₀) (R1 : S • u₁ = K ≫ N + M ≫ H2 + Φ₁)
    (i0 : y₀ ≫ u₀ = 𝟙 _) (i1 : u₁ ≫ y₁ = 𝟙 _) :
    (S * S) • 𝟙 X₂ = (S • (K ≫ y₀)) ≫ N + M ≫ (S • (H2 ≫ y₁)) +
      (S • (Φ₁ ≫ y₁) - K ≫ y₀ ≫ N ≫ Φ₁ ≫ y₁ + K ≫ y₀ ≫ Φ₀ ≫ N ≫ y₁) := by
  have c1 := congrArg (fun f => K ≫ y₀ ≫ f ≫ N ≫ y₁) R0
  have c2 := congrArg (fun f => K ≫ y₀ ≫ N ≫ f ≫ y₁) R1
  have c3 := congrArg (fun f => S • (f ≫ y₁)) R1
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, reassoc_of% i0, reassoc_of% PN,
    reassoc_of% NM, i1, Category.comp_id, Category.id_comp, zero_comp, comp_zero, add_zero, zero_add] at c1 c2 c3 ⊢
  linear_combination (norm := module) c3 + c1 - c2

theorem comp_relation_pred_degree {X₀ X₁ X₂ : ModuleCat.{0} A} (P : X₀ ⟶ X₁) (N : X₁ ⟶ X₂) (PN : P ≫ N = 0) (q : A) (e c : ℕ)
    (a₀ : X₁ ⟶ X₀) (β α : X₂ ⟶ X₁) (F₀ g₀ : X₁ ⟶ X₁)
    (E0 : q ^ e • 𝟙 X₁ = a₀ ≫ P + N ≫ β + F₀ + q ^ (2 * e + c) • g₀) :
    q ^ (2 * e) • (𝟙 X₁ - q ^ c • (g₀ ≫ (q ^ e • 𝟙 X₁ - N ≫ α))) =
      (q ^ e • a₀) ≫ P + N ≫ (q ^ e • (α + β) - β ≫ N ≫ α) + F₀ ≫ (q ^ e • 𝟙 X₁ - N ≫ α) := by
  have c0 := congrArg (· ≫ (q ^ e • 𝟙 X₁ - N ≫ α)) E0
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, reassoc_of% PN, Category.comp_id,
    Category.id_comp, zero_comp, comp_zero, add_zero, zero_add, sub_zero, smul_add, smul_sub] at c0 ⊢
  linear_combination (norm := module) c0

theorem comp_relation_degree {X₁ X₂ X₃ : ModuleCat.{0} A} (N : X₁ ⟶ X₂) (M : X₂ ⟶ X₃) (NM : N ≫ M = 0) (q : A) (e c : ℕ)
    (b₁ : X₃ ⟶ X₂) (β α : X₂ ⟶ X₁) (F₁ g₁ : X₂ ⟶ X₂)
    (E1 : q ^ e • 𝟙 X₂ = α ≫ N + M ≫ b₁ + F₁ + q ^ (2 * e + c) • g₁) :
    q ^ (2 * e) • (𝟙 X₂ - q ^ c • ((q ^ e • 𝟙 X₂ - β ≫ N) ≫ g₁)) =
      (q ^ e • (α + β) - β ≫ N ≫ α) ≫ N + M ≫ (q ^ e • b₁) + (q ^ e • 𝟙 X₂ - β ≫ N) ≫ F₁ := by
  have c0 := congrArg ((q ^ e • 𝟙 X₂ - β ≫ N) ≫ ·) E1
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, reassoc_of% NM, Category.comp_id,
    Category.id_comp, zero_comp, comp_zero, add_zero, zero_add, sub_zero, smul_add, smul_sub] at c0 ⊢
  linear_combination (norm := module) c0

theorem exists_eq_comp_add_smul {X Y : ModuleCat.{0} A} {r : ℕ} (p : A) {F : X ⟶ Y} (h : HasRankModuloIdeal (Ideal.span {p}) r F) :
    ∃ (s : X ⟶ ModuleCat.of A (Fin r → A)) (t : ModuleCat.of A (Fin r → A) ⟶ Y) (g : X ⟶ Y), F = s ≫ t + p • g := by
  obtain ⟨s, t, h⟩ := h
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨g, -, hg⟩ := h
  exact ⟨s, t, g, by rw [hg]; abel⟩

theorem isUnit_of_isUnit_mod_of_isNilpotent {q : A} (nil : IsNilpotent q) {b : ℕ} (hb : 0 < b) {h : A}
    (u : IsUnit (ArtinAllFieldsProofs.BlockStagewiseFiniteness.quotientSpanPowMk A q b h)) : IsUnit h := by
  unfold ArtinAllFieldsProofs.BlockStagewiseFiniteness.quotientSpanPowMk at u
  obtain ⟨v, hv⟩ := u.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hm : h * c - 1 ∈ Ideal.span {q ^ b} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hv, sub_self]
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.1 hm
  have nm : IsNilpotent (m * q ^ b) := by
    obtain ⟨k, hk⟩ := nil
    exact ⟨k, by rw [mul_pow, ← pow_mul, mul_comm b k, pow_mul, hk, zero_pow (by omega), mul_zero]⟩
  have e1 : 1 + m * q ^ b = h * c := by rw [hm]; ring
  have : IsUnit (h * c) := by have := nm.isUnit_one_add; rwa [e1] at this
  exact isUnit_of_mul_isUnit_left this

theorem exists_inv {X : ModuleCat.{0} A} {q : A} (nil : IsNilpotent q) (c : ℕ) (G : X ⟶ X) :
    ∃ y : X ⟶ X, y ≫ (𝟙 X - q ^ (c + 1) • G) = 𝟙 X ∧ (𝟙 X - q ^ (c + 1) • G) ≫ y = 𝟙 X := by
  let x : End X := q ^ (c + 1) • G
  let Gx : End X := G
  have px : ∀ m : ℕ, x ^ m = (q ^ (c + 1)) ^ m • (Gx ^ m) := fun m => smul_pow _ _ m
  have nx : IsNilpotent x := by
    obtain ⟨k, hk⟩ := nil
    exact ⟨k, by rw [px, ← pow_mul, mul_comm, pow_mul, hk, zero_pow (by omega), zero_smul]⟩
  obtain ⟨w, hw⟩ := nx.isUnit_one_sub
  refine ⟨((w⁻¹ : (End X)ˣ) : End X), ?_, ?_⟩
  · have h1 := w.val_inv
    rw [hw, End.mul_def] at h1
    exact h1
  · have h1 := w.inv_val
    rw [hw, End.mul_def] at h1
    exact h1

theorem core (q : A) (nil : IsNilpotent q) {X₀ X₁ X₂ X₃ : ModuleCat.{0} A}
    (P : X₀ ⟶ X₁) (N : X₁ ⟶ X₂) (M : X₂ ⟶ X₃) (PN : P ≫ N = 0) (NM : N ≫ M = 0) (e b : ℕ) (hb : 2 * e < b)
    (r₀ r₁ : ℕ) (a₀ : X₁ ⟶ X₀) (b₀ : X₂ ⟶ X₁)
    (h0 : HasRankModuloIdeal (Ideal.span {q ^ b}) r₀ (q ^ e • 𝟙 X₁ - a₀ ≫ P - N ≫ b₀))
    (a₁ : X₂ ⟶ X₁) (b₁ : X₃ ⟶ X₂) (h1 : HasRankModuloIdeal (Ideal.span {q ^ b}) r₁ (q ^ e • 𝟙 X₂ - a₁ ≫ N - M ≫ b₁)) :
    ∃ (a : X₂ ⟶ X₁) (b' : X₃ ⟶ X₂), HasRankModuloIdeal ⊥ (r₀ + 2 * r₁) (q ^ (4 * e) • 𝟙 X₂ - a ≫ N - M ≫ b') := by
  obtain ⟨c, rfl⟩ : ∃ c, b = 2 * e + (c + 1) := ⟨b - 2 * e - 1, by omega⟩
  obtain ⟨s₀, t₀, g₀, E0⟩ := exists_eq_comp_add_smul _ h0
  obtain ⟨s₁, t₁, g₁, E1⟩ := exists_eq_comp_add_smul _ h1
  replace E0 : q ^ e • 𝟙 X₁ = a₀ ≫ P + N ≫ b₀ + s₀ ≫ t₀ + q ^ (2 * e + (c + 1)) • g₀ := by
    linear_combination (norm := module) E0
  replace E1 : q ^ e • 𝟙 X₂ = a₁ ≫ N + M ≫ b₁ + s₁ ≫ t₁ + q ^ (2 * e + (c + 1)) • g₁ := by
    linear_combination (norm := module) E1
  have R0 := comp_relation_pred_degree P N PN q e (c + 1) a₀ b₀ a₁ (s₀ ≫ t₀) g₀ E0
  have R1 := comp_relation_degree N M NM q e (c + 1) b₁ b₀ a₁ (s₁ ≫ t₁) g₁ E1
  obtain ⟨y₀, i0, -⟩ := exists_inv nil c (g₀ ≫ (q ^ e • 𝟙 X₁ - N ≫ a₁))
  obtain ⟨y₁, -, i1⟩ := exists_inv nil c ((q ^ e • 𝟙 X₂ - b₀ ≫ N) ≫ g₁)
  have KE := key P N M PN NM (q ^ (2 * e)) _ y₀ ((s₀ ≫ t₀) ≫ (q ^ e • 𝟙 X₁ - N ≫ a₁)) _ y₁
    ((q ^ e • 𝟙 X₂ - b₀ ≫ N) ≫ (s₁ ≫ t₁)) (q ^ e • a₀) (q ^ e • (a₁ + b₀) - b₀ ≫ N ≫ a₁) (q ^ e • b₁)
    R0 R1 i0 i1
  have F0 : HasRankModuloIdeal (⊥ : Ideal A) r₀ (s₀ ≫ t₀) := ⟨s₀, t₀, by simp⟩
  have F1 : HasRankModuloIdeal (⊥ : Ideal A) r₁ (s₁ ≫ t₁) := ⟨s₁, t₁, by simp⟩
  have T1 := ((F1.pre (q ^ e • 𝟙 X₂ - b₀ ≫ N)).post y₁).smul (q ^ (2 * e))
  have T2 := ((F1.pre (q ^ e • 𝟙 X₂ - b₀ ≫ N)).pre ((q ^ e • (a₁ + b₀) - b₀ ≫ N ≫ a₁) ≫ y₀ ≫ N)).post y₁
  have T3 := ((F0.post (q ^ e • 𝟙 X₁ - N ≫ a₁)).pre ((q ^ e • (a₁ + b₀) - b₀ ≫ N ≫ a₁) ≫ y₀)).post (N ≫ y₁)
  refine ⟨q ^ (2 * e) • ((q ^ e • (a₁ + b₀) - b₀ ≫ N ≫ a₁) ≫ y₀), q ^ (2 * e) • ((q ^ e • b₁) ≫ y₁),
    (((T1.sub T2).add T3).mono (by omega)).of_eq ?_⟩
  rw [show q ^ (4 * e) = q ^ (2 * e) * q ^ (2 * e) by ring, KE]
  simp only [Category.assoc]
  abel

theorem rankAt_lift' (q : A) (nil : IsNilpotent q) (Y : ArtinAllFields.OperatorCalculus.Cx A) (e b : ℕ) (hb : 2 * e < b)
    (n : ℤ) (r₀ r₁ : ℕ)
    (h₀ : ArtinAllFields.OperatorCalculus.RankAt (ArtinAllFieldsProofs.BlockStagewiseFiniteness.quotientSpanPowMk A q b) (q ^ e • 𝟙 Y) (n - 1) r₀)
    (h₁ : ArtinAllFields.OperatorCalculus.RankAt (ArtinAllFieldsProofs.BlockStagewiseFiniteness.quotientSpanPowMk A q b) (q ^ e • 𝟙 Y) n r₁) :
    ArtinAllFields.OperatorCalculus.RankAt (.id A) (q ^ (4 * e) • 𝟙 Y) n (r₀ + 2 * r₁) := by
  have ker : RingHom.ker (ArtinAllFieldsProofs.BlockStagewiseFiniteness.quotientSpanPowMk A q b) = Ideal.span {q ^ b} := Ideal.mk_ker
  have norm : ∀ {i : ℤ} {r : ℕ}, ArtinAllFields.OperatorCalculus.RankAt (ArtinAllFieldsProofs.BlockStagewiseFiniteness.quotientSpanPowMk A q b) (q ^ e • 𝟙 Y) i r →
      HasRankModIdealHomotopy (Ideal.span {q ^ b}) r (q ^ e • 𝟙 Y) i := by
    intro i r h
    obtain ⟨u, hu, h⟩ := rankAt_iff.1 h
    obtain ⟨v, rfl⟩ := isUnit_of_isUnit_mod_of_isNilpotent nil (by omega) hu
    rw [ker] at h
    exact (h.smul ((v⁻¹ : Aˣ) : A)).of_eq (by rw [smul_smul, Units.inv_mul, one_smul])
  obtain ⟨a₀, b₀, m0⟩ := (hasRankModIdealHomotopy_iff (i₀ := n - 1 - 1) (i₁ := n) rfl (by omega)).1 (norm h₀)
  obtain ⟨a₁, b₁, m1⟩ := (hasRankModIdealHomotopy_iff (i₀ := n - 1) (i₁ := n + 1) rfl rfl).1 (norm h₁)
  simp only [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f] at m0 m1
  obtain ⟨a, b', h⟩ := core q nil (Y.d (n - 1 - 1) (n - 1)) (Y.d (n - 1) n) (Y.d n (n + 1))
    (Y.d_comp_d _ _ _) (Y.d_comp_d _ _ _) e b hb r₀ r₁ a₀ b₀ m0 a₁ b₁ m1
  refine rankAt_iff.2 ⟨1, by simp, ?_⟩
  rw [one_smul]
  refine HasRankModIdealHomotopy.le ?_ bot_le
  refine (hasRankModIdealHomotopy_iff rfl rfl).2 ⟨a, b', ?_⟩
  simpa only [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f] using h

end ArtinAllFieldsProofs.RankAtLift
