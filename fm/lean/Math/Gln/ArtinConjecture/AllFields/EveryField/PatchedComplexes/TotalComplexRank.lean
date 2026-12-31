import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.SummandFrame
noncomputable section
namespace ArtinAllFields.EF.Sh
open CategoryTheory Limits
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {R A : Type} [CommRing R] [CommRing A] {x : R →+* A} {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive]
  {V V' V'' : CochainComplex 𝒞 ℤ} {n : ℤ} {r : ℕ}

theorem isSplit_tot {f : V' ⟶ V} {g : V ⟶ V''} (z : f ≫ g = 0)
    (h : ∀ i, ∃ r s, f.f i ≫ r = 𝟙 _ ∧ s ≫ g.f i = 𝟙 _ ∧ r ≫ f.f i + g.f i ≫ s = 𝟙 _) : CyclicPatchedModules.IsSplit ((tot Φ).map f) ((tot Φ).map g) := by
  choose r s h₁ h₂ h₃ using h
  refine ⟨by rw [← Functor.map_comp, z, Functor.map_zero], fun n => ⟨totDesc Φ n fun a b => (Φ.map (r a)).f b ≫ totOf Φ _ a b n,
    totDesc Φ n fun a b => (Φ.map (s a)).f b ≫ totOf Φ _ a b n, ?_, ?_, ?_⟩⟩ <;> refine tot_ext fun a b e => ?_
  · simpa [totOf_desc e] using congr((Φ.map $(h₁ a)).f b ≫ totOf Φ _ a b n)
  · simpa [totOf_desc_assoc e] using congr((Φ.map $(h₂ a)).f b ≫ totOf Φ _ a b n)
  · simpa [totOf_desc_assoc e, totOf_desc e] using congr((Φ.map $(h₃ a)).f b ≫ totOf Φ _ a b n)

namespace Tot

theorem rank_one {a : ℤ} (z : ∀ i ≠ a, IsZero (V.X i)) (w : V ⟶ V) (h : RankAt x (Φ.map (w.f a)) (n - a) r) : RankAt x ((tot Φ).map w) n r := by
  obtain ⟨b, e⟩ : ∃ b, a + b = n := ⟨n - a, by simp⟩
  rw [show n - a = b by omega] at h
  simp only [ArtinAllFields.OperatorCalculus.RieszCalculus.rankAt_iff, ArtinAllFields.OperatorCalculus.RieszCalculus.hasRankModIdealHomotopy_iff rfl rfl] at h ⊢
  obtain ⟨c, u, α, β, h⟩ := h
  have := isIso_totOf (Φ := Φ) z e
  have := isIso_totOf (Φ := Φ) z (show a + (b + 1) = n + 1 by omega)
  refine ⟨c, u, a.negOnePow • inv (totOf Φ V a b n) ≫ α ≫ totOf Φ V a _ _, a.negOnePow • inv (totOf Φ V a (b + 1) (n + 1)) ≫ β ≫ totOf Φ V a _ _,
    ((h.post (totOf Φ V a b n)).pre (inv (totOf Φ V a b n))).of_eq ?_⟩
  rw [IsIso.inv_comp_eq]
  simp [totOf_d_assoc e rfl rfl rfl, totOf_d (show a + (b - 1) = n - 1 by omega) rfl (sub_add_cancel b 1) (sub_add_cancel n 1),
    (z (a + 1) (by simp)).eq_of_tgt (V.d a _) 0, smul_smul]

theorem exists_part {Z : 𝒞} (z : IsZero Z) (P : ℤ → Prop) (w : V ⟶ V) : ∃ (W : CochainComplex 𝒞 ℤ) (v : W ⟶ W) (i : ∀ a, W.X a ⟶ V.X a)
    (r : ∀ a, V.X a ⟶ W.X a), (∀ a, i a ≫ r a = 𝟙 _) ∧ (∀ a, P a → r a ≫ i a = 𝟙 _) ∧ (∀ a, ¬ P a → i a = 0 ∧ r a = 0) ∧
    (∀ a b, W.d a b = i a ≫ V.d a b ≫ r b) ∧ ∀ a, v.f a = i a ≫ w.f a ≫ r a := by
  have k (a) : ∃ (X : 𝒞) (i : X ⟶ V.X a) (r : V.X a ⟶ X), i ≫ r = 𝟙 _ ∧ (P a → r ≫ i = 𝟙 _) ∧ (¬ P a → i = 0 ∧ r = 0) := by
    by_cases h : P a
    exacts [⟨_, 𝟙 _, 𝟙 _, by simp [h]⟩, ⟨Z, 0, 0, z.eq_of_src _ _, by simp [h]⟩]
  choose X i r h₁ h₂ h₃ using k
  refine ⟨⟨X, fun a b => i a ≫ V.d a b ≫ r b, fun a b h => by simp [V.shape a b h], fun a b c _ _ => ?_⟩,
    ⟨fun a => i a ≫ w.f a ≫ r a, fun a b _ => ?_⟩, i, r, h₁, h₂, h₃, fun _ _ => rfl, fun _ => rfl⟩
  · by_cases h : P b <;> simp [h, reassoc_of% h₂ b, h₃ b]
  · by_cases h : P b <;> by_cases k : P a <;> simp [h, k, reassoc_of% h₂, h₃]

theorem pow_comm {a : V ⟶ V} {b : V' ⟶ V'} {f : V ⟶ V'} (h : a ≫ f = f ≫ b) (m : ℕ) : (a ≫ ·)^[m] (𝟙 V) ≫ f = f ≫ (b ≫ ·)^[m] (𝟙 V') := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply', Category.assoc, ih, reassoc_of% h]

theorem rank_iterate (m : ℕ) (lo : ℤ) (z : ∀ i, i < lo ∨ lo + m ≤ i → IsZero (V.X i)) (w : V ⟶ V) (h : ∀ a, RankAt x (Φ.map (w.f a)) (n - a) r) :
    RankAt x ((tot Φ).map ((w ≫ ·)^[m] (𝟙 V))) n (m * r) := by
  induction m generalizing V lo with
  | zero => exact (ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal (.of_eq .zero ((isZero_tot fun a _ _ => isZero_obj (z a (by omega))).eq_of_src _ _))).rankAt
  | succ m ih =>
    obtain ⟨V', w', i, ρ, a₁, a₂, a₃, a₄, a₅⟩ := exists_part (z (lo - 1) (by omega)) (lo < ·) w
    obtain ⟨V'', w'', σ, q, b₁, b₂, b₃, b₄, b₅⟩ := exists_part (z (lo - 1) (by omega)) (¬ lo < ·) w
    simp only [not_not] at b₃
    let f : V' ⟶ V := ⟨i, fun a b (e : a + 1 = b) => by
      by_cases k : lo < a
      · simp [a₄, a₂ b (by omega)]
      · simp [a₄, a₃ a k]⟩
    let g : V ⟶ V'' := ⟨q, fun a b (e : a + 1 = b) => by
      by_cases k : lo < b
      · simp [b₄, b₃ b k]
      · simp [b₄, reassoc_of% b₂ a (by omega)]⟩
    have all (a) : (f ≫ g).f a = 0 ∧ ρ a ≫ i a + q a ≫ σ a = 𝟙 _ ∧ (w' ≫ f).f a = (f ≫ w).f a ∧ (g ≫ w'').f a = (w ≫ g).f a := by
      by_cases k : lo < a
      · simp [f, g, a₅, b₅, a₂ a k, b₃ a k]
      · simp [f, g, a₅, b₅, a₃ a k, b₂ a k, reassoc_of% b₂ a k]
    have r₁ := (ih (V := V') (lo + 1) (fun a k => by
      rw [IsZero.iff_id_eq_zero, ← a₁]
      rcases k with k | k
      · simp [a₃ a (by omega)]
      · simp [(z a (by omega)).eq_of_tgt (i a) 0]) w' fun a => by
      rw [a₅, Φ.map_comp, Φ.map_comp]; exact ((h a).postcomp _).precomp _).postcomp ((tot Φ).map f)
    have r₂ := (rank_one Φ (x := x) (n := n) (r := r) (a := lo) (fun a e => by
      rw [IsZero.iff_id_eq_zero, ← b₁]
      by_cases k : lo < a
      · simp [b₃ a k]
      · simp [(z a (by omega)).eq_of_tgt (σ a) 0]) w'' (by
      rw [b₅, Φ.map_comp, Φ.map_comp]; exact ((h lo).postcomp _).precomp _)).precomp ((tot Φ).map g)
    rw [← Functor.map_comp, pow_comm (HomologicalComplex.hom_ext _ _ fun a => (all a).2.2.1), Functor.map_comp] at r₁
    rw [← Functor.map_comp, HomologicalComplex.hom_ext _ _ fun a => (all a).2.2.2, Functor.map_comp] at r₂
    rw [Function.iterate_succ_apply', Functor.map_comp, add_one_mul, add_comm]
    exact ArtinAllFields.OperatorCalculus.RieszCalculus.ghost (CyclicPatchedModules.Compression₂.weakKer (isSplit_tot Φ (HomologicalComplex.hom_ext (f ≫ g) 0 fun a => (all a).1)
      fun a => ⟨_, _, a₁ a, b₁ a, (all a).2.1⟩)) r₂ r₁

theorem rank_within {b : ℕ} (z : Within b V) (w : V ⟶ V) (h : ∀ a : ℤ, a.natAbs ≤ b → RankAt x (Φ.map (w.f a)) (n - a) r) :
    RankAt x ((tot Φ).map ((w ≫ ·)^[2 * b + 1] (𝟙 V))) n ((2 * b + 1) * r) :=
  rank_iterate Φ _ (-b) (fun i k => z i (by omega)) w fun a => (le_or_gt a.natAbs b).elim (h a) fun k =>
    (ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal (.of_eq .zero ((isZero_obj (z a k)).eq_of_src _ _))).rankAt

end Tot

theorem rankAt_tot {b : ℕ} (z : Within b V) (w : End V) (h : ∀ a : ℤ, a.natAbs ≤ b → RankAt x (Φ.map (w.f a)) (n - a) r) :
    RankAt x ((tot Φ).map (w ^ (2 * b + 1) : End V)) n ((2 * b + 1) * r) := by
  rw [← mul_right_iterate_apply_one]; exact Tot.rank_within Φ z w h

theorem rankAt_tot_smul [Linear R 𝒞] [Φ.Linear R] {b : ℕ} (z : Within b V) (u : R) (h : ∀ a : ℤ, a.natAbs ≤ b →
    ∃ κ α β, u • 𝟙 (V.X a) = κ + α ≫ V.d (a - 1) a + V.d a (a + 1) ≫ β ∧ RankAt x (Φ.map κ) (n - a) r) :
    RankAt x ((u * u) ^ (2 * b + 1) • 𝟙 ((tot Φ).obj V)) n ((2 * b + 1) * (r + r)) := by
  choose! κ α β e h using h
  let ho := HomotopyCategory.quotient 𝒞 (.up ℤ)
  have ex (h : ∀ i j, V.X i ⟶ V.X j) : ∃ v : V ⟶ V, ho.map v = u • 𝟙 _ ∧ ∀ i, v.f i = u • 𝟙 _ - (V.d i (i + 1) ≫ h _ i + h i (i - 1) ≫ V.d _ i) :=
    ⟨u • 𝟙 V - Homotopy.nullHomotopicMap' fun i j _ => h i j, by simp [ho, HomotopyCategory.eq_of_homotopy _ _ (Homotopy.nullHomotopy' _)],
      fun i => by simp [Homotopy.nullHomotopicMap'_f (c := .up ℤ) (k₂ := i - 1) (k₁ := i) (k₀ := i + 1) (by simp) rfl]⟩
  obtain ⟨v, hv, fv⟩ := ex fun i j => Pi.single (M := fun i => V.X i ⟶ V.X j) (j + 1) (β j) i
  obtain ⟨w, hw, fw⟩ := ex fun i => Pi.single (i - 1) (α i)
  rw [← (tot Φ).map_id, ← Functor.map_smul]
  refine (ArtinAllFields.OperatorCalculus.RieszCalculus.near ((tot_htpy Φ ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩).null x n)).1 (Tot.rank_within Φ z (v ≫ w) fun a k => ?_)
  · generalize 2 * b + 1 = m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Functor.map_comp, Functor.map_comp, ih, hv, hw]; simp [ho]; module
  obtain ⟨c, hc⟩ : ∃ c, v.f a = κ a + (α a - c) ≫ V.d _ a :=
    ⟨Pi.single (M := fun i => V.X i ⟶ V.X (a - 1)) _ (β _) a, by rw [fv, e a k]; simp; abel⟩
  obtain ⟨c', hc'⟩ : ∃ c, w.f a = κ a + V.d a _ ≫ (β a - c) :=
    ⟨Pi.single (M := fun j => V.X (a + 1) ⟶ V.X j) _ (α _) a, by rw [fw, e a k]; simp; abel⟩
  rw [show (v ≫ w).f a = κ a ≫ w.f a + ((α a - c) ≫ V.d _ a) ≫ κ a by simp [hc, hc']; abel, Φ.map_add, Φ.map_comp, Φ.map_comp]
  exact ((h a k).postcomp _).add ((h a k).precomp _)

end ArtinAllFields.EF.Sh
