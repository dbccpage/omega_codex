import Gln.AlgebraicGeometry.Flattening.Chow.HomogeneousCoordinates

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Chow

lemma lift_dom {U Ω W A : Scheme.{u}} (d : U ⟶ Ω) [IsSchemeTheoreticallyDominant d] (c : W ⟶ A)
    [IsClosedImmersion c] (r : Ω ⟶ A) (w : U ⟶ W) (h : w ≫ c = d ≫ r) :
    ∃ s : Ω ⟶ W, s ≫ c = r ∧ d ≫ s = w := by
  have H : c.ker ≤ r.ker := by
    have : (d ≫ r).ker = r.ker := by
      rw [Scheme.Hom.ker_comp, d.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    rw [← this, ← h]
    exact Scheme.Hom.le_ker_comp _ _
  refine ⟨IsClosedImmersion.lift c r H, IsClosedImmersion.lift_fac _ _ _, ?_⟩
  rw [← cancel_mono c, Category.assoc, IsClosedImmersion.lift_fac, h]

lemma ext_dom {U Ω X S : Scheme.{u}} (d : U ⟶ Ω) [IsSchemeTheoreticallyDominant d] {p p' : Ω ⟶ X}
    (f : X ⟶ S) [IsSeparated f] (h : p ≫ f = p' ≫ f) (hd : d ≫ p = d ≫ p') : p = p' := by
  obtain ⟨s, hs, -⟩ := lift_dom d (pullback.diagonal f) (pullback.lift p p' h) (d ≫ p)
    (by apply pullback.hom_ext <;> simp [hd, pullback.lift_fst, pullback.lift_snd])
  have h1 := hs =≫ pullback.fst _ _
  have h2 := hs =≫ pullback.snd _ _
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    pullback.lift_fst, pullback.lift_snd] at h1 h2
  rw [← h1, h2]

noncomputable def pair {Ω X T : Scheme.{u}} (p : Ω ⟶ X) (q : Ω ⟶ T) :
    Ω ⟶ pullback (terminal.from X) (terminal.from T) :=
  pullback.lift p q (terminal.hom_ext _ _)

@[reassoc (attr := simp)]
lemma pair_fst {Ω X T : Scheme.{u}} (p : Ω ⟶ X) (q : Ω ⟶ T) : pair p q ≫ pullback.fst _ _ = p :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma pair_snd {Ω X T : Scheme.{u}} (p : Ω ⟶ X) (q : Ω ⟶ T) : pair p q ≫ pullback.snd _ _ = q :=
  pullback.lift_snd _ _ _

lemma comp_pair {Ω' Ω X T : Scheme.{u}} (k : Ω' ⟶ Ω) (p : Ω ⟶ X) (q : Ω ⟶ T) :
    k ≫ pair p q = pair (k ≫ p) (k ≫ q) := by
  apply pullback.hom_ext <;> simp

lemma pair_post {Ω X X' T : Scheme.{u}} (p : Ω ⟶ X) (q : Ω ⟶ T) (c : X ⟶ X') [IsImmersion c] :
    IsImmersion (pair (p ≫ c) q) ↔ IsImmersion (pair p q) := by
  have : MorphismProperty.IsStableUnderComposition (C := Scheme.{u}) @IsImmersion :=
    ⟨fun _ _ _ _ => inferInstance⟩
  have h := MorphismProperty.pullbackMap (P := @IsImmersion) (f := terminal.from X)
    (g := terminal.from T) (f' := terminal.from X') (g' := terminal.from T) (i₁ := c) (i₂ := 𝟙 T)
    inferInstance inferInstance (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  rw [← @IsImmersion.comp_iff _ _ _ (pair p q) _ h]
  refine iff_of_eq (congrArg _ ?_)
  apply pullback.hom_ext <;> simp [pullback.map, pullback.lift_fst, pullback.lift_snd]

lemma ring_key {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (Y : ∀ i, κ i → R) (o : ∀ i, κ i) (ho : ∀ i, Y i (o i) = 1) (t : (∀ i, κ i) → R)
    (h : ∀ a b, (∏ i, Y i (a i)) * t b = (∏ i, Y i (b i)) * t a) (c : ∀ i, κ i) (hc : t c = 1)
    (i : ι) (a : κ i) : t (Function.update c i a) * Y i (c i) = Y i a := by
  have h1 := h c o
  have h2 := h (Function.update c i a) c
  have h3 : (∏ j, Y j (Function.update c i a j)) * Y i (c i) = (∏ j, Y j (c j)) * Y i a := by
    rw [← Finset.mul_prod_erase _ (fun j => Y j (Function.update c i a j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => Y j (c j)) (Finset.mem_univ i), Function.update_self,
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    ring
  simp only [ho, Finset.prod_const_one, hc, mul_one] at h1 h2
  linear_combination (Y i a - t (Function.update c i a) * Y i (c i)) * h1 + t o * h3 -
    t o * Y i (c i) * h2

lemma to_open {Y X : Scheme.{u}} (g : Y ⟶ X) (W : X.Opens) (h : ∀ y, g y ∈ W) :
    ∃ w : Y ⟶ W.toScheme, w ≫ W.ι = g :=
  ⟨IsOpenImmersion.lift W.ι g (by rintro _ ⟨y, rfl⟩; exact ⟨⟨_, h y⟩, rfl⟩),
    IsOpenImmersion.lift_fac _ _ _⟩

end FlatteningTheory.Chow
