import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.WreathProduct
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

attribute [local irreducible] H IsTateEquivalence IsEqv
variable (S : Type) (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] (n : ℕ)

def Move (m N M : ℕ) : Prop := ∃ (Φ : GSp × SingleObj (Multiplicative (ZMod m)) ⥤ GSp) (Ψ : GSp ⥤ GSp),
  Mover p N (und Φ) ∧ Mover p M Ψ ∧ ∀ {I C : Type} [SmallCategory I] [Group C] (q : I ⥤ SingleObj (Multiplicative (ZMod m)))
    (u : ℕ → SingleObj C ⥤ I) (X : KSp κ I), Nat.card C = p → (∀ a, (u a ⋙ q).Faithful) → IsMod p X → Linked p u (X ⋙ Ψ) ((twistAlong Φ q).obj X)

abbrev lat (k : ℕ) : ℕ × SingleObj (Lat S (p ^ k)) ⥤ ℕ × SingleObj (LayerGroup S (p ^ k)) :=
  (𝟭 ℕ).prod (SemidirectProduct.inl : _ →* LayerGroup S (p ^ k)).toFunctor
abbrev dn (k : ℕ) := (𝟭 ℕ).prod (Mid.down S (step p k)).toFunctor
abbrev up (k : ℕ) := (𝟭 ℕ).prod (Mid.up S (step p k)).toFunctor
abbrev gal (k c : ℕ) := cyc (Mid.c S (step p k)) ⋙ Prod.sectR c (SingleObj (Mid S (step p k)))

lemma card_gal (k : ℕ) : Nat.card (Subgroup.zpowers (Mid.c S (step p k))) = p := by rw [Nat.card_zpowers, Mid.orderOf_c]

def toCyc {r k : ℕ} (h : r ≤ k) : ℕ × SingleObj (LayerGroup S (p ^ k)) ⥤ SingleObj (Multiplicative (ZMod (p ^ r))) :=
  CategoryTheory.Prod.snd _ _ ⋙ ((cycMap (pow_dvd_pow p h)).comp SemidirectProduct.rightHom).toFunctor

def Raise (s : ℕ → ℕ) : Prop := ∀ L : Ladders S p κ n, ∃ L' : Ladders S p κ n,
  ∀ k, IsHomologyShift p (s k) ((scalarDiagramRestriction κ (lat S p k)).obj (L.X k)) ((scalarDiagramRestriction κ (lat S p k)).obj (L'.X k))

variable {S p κ n}

lemma Raise.zero : Raise S p κ n 0 := fun L => ⟨L, fun _ => .of_iso (.refl _)⟩

lemma Raise.add {s t} (h : Raise S p κ n s) (h' : Raise S p κ n t) : Raise S p κ n (s + t) := fun L => by
  obtain ⟨L₁, a⟩ := h L
  obtain ⟨L₂, b⟩ := h' L₁
  exact ⟨L₂, fun k => (a k).trans (b k)⟩

lemma Raise.nsmul {s} (h : Raise S p κ n s) (m : ℕ) : Raise S p κ n (m • s) := by
  induction m with
  | zero => rw [zero_nsmul]; exact .zero
  | succ m ih => rw [succ_nsmul]; exact ih.add h

lemma cycMap_cycMap {a b c : ℕ} (h : a ∣ b) (h' : b ∣ c) (x) : cycMap h (cycMap h' x) = cycMap (h.trans h') x :=
  DFunLike.congr_fun (ZMod.castHom_comp h h') x.toAdd

lemma gal_triv {d a b : ℕ} (h : d ∣ a) (h' : a ∣ b) (x : Subgroup.zpowers (Mid.c S h')) : cycMap (h.trans h') x.1.right = 1 := by
  have : Mid.c S h' ∈ ((cycMap (h.trans h')).comp SemidirectProduct.rightHom).ker :=
    (map_natCast (ZMod.castHom (h.trans h') (ZMod d)) a).trans ((ZMod.natCast_eq_zero_iff _ _).2 h)
  exact Subgroup.zpowers_le.2 this x.2

lemma gal_inj {a b : ℕ} (h : a ∣ b) (x y : Subgroup.zpowers (Mid.c S h))
    (e : cycMap (dvd_refl b) x.1.right = cycMap (dvd_refl b) y.1.right) : x = y := by
  have l (x : Subgroup.zpowers (Mid.c S h)) : x.1.left = 1 := by
    obtain ⟨g, hg⟩ := Subgroup.zpowers_le.2 (show Mid.c S h ∈ SemidirectProduct.inr.range from ⟨_, rfl⟩) x.2
    rw [← hg]; rfl
  exact Subtype.ext (SemidirectProduct.ext ((l x).trans (l y).symm) (by simpa [cycMap] using e))

lemma Move.raise {r N M : ℕ} (h : Move p κ (p ^ (r + 1)) N M) : Raise S p κ n fun k => if r + 1 ≤ k then N else M := fun L => by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := h
  refine ⟨⟨fun k => if c : r + 1 ≤ k then (twistAlong Φ (toCyc S p c)).obj (L.X k) else L.X k ⋙ Ψ, fun k hk => ?_, fun k hk => ?_⟩, fun k => ?_⟩
  · split_ifs
    exacts [hΦ.isMod_tw _ (L.isMod k hk), hΨ.isMod (L.isMod k hk)]
  · have l := hΨ.linked (card_gal S p k) (L.linked k hk)
    split_ifs with a b b
    · have e : dn S p k ⋙ toCyc S p a = up S p k ⋙ toCyc S p b := singleObj_functor_ext fun _ _ f => cycMap_cycMap (pow_dvd_pow p a) (step p k) _
      rw [restriction_twistAlong, restriction_twistAlong, e]
      exact hΦ.linked_tw _ (card_gal S p k) (fun _ _ _ f => gal_triv (pow_dvd_pow p a) (step p k) f) (L.linked k hk)
    · omega
    · obtain rfl : r = k := by omega
      rw [restriction_twistAlong]
      exact link_trans l (h _ _ _ (card_gal S p r) (fun _ => ⟨fun {_ _} x y e => gal_inj (step p r) x y e⟩) (isMod_restriction _ (L.isMod _ hk)))
    · exact l
  · dsimp only
    split_ifs with a
    · exact hΦ.sh_tw _ _ (fun _ _ _ => map_one (cycMap (pow_dvd_pow p a))) _
    · exact hΨ.sh.res ((scalarDiagramRestriction κ (lat S p k)).obj (L.X k))

theorem exists_raise (h₁ : ∀ r, Move p κ (p ^ (r + 1)) 2 0) (h₂ : ∀ r, Move p κ (p ^ (r + 1)) 0 2) (d : ℕ → ℕ) (r : ℕ) :
    ∃ s D, Raise S p κ n s ∧ ∀ k ≤ r, (d k + s k) / 2 = D := by
  induction r with
  | zero => exact ⟨0, d 0 / 2, .zero, by simp⟩
  | succ r ih =>
    obtain ⟨s, D, h, e⟩ := ih
    refine ⟨_, D + (d (r + 1) + s (r + 1)) / 2,
      (h.add ((h₁ r).raise.nsmul D)).add ((h₂ r).raise.nsmul ((d (r + 1) + s (r + 1)) / 2)), fun k hk => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with c
    · obtain rfl : k = r + 1 := by omega
      omega
    · have := e k (by omega)
      omega

end ArtinAllFields.GammaSpaceModel.Lim
