import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.ToriDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.FiniteLevelPoints
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Defs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
variable {p N n k : ℕ} [Fact p.Prime] {E : ImagQuad p} {α C Γ : Type} [Preorder C] [CommGroup Γ] [TopologicalSpace Γ]

scoped instance (priority := high) levelCat : SmallCategory (ℕ × ℕ) := Preorder.smallCategory _

def toT {F : Fld E} (S : F.Lev) (N : ℕ) (a : StageIndex₂) : Torus (F.StageField a.2) N →* Qt (S.Tor N) a.1 :=
  ∏ i, (ArtinAllFields.Pat.Qt.map a.1 (S.emb i)).comp ((ArtinAllFields.Pat.toH S a).comp (Pi.evalMonoidHom (fun _ => ArtinAllFields.Pat.StageIdeles F a) i))

structure Grid.Fills (G : Grid Γ ((ℕ × ℕ) × SingleObj (GammaSpaceModel.Lat α (p ^ k)))) (ν : GammaSpaceModel.Lat α (p ^ n) →* Γ) (Λ : ℕ → Set Γ) : Prop where
  one : ∀ {c c' : ℕ × ℕ} (u : c ⟶ c') t, G.map (c := (c, .star _)) (c' := (c', .star _)) (u, GammaSpaceModel.Lat.norm α (p ^ k) (p ^ n) t) 1 = G.q _ (ν t)
  range : ∀ l c : ℕ, ∃ (l' : ℕ) (u : (l, c) ⟶ (l', c)), ∀ x, ∃ t,
    G.map (c := ((l, c), .star _)) (c' := ((l', c), .star _)) (u, 𝟙 _) x = G.q _ t
  anti : Antitone Λ
  kills : ∀ l c, ∀ t ∈ Λ c, G.q ((l, c), .star _) t = 1
  ker : ∀ c (U : OpenSubgroup Γ), Λ c ⊆ U → ∃ l, ∀ t, G.q ((l, c), .star _) t = 1 → t ∈ U

variable {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev} (T : Tori le S N n) (U : Levels C T.g)

structure IsNeat : Prop where
  isOpen : ∀ c, IsOpen (U.U c : Set T.𝒬)
  neat : ∃ (T₀ : Tori le S N n), ∀ k ≤ n, ∀ c t, T.q k t ∈ U.U c → ∃ y, y ^ p ^ T₀.c = T₀.q k t

variable {T U} in
abbrev IsNeat.grid (h : IsNeat T U) (V : LatMap p α T.g n) (l : k ≤ n) : Grid ((S.above (le k)).Tor N) (C × SingleObj (GammaSpaceModel.Lat α (p ^ k))) where
  Q c := Pts p U k c.1
  finite c := have := Subgroup.quotient_finite_of_isOpen _ (h.isOpen c.1); inferInstance
  q c := ((QuotientGroup.mk' _).comp (T.q k).toMonoidHom).codRestrict _ fun t => mk_mem_pts ((T.range k l _).1 ⟨t, rfl⟩)
  isOpen c := by
    convert (h.isOpen c.1).preimage (T.q k).continuous
    exact Set.ext fun t => Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)
  map {c _} u x := (V.lower l).pts U c.1 u.2 * Pts.proj u.1.le x
  map_id c x := (congrArg₂ (· * ·) (MonoidHom.map_one _) (Pts.proj_self x)).trans (one_mul x)
  map_comp u v x := by
    simp only [prod_comp_snd, SingleObj.comp_as_mul, _root_.map_mul, Pts.proj_proj]
    rw [mul_assoc, mul_left_comm]; rfl
  map_mul u t x := by rw [_root_.map_mul, mul_left_comm]; rfl

end ArtinAllFields.SphereSpectrum.Lim
