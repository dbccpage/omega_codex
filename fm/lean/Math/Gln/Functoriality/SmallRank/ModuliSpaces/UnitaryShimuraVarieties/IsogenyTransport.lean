import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {R : Type} [CommRing R] {g : ℕ}

theorem app_id {X : AbS R g} {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem inv_ex {X Y : AbS R g} (θ : Hom X Y) (h : IsIso (Hom.m θ)) :
    ∃ θi : Hom Y X, Hom.comp θi θ = Hom.id X ∧ Hom.comp θ θi = Hom.id Y := by
  obtain ⟨θi, hi⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  exact ⟨θi, Hom.ext' (by rw [Hom.comp_m, hi, IsIso.hom_inv_id]; rfl),
    Hom.ext' (by rw [Hom.comp_m, hi, IsIso.inv_hom_id]; rfl)⟩

theorem orderLinear_inv {A B : AbelianSchemeWithAction₂ O R g} {f : Hom A.X B.X} {f' : Hom B.X A.X} (h : IsOrderLinearHom A.i B.i f)
    (h1 : Hom.comp f' f = Hom.id _) (h2 : Hom.comp f f' = Hom.id _) : IsOrderLinearHom B.i A.i f' := fun b => by
  calc Hom.comp f' (End.h (B.i b)) = Hom.comp f' (Hom.comp (End.h (B.i b)) (Hom.comp f f')) := by
        rw [h2, Hom.comp_id]
    _ = Hom.comp (Hom.comp f' (Hom.comp (End.h (B.i b)) f)) f' := by simp only [Hom.comp_assoc]
    _ = Hom.comp (Hom.comp f' (Hom.comp f (End.h (A.i b)))) f' := by rw [← h b]
    _ = Hom.comp (End.h (A.i b)) f' := by rw [← Hom.comp_assoc f' f, h1, Hom.id_comp]

theorem orderLinear_comp₄ {A B C : AbelianSchemeWithAction₂ O R g} {f : Hom A.X B.X} {f' : Hom B.X C.X} (h : IsOrderLinearHom A.i B.i f)
    (h' : IsOrderLinearHom B.i C.i f') : IsOrderLinearHom A.i C.i (Hom.comp f' f) := fun b => by
  rw [Hom.comp_assoc, h b, ← Hom.comp_assoc, h' b, Hom.comp_assoc]

structure IsoSq {X₀ Y₀ X Y : AbelianSchemeWithAction₂ O R g} (θ : Hom X₀.X X.X) (θi : Hom X.X X₀.X) (θ' : Hom Y₀.X Y.X)
    (θi' : Hom Y.X Y₀.X) (φ₀ : Hom X₀.X Y₀.X) (φ : Hom X.X Y.X) : Prop where
  i1 : Hom.comp θi θ = Hom.id _
  i2 : Hom.comp θ θi = Hom.id _
  j1 : Hom.comp θi' θ' = Hom.id _
  j2 : Hom.comp θ' θi' = Hom.id _
  lin : IsOrderLinearHom X₀.i X.i θ
  lin' : IsOrderLinearHom Y₀.i Y.i θ'
  sq : Hom.comp φ θ = Hom.comp θ' φ₀

namespace IsoSq
variable {X₀ Y₀ X Y : AbelianSchemeWithAction₂ O R g} {θ : Hom X₀.X X.X} {θi : Hom X.X X₀.X} {θ' : Hom Y₀.X Y.X}
  {θi' : Hom Y.X Y₀.X} {φ₀ : Hom X₀.X Y₀.X} {φ : Hom X.X Y.X}

theorem eq (S : IsoSq θ θi θ' θi' φ₀ φ) : φ = Hom.comp θ' (Hom.comp φ₀ θi) := by
  rw [← Hom.comp_assoc, ← S.sq, Hom.comp_assoc, S.i2, Hom.comp_id]

theorem symm (S : IsoSq θ θi θ' θi' φ₀ φ) : IsoSq θi θ θi' θ' φ φ₀ where
  i1 := S.i2
  i2 := S.i1
  j1 := S.j2
  j2 := S.j1
  lin := orderLinear_inv S.lin S.i1 S.i2
  lin' := orderLinear_inv S.lin' S.j1 S.j2
  sq := by rw [S.eq, ← Hom.comp_assoc θi' θ', S.j1, Hom.id_comp]

theorem oLin_of_isoSq (S : IsoSq θ θi θ' θi' φ₀ φ) (h : IsOrderLinearHom X₀.i Y₀.i φ₀) : IsOrderLinearHom X.i Y.i φ := by
  rw [S.eq]; exact orderLinear_comp₄ (orderLinear_comp₄ (orderLinear_inv S.lin S.i1 S.i2) h) S.lin'

theorem mult (S : IsoSq θ θi θ' θi' φ₀ φ) {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {c₀' : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A}
    {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {m t : ℕ} (h : Mult c₀ c₀' φ₀ m)
    (hθ : Mult c₀ c θ t) (hθ' : Mult c₀' c' θ' t) : Mult c c' φ m := by
  intro T s x y
  have ex : ∀ z : X.X.Pt s, Hom.app θ s (Hom.app θi s z) = z := fun z => by
    rw [← Hom.comp_app, S.i2, app_id]
  rw [← ex x, ← ex y, ← Hom.comp_app φ θ, ← Hom.comp_app φ θ, S.sq, Hom.comp_app, Hom.comp_app, hθ', h, hθ]
  exact smul_comm _ _ _

theorem qi (S : IsoSq θ θi θ' θi' φ₀ φ) {n : ℕ} (h : ∃ f' : Hom Y₀.X X₀.X, Hom.comp f' φ₀ = n • Hom.id X₀.X) :
    ∃ f' : Hom Y.X X.X, Hom.comp f' φ = n • Hom.id X.X := by
  obtain ⟨f', hf'⟩ := h
  refine ⟨Hom.comp θ (Hom.comp f' θi'), ?_⟩
  rw [S.eq]; simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc θi' θ', S.j1, Hom.id_comp, ← Hom.comp_assoc f' φ₀, hf']
  simp only [Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, S.i2]

theorem dv1 (S : IsoSq θ θi θ' θi' φ₀ φ) (L : SplitPlaceIdempotents₂ O W) {w : W} {r : ℕ} (h : L.DividesAtPlace₂ w φ₀ (L.mul X₀ r)) :
    L.DividesAtPlace₂ w φ (L.mul X r) := by
  obtain ⟨b, ρ, hb, e⟩ := h
  refine ⟨b, Hom.comp θ (Hom.comp ρ θi'), hb, ?_⟩
  have key : Hom.comp θ (Hom.comp (End.h (X₀.i b)) θi) = End.h (X.i b) := by
    rw [← Hom.comp_assoc, S.lin b, Hom.comp_assoc, S.i2, Hom.comp_id]
  rw [S.eq]; simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc θi' θ', S.j1, Hom.id_comp, ← Hom.comp_assoc ρ φ₀, ← e]
  simp only [SplitPlaceIdempotents₂.mul, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, key]

theorem dv2 (S : IsoSq θ θi θ' θi' φ₀ φ) (L : SplitPlaceIdempotents₂ O W) {w : W} {r : ℕ} (h : L.DividesAtPlace₂ w (L.mul X₀ r) φ₀) :
    L.DividesAtPlace₂ w (L.mul X r) φ := by
  obtain ⟨b, ρ, hb, e⟩ := h
  refine ⟨b, Hom.comp θ' (Hom.comp ρ θi), hb, ?_⟩
  rw [S.eq]; simp only [Hom.comp_assoc]
  rw [S.symm.lin b, ← Hom.comp_assoc φ₀, e]
  simp only [SplitPlaceIdempotents₂.mul, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id, Hom.comp_assoc]

theorem isQ_of_atPlace (L : SplitPlaceIdempotents₂ O W) {w : W} {r : ℕ} {A B : AbelianSchemeWithAction₂ O R g} {c : _root_.UnitaryShimuraModels.Cl.Pic A.X.A}
    {c' : _root_.UnitaryShimuraModels.Cl.Pic B.X.A} {f : Hom A.X B.X} (h : L.AtW w r c c' f) : IsLinearWithQuasiInverse f := by
  obtain ⟨f', hf'⟩ := h.qi
  exact ⟨h.lin, f', _, pow_pos L.prime.pos _, hf'⟩

theorem atPlace₃ (S : IsoSq θ θi θ' θi' φ₀ φ) (L : SplitPlaceIdempotents₂ O W) {w : W} {r : ℕ} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A}
    {c₀' : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    (h : L.AtW w r c₀ c₀' φ₀) (hM : Mult c c' φ (L.l ^ (2 * r))) : L.AtW w r c c' φ where
  lin := S.oLin_of_isoSq h.lin
  qi := S.qi h.qi
  mult := hM
  off := fun u h1 h2 => ⟨S.dv1 L (h.off u h1 h2).1, S.dv2 L (h.off u h1 h2).2⟩
end IsoSq
