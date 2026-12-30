import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.EulerCompressions
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.LocallyConstantIntegral
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.EulerHeckeOperators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

def idHom (𝔯 : Rings p W) : 𝔯.Hom 𝔯 := ⟨fun _ => AlgHom.id W _, RingHom.id _, fun _ => rfl⟩

theorem mem_bot_smul {N : Type} [AddCommGroup N] [Module k N] (x : N) : x ∈ (⊥ : Ideal k) • (⊤ : Submodule k N) ↔ x = 0 := by
  rw [Submodule.bot_smul, Submodule.mem_bot]

theorem euler (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) (nb : y.Numbered) (disc : f' (𝔯'.x y.disc) ≠ 0) {h : ℕ} {Z : ZetaOperators h F 𝔯'.Λ} {c : 𝔯'.Λ} (hc : f' c ≠ 0) (rep : IsRep C f' 𝔫 y Z c) :
    ∃ ℋ : Set (Matrix (Fin h) (Fin h) k), (∀ a ∈ ℋ, (∀ b ∈ ℋ, Commute a b) ∧ ∀ ν : Name C.S, Commute a (Z.at_ f' ν.l)) ∧
      ∀ T, IsDeepModulus C.S T → ∀ w ∉ T, IsDeepModulus C.S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (m : ℕ) (a : Fin (m + 1) → ℋ), (a 0).1 = 1 ∧
        ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (m + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
          Z.at_ f' l = ∑ i, (a i).1 * Z.at_ f' (l' i) := by
  classical
  obtain ⟨deg, -, H⟩ := rep
  obtain ⟨s, t, bs, bt, sd, dt, st, ts, hz⟩ := H 𝔯' (idHom 𝔯') k f' ⊥ fun a ha => (Ideal.mem_bot).2 ha
  let Y := cx C f' 𝔫 (y.map (idHom 𝔯').sq).δ
  have m : Cmp Y deg s t (f' c) :=
    { bs := bs, bt := bt
      sd := fun i => (mem_bot_smul _).1 (sd i)
      dt := fun i => (mem_bot_smul _).1 (dt i)
      st := fun i => sub_eq_zero.1 ((mem_bot_smul _).1 (st i))
      ts := fun i => by
        obtain ⟨e, a, b, -, he⟩ := ts i
        refine ⟨f' e, a, b, ?_⟩
        have := (mem_bot_smul _).1 he
        rw [sub_sub, sub_sub, sub_eq_zero, ← add_assoc] at this
        exact this }
  have hZ : ∀ T, IsDeepModulus C.S T → ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ,
      cmp Y deg s t (C.katzLetterEndomorphism f' B (y.map (idHom 𝔯').sq).δ (V₀ C 𝔯' 𝔫) (lc l)) = Z.at_ f' l := by
    intro T mdl l
    have e := fun i => sub_eq_zero.1 ((mem_bot_smul _).1 (hz T mdl (lc l) (isLetter_cast (p := p) l) i))
    unfold cmp
    rw [Finset.sum_congr rfl fun i _ => e i, ← comp_sum', sum_blk, LinearMap.comp_id, LinearMap.toMatrix'_toLin']
    ext u v
    simp only [Matrix.map_apply, ZetaOperators.at_]
    congr 1
    exact integ_cast (p := p) _ l
  obtain ⟨𝓗, comm, hcomm, eul⟩ := low_euler C f' B (y.map (idHom 𝔯').sq).δ (V₀ C 𝔯' 𝔫) pos
  refine ⟨(fun X => (f' c)⁻¹ • cmp Y deg s t X) '' 𝓗, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨?_, fun ν => ?_⟩
    · rintro _ ⟨X', hX', rfl⟩
      show _ * _ = _ * _
      rw [smul_mul_smul, smul_mul_smul, m.cmp_comp hc, m.cmp_comp hc, comm X hX X' hX']
    · rw [← hZ ν.T ν.mdl ν.l]
      show _ * _ = _ * _
      rw [smul_mul_assoc, mul_smul_comm, m.cmp_comp hc, m.cmp_comp hc, m.cmp_htpy (hcomm X hX ν.T ν.mdl ν.l).some]
  · intro T mdl w hw mdl' φ fr
    obtain ⟨m', a, h0, hrel⟩ := eul T mdl w hw mdl' φ fr
    refine ⟨m', fun i => ⟨(f' c)⁻¹ • cmp Y deg s t (a i).1, (a i).1, (a i).2, rfl⟩, ?_, fun l l' hl => ?_⟩
    · show (f' c)⁻¹ • cmp Y deg s t (a 0).1 = 1
      rw [m.cmp_htpy h0.some, m.cmp_id, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rw [← hZ _ mdl' l, m.cmp_htpy (hrel l l' hl).some, cmp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hZ _ mdl (l' i), smul_mul_assoc, m.cmp_comp hc, smul_smul, inv_mul_cancel₀ hc, one_smul]

end ArtinAllFieldsProofs.StageRingChange
