import Gln.GaussianModel.AllRanks.Twisted.ThreeVariableBasis
import Gln.GaussianModel.AllRanks.Twisted.Lang.Main
import Gln.GaussianModel.AllRanks.Twisted.Frames

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function Descent Twisted
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (H : FarHeight (matrices L) n) (m : Mirror (matrices L) n)

instance FarHeight.tame : Twisted.Tame H.world :=
  ⟨H.rich_farHeight_constants, fun _ => le_baseConstants_of_swaps (F := ⊤) (.of_hasSwaps (k := constants H.world) H.hasSwaps) trivial⟩

section
variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {A : Maass.Curve k (FarGroup n) (Fin n → 𝔸)} (O : Above A 0)

theorem Stage.exists_keeps (S : Stage (matrices L) n) (x : (Sht.line (matrices L) n).Ext A) (pt : x.pt 0 = 0) : ∃ ρ : S.var.Hom O.var (.refl _), Keeps ρ ∧
    ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι), ρ.emb (S.ext.emb X) = O.ext.emb (x.emb X) :=
  (S.isOver.exists_hom_ext O.isOver x pt).imp fun ρ h => ⟨fun _ _ X f ξ => by rw [O.smul_base, S.smul_base, h.2 f], h.1⟩

end

theorem Twisted.hasLang (O : Above m.symm.isGeneric.line 0) : Twisted.HasLang O.var (Sht.line (matrices L) n) (O.ext.emb.comp m.isGeneric.emb) :=
  hasLang_of m O.ext O.isOver O.base O.full fun _ => m.isGeneric.map_mem

namespace FarHeight
variable {A : Maass.Curve H.world (FarGroup n) (Fin n → 𝔸)} {x : (Sht.line (matrices L) n).Ext A} (O : Above A 0) (emb : x.emb = H.emb.comp m.emb) (pt : x.pt 0 = 0)
include emb pt

theorem hasCross : HasCross (dual O.isGround) H.line 0 := by
  obtain ⟨S⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨K⟩ := nonempty_above _ m.symm.isGeneric.isFull_line 0
  obtain ⟨y, a, b⟩ := H.exists_lineExt
  have e {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) : (y.comp H.isGeneric.lineExt).emb X = H.emb X := by rw [Curve.Ext.comp_emb, a]; rfl
  rw [show (0 : Theta.Pts n) = y.pt 0 from (b 0).symm]
  refine Common.hasCross (x := y.comp H.isGeneric.lineExt) (v₀ := S.var) (j₀ := S.ext.emb.comp m.symm.emb) (j₁ := K.ext.emb.comp m.isGeneric.emb)
    ⟨(Sht.isGeneric _ n).isFull_line,
    ⟨Curve.IsAdditive.bound_eq (C := Sht.line _ n), Curve.IsAdditive.bound_eq⟩, ⟨_, Sht.rich_shtuka_constants _ n, ?_⟩, S.isOver.const_eq.trans (SubField.ext fun _ _ X => ?_),
    S.tendsto_far, K.tendsto_far, (S.exists_keeps K m.symm.isGeneric.lineExt rfl).imp fun ρ h => ⟨h.1, fun X => (h.2 _).trans (congrArg (K.ext.emb ·) (m.emb_symm_apply X))⟩,
    (S.exists_keeps O x pt).imp fun ρ h => ⟨h.1, fun X => Eq.trans ?_ (e X).symm⟩, ?_⟩ (hasLang m K)
  · rintro _ _ _ ⟨X, -, rfl⟩; exact (congrArg (Neutral ·) (e _)).mpr (by simpa using H.neutral_coeff X)
  · simp only [SitedFieldEmbedding.range_apply]; exact ⟨fun ⟨Y, e⟩ => ⟨m Y, by simpa⟩, fun ⟨Y, e⟩ => ⟨_, e⟩⟩
  · rw [SitedFieldEmbedding.comp_apply, h.2, General.ofExt_emb, emb]; simp
  · convert S.hasFrames H m; exact SitedFieldEmbedding.ext fun _ _ => e

theorem hasThetas_first : (dual O.isGround).HasThetas fun φ => H.rho 0 (Test.realPartFourierTransform φ) := hasThetas_dual _ O.base (H.hasCross m O emb pt)

end FarHeight
end Grand
