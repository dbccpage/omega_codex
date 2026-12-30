import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal HomologicalComplex
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R R' : Type} [CommRing W] [IsScal p W] [CommRing R] [CommRing R'] {D : Setting p} {n b : ℕ} {S : D.K.Lev}

instance isScal_ultrapower : IsScal p (OO W) := have := InductionComplexes.isScal_ultra W; InductionComplexes.isScal_ultra (ArtinSoluble.UltraRing W)
instance : Nonempty (Frame W n S) := Fr.nonempty_frame

section
variable {A : ℕ → Type} [∀ j, CommRing (A j)] (𝔫 : Sh.Num D.K) (x : Sh.StageRingProduct A →+* R) (V : Sh.Tower n 𝔫.K A) (S)
theorem InductionComplexes.opHom : ∃ f : 𝔫.Ops n S A →+* End ((𝔫.cx S x ⊥).obj V), ⇑f = fun T => (𝔫.op x ⊥ T).app V := by
  have o : 𝔫.op x ⊥ (1 : 𝔫.Ops n S A) = 1 := Sh.patchOp_one _ _ _ _ _ (by simp [ArtinAllFields.Cx.Side.IsSupp])
  have m (a b : 𝔫.Ops n S A) : 𝔫.op x ⊥ (a * b) = 𝔫.op x ⊥ a * 𝔫.op x ⊥ b := Sh.patchOp_mul ..
  have a (a b : 𝔫.Ops n S A) : 𝔫.op x ⊥ (a + b) = 𝔫.op x ⊥ a + 𝔫.op x ⊥ b := Sh.patchOp_add ..
  generalize 𝔫.op (N := n) (S := S) x ⊥ = f at *
  generalize 𝔫.cx (N := n) S x ⊥ = Φ at *
  exact ⟨.mk' ⟨⟨fun T => (f T).app V, NatTrans.congr_app o V⟩, fun _ _ => NatTrans.congr_app (m ..) V⟩ fun _ _ => NatTrans.congr_app (a ..) V, rfl⟩
theorem InductionComplexes.point (φ : R →+* R') (x') (h : x' = φ.comp x) : ∃ e : (ArtinAllFields.OperatorCalculus.tens φ).cx.obj ((𝔫.cx S x ⊥).obj V) ≅ (𝔫.cx S x' ⊥).obj V,
    Sh.Carries e.hom (fun T => (ArtinAllFields.OperatorCalculus.tens φ).cx.map ((𝔫.op x ⊥ T).app V)) fun T => (𝔫.op x' ⊥ T).app V := by
  subst h
  obtain ⟨e⟩ := Sh.nonempty_patF_comp_tens_iso x φ
  delta Sh.Num.op Sh.Num.cx Sh.patchOp Sh.patch
  generalize Sh.patchingFunctor x = Φ, Sh.patchingFunctor (φ.comp x) = Ψ, (ArtinAllFields.OperatorCalculus.tens φ).cx = Θ at *
  exact ⟨e.app _, fun T => e.hom.naturality _⟩
end
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

namespace Frame
variable (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) D.K n →+* R)
theorem exists_equiv : ∃ e : OO 𝔣.Λ ≃+* Ser (OO W) (Fin 𝔣.r), ∀ a, 𝔣.ι a = Ser.ev (OO W) (fun k => Ser.X (OO W) (𝔣.var k)) (e a) := Fr.frame_equiv 𝔣
theorem exists_opHom : ∃ f : 𝔣.Ops 𝔫 →+* End (𝔣.cx τ g), ⇑f = 𝔣.op τ g := InductionComplexes.opHom ..
theorem hecke_comm (v v' i k) : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g (𝔫.hecke _ S _ v i * 𝔫.hecke _ S _ v' k)) (𝔣.op τ g (𝔫.hecke _ S _ v' k * 𝔫.hecke _ S _ v i)) :=
  ⟨.ofEq (congrArg (𝔣.op τ g) (funext fun j => (Sh.Oper.hecke_comm 𝔫.X (𝔫.isLev S j.2) (𝔫.pl v j.2) (𝔫.pl v' j.2) i k).eq))⟩
theorem exists_iso (φ : R →+* R') : ∃ e : (ArtinAllFields.OperatorCalculus.tens φ).cx.obj (𝔣.cx τ g) ≅ 𝔣.cx τ (φ.comp g),
    Sh.Carries e.hom (fun T => (ArtinAllFields.OperatorCalculus.tens φ).cx.map (𝔣.op τ g T)) (𝔣.op τ _) := InductionComplexes.point _ _ _ _ φ _ (RingHom.comp_assoc ..)
variable {𝔣 τ g} {e : 𝔣.Ops 𝔫 →₀ R} {val val' : 𝔣.Ops 𝔫 → R}
theorem CutsOutRankOneEigenmodule.has (h : 𝔣.CutsOutRankOneEigenmodule τ g e val) : 𝔣.Has τ g val := ⟨h.1, h.2.imp fun _ => And.right⟩
theorem CutsOutRankOneEigenmodule.unique (h : 𝔣.CutsOutRankOneEigenmodule τ g e val) (h' : 𝔣.CutsOutRankOneEigenmodule τ g e val') : val = val' := by
  obtain ⟨-, c, h, k⟩ := h
  obtain ⟨-, c', h', k'⟩ := h'
  funext T; rw [← k, ← k', InductionComplexes.val_eq h h']
theorem _root_.ArtinAllFields.EF.RankInduction₂.InductionComplexes.eigen (h : 𝔣.Eigen g val) (φ : R →+* R') : 𝔣.Eigen (φ.comp g) (φ ∘ val) := fun v m i T =>
  (h v m i T).imp (fun e => (congrArg φ e).trans (φ.map_mul ..)) fun e => (congrArg φ e).trans (φ.map_mul ..)
theorem Has.map (h : 𝔣.Has τ g val) (φ : R →+* R') : 𝔣.Has τ (φ.comp g) (φ ∘ val) := by
  obtain ⟨h, c, k⟩ := h
  obtain ⟨i, hi⟩ := 𝔣.exists_iso τ g φ
  obtain ⟨c₁, h₁⟩ := InductionComplexes.vec_tens c φ
  obtain ⟨c₂, h₂⟩ := InductionComplexes.vec_iso c₁ i
  exact ⟨InductionComplexes.eigen h φ, c₂, fun T => (h₂ _ _ (hi T)).1.trans ((h₁ _).1.trans (congrArg φ (k T)))⟩
theorem CutsOutRankOneEigenmodule.map (h : 𝔣.CutsOutRankOneEigenmodule τ g e val) (φ : R →+* R') : 𝔣.CutsOutRankOneEigenmodule τ (φ.comp g) (e.mapRange φ φ.map_zero) (φ ∘ val) := by
  obtain ⟨h, c, pr, k⟩ := h
  obtain ⟨i, hi⟩ := 𝔣.exists_iso τ g φ
  obtain ⟨c₁, h₁⟩ := InductionComplexes.vec_tens c φ
  obtain ⟨c₂, h₂⟩ := InductionComplexes.vec_iso c₁ i
  refine ⟨InductionComplexes.eigen h φ, c₂, (h₂ _ _ ?_).2 ((h₁ _).2 pr), fun T => (h₂ _ _ (hi T)).1.trans ((h₁ _).1.trans (congrArg φ (k T)))⟩
  simp only [act, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_mapRange_index (by simp)]
  simp only [Finsupp.sum, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, ArtinAllFields.OperatorCalculus.Coeff.coeffComplex_map_smul, Linear.smul_comp, Linear.comp_smul, hi _]
end Frame

namespace ComplexChoices
variable [Algebra ℤ_[p] W] (𝔱 : ComplexChoices W D) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n)
include dp hb
theorem isFin : ∀ τ ∈ [(𝔱.fr n S).ord 𝔱.𝔫, 𝔱.crit n b S, 𝔱.comp n b S], ∃ c, 𝔱.𝔫.IsFin (𝔱.fr n S).y.st (p ^ c) τ :=
  List.forall_mem_cons.2 ⟨⟨0, .ord⟩, List.forall_mem_cons.2 ⟨InductionComplexes.fin_crit 𝔱 dp (Nat.succ_le_succ hb), List.forall_mem_singleton.2 (InductionComplexes.fin_comp 𝔱 dp (Nat.succ_le_succ hb))⟩⟩

theorem triangle (g : 𝕋 (OO W) D.K n →+* R) (u : IsUnit (p : R)) (k : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g) (w : g (uT _ _ n).w = 0) :
    letI 𝔣 := 𝔱.fr n S
    ∃ (f : 𝔣.cx (𝔣.ord 𝔱.𝔫) g ⟶ 𝔣.cx (𝔱.crit n b S) g) (h : _ ⟶ 𝔣.cx (𝔱.comp n b S) g),
      (∀ T, ArtinAllFields.OperatorCalculus.Htpy (𝔣.op _ g T ≫ f) (f ≫ 𝔣.op _ g T) ∧ ArtinAllFields.OperatorCalculus.Htpy (𝔣.op (𝔱.crit n b S) g T ≫ h) (h ≫ 𝔣.op _ g T)) ∧
      ∀ j, ∃ d : (𝔣.cx (𝔱.comp n b S) g).homology j ⟶ (𝔣.cx (𝔣.ord 𝔱.𝔫) g).homology (j + 1),
        (∀ T, homologyMap (𝔣.op _ g T) _ ≫ d = d ≫ homologyMap (𝔣.op _ g T) _) ∧ Function.Exact (homologyMap f j) (homologyMap h j) ∧
          Function.Exact (homologyMap h j) d ∧ Function.Exact d (homologyMap f (j + 1)) := InductionComplexes.triangle_ord_crit_comp 𝔱 dp (Nat.succ_le_succ hb) g u k w
end ComplexChoices
end ArtinAllFields.EF.RankInduction₂
