import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.Completeness
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.OrdinaryChains
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem IsLim.exists_lift {I Λ Λ' : Type} {A B : I → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)] [CommRing Λ] [CommRing Λ'] [CA.IsCNL Λ]
    [CA.IsCNL Λ'] {𝒰 : Ultrafilter I} {x : (∀ i, A i) →+* Λ} {y : (∀ i, B i) →+* Λ'} (h : IsLim 𝒰 x) (k : IsLim 𝒰 y) (φ : Λ →+* Λ')
    (res : Function.Surjective ((IsLocalRing.residue Λ').comp φ)) {ψ : ∀ i, A i →+* B i} (e : ∀ a, (y fun i => ψ i (a i)) = φ (x a))
    {Y : ∀ i, OperatorCalculus.Cx (A i)} {Y' : ∀ i, OperatorCalculus.Cx (B i)} (L : ∀ i, OperatorCalculus.Lift (ψ i) (Y i) (Y' i)) (hL : ∀ i, (L i).C = OperatorCalculus.tens (ψ i)) :
    ∃ M : OperatorCalculus.Lift φ (pat x Y) (pat y Y'), ∀ f, M.map (patchedMap x f) = patchedMap y fun i => (L i).map (f i) :=
  (Ex.exists_lift_patched_completedBaseChange h k res e L hL).imp fun _ => And.right

theorem exists_stLift (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮) (φ : Γ →ₜ* Δ) (i : StageIndex₂) :
    ∃ L : OperatorCalculus.Lift (StageRing.push W i.1 φ).toRingHom (stY W δ 𝒮 i) (stY W (φ.comp δ) 𝒮 i), L.C = OperatorCalculus.tens _ ∧
      (∀ T ≥ S, ∀ la : ∀ i, StageIdeles F i → StageRing W Γ i.1, IsClassFn (T.st i.2) (la i) →
        L.map (stZ κ δ 𝒮 T la i) = stZ κ (φ.comp δ) 𝒮 T (fun i => StageRing.push W i.1 φ ∘ la i) i) ∧
      ∀ v : F.Prime, v.st i.2 ∉ S.st i.2 → ∀ k, L.map (stT W δ 𝒮 v k i) = stT W (φ.comp δ) 𝒮 v k i := by
  obtain ⟨L, hL, z, t⟩ := Ex.exists_ordLift (φ := (StageRing.push W i.1 φ).toRingHom) (δ' := chr W (φ.comp δ) i) (F.side i.2) (isChar W δ i) (fun k x => by
    refine Eq.trans ?_ (StageRing.push_of φ _).symm
    simp only [chr, MonoidHom.comp_apply]
    induction toH S i (part (S.st i.2) x) using QuotientGroup.induction_on; rfl) (isSupp_supp i.2 𝒮)
  refine ⟨L, hL, fun T le la cl => z _ _ _ _ (S.st_mono T le _) (T.isLev_st _) ?_ ?_ (fun _ _ => (StageRing.push W i.1 φ).commutes _) cl, fun v => t _⟩ <;>
    rw [← κ.zetaKernel_eq_ker] <;> apply Zeta.isKernel

theorem real_ext (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮) (φ : Γ →ₜ* Δ) :
    ∃ L : OperatorCalculus.Lift (push (OO W) φ).toRingHom (((real κ).ch δ).Y 𝒮) (((real κ).ch (φ.comp δ)).Y 𝒮),
      (∀ T ≥ S, ∀ l, IsLetter l → L.map (((real κ).ch δ).Z 𝒮 T l) = ((real κ).ch (φ.comp δ)).Z 𝒮 T (push (OO W) φ ∘ l)) ∧
      ∀ w ∉ S, ∀ k, L.map (((real κ).ch δ).hecke 𝒮 (F.prime w) k) = ((real κ).ch (φ.comp δ)).hecke 𝒮 (F.prime w) k := by
  choose L hL z t using exists_stLift κ δ 𝒮 φ
  obtain ⟨M, -, hM⟩ := Ex.exists_lift_patched_completedBaseChange (isLim W Γ) (isLim W Δ) (φ := (push (OO W) φ).toRingHom) (ψ := fun i : StageIndex₂ => (StageRing.push W i.1 φ).toRingHom) (IsLocalRing.residue_surjective.forall.2 fun μ =>
    ⟨algebraMap _ _ (aug (OO W) Δ μ), Ideal.Quotient.eq.2 (by simp [Iwasawa.isUnit_iff])⟩) (lim_push φ) L hL
  refine ⟨M, fun T le l hl => ?_, fun w hw k => (hM _).trans ((isLim W Δ).map_congr (StageUltrafilter₃.of_forall fun j => ?_))⟩
  · have a := approx_spec hl
    have b : Approx (push (OO W) φ ∘ l) fun i => StageRing.push W i.1 φ ∘ approx l i := ⟨fun i => by
      obtain ⟨a, b, c⟩ := a.cls i
      exact ⟨a.comp _, by simp +contextual [b], by simp +contextual [c]⟩, fun x => (lim_push φ _).trans (congrArg _ (a.lim x))⟩
    rw [b.Z_eq κ le]
    exact (hM _).trans (congrArg (patchedMap _) (funext fun i => z i T le _ (a.cls i)))
  · exact (S.mem_st (F.prime w)).mono fun m e => t (j, m) _ (mt e.1 (by simpa using hw)) k

end ArtinAllFields.Pat
