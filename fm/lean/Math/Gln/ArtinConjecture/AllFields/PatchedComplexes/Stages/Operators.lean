import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

abbrev stC (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (i : StageIndex₂) : StChains (F.StageField i.2) (StageRing W Γ i.1) :=
  ord (F.side i.2) (S.st i.2) (chr W δ i) (supp 𝒮 i.2) (κ.ker F _ N i.2)

abbrev chains (δ : S.Tor N →ₜ* Γ) : Chains S N (Iwasawa (OO W) Γ) :=
  ⟨fun 𝒮 => pat (lim W Γ) (stY W δ 𝒮), fun 𝒮 T l => patchedMap _ (stZ κ δ 𝒮 T (approx l)), fun 𝒮 v k => patchedMap _ (stT W δ 𝒮 v k)⟩

theorem real_chains_eq (δ : S.Tor N →ₜ* Γ) : (real κ).ch δ = chains κ δ := rfl

theorem Approx.chains_Z {l la} (h : Approx (T := T) l la) (le : S ≤ T) (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮) :
    (chains κ δ).Z 𝒮 T l = patchedMap (Pat.lim W Γ) (stZ κ δ 𝒮 T la) := h.Z_eq κ le δ 𝒮

theorem StageUltrafilter₃.snd {P : ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 := StageUltrafilter₃.of_forall fun _ => h

theorem st_notMem {w : Place p} (h : w ∉ S) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (F.prime w).st i.2 ∉ S.st i.2 :=
  (StageUltrafilter₃.snd (S.mem_st (F.prime w))).mono fun _ k m => h (S.prime_mem_primes.1 (k.1 m))

def stName (i : StageIndex₂) : Name S T (Iwasawa (OO W) Γ) → StName p (StageRing W Γ i.1) (S.st i.2) (T.st i.2)
  | .zeta T' le l h => .zeta _ (T.st_mono T' le _) (T'.isLev_st _) (approx l i) ((approx_spec h).cls i)
  | .hecke w _ k => if h : (F.prime w).st i.2 ∈ S.st i.2 then .zeta _ le_rfl (T.isLev_st _) _ (cls_const 0) else .hecke _ h k

theorem op_eq {S' : F.Lev} (δ : S'.Tor N →ₜ* Γ) (𝒮) (a : Name S T (Iwasawa (OO W) Γ)) :
    (chains κ δ).op 𝒮 a = patchedMap (lim W Γ) (Y := stY W δ 𝒮) (Y' := stY W δ 𝒮) fun i => (stC κ δ 𝒮 i).op (stName i a) := by
  obtain _ | ⟨w, h, k⟩ := a
  · dsimp only [Chains.op, stName, StChains.op]
  · dsimp only [Chains.op, stName]
    exact (isLim W Γ).map_congr ((st_notMem h).mono fun i m => by rw [dif_neg m]; dsimp only [StChains.op])

theorem st_mem_image {V : Set S.primes} {v : S.primes} : (∀ᶠ m in NatHyperfilter, v.1.st m ∈ (fun v : S.primes => v.1.st m) '' V) ↔ v ∈ V :=
  ⟨fun h => let ⟨_, ⟨w, m, e⟩, b⟩ := (h.and S.bijOn_st).exists; Subtype.ext (b.injOn w.2 v.2 e) ▸ m, fun h => .of_forall fun _ => ⟨v, h, rfl⟩⟩

theorem reciprocity_part_image (V : Set S.primes) (x : F.IdeleSequence) :
    S.localArtinSymbol (fun m => part ((fun v : S.primes => v.1.st m) '' V) (x m)) = S.part V (S.localArtinSymbol x) :=
  (S.localArtinSymbol_part _ x).trans (congrArg (S.part · _) (Set.ext fun _ => st_mem_image))

variable (W) in
theorem chr_eq (δ : S.Tor N →ₜ* Γ) (j : ℕ) (x : F.IdeleSequence) : ∀ᶠ m in NatHyperfilter, ∀ k, chr W δ (j, m) k (x m) = StageRing.of W (δ (S.emb k (S.localArtinSymbol x)) : Qt Γ j) :=
  ((isCharacter_toFiniteTorus S j).lim x).mono fun _ e k => congrArg (fun q => StageRing.of W (Qt.map j (δ.comp (S.emb k)) q)) e

end ArtinAllFields.Pat
