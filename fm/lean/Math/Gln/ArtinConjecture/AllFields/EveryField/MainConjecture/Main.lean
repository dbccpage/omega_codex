import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Dense
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Conclusion
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Family
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Specialization
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open LocalAtP
variable {p n : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [Algebra (OO W) R]
  {D : Setting p} {A : D.Cls} {X : Set (WildPrime D.K)} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔭 : Ideal (PlainUniversalRing (OO W) D Empty n)} {𝔨 : GlobalChoices₂ D.B} {𝔫 : Sh.Num D.K}

variable (p) in
theorem Mn.Res.isFFinite {O U : Type} [CommRing O] [IsScal p O] [CommRing U] [IsCNL U] [PComplete p U] {j : O →+* U} (h : Mn.Res j) : FFinite p U := by
  have := h.loc
  have : CharP (ResidueField U) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p U))
  have : IsAlgClosed (ResidueField U) := .of_ringEquiv _ _ (.ofBijective (ResidueField.map j) ⟨RingHom.injective _,
    residue_surjective.forall.2 fun r => (h r).elim fun c m => ⟨residue O c, (Ideal.Quotient.eq.2 m).symm⟩⟩)
  exact .of_completeNoetherianLocal p _

def solRep (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) : MatRep D.K.G (Fin (n + 1)) R := asHom ((uS (OO W) D.K n).map s).mat

theorem FieldChoices.main [Ints p W] [Fits p W] (𝔬 : FieldChoices 𝔨 𝔫) (inp : Inputs) (hn : 0 < n) (y : IsBase A 𝔶) (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (l : Lifts 𝔶 𝔭)
    (w : HasWitness 𝔭) (sum : HasSum A 𝔭) : ∀ᶠ S in high A, ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R]
    (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) (P : PlainUniversalRing (OO W) D Empty n →ₐ[OO W] R) Θ, IsLocalHom s → IsLocalHom P → parallelLocus 0 𝔭 {} S ≤ RingHom.ker P →
    s.comp (plainToLadder (OO W) D n) = P.comp (toK (OO W) D Empty n) → 𝔬.patchedTheta.IsSheetEigenvalueAt 𝔶 S s Θ → ∀ T ≥ 𝔬.X ⊔ S,
    Sim (tameKer 𝔬.X.set S.set T) (Θ T) (Xi D.B 𝔨.s ((const W R).comp Ints.unr) (solRep s) T) := by
  filter_upwards [Mn.inFam inp y h hX l w sum, Mn.exists_sheet y] with S fam sh R _ _ _ _ _ s P Θ ls lP le e ⟨𝔣, θ, v, sys⟩ T lT
  obtain ⟨si, B, Λ, _, _, _, _, _, _, Z, φ, η, θ', ρ, ⟨_, _, _, _, _, _⟩, F, rep, val⟩ := fam R s P ls lP le e 𝔣 𝔫 θ v
  obtain ⟨κ, u, sp⟩ : ∃ κ, IsUnit κ ∧ 𝔬.Splits 𝔣 κ (maximalIdeal Λ) 1 θ' := by
    obtain ⟨Λ₁, _, _, _, _, _, _, Q, 𝔰, θ₁, K, H⟩ := sh 𝔣 𝔫 si
    obtain ⟨ρ₁, _, val₁⟩ := H R s θ v
    obtain ⟨𝔮, mono, fa⟩ := K.faces
    have pr := K.sheet.seed.prime
    have := K.res.isFFinite p
    obtain ⟨κ, u, sp⟩ := K.sheet.splits 𝔬 inp K.simple K.val le_rfl K.sheet.seed.t
      ⟨fun j => 𝔮 (.Ici j), mono.comp_antitone antitone_Ici, (fa _).1, (fa _).2.1, fun j => (fa _).2.2⟩
    exact ⟨κ, u, Mn.splits_residue sp pr.ne_top K.res K.one ρ₁ ρ fun T c => (val₁ T c).trans (val T c).symm⟩
  obtain ⟨g, hg, lg, a, v⟩ := F.val
  obtain ⟨Θ', sys'⟩ := 𝔬.exists_sys a.deep (v.isOpChar a ⟨lg.1⟩)
  obtain ⟨𝔤, gr⟩ := 𝔨.exists_values n D.K D.fixed_K
  have eX : 𝔤.X = 𝔬.X := SetLike.ext fun w => (gr.mem_X w).trans (𝔬.mem_X w).symm
  have lT' : 𝔤.X ⊔ S ≤ T := eX ▸ lT
  have := Mn.sim_map ρ.toRingHom (CoreGluing.small φ 𝔤 F.fam.1 lT') (le_sup_left.trans lT') <| 𝔤.main _ F.fam (gr.finalFields inp hn)
    (𝔬.interpolates gr u sp sys' F.fam inp hn ⟨F.res, F.rad, F.dim⟩ η F.small F.chart hg a v) (fun _ => 𝔬.associated_residue gr u sp sys' F.fam ⟨F.res, F.rad, F.dim⟩) lT'
  rwa [Mn.sys_eq D.fixed_K ρ.toRingHom sys' sys (fun _ _ l t => val _ (𝔬.central (𝔬.isSeq l t))) lT, rep, eX, gr.t, ← RingHom.comp_assoc, Mn.comp_const] at this

end ArtinAllFields.EF.MC
