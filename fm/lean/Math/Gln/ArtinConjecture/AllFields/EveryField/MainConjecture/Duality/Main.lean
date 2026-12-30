import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Splitting
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Laws
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Interpolation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.OperatorDuality
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [PComplete p R]

section
variable {E : ImagQuad p} {F : Fld E} {S X T : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)
  {A : Type} [CommRing A] [IsCNL A] {P : Rep p n A}

theorem sim_xi_dualRep_of_antidiagReflect [B.Over F.G] {x x' : MatRep F.G (Fin (n + 1)) R} (sm : Small T x') (e : ∀ g, x' g = rf (x g⁻¹)) (l : X ≤ T) {Q t j Θ}
    (h : Sim (tameKer X.set Q T) Θ (Xi B t j x' T)) : Sim (tameKer X.set Q T) Θ (Xi B t j (dualRep x) T) := by
  have k (g) : dualRep x g = (x' g).submatrix Fin.revPerm Fin.revPerm := by ext; simp [e, antidiagReflect_apply, dualRep]
  have s : Small T (dualRep x) := ⟨⟨sm.1.1, fun i j => by simp only [k]; exact sm.1.2 _ _, fun g m => by rw [k, sm.1.3 g m, Matrix.submatrix_one_equiv]⟩,
    fun g i j => by rw [k, ← Matrix.submatrix_one_equiv Fin.revPerm]; exact sm.2 g _ _, sm.3⟩
  obtain ⟨u, b, hu, hb, e⟩ := Xi_perm (B := B) sm s k t j X
  have le : ArtinSoluble.L.localIn T.toCl X.set ≤ tameKer X.set Q T := iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun g hg => CoreGluing.mem_tameKer.2 fun γ t => t.triv w hw g hg
  exact (sim_equivalence _).trans h ⟨u, _, hu, hb.map (glob X T), BoundaryRing₂.supp_mono (supp_glob l b) le, e⟩

variable [IsDomain R] [Algebra (OO W) R]

theorem splits [OverWitt p W] [FFinite p R] [Algebra ℤ_[p] R] {P : GPt F n R} {𝔰} (h : OnSheet S P 𝔰) (inp : Inputs) (a : Simple 𝔣 𝔫 (RingHom.ker ((pointData P).hom (OO W))))
    (v : IsVal 𝔣 𝔫 ((pointData P).hom (OO W)).toRingHom ⊥ (.id R) θ) {𝔯 : Ideal R} [𝔯.IsPrime] (l : 𝔯 ≤ 𝔰) (t : ∀ j, P.t j ∈ 𝔯)
    (chain : ∃ 𝔮 : ℕ → Ideal R, Antitone 𝔮 ∧ 𝔮 0 ≤ 𝔯 ∧ (p : R) ∉ 𝔮 0 ∧ ∀ j, (𝔮 j).IsPrime ∧ ∀ i, P.t i ∈ 𝔮 j ↔ j ≤ i.1) :
    ∃ κ, IsUnit κ ∧ 𝔬.Splits 𝔣 κ 𝔯 (fun i g => P.χ i g⁻¹) fun Z => θ (ops Z) := (MainConjecturePropagation.isEis h inp a v l t chain).splits_dual 𝔬 h.large h.deep

theorem interpolates [Ints p W] [Fits p W] [B.Over F.G] [IsDomain A] [Algebra ℤ_[p] A] {φ : A →+* R} [IsLocalHom φ] {𝔤 : Ground B F} {κ} (gr : 𝔨.IsGround n 𝔤)
    (hκ : IsUnit κ) (res : 𝔬.Splits 𝔣 κ (maximalIdeal R) 1 fun Z => θ (ops Z)) {Θ : Sys F R} (sys : 𝔬.patchedTheta.dual.IsSys 𝔣 θ Θ) (fam : IsFamily S P)
    (inp : Inputs) (hn : 0 < n) (ext : IsScalarExt W φ) (η : TamePrime F → Fin (n + 1) → A) (sm : ∀ v i, η v i ∈ maximalIdeal A)
    (chart : ∀ v : TamePrime F, v.1 ∈ S.primes → P.rep F (Gal.tau v.1) = 1 + Polynomial.aeval (P.rep F (frob v.1) - 1) (poly (η v)) ∧
      ((P.rep F (frob v.1)).charpoly.map (algebraMap A (FractionRing A))).Separable)
    {g : 𝕋 (OO W) F n →+* R} (hg : g = (Dat.map φ { P.dat F with η }).hom (OO W)) (a : Simple 𝔣 𝔫 (RingHom.ker g)) (v : IsVal 𝔣 𝔫 g ⊥ (.id R) θ) :
    𝔤.Interpolates ((const W R).comp Ints.unr) S P.dual φ Θ :=
  Interpolation₂.interpolates (𝔷 := 𝔬.patchedTheta.dual) (du := true) (Interpolation₂.X_eq 𝔬 gr) (pushes (Interpolation₂.pushes 𝔬)) (hasEigs (Interpolation₂.hasEigs 𝔬 gr inp hn))
    ((Interpolation₂.residual 𝔬 gr hκ res ext.res).imp fun _ => .imp_right fun h c s => by rw [seq_dual]; exact h c s) sys fam ext.res ext.rad ext.dim η sm chart hg a v
    (fun _ => 𝔬.central_dual) fun l => 𝔬.exists_pole_dual a.deep (v.isOpChar a l)
end

open LocalAtP
variable {D : Setting p} {A : D.Cls} {X : Set (WildPrime D.K)} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔭 : Ideal (PlainUniversalRing (OO W) D Empty n)} {𝔨 : GlobalChoices₂ D.B} {𝔫 : Sh.Num D.K}

theorem main [Ints p W] [Fits p W] (𝔬 : FieldChoices 𝔨 𝔫) (inp : Inputs) (hn : 0 < n) (y : IsBase A 𝔶) (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (l : Lifts 𝔶 𝔭)
    (w : HasWitness 𝔭) (sum : HasSum A 𝔭) : ∀ᶠ S in high A, ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R]
    (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) (P : PlainUniversalRing (OO W) D Empty n →ₐ[OO W] R) Θ, IsLocalHom s → IsLocalHom P → parallelLocus 0 𝔭 {} S ≤ RingHom.ker P →
    s.comp (plainToLadder (OO W) D n) = P.comp (toK (OO W) D Empty n) → 𝔬.patchedTheta.dual.IsSheetEigenvalueAt 𝔶 S s Θ → ∀ T ≥ 𝔬.X ⊔ S,
    Sim (tameKer 𝔬.X.set S.set T) (Θ T) (Xi D.B 𝔨.s ((const W R).comp Ints.unr) (dualRep (solRep s)) T) := by
  filter_upwards [Mn.inFam inp y h hX l w sum, Mn.exists_sheet y] with S fam sh R _ _ _ _ _ s P Θ ls lP le e ⟨𝔣, θ, v, sys⟩ T lT
  obtain ⟨si, B, Λ, _, _, _, _, _, _, Z, φ, η, θ', ρ, ⟨_, _, _, _, _, _⟩, F, rep, val⟩ := fam R s P ls lP le e 𝔣 𝔫 θ v
  obtain ⟨κ, u, sp⟩ : ∃ κ, IsUnit κ ∧ 𝔬.Splits 𝔣 κ (maximalIdeal Λ) 1 fun Z => θ' (ops Z) := by
    obtain ⟨Λ₁, _, _, _, _, _, _, Q, 𝔰, θ₁, K, H⟩ := sh 𝔣 𝔫 si
    obtain ⟨ρ₁, _, val₁⟩ := H R s θ v
    obtain ⟨𝔮, mono, fa⟩ := K.faces
    have pr := K.sheet.seed.prime
    have := K.res.isFFinite p
    obtain ⟨κ, u, sp⟩ := splits 𝔬 K.sheet inp K.simple K.val le_rfl K.sheet.seed.t
      ⟨fun j => 𝔮 (.Ici j), mono.comp_antitone antitone_Ici, (fa _).1, (fa _).2.1, fun j => (fa _).2.2⟩
    exact ⟨κ, u, Mn.splits_residue sp pr.ne_top K.res (fun i _ => K.one i _) ρ₁ ρ fun T c => (val₁ _ (ops_central c)).trans (val _ (ops_central c)).symm⟩
  obtain ⟨g, hg, lg, a, v⟩ := F.val
  obtain ⟨Θ', sys', -⟩ := 𝔬.exists_sys_dual a.deep (v.isOpChar a ⟨lg.1⟩)
  obtain ⟨𝔤, gr⟩ := 𝔨.exists_values n D.K D.fixed_K
  have eX : 𝔤.X = 𝔬.X := SetLike.ext fun w => (gr.mem_X w).trans (𝔬.mem_X w).symm
  have lT' : 𝔤.X ⊔ S ≤ T := eX ▸ lT
  have sm := CoreGluing.small φ 𝔤 F.fam.dual.1 lT'
  have := Mn.sim_map ρ.toRingHom sm (le_sup_left.trans lT') <| 𝔤.main _ F.fam.dual (gr.finalFields inp hn)
    (interpolates 𝔬 gr u sp sys' F.fam inp hn ⟨F.res, F.rad, F.dim⟩ η F.small F.chart hg a v) (fun _ => 𝔬.associated_residue gr u sp (isSys_dual.1 sys') F.fam.dual ⟨F.res, F.rad, F.dim⟩) lT'
  replace := sim_xi_dualRep_of_antidiagReflect (x := ((Z.map φ).rep D.K).map ρ.toRingHom) (sm.map ρ.toRingHom) (fun g => congrArg (Matrix.map · ρ.toRingHom) (rep_dual F.fam.1 φ g)) (le_sup_left.trans lT') this
  rwa [Mn.sys_eq D.fixed_K ρ.toRingHom sys' sys (fun _ _ l t => val _ (𝔬.central_dual (𝔬.isSeq l t))) lT, rep, eX, gr.t, ← RingHom.comp_assoc, Mn.comp_const] at this

end ArtinAllFields.EF.MC.OperatorDuality
