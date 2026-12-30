import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.OverWitt
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Fraction
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Parameter
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Dense
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Polydisc
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.HeckeRingFiniteness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Mn
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing RankInduction₂ Function
open Gal (frob wildLev Wild GPt Mat toMat)
open RingHom (ker mem_ker)
open Pat (OO)
open LocalAtP
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W Λ R B : Type} [CommRing W] [IsScal p W] [CommRing Λ] [CommRing R] [CommRing B] {S : F.Lev}
  {D : Setting p} {A : D.Cls} {X : Set (WildPrime D.K)}

theorem of_lift [Algebra W R] {s : 𝒰 W D.K n →ₐ[W] R} {P : PlainUniversalRing W D Empty n →ₐ[W] R} (e : s.comp (plainToLadder W D n) = P.comp (toK W D Empty n)) :
    ((uS W D.K n).map s).mat = ((uP W D Empty n).map P).mat ∧ s.comp (data W D.K n) = P.comp ((uP W D Empty n).dat.hom W) := by
  constructor
  · have := congrArg (fun f : PlainUniversalRing W D Empty n →ₐ[W] R => (uP W D Empty n).map f) e
    simp only [JetLifting.map_comp, JetLifting.map_plainToLadder, JetLifting.map_toK_eq_plain] at this
    exact congrArg (·.mat) this
  · rw [← JetLifting.plainToLadder_data, ← AlgHom.comp_assoc, e, AlgHom.comp_assoc, ← Dat.hom_map ((toK W D Empty n).comp _), map_dat, JetLifting.map_toK_eq_plain]; rfl

variable [Algebra ℤ_[p] W] [IsCNL Λ] [IsCNL B] [Algebra (OO W) Λ] {𝔣 : Frame W n S} {𝔫 : Sh.Num F}

theorem integral [IsDomain Λ] [Algebra ℤ_[p] Λ] (g : 𝕋 (OO W) F n →ₐ[OO W] Λ) (lo : IsLocalHom g) (si : Simple 𝔣 𝔫 (ker g)) {φ : R →+* Λ} [IsLocalHom φ]
    (inj : Injective φ) {d : Dat F n R} (e : (uT (OO W) F n).map g = d.map φ) (w : d.w = 0) (f : B →+* R) [IsLocalHom f] (η : ∀ v i, d.η v i ∈ f.range)
    (δ : ∀ (v : WildPrime F) (g : Gal.Dec v.1) i, g.1.1 ∈ v.1.place.I → d.δ v g i ∈ f.range) (c) : f.IsIntegralElem (d.co c) := by
  have co c : g (Ser.X _ c) = φ (d.co c) := by
    rw [← RankInduction₂.Rep.dat_co_map, ← e]; exact ((RankInduction₂.Rep.dat_co_map g.toRingHom _ c).trans (congrArg g (RankInduction₂.Rep.dat_co_of _ c))).symm
  let _ := (φ.comp f).toAlgebra
  have : IsLocalHom (algebraMap B Λ) := RingHom.isLocalHom_comp φ f
  have l : IsLocalHom g.toRingHom := ⟨lo.1⟩
  have wt a (h : ParallelLoci.FiniteHeckeLoci.IsWt a) : g (Ser.X _ a) ∈ Set.range (algebraMap B Λ) := by
    suffices d.co a ∈ f.range from Exists.imp (fun _ e => (congrArg φ e).trans (co a).symm) this
    obtain _ | ⟨v, a, i, m⟩ | ⟨v, i⟩ := h
    exacts [⟨0, f.map_zero.trans w.symm⟩, f.range.sub_mem (δ v a i m) (one_mem _), η v i]
  have fin := 𝔫.finite_values (A := B) si.deep (Sh.SolutionCorrespondence.p_mem g.toRingHom) (Sh.SolutionCorrespondence.eig_small 𝔣 _) (.inl rfl)
    ((Nat.choose_pos (Nat.zero_le _)).trans_le ((si.mult Λ g.toRingHom l rfl).1 ⊥ (.inl rfl) 0)).ne' (ParallelLoci.FiniteHeckeLoci.weights_subset 𝔣 g si.rel wt)
  obtain ⟨Q, m, z⟩ := ParallelLoci.FiniteHeckeLoci.X_mem 𝔣 g si.rel (integralClosure B Λ).toSubring (fun a h => (integralClosure B Λ).range_subset (wt a h))
    (fun x m => IsIntegral.of_mem_of_fg _ (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin m)) c
  exact ⟨Q, m, inj (by rw [Polynomial.hom_eval₂, ← co, map_zero]; exact z)⟩

variable (𝔣 𝔫) in
structure IsFam [Algebra ℤ_[p] B] (Z : MC.Rep p n B) (φ : B →+* Λ) (η : TamePrime F → Fin (n + 1) → B) (θ : 𝔣.Ops 𝔫 → Λ) : Prop where
  fam : IsFamily S Z
  res : Res (algebraMap (OO W) Λ)
  rad : ((maximalIdeal B).map φ).radical = maximalIdeal Λ
  dim : ringKrullDim Λ = ringKrullDim B
  inj : Injective φ
  small : ∀ v i, η v i ∈ maximalIdeal B
  chart : ∀ v : TamePrime F, v.1 ∈ S.primes → Z.rep F (Gal.tau v.1) = 1 + Polynomial.aeval (Z.rep F (frob v.1) - 1) (poly (η v)) ∧
    ((Z.rep F (frob v.1)).charpoly.map (algebraMap B (FractionRing B))).Separable
  val : ∃ g : 𝕋 (OO W) F n →+* Λ, g = (Dat.map φ { Z.dat F with η }).hom (OO W) ∧ IsLocalHom g ∧ Simple 𝔣 𝔫 (ker g) ∧ IsVal 𝔣 𝔫 g ⊥ (.id Λ) θ

variable (𝔣 𝔫) in
def InFam [Algebra (OO W) R] (x : MatRep F.G (Fin (n + 1)) R) (θ : 𝔣.Ops 𝔫 → R) : Prop :=
  ∃ (B Λ : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra ℤ_[p] B) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : Algebra (OO W) Λ) (Z : _) (φ : B →+* Λ) (η θ' : _) (ρ : Λ →ₐ[OO W] R),
    (IsDomain B ∧ IsDomain Λ ∧ PComplete p Λ ∧ CharZero Λ ∧ IsLocalHom φ ∧ IsLocalHom ρ.toRingHom) ∧
    IsFam 𝔣 𝔫 Z φ η θ' ∧ ((Z.map φ).rep F).map ρ.toRingHom = x ∧ ∀ T, Central 𝔫 T → ρ (θ' T) = θ T

theorem inFam [OverWitt p W] {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔭 : Ideal (PlainUniversalRing (OO W) D Empty n)} (inp : Inputs) (y : RankInduction₂.IsBase A 𝔶) (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (l : Lifts 𝔶 𝔭)
    (w : HasWitness 𝔭) (sum : HasSum A 𝔭) : ∀ᶠ S in high A, ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [Algebra (OO W) R]
    (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) (P : PlainUniversalRing (OO W) D Empty n →ₐ[OO W] R), IsLocalHom s → IsLocalHom P → parallelLocus 0 𝔭 {} S ≤ ker P →
    s.comp (plainToLadder (OO W) D n) = P.comp (toK (OO W) D Empty n) → ∀ (𝔣 : Frame W n S) 𝔫 θ, IsVal 𝔣 𝔫 (data (OO W) D.K n).toRingHom (Cond.locus {} 𝔶 S) s.toRingHom θ →
    Simple 𝔣 𝔫 (hecke (Cond.locus {} 𝔶 S)) ∧ InFam 𝔣 𝔫 (asHom ((uS (OO W) D.K n).map s).mat) θ := by
  filter_upwards [simple_sheet inp y h hX l (n + 1), l.family h y, high_le (((exists_zForm h).and (isFamily h w sum)).and (far_isLevel.and (Lo.eventually_far_un h)))]
    with S ⟨m, si⟩ lift ⟨⟨⟨B, _, _, _, _, Q, Z, z⟩, fam⟩, lev, U⟩ R _ _ _ _ s P ls lP le e 𝔣 𝔫 θ v
  replace m := m.1.trans m.2
  rw [parallelLocus_blk] at m si
  have : (Cond.locus {} 𝔶 S).IsPrime := by obtain ⟨-, k, _, g, -, e, -⟩ := v; exact e ▸ RingHom.ker_isPrime g
  have sh := si 𝔣 𝔫 ((Cond.locus {} 𝔶 S).comap (data (OO W) D.K n).toRingHom) ⟨le_rfl, m⟩ inferInstance
  refine ⟨sh, ?_⟩
  obtain ⟨pr, ge⟩ := (ThinLocus.isLocus U).min.1
  obtain ⟨a, c, f⟩ := exists_frac (si 𝔣 𝔫 ((parallelLocus 0 𝔭 {} S).comap ((uP (OO W) D Empty n).dat.hom (OO W)).toRingHom) ⟨m, le_rfl⟩ inferInstance)
  have := ThinLocus.isCNL_quotient_plainSolutionIdeal n (OO W) S
  obtain ⟨Λ, _, _, _, _, _, _, π, θ', _, k, p0, res, H, si, v'⟩ := f.exists_ring res_ser pr (Smo.isCompleteNoetherianLocal_quotient_of_le (ThinLocus.plainSolutionIdeal_le_pall.trans ge) le_rfl pr)
  have := res.loc
  obtain ⟨φ, inj, lφ, eq, rad, dim, dat, mat, chart⟩ := exists_emb (π := π) (k.symm ▸ z) H.fin (ge.trans k.ge) h.toIsBig (k.le.trans (ThinLocus.isLocus U).le) lev.1
  obtain ⟨C, _, _, _, s', P', σ, k', le', e', rfl, eP⟩ := lift R s P ls lP le v.1 e
  obtain ⟨ρ, lρ, rfl, val⟩ := H.liftAlg (y := θ) P ⊥ P'.toRingHom (k'.trans k.symm) σ.toRingHom bot_le (AlgHom.congr_fun eP) fun T t => by
    have := RingHom.ker_isPrime s'
    have eJ : (ker s').comap (data (OO W) D.K n).toRingHom = (ker P').comap ((uP (OO W) D Empty n).dat.hom (OO W)).toRingHom := congrArg ker (of_lift e').2
    rw [← k', ← eJ] at f
    obtain ⟨a', c', ne, m, q⟩ := f.takes (v.restrict sh le' (fun x z => (congrArg σ z).trans (map_zero σ)) f.simple) T t
    have d x : s' ((data (OO W) D.K n).toRingHom x) = _ := AlgHom.congr_fun (of_lift e').2 x
    rw [mem_ker, map_sub, map_mul, map_mul, d, d] at m
    exact ⟨s' a', s' c', ne, m, q⟩
  have lo := RankInduction₂.Rep.local_comp π ((uP (OO W) D Empty n).dat.hom (OO W))
  have hd := (map_dat π).trans ((congrArg (·.dat) eq).trans (Q.dat_map φ))
  refine ⟨B, Λ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Z, φ, Q.η, θ', ρ,
    ⟨inferInstance, inferInstance, inferInstance, Flag.charZero p0 (PComplete.mem_maximalIdeal p Λ), lφ, ⟨lρ.1⟩⟩,
    ⟨fam B Q Z z fun c _ _ _ f _ η δ => integral (𝔣 := 𝔣) (𝔫 := 𝔫) _ lo si inj hd (congrArg (·.w) dat).symm f η δ c, res, rad, dim, inj, fun v i => z.small (.inl (.η v i)), chart,
      _, by rw [dat, ← hd, Dat.hom_map]; rfl, by exact ⟨lo.1⟩, si, v'⟩, (asHom_eq _).symm.trans (congrArg asHom (funext fun g => ?_)), val⟩
  rw [(of_lift e).1, JetLifting.map_comp, eq, CoreGluing.rep_map φ z.isRep, MatRep.map_apply, MatRep.map_apply, mat, Sol.mat, Gal.map_toMat, Gal.map_toMat]; rfl

end ArtinAllFields.EF.MC.Mn
