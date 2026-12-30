import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Scaling
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing ArtinSoluble.CA RankInduction₂ RankInduction₂.Fr Sh.ChartCharacters
open Gal (GPt frob)
open Pat (OO)
open EisensteinLadder.FlagFilling (ch)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {O W R C L : Type} [CommRing O] [Algebra ℤ_[p] O] [IsCoef p O] [CommRing W] [IsScal p W]
  [CommRing R] [IsCNL R] [CommRing C] [IsCNL C] [Field L] {𝔣 : RankInduction₂.Frame W n S} {ν : Purity₃.NumberedSplittingAlgebra 𝔣} [Algebra O ν.Λ] {P : GPt F n R} {g : 𝕋 (OO W) F n →+* R}
  {δ : ArtinAllFields.Pt (OO O) (S.Tor (n + 1)) (OO ν.Λ)} {f : R →+* C} {𝔰 : Ideal R}

variable (𝔣) in
theorem pointData_spec [Algebra (OO W) R] (h : Sh.IsRep S P) (z : ∀ v ∉ S.primes, P.η v = 0) :
    letI g := ((pointData P).hom (OO W)).toRingHom; IsLocalHom g ∧ rel₀ _ n S ≤ RingHom.ker g ∧ (eig 𝔣 g).BelongsTo₂ P := by
  have := NumberedRoots.scal_local (algebraMap (OO W) R) h.p_mem
  choose χ gd e using fun (v : WildPrime F) i => wild_char (.id R) h v.2 i
  replace e (v i g) : (pointData P).δ v g i = χ v i g := (e v i g).symm
  have m : ∀ c, (pointData P).co c ∈ maximalIdeal R := by
    rintro ((_ | ⟨v, g, i⟩) | _ | ⟨v, i⟩)
    · exact zero_mem _
    · exact res_one.1 ((congrArg _ (e v i g)).trans ((gd v i).1 g))
    · exact h.η_mem _ _
    change (P.mat _ - 1).charpoly.coeff _ ∈ _
    have : (P.mat (frob v.1)).map (residue R) = 1 := by
      rw [← P.mat_map, GPt.mat, show ((P.map (residue R)).x (frob v.1)).y = 1 from Sh.SolutionCorrespondence.res_one (h.y_mem _)]; simp
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, ← Matrix.charpoly_map, Matrix.map_sub _ (map_sub _), this]; simp [i.2.ne]
  have k := Dat.map_hom (O := OO W) m
  have l := (Ser.isLocalHom_iff ((pointData P).hom (OO W))).2 fun c => by rw [Dat.hom, Ser.ev_X m]; exact m c
  have l' : IsLocalHom ((pointData P).hom (OO W)).toRingHom := ⟨l.1⟩
  suffices rel : _ from ⟨l', rel, Sh.SolutionCorrespondence.eig_of 𝔣 _ ((congrArg (Sh.SolutionCorrespondence.IsDat P) k).mpr ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩) rel⟩
  refine (rel₀_le_ker ((pointData P).hom (OO W))).2 ⟨fun v i => (congrArg (fun d : Dat F n R => RankInduction₂.IsChar (d.δ v · i)) k).mpr
    ⟨by simp [e], ?_, fun g t => (h.repIsFlagged.tors v v.2 g t).1 i⟩, fun v o i => (congrArg (·.η v i) k).trans (congrFun (z v o) i)⟩
  have c := ((EisensteinLadder.FlagFilling.HasContinuousEntries.const ⟨Gal.uinv P.t (P.k v), 0⟩).hasContinuousEntries_gmul ⟨h.repIsFlagged.cont_y, h.repIsFlagged.cont_e⟩ P.t).hasContinuousEntries_gmul (.const ⟨P.k v, 0⟩) P.t
  exact (c.y i i).comp (continuous_subtype_val (p := (· ∈ Gal.Dec v.1)))

variable (ν P g δ f 𝔰) in
structure Stand [Algebra (OO ν.Λ) C] : Prop where
  atSeed : AtSeed C (Sh.lim ν.Λ) ν.y.st δ
  flat : f.Flat
  etale : PEtale p f
  centre : (maximalIdeal C).comap f = 𝔰
  ov : (algebraMap _ C).comp ν.oo = (f.comp g).comp 𝔣.ι
  chr : ∀ i a, ch δ i a = Fr.const _ (ν.y.δ i a).1
  isAt : ∃ (Z : Type) (_ : CommRing Z) (_ : IsCNL Z) (_ : Algebra Z C), At Z P f (δ.map (algebraMap _ C))

theorem flat_at {A Q : Type} [CommRing A] [IsNoetherianRing A] [FFinite p A] [Algebra A C] [CommRing Q] (q : Q →+* A) (hp : (p : C) ∈ maximalIdeal C) {d : A}
    (di : IsUnit (algebraMap A C d)) (fl : ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [FFinite p B] {u : A →+* B}, PEtale p u → (p : B) ∈ maximalIdeal B →
      IsUnit (u d) → (u.comp q).Flat) : ((algebraMap A (Localization.AtPrime ((maximalIdeal C).under A))).comp q).Flat := by
  refine fl (Stalk.etale_loc _) ?_ (IsLocalization.map_units (M := ((maximalIdeal C).under A).primeCompl) _ ⟨d, not_not.2 di⟩)
  rw [← map_natCast (algebraMap A _), IsLocalization.AtPrime.to_map_mem_maximal_iff _ ((maximalIdeal C).under A), Ideal.mem_comap, map_natCast]
  exact hp

set_option maxHeartbeats 400000 in
variable (O ν) in
theorem exists_stand [Algebra ℤ_[p] R] [FFinite p R] [Algebra O W] [Module.Finite O W] [IsScalarTower O W ν.Λ] [IsLocalHom g] (f1 : F.F1) (dp : S.IsDeep) (large : S.Large)
    (h : Sh.IsRep S P) (s : Sh.IsSeedAt S P 𝔰) (of : (eig 𝔣 g).BelongsTo₂ P) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : Algebra (OO ν.Λ) C) (δ : ArtinAllFields.Pt (OO O) _ _) (f : R →+* C), Stand ν P g δ f 𝔰 := by
  have := s.prime
  have : IsCNL 𝔰.ResidueField := {}
  obtain ⟨C, _, _, _, f, r, st, _, -, e⟩ := CyclicPatchedModules.Sd.exists_stalk p (algebraMap R 𝔰.ResidueField)
  have cm : (maximalIdeal C).comap f = 𝔰 := by rw [← maximalIdeal_comap r, Ideal.comap_comap, ← e, maximalIdeal_eq_bot]; exact 𝔰.ker_algebraMap_residueField
  obtain ⟨fin, δ, un, hδ⟩ := ν.exists_under dp O
  have loc {O B : Type} [CommRing O] [IsCoef p O] [CommRing B] [IsLocalRing B] (ι : O →+* B) (hp : ¬ IsUnit (p : B)) : IsLocalHom ι :=
    ((local_hom_TFAE ι).out 4 1).1 (by rw [IsCoef.maximalIdeal_eq (p := p)]; simpa using hp)
  obtain ⟨κ, hκ⟩ : ∃ κ : OO O →+* OO 𝔣.Λ, δ.comp (algebraMap _ _) = ν.oo.comp κ := by
    have := loc ((algebraMap W 𝔣.Λ).comp (algebraMap O W)) (NumberedRoots.p_of (MvPowerSeries.C (σ := Fin 𝔣.r) (R := W)))
    obtain ⟨φ, -, d⟩ := un
    refine (NumberedRoots.exists_ringHom_limO ((algebraMap W 𝔣.Λ).comp (algebraMap O W))).imp fun κ k => RingHom.ext (Sh.Tot.ultralimit_surjective.forall.2 fun w => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, k, ν.oo_limO_eq_limO_algebraMap, ← Pat.lim_algebraMap, d, ← NumberedRoots.lim_red]
    simp only [AlgHom.commutes, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply W 𝔣.Λ ν.Λ, ← IsScalarTower.algebraMap_apply O W ν.Λ]; rfl
  have := loc ((g.comp 𝔣.ι).comp κ) h.p_mem
  obtain ⟨Z, _, _, _, j, x, _, rfl, sc, c, sm, w⟩ := exists_at_over h dp large s f1 (.id R) ((g.comp 𝔣.ι).comp κ) f cm
  rw [RingHom.comp_id] at c w
  have ey : ((eig 𝔣 g).map j).toDatum = 𝔣.y.map (((j.comp g).comp 𝔣.ι).comp (Fr.const _)) :=
    congrArg 𝔣.y.map (RingHom.ext fun a => congrArg ((j.comp g).comp 𝔣.ι) (NumberedRoots.lim_const a) : (((j.comp g).comp 𝔣.ι).comp (Sh.lim _)).comp (algebraMap 𝔣.Λ _) = _)
  have sa := c.same of
  rw [ey] at sa
  obtain ⟨a, -, ⟨ov, ha⟩, -⟩ := ν.point dp ((j.comp g).comp 𝔣.ι) (δ := (dat P j (ch x)).δ) sm
    (fun v t i => by rw [← NumberedRoots.wildProjection_loc v]; exact congrArg Units.val (sa.δ i _)) (by dsimp only; rw [← sa.η, ← sa.s]; exact c.numbered h)
  obtain rfl : δ.map a = x := pt_ext (map_natCast j p ▸ map_nonunit j _ h.p_mem) sm (((congrArg a.comp hκ).trans (congrArg (·.comp κ) ov)).trans sc.symm)
    fun i t => (congrArg a (hδ i t)).trans (ha i t)
  obtain ⟨_, al⟩ : ∃ _ : Algebra (OO ν.Λ) C, algebraMap _ C = (algebraMap Z C).comp a := ⟨RingHom.toAlgebra _, rfl⟩
  rw [ArtinAllFields.Pt.map_map, ← al] at w
  have di : IsUnit (algebraMap _ C (Fr.const _ ν.y.disc)) := by
    simp only [← residue_ne_zero_iff_isUnit, Sh.Datum.disc, Sh.disc, map_prod, map_sub, ← hδ, Finset.prod_ne_zero_iff, sub_ne_zero]
    exact fun v _ i m => (w.sep v).ne (Finset.mem_offDiag.1 m).2.2
  obtain ⟨tf, fl⟩ := ν.flat dp δ hδ
  have := ν.regular.2
  have l : Pat.IsLim Pat.StageUltrafilter₃ (Sh.lim ν.Λ) := Sh.isLim_lim ν.Λ
  have h₁ : IsUnit (algebraMap _ C (Sh.lim ν.Λ ν.y.st.disc)) := by rw [NumberedRoots.disc_map, NumberedRoots.lim_const]; exact di
  have h₂ := flat_at (Ideal.Quotient.lift _ δ tf) (Sh.Scal.p_mem w.seed.seed) di fl
  have h₃ : AtSeed C (Sh.lim ν.Λ) ν.y.st δ := ⟨large, ν.isOk dp, ν.numbered, fin, l, un, w.seed.seed, w.seed.chain, h₁, tf, h₂⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, δ, (algebraMap Z C).comp j, h₃, st.flat, st.etale, cm, ?_, hδ, Z, inferInstance, inferInstance, inferInstance, w⟩
  simp only [al, RingHom.comp_assoc, ov]

namespace Stand
variable [Algebra (OO ν.Λ) C] (s : Stand ν P g δ f 𝔰)
include s

theorem on (𝒪 : OrdTh E O) (f1 : F.F1) : 𝒪.Th.IsPointOfSheet (δ.map (algebraMap _ C)) ∧
    ∀ v ∉ S.primes, ∀ i, (𝒪.Th.hecke (δ.map (algebraMap _ C)) v).coeff i = f ((P.mat (frob v)).charpolyRev.coeff i) := by
  obtain ⟨Z, _, _, _, w⟩ := s.isAt
  have large := s.atSeed.large
  obtain ⟨on, ma⟩ := Top.Gen.on_of_fills (A := Z) 𝒪.real.partI large (𝒪.partIII f1 s.atSeed.ok.deep large n).fills w.seed.seed w.seed.chain w.top w.mapIsFlagged w.above
  refine ⟨on, fun v nv i => ?_⟩
  have := ma v.place (mt S.mem_primes.2 nv) _ (Gal.isFrob_frob v)
  rw [show F.prime v.place = v by simp, P.mat_map] at this
  simp only [this, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.charpoly_map, Polynomial.coeff_map]

theorem interior (h : Sh.IsRep S P) (u : C →+* L) (ind : ∀ j, ∃ 𝔯 : Ideal R, 𝔯.IsPrime ∧ RingHom.ker (u.comp f) ≤ 𝔯 ∧ 𝔯 ≤ 𝔰 ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j) :
    S.IsInterior ((δ.map (algebraMap _ C)).map u).chr :=
  let ⟨_, _, _, _, w⟩ := s.isAt; w.interior h s.atSeed.ok.deep s.flat u (s.centre ▸ ind)

end ArtinAllFields.EF.MC.MainConjecturePropagation.Stand
