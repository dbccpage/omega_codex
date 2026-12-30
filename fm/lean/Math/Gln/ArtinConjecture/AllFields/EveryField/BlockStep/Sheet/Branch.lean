import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Sheet.Dual
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Sheet.XiMeasure
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Sheet.Line
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.Point
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.SheetValues
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing RankInduction₂ RankInduction₂.Fr Sh.ChartCharacters
open Function (Injective)
open Gal (GPt IsFlagged frob)
open Pat (OO StageIndex₂ StageUltrafilter₃)
open Sh (StageRingProduct TruncatedStageRing Datum)
open EisensteinLadder.FlagFilling (ch)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {O W R Z C Λ L : Type} [CommRing O] [Algebra ℤ_[p] O] [IsCoef p O]
  [CommRing R] [IsCNL R] [CommRing Z] [IsCNL Z] [CommRing C] [IsCNL C] [CommRing Λ] [IsCNL Λ] [Field L]

theorem loc_fin {i : R →+* Λ} (h : i.Finite) : IsLocalHom i :=
  ((local_hom_TFAE i).out 5 1).1 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' i h.to_isIntegral (maximalIdeal Λ)))

variable (p) in
theorem pc [PComplete p R] (i : R →+* Λ) [IsLocalHom i] : PComplete p Λ := .of_mem (maximalIdeal _) (map_natCast i p ▸ map_nonunit i _ (PComplete.mem_maximalIdeal p R))

theorem Fracs.of_comp {j : R →+* Z} {f : Z →+* C} (h : Fracs (f.comp j)) : Fracs f := fun k c => let ⟨a, b, h⟩ := h k c; ⟨j a, j b, h⟩

theorem exists_flat_isCNL_completion (𝔰 : Ideal R) [𝔰.IsPrime] : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (f : R →+* C), f.Flat ∧ Fracs f ∧ (maximalIdeal C).comap f = 𝔰 := by
  obtain ⟨B, _, _, _, _, _⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), IsLocalRing B ∧ IsNoetherianRing B ∧ IsLocalization.AtPrime B 𝔰 :=
    ⟨Localization.AtPrime 𝔰, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  refine ⟨AdicCompletion (maximalIdeal B) B, inferInstance, {}, (algebraMap B _).comp (algebraMap R B), .comp (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat B 𝔰.primeCompl))
    (RingHom.flat_algebraMap_iff.2 inferInstance), fun k c => ?_, by rw [← Ideal.comap_comap, maximalIdeal_comap]; exact IsLocalization.AtPrime.comap_maximalIdeal B 𝔰⟩
  obtain ⟨x, e⟩ := Submodule.mkQ_surjective _ (c.1 k)
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj 𝔰.primeCompl x
  refine ⟨a, b, (IsLocalization.map_units B b).map (algebraMap B _), ?_⟩
  have : algebraMap B _ x - c ∈ maximalIdeal B ^ k • (⊤ : Submodule B _) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Ideal.fg_of_isNoetherianRing _), LinearMap.sub_mem_ker_iff]; exact e
  rw [Ideal.smul_top_eq_map, Ideal.map_pow] at this
  rw [RingHom.comp_apply, ← h, map_mul, mul_comm, RingHom.comp_apply, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_right_mono (map_maximalIdeal_le _) k this)

theorem exists_join [IsDomain C] {j : R →+* Z} [IsLocalHom j] {f : Z →+* C} {i : R →+* Λ} (fin : i.Finite) {l : Λ →+* C} (e : l.comp i = f.comp j) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (a : Z →+* B) (b : Λ →+* B) (g : B →+* C), IsLocalHom a ∧ IsLocalHom b ∧ Injective g ∧ g.comp a = f ∧ g.comp b = l := by
  obtain ⟨B, _, a, b, g, fa, inj, rfl, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (a : Z →+* B) (b : Λ →+* B) (g : B →+* C), a.Finite ∧ Injective g ∧ g.comp a = f ∧ g.comp b = l := by
    algebraize [j, f, f.comp j, i]
    let φ := Algebra.TensorProduct.lift (R := R) (Algebra.ofId Z C) ⟨l, RingHom.congr_fun e⟩ fun _ _ => .all _ _
    exact ⟨φ.range, inferInstance, algebraMap _ _, l.codRestrict φ.range fun x => ⟨1 ⊗ₜ x, by simp [φ]⟩, φ.range.val.toRingHom,
      RingHom.finite_algebraMap.2 (.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective), Subtype.val_injective, rfl, rfl⟩
  have := inj.isDomain
  have := isCNL_of_finite_of_isDomain a fa
  have := loc_fin fa
  refine ⟨B, _, ‹_›, a, b, g, this, ((local_hom_TFAE b).out 5 1).1 (eq_maximalIdeal
    (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' i fin.to_isIntegral ((maximalIdeal B).comap b) ?_)), inj, rfl, rfl⟩
  rw [Ideal.comap_comap, show b.comp i = a.comp j from (RingHom.cancel_left inj).1 e, maximalIdeal_comap]; infer_instance

def IsXiOver (f : R →+* C) (ρ : MatRep F.G (Fin (n + 1)) R) (m : Iwasawa C T.LevelClassGroup) : Prop := ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] [PComplete p Λ] (i : R →+* Λ) (l : Λ →+* C),
  i.Finite → Injective l → l.comp i = f → ∀ μ, mapCoeff _ l μ = m → Associated (push Λ (ClassGroupModTorsion.mk T) μ) (xi T (ρ.map i))

variable [PComplete p R] {P : GPt F n R} {ρ : MatRep F.G (Fin (n + 1)) R} {j : R →+* Z} {f : Z →+* C} (𝒪 : OrdTh E O) (D : Sh.Num F)

theorem Branch.isXiOver [IsDomain C] [IsLocalHom j] {x : ArtinAllFields.Pt (OO O) (S.Tor (n + 1)) Z} (b : Branch f x (P.map j)) (de : Fracs f) (m : IsDeepModulus S T) (h : ρ.IsRep R T.set)
    (s : Equiv.Perm (Fin (n + 1))) (hρ : ∀ g i k, P.mat g i k = ρ g (s i) (s k)) {θ : S.BoundedMeasures (x.map f).centre} (K : 𝒪.Th.IsKatz θ) (ex : 𝒪.Th.Extends θ) :
    IsXiOver (f.comp j) ρ (θ.val T ((x.map f).germ T.LevelClassGroup)) := by
  intro Λ _ _ _ i l fin il e μ hμ
  obtain ⟨B, _, _, a, c, g, _, _, inj, rfl, rfl⟩ := exists_join fin e
  have := loc_fin fin
  have := pc p c
  have := pc p j
  have : PComplete p C := .of_mem (maximalIdeal _) (Sh.Scal.p_mem b.chain.seed)
  have b' := b.map a (.id C) (g := g) rfl
  obtain ⟨σ, rep, hσ⟩ := EisensteinContinuation₃.FamilyConstruction.exists_rep b'.branchIsFlagged (PComplete.mem_maximalIdeal p B)
  replace rep : σ.IsRep B T.set := rep.mono m.le
  have A := b'.associated 𝒪.real.partI 𝒪.partIII inj de.of_comp m rep hσ (θ := θ) rfl K
    (Theory.EisensteinDivisorTheorem.isXi 𝒪.partIII 𝒪.real.partI 𝒪.real.partII b.chain.f1 b.chain.deep b.chain.large K ex m.toDeepLE) (μ := mapCoeff _ c (push Λ (ClassGroupModTorsion.mk T) μ))
    (Eq.trans (by rw [mapCoeff_mapCoeff, push_mapCoeff]) (congrArg (push C (ClassGroupModTorsion.mk T)) hμ))
  have X := (xi_perm rep ((h.localHom i).localHom c) s fun γ u v => by
    simp only [hσ, GPt.mat_map, Matrix.map_apply, hρ]; exact inj (RingHom.congr_fun e.symm _)).trans (xi_map (h.localHom i) c)
  have pr : IsPrimitive (xi T (ρ.map i)) := by
    obtain ⟨u, e⟩ := X
    rw [← isPrimitive_mapCoeff c, ← e, isPrimitive_mul]; exact ⟨b'.prim m rep hσ, .of_isUnit u.isUnit⟩
  exact (pr.associated_of_forall (fun _ : Unit => c) (fun x z => il (congrArg g ((z ()).trans c.map_zero.symm))) fun _ => (A.trans X).symm).symm

section
variable {A : Type} [CommRing A] [IsCNL A] {Q : ℕ → Type} [∀ j, CommRing (Q j)] [∀ j, Algebra ℤ_[p] (Q j)] [∀ j, Algebra O (Q j)]
  {x : StageRingProduct Q →+* A} {y : Datum (n + 1) (StageRingProduct Q) S} {δ : ArtinAllFields.Pt (OO O) (S.Tor (n + 1)) A} {a : A →+* Z} {u : C →+* L}

variable (P j f x y δ a u) in
structure Setup : Prop where
  ok : y.Ok
  nb : y.Numbered
  under : y.Under x δ
  tf : tors (OO O) _ ≤ RingHom.ker δ
  disc : IsUnit (f (a (x y.disc)))
  branch : Branch f (δ.map a) (P.map j)
  int : S.IsInterior (((δ.map a).map f).map u).chr

variable [IsLocalHom j] [∀ j, Module.Finite O (Q j)] (h : Setup P j f x y δ a u) (lm : Pat.IsLim StageUltrafilter₃ x)
include h lm

theorem Setup.dual [IsDomain R] (fl : IsFlagged S R P) (ne : ∀ j, P.t j ≠ 0) (nil : ∀ j, nilradical (Q j) ^ (j + 1) = ⊥) :
    ∃ y', Setup (dual P) j f x y' (δ.pull (opp n S)) a u ∧ ∀ i, y'.δ i = (y.δ i.rev)⁻¹ := by
  obtain ⟨y', ok, nb, e⟩ := exists_datum h.ok h.nb
  have b := h.branch
  refine ⟨y', ⟨ok, nb, ?_, (ArtinAllFields.Pt.augIdeal_le_ker _).2 fun t m => ?_, disc_dual e ((f.comp a).comp x) h.disc,
    ⟨⟨fun μ k => (isLocalHom_push (p := p) (opp n S)).1 μ (b.loc.1 _ k)⟩, chain_dual b.chain,
      (isFlagged_dual fl ne).map j (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit j) j fun _ => rfl, above_dual fl (f := f.comp j) b.above⟩, interior_dual h.int⟩, e⟩
  swap; · rw [ArtinAllFields.Pt.chr_pull]; exact (ArtinAllFields.Pt.augIdeal_le_ker _).1 h.tf _ ((opp n S).toMonoidHom.isOfFinOrder m)
  obtain ⟨δ', un, -⟩ := ok.exists_under O lm nil
  suffices δ' = δ.pull (opp n S) from this ▸ un
  have l (μ) (k : IsUnit (δ μ)) : IsUnit (aug _ _ μ) := (b.loc.1 μ (k.map a)).map _
  refine pt_ext (fun k => PComplete.mem_maximalIdeal p (OO O) (by simpa using l p (by rwa [map_natCast]))) (fun i t k => ?_) (RingHom.ext (Sh.Tot.ultralimit_surjective.forall.2 fun w => ?_)) fun i t => ?_
  · have := pc p j
    have e : residue Z (a (ch (δ.pull (opp n S)) i t)) = 1 := by
      change residue Z (a ((δ.pull (opp n S)).chr (S.emb i t)).1) = 1
      rw [ArtinAllFields.Pt.chr_pull]; exact b.small (opp n S (S.emb i t))
    exact ((k.map a).map (residue Z)).ne_zero (by rw [a.map_sub, map_sub, e, a.map_one, map_one, sub_self])
  · obtain ⟨⟨φ, -, d⟩, φ', -, d'⟩ := And.intro un h.under
    rw [RingHom.comp_apply, RingHom.comp_apply, ArtinAllFields.Pt.pull_apply, AlgHom.commutes, ← Pat.lim_algebraMap, d, d']
    simp only [AlgHom.commutes]
  · change (δ'.chr (S.emb i t)).1 = ((δ.pull (opp n S)).chr (S.emb i t)).1
    rw [ArtinAllFields.Pt.chr_pull, Sh.PerfectComplexOperators.under_chr un, Sh.PerfectComplexOperators.under_chr h.under]
    exact Fintype.prod_equiv Fin.revPerm _ _ fun k => by simp [e, show ∀ t i, opp n S t i = (t i.rev)⁻¹ from fun _ _ => rfl]

variable [IsDomain C] (de : Fracs f) (hp : (p : L) ≠ 0) (rep : ρ.IsRep R S.set)
include de hp rep

theorem Setup.line (s : Equiv.Perm (Fin (n + 1))) (hρ : ∀ g i k, P.mat g i k = ρ g (s i) (s k)) : ∃ val, HasLine D y ((u.comp (f.comp a)).comp x) (fun v => (ρ (frob v)).map (u.comp (f.comp j))) val ∧
    ∀ T, IsDeepModulus S T → ∃ m, IsXiOver (f.comp j) ρ m ∧ ∀ (U : OpenSubgroup T.LevelClassGroup) q, val (mass n D S Q 𝒪 q) = u ((proj U m).coeff q) := by
  have := pc p j
  obtain ⟨o, ma⟩ := h.branch.on 𝒪.real.partI 𝒪.partIII
  obtain ⟨val, θ, K, ex, l, v⟩ := exists_line D 𝒪 lm (f := f.comp a) h.branch.chain.large h.ok h.nb h.under o h.tf h.disc ma u hp h.int
  refine ⟨val, ⟨?_, l.vec⟩, fun T m => ⟨_, h.branch.isXiOver 𝒪 de m (rep.mono m.le) s hρ K ex, v T m.toDeepLE⟩⟩
  have this (g) : ((((P.map j).map f).mat g).map u).charpolyRev = ((ρ g).map (u.comp (f.comp j))).charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← Matrix.charpoly_reindex s.symm ((ρ g).map _)]
    congr 2; ext; simp [hρ]
  simpa only [this] using l.eig

theorem Setup.both [IsDomain R] (fl : IsFlagged S R P) (ne : ∀ j, P.t j ≠ 0) (nil : ∀ j, nilradical (Q j) ^ (j + 1) = ⊥) (hρ : ∀ g, ρ g = P.mat g) (s : Bool) :
    ∃ val, HasLine D y ((u.comp (f.comp a)).comp x) (fun v => (ρ (frob v)).map (u.comp (f.comp j))) val ∧ ∀ T, IsDeepModulus S T → ∃ m, IsXiOver (f.comp j) (bif s then MC.dualRep ρ else ρ) m ∧
      ∀ (U : OpenSubgroup T.LevelClassGroup) q, val (fun i => bif s then (mass n D S Q 𝒪 q i).flip else mass n D S Q 𝒪 q i) = u ((proj U m).coeff q) := by
  cases s
  · exact h.line 𝒪 D lm de hp rep 1 fun _ _ _ => by rw [hρ]; rfl
  obtain ⟨y', h', e⟩ := h.dual lm fl ne nil
  obtain ⟨val, l, v⟩ := h'.line 𝒪 D lm de hp (ρ := MC.dualRep ρ) rep.dual Fin.revPerm fun _ _ _ => by rw [mat_dual, ← hρ]; rfl
  refine ⟨_, HasLine.dual (M' := fun v => (ρ (frob v)⁻¹).map (u.comp (f.comp j))) ⟨fun v m => ?_, l.vec⟩ h.ok ((Sh.factorsThroughGerm_of_isLim lm).comp _) e fun v => ?_, ?_⟩
  · rw [← Matrix.reverse_charpoly, ← Matrix.charpoly_transpose, Matrix.reverse_charpoly]; exact l.eig v m
  · rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel]; simp
  · simpa only [cond_true, Sh.Oper.flip_flip _ (D.isLev S _) (h.ok.ring _).nil] using v
end

variable [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra O W] [Module.Finite O W] {𝔣 : RankInduction₂.Frame W n S} {g : 𝕋 (OO W) F n →+* R} {𝔰 : Ideal R}

theorem nil_st (ν : Purity₃.NumberedSplittingAlgebra 𝔣) (dp : S.IsDeep) (j) : nilradical (TruncatedStageRing ν.Λ j) ^ (j + 1) = ⊥ := by
  have st := Sh.FixedFieldPlaces.nil_iff ((ν.isOk dp).ring j)
  have su : Function.Surjective (algebraMap ν.Λ (TruncatedStageRing ν.Λ j)) := Ideal.Quotient.mk_surjective
  have : Nontrivial (TruncatedStageRing ν.Λ j) := not_subsingleton_iff_nontrivial.1 fun _ => (st 0).1 .zero (isUnit_of_subsingleton _)
  have := IsLocalRing.of_surjective' _ su
  rw [show nilradical _ = maximalIdeal _ from Ideal.ext st, ← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]; exact Ideal.map_quotient_self _

section
variable {D} {Q Q' : ℕ → Type} [∀ j, CommRing (Q j)] [∀ j, Algebra ℤ_[p] (Q j)] [∀ j, CommRing (Q' j)] {x : StageRingProduct Q →+* L} {y : Datum (n + 1) (StageRingProduct Q) S}
  {M : F.Prime → Gal.Mat n L} {val : D.Ops (n + 1) S Q → L} (h : HasLine D y x M val) (ae : Sh.FactorsThroughGerm x) (φ : ∀ i : StageIndex₂, Q' i.1 →+* Q i.1)
include h ae

theorem HasLine.push_eig {v} (nv : v ∉ S.primes) {k t} (e : (M v).charpolyRev.coeff k = t) (U : D.Ops (n + 1) S Q') :
    val (D.push S φ (U * D.hecke _ S _ v k)) = t * val (D.push S φ U) ∧ val (D.push S φ (D.hecke _ S _ v k * U)) = t * val (D.push S φ U) := by
  have out : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, D.pl v i.2 ∉ D.lev S i.2 := Pat.StageUltrafilter₃.of_forall fun _ => (D.mem_lev S v).mono fun m e => mt e.1 nv
  subst e
  refine (h.eig v nv k _).imp (h.congr ae ?_).trans (h.congr ae ?_).trans <;> filter_upwards [out] with i m <;>
    simp only [Sh.Num.push, Pi.mul_apply, Sh.Num.hecke, ← Sh.Oper.push_hecke (φ i) subset_rfl (D.isLev S _) (D.isLev S _) _ m] <;> exact (Sh.Oper.pushHom (φ i) subset_rfl).map_mul _ _

theorem HasLine.push_val [∀ j, Algebra ℤ_[p] (Q' j)] [∀ j, Algebra O (Q j)] [∀ j, Algebra O (Q' j)] (le : S ≤ T) (nil : ∀ j, IsNilpotent (p : Q' j))
    (e : ∀ i a, φ i (algebraMap O _ a) = algebraMap O _ a) {s : Bool} {U : OpenSubgroup T.LevelClassGroup} {q : T.LevelClassGroup ⧸ U.toSubgroup} {V : D.Ops (n + 1) S Q'}
    (k : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, V i = bif s then (mass n D S Q' 𝒪 q i).flip else mass n D S Q' 𝒪 q i) :
    val (D.push S φ V) = val fun i => bif s then (mass n D S Q 𝒪 q i).flip else mass n D S Q 𝒪 q i := h.congr ae <| k.mono fun i k => by
  rw [Sh.Num.push, k, ← push_mass D 𝒪 le q i (nil _) (φ i) (e i)]
  cases s; exacts [rfl, Sh.Oper.push_flip _ (D.isLev S _) (nil _) _ (D.isLev S _) subset_rfl]
end

theorem vec_pull {κ κ' : Type*} {Y Y' : ArtinAllFields.OperatorCalculus.Cx L} {a : κ → (Y ⟶ Y)} {b : κ' → (Y' ⟶ Y')} {φ : κ → κ'} {d} {val : κ' → L} (h : ∃ w : RankInduction₂.Vec Y' d, ∀ U, w.val (b U) = val U)
    (e : ∃ c : Y ⟶ Y', Sh.IsHomotopyEquivalence c ∧ ∀ U, CategoryTheory.CategoryStruct.comp (a U) c = CategoryTheory.CategoryStruct.comp c (b (φ U))) :
    ∃ w : RankInduction₂.Vec Y d, ∀ U, w.val (a U) = val (φ U) :=
  let ⟨w, h⟩ := h; let ⟨_, he, c⟩ := e; (HeckeTwists.exists_vec_val_of_isHomotopyEquivalence w he).imp fun _ k V => (k _ _ (c V)).trans (h _)

attribute [local irreducible] mass Sh.Oper.flip Sh.Num.push Sh.Num.hecke Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.ordWild
set_option maxHeartbeats 800000

section
variable {D} (ν : Purity₃.NumberedSplittingAlgebra 𝔣) {a : OO ν.Λ →+* L} {M : F.Prime → Gal.Mat n L} {val : D.Ops (n + 1) S (TruncatedStageRing ν.Λ) → L} {γ : 𝕋 (OO W) F n →+* L}

theorem st_scal [Algebra O ν.Λ] [IsScalarTower O W ν.Λ] (j) (w : O) : (ν.st j).toRingHom (algebraMap O _ w) = algebraMap O _ w :=
  ((ν.st j).commutes (algebraMap O _ w)).trans (congrArg (algebraMap ν.Λ (TruncatedStageRing ν.Λ j))
    (((IsScalarTower.algebraMap_apply O W ν.Λ w).trans (IsScalarTower.algebraMap_apply W 𝔣.Λ ν.Λ _)).trans
      (congrArg (algebraMap 𝔣.Λ ν.Λ) (IsScalarTower.algebraMap_apply O W 𝔣.Λ w).symm)).symm)

variable (l : HasLine D ν.y.st (a.comp (Sh.lim ν.Λ)) M val)
include l

theorem frame_eig (e : ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ k, (M v.1).charpolyRev.coeff k = γ ((uT _ F n).rev v k)) : 𝔣.Eigen γ fun V => val (ν.push D V) := by
  intro v nv k U
  have := l.push_eig (Q' := TruncatedStageRing 𝔣.Λ) (ν.ae a) (fun i => (ν.st i.1).toRingHom) nv (e v nv k) U
  exact this

theorem frame_has (dp : S.IsDeep) (ov : a.comp ν.oo = γ.comp 𝔣.ι) (di : IsUnit (a (Sh.lim ν.Λ ν.y.st.disc)))
    (e : ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ k, (M v.1).charpolyRev.coeff k = γ ((uT _ F n).rev v k)) : 𝔣.Has (𝔣.ord D) γ fun V => val (ν.push D V) := by
  have c := ν.exists_homotopyEquivalence_ord_ocx dp D (f := a) (g := γ) ov di
  have w := l.vec
  have := vec_pull (φ := ν.push D) w c
  exact ⟨frame_eig ν l e, this⟩

theorem frame_val [Algebra O ν.Λ] [IsScalarTower O W ν.Λ] (le : S ≤ T) (s : Bool) (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup) (V : 𝔣.Ops D)
    (k : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, V i = bif s then (mass n D S (TruncatedStageRing 𝔣.Λ) 𝒪 q i).flip else mass n D S (TruncatedStageRing 𝔣.Λ) 𝒪 q i) :
    val (ν.push D V) = val fun i => bif s then (mass n D S (TruncatedStageRing ν.Λ) 𝒪 q i).flip else mass n D S (TruncatedStageRing ν.Λ) 𝒪 q i := by
  have nil (j) := (Sh.isSt_st (p := p) (A := 𝔣.Λ) (NumberedRoots.p_of (MvPowerSeries.C (σ := Fin 𝔣.r) (R := W))) j).nil
  have := l.push_val (Q' := TruncatedStageRing 𝔣.Λ) 𝒪 (ν.ae a) (fun i => (ν.st i.1).toRingHom) le nil (fun i => st_scal ν i.1) (s := s) (q := q) (V := V) k
  exact this
end

variable [IsDomain R] [Algebra ℤ_[p] R] [IsLocalHom g] (f1 : F.F1) (dp : S.IsDeep) (large : S.Large) (h : Sh.IsRep S P) (s : Sh.IsSeedAt S P 𝔰) (of : (MC.eig 𝔣 g).BelongsTo₂ P)
  (ind : ∀ j, ∃ 𝔯 ≤ 𝔰, 𝔯.IsPrime ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j)
include f1 dp large h s of ind

variable (O) in
theorem exists_setup (ν : Purity₃.NumberedSplittingAlgebra 𝔣) [Algebra O ν.Λ] [IsScalarTower O W ν.Λ] : ∃ (Z C L : Type) (_ : CommRing Z) (_ : IsCNL Z) (_ : CommRing C) (_ : IsCNL C) (_ : Field L)
    (j : R →+* Z) (f : Z →+* C) (u : C →+* L) (a : OO ν.Λ →+* Z) (δ : ArtinAllFields.Pt (OO O) _ _), IsLocalHom j ∧ Injective u ∧ Injective (f.comp j) ∧ Fracs f ∧
    a.comp ν.oo = (j.comp g).comp 𝔣.ι ∧ Setup P j f (Sh.lim ν.Λ) ν.y.st δ a u := by
  have := s.prime
  obtain ⟨C, _, _, f, flat, de, cm⟩ := exists_flat_isCNL_completion 𝔰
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
  obtain ⟨Z, _, _, _, j, x, lj, rfl, sc, c, sm, w⟩ := exists_at_over h dp large s f1 (.id R) ((g.comp 𝔣.ι).comp κ) f cm
  rw [RingHom.comp_id] at c w
  have ey : ((MC.eig 𝔣 g).map j).toDatum = 𝔣.y.map (((j.comp g).comp 𝔣.ι).comp (Fr.const _)) :=
    congrArg 𝔣.y.map (RingHom.ext fun a => congrArg ((j.comp g).comp 𝔣.ι) (NumberedRoots.lim_const a) : (((j.comp g).comp 𝔣.ι).comp (Sh.lim _)).comp (algebraMap 𝔣.Λ _) = _)
  have sa := c.same of
  rw [ey] at sa
  obtain ⟨a, _, ⟨ov, ha⟩, -⟩ := ν.point dp ((j.comp g).comp 𝔣.ι) (δ := (dat P j (ch x)).δ) sm
    (fun v t i => by rw [← NumberedRoots.wildProjection_loc v]; exact congrArg Units.val (sa.δ i _)) (by dsimp only; rw [← sa.η, ← sa.s]; exact c.numbered h)
  obtain rfl : δ.map a = x := pt_ext (map_natCast j p ▸ map_nonunit j _ h.p_mem) sm (((congrArg a.comp hκ).trans (congrArg (·.comp κ) ov)).trans sc.symm)
    fun i t => (congrArg a (hδ i t)).trans (ha i t)
  have di : IsUnit (algebraMap Z C (a (Sh.lim ν.Λ ν.y.st.disc))) := by
    rw [NumberedRoots.disc_map, NumberedRoots.lim_const]
    simp only [← residue_ne_zero_iff_isUnit, Sh.Datum.disc, Sh.disc, map_prod, map_sub, ← hδ, Finset.prod_ne_zero_iff, sub_ne_zero]
    exact fun v _ i m => (w.sep v).ne (Finset.mem_offDiag.1 m).2.2
  obtain ⟨Q, -, pr, e⟩ := below flat (maximalIdeal C) ⊥ bot_le
  obtain ⟨B, _, _, q, _, rfl, su, dom⟩ := exists_quot pr.ne_top
  have := dom pr
  obtain ⟨L, _, u, k⟩ := exists_field (⊥ : Ideal B)
  have lm : Pat.IsLim StageUltrafilter₃ (Sh.lim ν.Λ) := Sh.isLim_lim ν.Λ
  have := Sh.ScalarKoszulComplex.under_local (ν.isOk dp) lm un
  have := pc p j
  have b : Branch (algebraMap Z C) (δ.map a) (P.map j) := ⟨RingHom.isLocalHom_comp a δ, w.seed,
    h.repIsFlagged.map j (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit j) j fun _ => rfl, w.above⟩
  have st : Setup P j (q.comp (algebraMap Z C)) (Sh.lim ν.Λ) ν.y.st δ a u := ⟨ν.isOk dp, ν.numbered, un, (ν.flat dp δ hδ).1, di.map q, b.map (.id Z) q rfl,
    w.interior h dp flat (u.comp q) fun i => (ind i).imp fun 𝔯 r => ⟨r.2.1,
      ((congrArg (Ideal.comap (q.comp ((algebraMap Z C).comp j))) k).trans e).le.trans bot_le, r.1.trans cm.ge, r.2.2⟩⟩
  refine ⟨Z, B, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, _, u, a, δ, lj, (RingHom.injective_iff_ker_eq_bot _).2 k,
    (RingHom.injective_iff_ker_eq_bot _).2 (by exact e), fun k => su.forall.2 fun c => ?_, ov, st⟩
  obtain ⟨a, b, u, m⟩ := de.of_comp k c
  exact ⟨a, b, u.map q, Ideal.pow_right_mono (map_maximalIdeal_le q) k (by simpa [Ideal.map_pow] using Ideal.mem_map_of_mem q m)⟩

theorem exists_val (hp : (p : R) ≠ 0) (rep : ρ.IsRep R S.set) (hρ : ∀ g, ρ g = P.mat g) : ∃ (C L : Type) (_ : CommRing C) (_ : Field L) (f : R →+* C) (u : C →+* L),
    Injective f ∧ Injective u ∧ ∀ s : Bool, ∃ val, 𝔣.Has (𝔣.ord D) ((u.comp f).comp g) val ∧ ∀ T, IsDeepModulus S T → ∃ m, IsXiOver f (bif s then MC.dualRep ρ else ρ) m ∧
      ∀ (U : OpenSubgroup T.LevelClassGroup) q (V : 𝔣.Ops D), (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, V i = bif s then (mass n D S (TruncatedStageRing 𝔣.Λ) 𝒪 q i).flip else mass n D S (TruncatedStageRing 𝔣.Λ) 𝒪 q i) →
        val V = u ((proj U m).coeff q) := by
  obtain ⟨ν⟩ := NumberedRoots.nonempty_selfNumbering 𝔣 dp
  obtain ⟨_, _⟩ : ∃ _ : Algebra O ν.Λ, IsScalarTower O W ν.Λ := letI := ((algebraMap W ν.Λ).comp (algebraMap O W)).toAlgebra; ⟨this, .of_algebraMap_eq' rfl⟩
  obtain ⟨Z, C, L, _, _, _, _, _, j, f, u, a, δ, _, iu, inj, de, ov, st⟩ := exists_setup O f1 dp large h s of ind ν
  have := iu.isDomain
  have := (ν.exists_under dp O).1
  have lm : Pat.IsLim StageUltrafilter₃ (Sh.lim ν.Λ) := Sh.isLim_lim ν.Λ
  refine ⟨C, L, _, _, f.comp j, u, inj, iu, fun s => ?_⟩
  obtain ⟨val, l, v⟩ := st.both 𝒪 D lm de (fun z => hp (inj (iu (by simpa)))) rep h.repIsFlagged (fun i z => (ind i).elim fun 𝔯 r => (r.2.2 i).1 (z ▸ 𝔯.zero_mem) rfl) (nil_st ν dp) hρ s
  have has := frame_has ν l (γ := (u.comp (f.comp j)).comp g) dp (by simp only [RingHom.comp_assoc, ov]) (st.disc.map u) fun v nv k => by
    rw [rev_map, hρ, ← of.hecke _ nv, Sh.SolutionCorrespondence.eig_coeff 𝔣 g v, RingHom.comp_apply _ g]
  refine ⟨_, has, fun T m => ?_⟩
  obtain ⟨μ, xi, e⟩ := v T m
  exact ⟨μ, xi, fun U q V k => (frame_val 𝒪 ν l m.le s U q V k).trans (e U q)⟩

end ArtinAllFields.EF.BlockStep₂.SheetValues
