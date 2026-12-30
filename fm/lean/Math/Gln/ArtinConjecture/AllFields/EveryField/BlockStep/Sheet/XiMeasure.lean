import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Standard
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.AllTwists
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.XiFunction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionAbove
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.DivisionWithRemainder
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.SheetValues
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing
open Function (Injective)
open Gal (GPt IsFlagged)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {O Z C D G : Type} [CommRing O] [CommRing Z] [CommRing C] [CommRing D]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem exists_sub [IsNoetherianRing Z] (g : Z →+* D) (M : Submonoid Z) (u : ∀ m : M, IsUnit (g m)) : ∃ (B : Type) (_ : CommRing B) (i : B →+* D) (φ : Z →+* B),
    Injective i ∧ i.comp φ = g ∧ (∀ c : C →+* D, (∀ x, ∃ m ∈ M, ∃ a, g a = g m * c x) → ∃ l, i.comp l = c) ∧ ∀ α β,
    (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (r : B →+* R), r (φ β) = 0 → r (φ α) = 0) → ∃ m ∈ M, ∃ ν, g (m * α - β * ν) = 0 := by
  obtain ⟨B, _, mem⟩ : ∃ B : Subring D, IsNoetherianRing B ∧ ∀ x, x ∈ B ↔ ∃ m ∈ M, ∃ a, g a = g m * x := by
    refine ⟨(IsLocalization.lift (S := Localization M) u).range, inferInstance, fun x => ⟨fun ⟨y, e⟩ => ?_,
      fun ⟨m, h, a, e⟩ => ⟨_, (IsLocalization.lift_mk'_spec u a x ⟨m, h⟩).2 e⟩⟩⟩
    obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq M y
    exact ⟨m, m.2, a, (IsLocalization.lift_mk'_spec u a x m).1 e⟩
  let φ := g.codRestrict B fun a => (mem _).2 ⟨1, one_mem _, a, by simp⟩
  refine ⟨B, inferInstance, B.subtype, φ, Subtype.val_injective, rfl, fun c h => ⟨c.codRestrict B fun x => (mem _).2 (h x), rfl⟩, fun α β h => ?_⟩
  obtain ⟨x, e⟩ : φ β ∣ φ α := Ideal.mem_span_singleton.1 (Ideal.mem_of_localization_maximal fun P _ => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ l =>
    h R (q.comp (algebraMap _ _)) (l (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))))
  obtain ⟨m, k, a, f⟩ := (mem _).1 x.2
  exact ⟨m, k, a, by rw [map_sub, map_mul, map_mul, f, show g α = g β * x from congrArg Subtype.val e]; ring⟩

variable [IsCNL Z] [IsCNL C] [PComplete p Z] {f : Z →+* C}

variable (f) in
def Fracs : Prop := ∀ (k : ℕ) c, ∃ a b, IsUnit (f b) ∧ f a - f b * c ∈ maximalIdeal C ^ k

variable (f) in
structure Bdd (φ : Iwasawa Z G →+* D) : Prop where
  const : ∃ (c : C →+* D) (k : ℕ), maximalIdeal C ^ k ≤ RingHom.ker c ∧ φ.comp (algebraMap Z _) = c.comp f
  sub : ∃ (B : Type) (_ : CommRing B) (i : D →+* B) (j : Iwasawa C G →+* B), Injective i ∧ i.comp φ = j.comp (mapCoeff G f)

include p in
theorem dvd_of_forall_artinian (inj : Injective f) (de : Fracs f) {α β : Iwasawa Z G} (pr : IsPrimitive β) (h : ∀ (D : Type) [CommRing D] (φ : _ →+* D), Bdd f φ →
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (r : D →+* R), r (φ β) = 0 → r (φ α) = 0) : β ∣ α := by
  obtain ⟨ℓ, hℓ⟩ := pr.exists_retraction
  suffices ∀ (B : Type) [CommRing B] (q : C →+* B) (k : ℕ), maximalIdeal C ^ k ≤ RingHom.ker q → mapCoeff G (q.comp f) (α - β * ℓ α) = 0 by
    refine ⟨ℓ α, sub_eq_zero.1 ?_⟩
    generalize α - _ = x at this
    refine ext_coeff fun U g => inj (.trans (IsHausdorff.haus' (I := maximalIdeal C) _ fun k => ?_) (by simp))
    simpa [SModEq.zero, Ideal.Quotient.eq_zero_iff_mem] using congr((proj U $(this _ _ k Ideal.mk_ker.ge)).coeff g)
  intro B _ q k le
  have un {b} (u : IsUnit (f b)) : IsUnit (mapCoeff G (q.comp f) (algebraMap Z _ b)) := by rw [mapCoeff_algebraMap]; exact (u.map q).map _
  obtain ⟨D, _, i, φ, ii, e, lift, H⟩ := exists_sub (C := C) (mapCoeff G (q.comp f)) (((IsUnit.submonoid C).comap f).map (algebraMap Z _))
    (by rintro ⟨_, b, u, rfl⟩; exact un u)
  obtain ⟨c, hc⟩ := lift ((algebraMap B _).comp q) fun x => by
    obtain ⟨a, b, u, m⟩ := de k x
    exact ⟨_, ⟨b, u, rfl⟩, algebraMap Z _ a, by simp [(RingHom.sub_mem_ker_iff q).1 (le m)]⟩
  have hc (x) : i (c x) = _ := RingHom.congr_fun hc x
  obtain ⟨_, ⟨b, u, rfl⟩, ν, z⟩ := H α β (h D φ ⟨⟨c, k, fun x m => ii (by simp [hc, show q x = 0 from le m]),
    RingHom.ext fun a => ii ((RingHom.congr_fun e _).trans (by simp [hc]))⟩, _, _, i, mapCoeff G q, ii, e.trans (RingHom.ext fun _ => (mapCoeff_mapCoeff ..).symm)⟩)
  have ker (x) : mapCoeff G (q.comp f) x = 0 ↔ x ∈ RingHom.ker (q.comp f) • (⊤ : Submodule Z _) := by
    rw [← RingHom.mem_ker, ker_mapCoeff, Ideal.smul_top_eq_map] <;> first | rfl | exact Ideal.fg_of_isNoetherianRing _
  have z' := (ker _).2 (Submodule.smul_top_le_comap_smul_top _ ℓ ((ker _).1 z))
  rw [ℓ.map_sub, hℓ, ← Algebra.smul_def, ℓ.map_smul, Algebra.smul_def] at z'
  refine (un u).mul_right_eq_zero.1 ?_
  simp only [map_sub, map_mul] at z z' ⊢
  linear_combination z - mapCoeff G (q.comp f) β * z'

variable (T Z) in
theorem domain [IsDomain Z] : IsDomain (Iwasawa Z (ClassGroupModTorsion T)) := by
  obtain ⟨r, -, _, h⟩ := exists_coords T
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin r) Z)
  exact (h Z).choose.toMulEquiv.isDomain _

variable {ρ : MatRep F.G (Fin (n + 1)) Z}

theorem span_xi (h : ρ.IsRep Z T.set) : Ideal.span {xi T ρ} = (ρ.twistBy (toG T)).selmerDetIdeal (Iwasawa Z (ClassGroupModTorsion T)) T.set (T.set \ E.P) :=
  (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h).span_selDet (.xi F.le T.isLevel)

theorem xi_perm {ρ' : MatRep F.G (Fin (n + 1)) Z} (h : ρ.IsRep Z T.set) (h' : ρ'.IsRep Z T.set) (s : Equiv.Perm (Fin (n + 1))) (e : ∀ g i k, ρ g i k = ρ' g (s i) (s k)) :
    Associated (xi T ρ) (xi T ρ') := Fitting.associated_of_span_eq <| by
  rw [span_xi h, span_xi h', Selmer.selIdeal_prod F.odd (.xi F.le T.isLevel) (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h) (fun _ : Unit => ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h'), Fintype.prod_unique]
  intro g
  rw [Fintype.prod_unique, ← Matrix.charpoly_reindex s.symm (ρ'.twistBy _ g)]
  exact congrArg _ (Matrix.ext (by simp [MatRep.twistBy_apply, e]))

section
variable (hζ : ¬ (p : Iwasawa ℤ_[p] (ClassGroupModTorsion T)) ∣ push _ (ClassGroupModTorsion.mk T) T.zeta)
include hζ

theorem zeta_ne (j : T.Λ →+* Iwasawa Z (ClassGroupModTorsion T)) (e : ∀ c, j (of _ c) = of Z (ClassGroupModTorsion.mk T c)) : IsLocalHom j ∧ j T.zeta ≠ 0 := by
  have : IsCNL ℤ_[p] := {}
  have : IsLocalHom (push ℤ_[p] (ClassGroupModTorsion.mk T)).toRingHom := ⟨(isLocalHom_push (p := p) _).1⟩
  have l : IsLocalHom (padicIntHom p Z) := ((local_hom_TFAE _).out 4 1).1 (by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]; exact PComplete.mem_maximalIdeal p Z)
  obtain rfl : j = (mapCoeff _ (padicIntHom p Z)).comp (push ℤ_[p] (ClassGroupModTorsion.mk T)).toRingHom :=
    MC.Det.hom_ext (fun g u => by simpa [e] using u.map (aug Z _)) (fun a => by simp only [padicIntHom_unique (algebraMap ℤ_[p] T.Λ), map_padicIntHom₂]) (by simp [e])
  refine ⟨inferInstance, fun z => hζ ?_⟩
  have : RingHom.ker (mapCoeff (ClassGroupModTorsion T) (padicIntHom p Z)) = (RingHom.ker (padicIntHom p Z)).map (algebraMap _ _) := by rw [ker_mapCoeff] <;> exact Ideal.fg_of_isNoetherianRing _
  simpa [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Ideal.mem_span_singleton] using Ideal.map_mono (le_maximalIdeal (RingHom.ker_ne_top _)) (this.le z)

theorem xi_ne [IsDomain Z] (h : ρ.IsRep Z T.set) (tri : ∀ g i k, k < i → ρ g i k = 0) (d : ∀ g i, ρ g i i = 1) : xi T ρ ≠ 0 := by
  have := domain T Z
  obtain ⟨j, e⟩ : ∃ j : T.Λ →+* Iwasawa Z (ClassGroupModTorsion T), ∀ c, j (of _ c) = of Z (ClassGroupModTorsion.mk T c) := ⟨(mapCoeff _ (padicIntHom p Z)).comp (push ℤ_[p] (ClassGroupModTorsion.mk T)).toRingHom, by simp⟩
  have : IsCNL ℤ_[p] := {}
  obtain ⟨l, ne⟩ := zeta_ne hζ j e
  obtain ⟨r, s⟩ := ArtinSoluble.C.selIdeal_eq (W := ℤ_[p]) (A := Iwasawa Z (ClassGroupModTorsion T)) F.le T.isLevel j l (ρ := MatRep.twistBy (1 : MatRep F.G Unit Z) (toG T)) fun g =>
    .trans (by simp [MatRep.twistBy_apply, toG]) (e (T.toCl g)).symm
  rw [Ne, ← Ideal.span_singleton_eq_bot, span_xi h, Selmer.selIdeal_prod F.odd (.xi F.le T.isLevel) (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h) (fun _ : Fin (n + 1) => r), s,
    Ideal.prod_span_singleton, Ideal.span_singleton_eq_bot]
  · exact Finset.prod_ne_zero_iff.2 fun _ _ => ne
  intro g
  rw [Matrix.charpoly_of_upperTriangular (ρ.twistBy _ g) fun i k l => by simp [MatRep.twistBy_apply, tri g i k l]]
  simp [Matrix.charpoly, MatRep.twistBy_apply, d]
end

variable [IsCoef p O]

theorem over_nil {x : ArtinAllFields.Pt O (S.Tor (n + 1)) C} (s : S.IsSeedPt x.centre) {c : C →+* D} {k : ℕ} (l : maximalIdeal C ^ k ≤ RingHom.ker c) : S.Over x.centre (x.map c) := by
  refine ⟨?_, fun a m => (not_not.1 m).map c⟩
  have z : (S.eis O _).map (x.map c) ^ k = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun a m => l (Ideal.le_comap_pow x k (Ideal.pow_right_mono s.eis_le k m))
  generalize (S.eis O _).map (x.map c) = I at z ⊢
  exact { haus' := fun x h => by simpa [z] using h k
          prec' := fun a h => ⟨a k, fun m => (le_total m k).elim h fun l => by rw [show a k = a m by simpa [z] using h l]⟩ }

variable (f) in
structure Branch (x : ArtinAllFields.Pt O (S.Tor (n + 1)) Z) (P : GPt F n Z) : Prop where
  loc : IsLocalHom x
  chain : EisensteinLadder.IsChainPt (x.map f).centre
  branchIsFlagged : IsFlagged S Z P
  above : (P.map f).Above (x.map f)

namespace Branch
variable {x : ArtinAllFields.Pt O (S.Tor (n + 1)) Z} {P : GPt F n Z} (b : Branch f x P)
include b

theorem map {Z' : Type} [CommRing Z'] [IsCNL Z'] [IsCNL D] (j : Z →+* Z') [IsLocalHom j] (c : C →+* D) [IsLocalHom c] {g : Z' →+* D} (e : g.comp j = c.comp f) :
    Branch g (x.map j) (P.map j) := by
  have := b.loc
  have a : (x.map j).map g = (x.map f).map c := congrArg x.map e
  refine ⟨RingHom.isLocalHom_comp j x, by rw [a, ArtinAllFields.Pt.centre_map]; exact b.chain, b.branchIsFlagged.map j (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit j) j fun _ => rfl, ?_⟩
  rw [a, show (P.map j).map g = (P.map f).map c from congrArg (fun f : Z →+* D => P.map f) e]
  exact EisensteinContinuation₃.ConormalRestriction.above_map b.above c

theorem on {Th : Theory E O} (I : Th.ComplexesTheorems) (III : Th.EisensteinDivisorTheorem) : Th.IsPointOfSheet (x.map f) ∧ Th.Matches (x.map f) (P.map f) :=
  letI := f.toAlgebra
  Top.Gen.on_of_fills (A := Z) I b.chain.large (III b.chain.f1 b.chain.deep b.chain.large n).fills b.chain.seed b.chain.chain
    ⟨x, b.loc, fun μ => show ¬ IsUnit (f (x μ) - f (x μ)) by simp⟩ (b.branchIsFlagged.map (.id Z) le_rfl f fun _ => rfl) b.above

theorem small (t) : residue Z (x.chr t) = 1 := by
  have := b.loc
  have := map_nonunit x (of O t - 1) fun u => by simpa using u.map (aug O _)
  rwa [← residue_eq_zero_iff, map_sub, map_sub, map_one, map_one, sub_eq_zero] at this

theorem prim (m : IsDeepModulus S T) (h : ρ.IsRep Z T.set) (e : ∀ g, ρ g = P.mat g) : IsPrimitive (xi T ρ) := by
  have : IsCNL (ResidueField Z) := {}
  have : PComplete p (ResidueField Z) := .of_mem (maximalIdeal _) (map_natCast (residue Z) p ▸ map_nonunit _ _ (PComplete.mem_maximalIdeal p Z))
  have := domain T (ResidueField Z)
  refine fun nil => xi_ne (m.zeta b.chain.large) (h.localHom (residue Z)) (fun g i k l => ?_) (fun g i => ?_) ((xi_map h _).eq_zero_iff.2 nil.eq_zero) <;>
    change residue Z (ρ g _ _) = _ <;> rw [e, GPt.mat, Gal.toMat_apply]
  · rw [Gal.wt_update P.t (j := ⟨k, by omega⟩) ⟨le_rfl, l⟩, mul_assoc, residue_eq_zero_iff]
    exact Ideal.mul_mem_right _ _ fun u => b.above.t_mem _ (u.map f)
  · rw [Gal.wt_self, one_mul, ← b.small (S.glob i (S.toCl g)), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact fun u => b.above.diag g i (by have := u.map f; rwa [map_sub] at this)

set_option maxHeartbeats 800000 in
theorem associated [PComplete p C] {Th : Theory E O} (I : Th.ComplexesTheorems) (III : Th.EisensteinDivisorTheorem) (inj : Injective f) (de : Fracs f) (m : IsDeepModulus S T) (h : ρ.IsRep Z T.set)
    (hρ : ∀ g, ρ g = P.mat g) {𝔰} (cen : (x.map f).centre = 𝔰) {θ : S.BoundedMeasures 𝔰} (K : Th.IsKatz θ) (X : Th.GeneratesXiIdeal θ T) {μ}
    (hμ : mapCoeff _ f μ = push C (ClassGroupModTorsion.mk T) (θ.val T ((x.map f).germ T.LevelClassGroup))) : Associated μ (xi T ρ) := by
  subst cen
  have := b.loc
  obtain ⟨Y, _, Y₁, Y₂, Y₃⟩ : ∃ Y : ArtinAllFields.Pt O (S.Tor (n + 1) × T.LevelClassGroup) (Iwasawa Z (ClassGroupModTorsion T)), IsLocalHom Y ∧ Y.fst = x.map (algebraMap Z _) ∧
      (∀ a, Y (of O a) = algebraMap Z _ (x.chr a.1) * of Z (ClassGroupModTorsion.mk T a.2)) ∧ Y.map (mapCoeff _ f) = ((x.map f).germ T.LevelClassGroup).map (push C (ClassGroupModTorsion.mk T)).toRingHom := by
    refine ⟨(x.germ T.LevelClassGroup).map (push Z (ClassGroupModTorsion.mk T)).toRingHom, ⟨fun a u => (isLocalHom_push (p := p) (.fst _ _)).1 a (.of_map x _ ?_)⟩, ?_,
      by simp [ArtinAllFields.Pt.map_apply, ArtinAllFields.Pt.germ_of], RingHom.ext (by simp [ArtinAllFields.Pt.map_apply, ArtinAllFields.Pt.germ_map, push_mapCoeff])⟩
    · rw [← ArtinAllFields.Pt.pull_apply, ← ArtinAllFields.Pt.germ_aug]; exact ((isLocalHom_push (p := p) (ClassGroupModTorsion.mk T)).1 (x.germ T.LevelClassGroup a) u).map (aug Z _)
    · change (x.germ T.LevelClassGroup).fst.map (push Z (ClassGroupModTorsion.mk T)).toRingHom = _
      exact RingHom.ext (by simp [ArtinAllFields.Pt.map_apply])
  have ov {D : Type} [CommRing D] {φ : _ →+* D} {c : C →+* D} {k : ℕ} (l : maximalIdeal C ^ k ≤ RingHom.ker c) (e : φ.comp (algebraMap Z (Iwasawa Z (ClassGroupModTorsion T))) = c.comp f)
      {R : Type} [CommRing R] (r : D →+* R) : S.Over (x.map f).centre (Y.map (r.comp φ)).fst := by
    rw [show (Y.map (r.comp φ)).fst = (x.map f).map (r.comp c) from (congrArg (·.map (r.comp φ)) Y₁).trans (congrArg (fun g => (x.map g).map r) e)]
    exact over_nil b.chain.seed fun a m => (congrArg r (l m)).trans r.map_zero
  have val {B : Type} [CommRing B] (j : Iwasawa C (ClassGroupModTorsion T) →+* B) (o : S.Over (x.map f).centre (Y.map (j.comp (mapCoeff _ f))).fst) :
      θ.val T (Y.map (j.comp (mapCoeff _ f))) = j (mapCoeff _ f μ) := by
    rw [← ArtinAllFields.Pt.map_map, Y₃, ArtinAllFields.Pt.map_map] at o ⊢
    have : IsCNL (Iwasawa C T.LevelClassGroup) := {}
    rw [hμ]; refine θ.val_map T _ _ ?_ o
    rw [ArtinAllFields.Pt.germ_fst]
    exact (Fld.Lev.Near.of_complete (by rw [ArtinAllFields.Pt.centre_map]; exact b.chain.seed)).over (ArtinAllFields.Pt.centre_map_le ..)
  have key (D : Type) [CommRing D] (φ : _ →+* D) (bd : Bdd f φ) (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (r : D →+* R) :
      r (φ μ) = 0 ↔ r (φ (xi T ρ)) = 0 := by
    obtain ⟨⟨c, k, l, e⟩, B, _, i, j, ii, e'⟩ := bd
    have v : θ.val T (Y.map (r.comp φ)) = r (φ μ) := (θ.val_map T (Y.map φ) r (ov l e (.id _)) (ov l e r)).trans <| congrArg r <| ii <| by
      rw [← θ.val_map T (Y.map φ) i (ov l e (.id _)) (ov l e i), ArtinAllFields.Pt.map_map, ← i.comp_apply φ, e']; exact val j (e' ▸ ov l e i)
    have : IsCNL R := {}
    have : IsLocalHom (r.comp c) := ⟨fun a u => by_contra fun n => (u.pow k).ne_zero (by
      rw [← map_pow]; exact (congrArg r (l (Ideal.pow_mem_pow n k))).trans r.map_zero)⟩
    have b' := b.map (algebraMap Z (Iwasawa Z (ClassGroupModTorsion T))) (r.comp c) (g := r.comp φ) (congrArg r.comp e)
    rw [← Y₁] at b'
    rw [← v, ← r.comp_apply φ]
    have le : (Y.map (r.comp φ)).fst.centre ≤ (x.map f).centre := fun a m => by_contra fun n => m ((ov l e r).isUnit a n)
    generalize r.comp φ = g at b' le
    obtain ⟨_, rfl⟩ : ∃ _ : Algebra (Iwasawa Z (ClassGroupModTorsion T)) R, g = algebraMap _ R := ⟨g.toAlgebra, rfl⟩
    have snd (a) : ((Y.map (algebraMap _ R)).snd.chr a).1 = algebraMap _ R (of Z (ClassGroupModTorsion.mk T a)) := by simp [ArtinAllFields.Pt.coe_chr, ArtinAllFields.Pt.map_apply, Y₂]
    have := (X (Iwasawa Z (ClassGroupModTorsion T)) (Y.map (algebraMap _ R)) _ (b'.on I III).1 le b'.chain.chain ⟨Y, ‹_›, by simp [ArtinAllFields.Pt.map_apply]⟩
      ((ArtinAllFields.Pt.augIdeal_le_ker _).2 fun a t => Units.ext (by
        rw [snd, show ClassGroupModTorsion.mk T a = 1 from (QuotientGroup.eq_one_iff a).2 (Subgroup.le_topologicalClosure _ t)]; simp))
      (b'.branchIsFlagged.map (.id _) le_rfl (algebraMap _ R) fun _ => rfl) b'.above ((ρ.twistBy (toG T)).map (algebraMap _ R)) fun g => by
        rw [snd]; ext; simp [MatRep.twistBy_apply, hρ, toG]).trans ((ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h).selmerDetIdeal_base R (.xi F.le T.isLevel))
    rw [← Ideal.span_singleton_eq_bot, this, ← span_xi h, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot]
  refine Fitting.associated_of_span_eq (le_antisymm (Ideal.span_singleton_le_span_singleton.2 (dvd_of_forall_artinian inj de (b.prim m h hρ) fun D _ φ bd R _ _ _ r => (key D φ bd R r).2))
    (Ideal.span_singleton_le_span_singleton.2 (dvd_of_forall_artinian inj de ?_ fun D _ φ bd R _ _ _ r => (key D φ bd R r).1)))
  obtain ⟨u, red⟩ := K.reduce T m.toDeepLE
  have o := ov (φ := (mapCoeff (ClassGroupModTorsion T) (residue C)).comp (mapCoeff _ f)) (c := (algebraMap _ _).comp (residue C)) (k := 1)
    (fun a m => by simp [(residue_eq_zero_iff a).2 (by rwa [pow_one] at m)]) (RingHom.ext (by simp)) (.id _)
  rw [RingHom.id_comp] at o
  have eq := red _ o
  rw [val _ o, (Ideal.map_eq_bot_iff_le_ker (I := ⨆ i, S.GlobalCharacterIdeal O i) (Y.map ((mapCoeff (ClassGroupModTorsion T) (residue C)).comp (mapCoeff _ f))).fst).2 fun a k =>
   show mapCoeff _ (residue C) (mapCoeff _ f (Y.fst a)) = 0 by
    simp [Y₁, ArtinAllFields.Pt.map_apply, (residue_eq_zero_iff (f (x a))).2 (b.chain.seed.eis_le (Ideal.mem_sup_right k))], Ideal.mem_bot] at eq
  have down (a : Iwasawa Z (ClassGroupModTorsion T)) (z : mapCoeff _ (residue C) (mapCoeff _ f a) = 0) : mapCoeff _ (residue Z) a = 0 := ext_coeff fun U g => by
    have := congr((proj U $z).coeff g)
    simp only [coeff_proj_mapCoeff] at this ⊢
    exact (residue_eq_zero_iff _).2 fun u => (residue_eq_zero_iff _).1 this (u.map f)
  replace eq := down (μ - Y u * ∏ i, (Y.pull (Fld.Lev.mulTw m.le i)).zp T.zeta) (by simp only [map_sub, map_mul, map_prod]; exact eq)
  have : IsCNL (ResidueField Z) := {}
  have : PComplete p (ResidueField Z) := .of_mem (maximalIdeal _) (map_natCast (residue Z) p ▸ map_nonunit _ _ (PComplete.mem_maximalIdeal p Z))
  have := domain T (ResidueField Z)
  rw [map_sub, sub_eq_zero, map_mul, map_prod] at eq
  refine fun nil => mul_ne_zero ((u.isUnit.map Y).map _).ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) (eq.symm.trans nil.eq_zero)
  exact (zeta_ne (m.zeta b.chain.large) ((mapCoeff _ (residue Z)).comp (Y.pull (Fld.Lev.mulTw m.le i)).zp)
    (by simp [ArtinAllFields.Pt.zp, ArtinAllFields.Pt.pull_apply, Y₂, b.small, Fld.Lev.mulTw])).2

end ArtinAllFields.EF.BlockStep₂.SheetValues.Branch
