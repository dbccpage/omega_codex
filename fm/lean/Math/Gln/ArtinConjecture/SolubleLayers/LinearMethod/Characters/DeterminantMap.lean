import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
noncomputable section
namespace ArtinSoluble.L.CharacterCase.DetMap
open C C.Mix Filter Topology IsLocalRing
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {T : Set (Place p)}

section
variable {A R M : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] [CommRing R] [CA.IsCNL R] [PComplete p R]
open ArtinSoluble.Net ArtinSoluble.Model in
theorem isCont_of [Algebra A R] [IsLocalHom (algebraMap A R)] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] {w : Place p}
    (ρ : MatRep ↥(w.D ⊓ K.toSubgroup) Unit R) (c : ρ.Cont A) {h} (a : IsContCocycle R (ρ.tensor M) ∅ h) : ArtinSoluble.IsCont A h := by
  have : CompactSpace ↥(w.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  have hp := PComplete.mem_maximalIdeal p A
  obtain ⟨_, D, u, -, k, -⟩ := (counts_local (K := K) (w := w)).exists_model (virtProP_inf_eps (c.virtProP hp) c.isClosed_ker' continuous_epsOn) continuous_epsOn inf_le_right
  have sol := fun (S : Type) [CommRing S] [Algebra S R] (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M] b =>
    (Eqns.sol_cocycle : _ ↔ b ∈ ρ.cocycleFam S ∅ M)
  have P := k.presents (Eqns.bounded_cocycle _) c hp inf_le_left (F := ρ.cocycleFam A ∅) (fun _ _ _ _ _ _ => Eqns.sol_cocycle) M
  have P' := k.presents (Eqns.bounded_cocycle _) (show ρ.Cont R from fun i j => (c i j).extend (IsCont.jacobson_le _)) (PComplete.mem_maximalIdeal p R) inf_le_left
    (F := ρ.cocycleFam R ∅) (sol R) M
  simp only [MatRep.limMat, MatRep.limRow, c.lim_extend hp R] at P P'
  exact ((Set.ext_iff.1 (P'.image_eq.symm.trans P.image_eq) h).1 a).cont

theorem locDet_map {v : P.V} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep (P.G v) Unit A} (c : ρ.Cont A) {d : (Option ι → _) → A}
    (h : Gal.IsLocDet A ρ d) (j : A →+* R) [l : IsLocalHom j] : Gal.IsLocDet R (ρ.map j) (j ∘ d) := by
  obtain ⟨e⟩ : Nonempty (P.G v ≃ₜ* ↥((B.place (P.g v)).D ⊓ K.toSubgroup)) := by
    let f := ((B.dec (P.g v)).toMonoidHom.comp (P.F v).fixingSubgroup.subtype).codRestrict ((B.place (P.g v)).D ⊓ K.toSubgroup) fun s => ⟨B.mem_D.2 ⟨s, rfl⟩, (P.loc v s).2⟩
    let e := MulEquiv.ofBijective f ⟨fun _ _ q => Subtype.ext (B.dec_injective _ (congrArg Subtype.val q)),
      fun g => (B.mem_D.1 g.2.1).elim fun s e => ⟨⟨s, (P.fld v s).2 (e ▸ g.2.2)⟩, Subtype.ext e⟩⟩
    have : CompactSpace (P.G v) := isCompact_iff_compactSpace.1 (P.F v).fixingSubgroup_isClosed.isCompact
    have c : Continuous e.toEquiv := ((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _
    exact ⟨e, c, c.continuous_symm_of_equiv_compact_to_t2⟩
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap A R) := l
  obtain ⟨n, _, _, D, u, Q, k⟩ := h.base_local R
  refine ⟨n, _, _, D, u, fun M _ m m' t => ?_, k⟩
  obtain rfl : m = m' := Module.ext' _ _ fun r x => by simpa only [smul_eq_mul, mul_one, m.one_smul] using t.1 r 1 x
  let _ := Module.compHom M (algebraMap A R)
  have : IsScalarTower A R M := .of_algebraMap_smul fun _ _ => rfl
  convert Q M using 1
  exact Set.ext fun h => ⟨fun a => ⟨a.mul, ((isCont_of (A := A) (h := h ∘ e.symm) (MonoidHom.comp (ρ.map j) e.symm.toMonoidHom)
    (fun x y => ((c x y).map (Algebra.linearMap A R)).comp e.symm.continuous) ⟨fun x y => (congrArg h (map_mul e.symm x y)).trans (a.mul _ _),
      a.cont.comp e.symm.continuous, nofun⟩).comp e.continuous).congr fun g => congrArg h (e.symm_apply_apply g), nofun⟩,
    fun a => ⟨a.mul, a.cont.extend (IsCont.jacobson_le _), nofun⟩⟩
end

theorem dagger_map {G R S σ ι : Type} [CommRing R] [Field S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] {χ : G → R} {d} {h : σ → G → R} {c : ι → G →₀ R}
    (H : Gal.IsDagger χ d h c) (f : R →+* S) {w : S} (w0 : w ≠ 0) (i : ι) : ∃ c, Gal.IsDagger (f ∘ χ) (fun g => w * f (d g)) (fun i g => f (h i g)) c := by
  let b := fun i => (c i).mapRange f f.map_zero
  refine ⟨fun j => (if j = i then w⁻¹ else 1) • b j, fun j => (LinearMap.map_smul _ _ _).trans (smul_eq_zero_of_right _ ?_), fun g => ?_⟩
  · simpa [b, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_mapRange_index] using congrArg f (H.1 j)
  obtain ⟨F, e, -⟩ := Gal.exists_multilinear (f ∘ d)
  have k := congrArg f (H.2 g)
  rw [Gal.map_app, e, f.map_det] at k
  have := (F.map_smul_univ (fun j => if j = some (.inr i) then w⁻¹ else 1) _).trans (congrArg _ k)
  rw [Fintype.prod_ite_eq', smul_eq_mul, eq_inv_mul_iff_mul_eq₀ w0, ← e] at this
  rw [Gal.app_mul]
  refine (congrArg (w * Gal.app _ ·) (funext ?_)).trans (this.trans (congrArg _ ?_))
  · rintro (_ | j | j) <;> simp [b]
  · ext a (_ | j) <;> simp

variable {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
theorem isPoint_alg (e : Iwasawa ℤ_[p] 𝒢 →ₐ[ℤ_[p]] Qp p) : IsPoint (Mix.emb.comp e.toRingHom) := by
  have lt : ∀ x ∈ maximalIdeal _, ‖e x‖ < 1 := fun x m => not_le.1 fun l => by
    have := invertibleOfNonzero (inv_ne_zero (norm_pos_iff.1 (one_pos.trans_le l)))
    obtain ⟨q, mon, z⟩ : IsIntegral ℤ_[p] (e x)⁻¹ := PointsOnArcs.isIntegral_of_norm_le (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l)
    rw [← Polynomial.eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at z
    refine (IsUnit.map e ((residue_ne_zero_iff_isUnit _).1 ?_)).ne_zero z
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, (residue_eq_zero_iff _).2 m]; simp [mon.leadingCoeff]
  refine isPoint_of_norm (fun x => (PointsOnArcs.norm_emb (e x)).trans_le ?_) fun x m => (PointsOnArcs.norm_emb _).trans_lt (lt x m)
  rw [← sub_add_cancel x (algebraMap _ _ (Iwasawa.aug ℤ_[p] 𝒢 x)), map_add, e.commutes]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (lt _ (by simp [Iwasawa.isUnit_iff])).le
    (by rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], norm_algebraMap']; exact PadicInt.norm_le_one _))

variable {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W]
variable (W) in
def hom (φ : 𝒢 →ₜ* Cl K.toSubgroup T) : Iwasawa ℤ_[p] 𝒢 →+* Iwasawa W (Cl K.toSubgroup T) :=
  (Iwasawa.push W φ).toRingHom.comp (Iwasawa.mapCoeff 𝒢 (algebraMap _ W))
variable (hT : IsLevel K T)
include hT
theorem isLocalHom (φ : 𝒢 →ₜ* Cl K.toSubgroup T) : IsLocalHom (hom W φ) := by
  have := System.zpFinite hT
  refine ⟨fun x u => ?_⟩
  replace u : IsUnit (algebraMap _ W (Iwasawa.aug ℤ_[p] 𝒢 x)) := by simpa [hom, Iwasawa.isUnit_iff] using u
  rw [Iwasawa.isUnit_iff]; by_contra n
  exact PComplete.mem_maximalIdeal p W (isUnit_of_dvd_unit (by simpa using map_dvd (algebraMap _ W) ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 n))) u)

variable {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} (hd : P.IsDets d) {v : P.V} (A : Rec.Ab (P.F v) 𝒢) {φ : 𝒢 →ₜ* Cl K.toSubgroup T}
theorem ev_hom (hφ : ∀ g, φ (A.gal g) = toCl _ T (P.loc v g)) {χ} {ψ : Rec.Char p 𝒢} (pt : IsPt T χ) (e : ∀ g, ψ (A.gal g) = χ (P.loc v g)) (x) :
    Mix.ev T W χ (hom W φ x) = Mix.emb (at₀ ψ x) := by
  have := System.zpFinite hT
  have := isLocalHom (W := W) hT φ
  exact DFunLike.congr_fun (((isPoint_of_norm (ι := (Mix.ev T W χ).toRingHom) (pt.norm_le hT) fun _ m => pt.norm_lt hT m).comp (hom W φ)).ext (isPoint_alg (at₀ ψ))
    (fun a => by simp [hom]; cases ‹Mix.Coef p W›; solve_by_elim) (A.gal_surj.forall.2 fun g => by simp [hom, hφ, e, pt.ev_of hT, up])) x

include hd
theorem dets_eq (hφ : ∀ g, φ (A.gal g) = toCl _ T (P.loc v g)) {d₀} (h : IsDet₀ A d₀) :
    ∃ u : (Iwasawa W (Cl K.toSubgroup T))ˣ, d v = fun g => u * hom W φ (d₀ g) := by
  have := System.zpFinite hT
  have := isLocalHom (W := W) hT φ
  have c : ArtinSoluble.IsCont (Iwasawa ℤ_[p] 𝒢) (Iwasawa.of ℤ_[p] : 𝒢 → _) := ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n g => by
    obtain ⟨U, k⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := Iwasawa.univChar ℤ_[p] 𝒢) (PComplete.mem_maximalIdeal p _) (by simp [Iwasawa.isUnit_iff]) n
    filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (by simp) U.mem_nhds_one] with x m
    simpa [ringJacobson_eq_maximalIdeal, sub_mul, -map_mul, ← MonoidHom.map_mul] using Ideal.mul_mem_right (Iwasawa.of ℤ_[p] g) _ (k _ m)⟩
  refine Gal.IsDet.unique (Δ := hom W φ ∘ d₀) ?_ (hd v)
  rw [show MatRep.ofChar ((universalChar W K.toSubgroup T).comp (P.loc v).toMonoidHom) = (univ₀ A).map (hom W φ) by ext g; simp [univ₀, hom, hφ, universalChar]]
  have : CA.IsCNL ℤ_[p] := {}
  exact locDet_map (fun _ _ => (c.comp A.gal.continuous).congr fun g => by simp [univ₀]) h _

theorem ev_dets {d₀} (h : IsDet₀ A d₀) : ∃ u : (Iwasawa W (Cl K.toSubgroup T))ˣ, ∀ χ (ψ : Rec.Char p 𝒢), IsPt T χ → (∀ g, ψ (A.gal g) = χ (P.loc v g)) →
    ∀ g, Mix.ev T W χ (d v g) = Mix.ev T W χ u * Mix.emb (at₀ ψ (d₀ g)) := by
  have := System.zpFinite hT
  obtain ⟨φ, k⟩ := A.gal_univ _ ((toCl _ T).comp (P.loc v))
  exact (dets_eq hT hd A (φ := φ) (DFunLike.congr_fun k) h).imp fun u q χ ψ pt e g => by rw [q, map_mul, ev_hom hT A (φ := φ) (DFunLike.congr_fun k) pt e]
end ArtinSoluble.L.CharacterCase.DetMap
