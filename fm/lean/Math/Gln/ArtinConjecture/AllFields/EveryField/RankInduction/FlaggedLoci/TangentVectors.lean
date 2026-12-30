import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InvariantDerivations
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.FlaggedLoci
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F}
  {R B : Type} [CommRing R] [Algebra O R] [CommRing B] [Algebra O B]
open TrivSqZeroExt

theorem isCNL_dualNumber [IsCNL B] : IsCNL (DualNumber B) := by
  have : IsLocalHom (L.Der.re (A := B)) := ⟨fun _ => isUnit_iff_isUnit_fst.2⟩
  have := (L.Der.re (A := B)).domain_isLocalRing
  have : Module.Finite B (DualNumber B) := inferInstanceAs (Module.Finite B (B × B))
  have := IsNoetherianRing.of_finite B (DualNumber B)
  have c := L.Der.complete (maximalIdeal B).fg_of_isNoetherianRing
  have m (x : DualNumber B) : x ∈ maximalIdeal _ ↔ x.fst ∈ maximalIdeal B := isUnit_iff_isUnit_fst.not
  rw [show L.Der.ideal (maximalIdeal B) = maximalIdeal _ from le_antisymm (sup_le (Ideal.map_le_iff_le_comap.2 fun x h => (m _).2 h)
    ((Ideal.span_singleton_le_iff_mem _).2 ((m _).2 (zero_mem _)))) fun x h => L.Der.mem ((m x).1 h)] at c
  exact {}

theorem analyticLocalRing_of_isLocalHom {σ : Type} [IsCNL O] [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] : AnalyticLocalRing O B :=
  have : IsLocalHom (algebraMap O B) := ⟨fun a h => (AnalyticLocalRing.loc (O := O) (B := Ser O σ)).1 a (.of_map f _ (by rwa [f.commutes]))⟩
  inferInstance

theorem local_mk [IsLocalRing R] (I : Ideal R) [Nontrivial (R ⧸ I)] : IsLocalHom (mkₐ O I) :=
  ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective).1⟩

section
variable {f : R →ₐ[O] B} {s : Set R} {d : R →ₗ[O] B} (h : d ∈ Tan f s)
include h
theorem tan_one : d 1 = 0 := by simpa using h.1 1 1
theorem tan_const (a) : d (algebraMap O R a) = 0 := by rw [Algebra.algebraMap_eq_smul_one, map_smul, tan_one h, smul_zero]
theorem exists_dual [IsLocalHom f] : ∃ g : R →ₐ[O] DualNumber B, IsLocalHom g ∧ (∀ r, (g r).fst = f r) ∧ ∀ r, (g r).snd = d r :=
  ⟨{ toFun r := (f r, d r)
     map_one' := Prod.ext (map_one f) (tan_one h)
     map_zero' := Prod.ext (map_zero f) (map_zero d)
     map_add' a b := Prod.ext (map_add f a b) (map_add d a b)
     map_mul' a b := Prod.ext (map_mul f a b) ((h.1 a b).trans (congrArg _ (mul_comm ..)))
     commutes' a := Prod.ext (f.commutes a) (tan_const h a) },
    ⟨fun _ u => .of_map f _ (isUnit_iff_isUnit_fst.1 u)⟩, fun _ => rfl, fun _ => rfl⟩
end

theorem det_tri (t) {y : Mat n R} {u} (h : y ∈ tri n R u) : (toMat t y).det = ∏ i, y i i := by
  cases u
  · rw [Matrix.det_of_lowerTriangular _ fun i k l => by simp [toMat_apply, h i k l]]; simp [toMat_apply]
  · rw [Matrix.det_of_upperTriangular fun i k l => by simp [toMat_apply, h i k l]]; simp [toMat_apply]

theorem isLoc_congr {P Q : Loc F n R} (H : IsLoc P) (hP : ∀ v g, (P.c v g).y ∈ tri n R (up v.1)) (hQ : ∀ v g, (Q.c v g).y ∈ tri n R (up v.1))
    (hδ : ∀ v g i, Q.δ v g i = P.δ v g i) (ht : ∀ j, Q.t j = P.t j) (he : ∀ v g j, (Q.c v g).e j = (P.c v g).e j)
    (hd : ∀ v g i, (Q.c v g).y i i = (P.c v g).y i i) (one : ∀ v, (Q.c v 1).y = 1) (mul : ∀ v g h, (Q.c v (g * h)).y = (Q.c v g).y * (Q.c v h).y)
    (cont : ∀ v i k, IsCont R fun g => (Q.c v g).y i k) : IsLoc Q := by
  have m (v g j) : minor Q.t j (Q.c v g).y = minor P.t j (P.c v g).y := by simp only [minor_tri _ (hP v g), minor_tri _ (hQ v g), hd]
  refine ⟨by simpa only [hδ] using H.chr, fun v => ⟨El.ext (one v) (funext fun j => by rw [he, (H.comp v).one]),
    fun g h => El.ext ((mul ..).trans (triangularAlgebraMul_eq_mul_of_triangular _ (hQ v g) (hQ v h)).symm) (funext fun j => ?_), ?_⟩, fun v g h => ?_⟩
  · simp only [he, (H.comp v).mul, groupLaw₂, defect_tri _ (hP v g) (hP v h), defect_tri _ (hQ v g) (hQ v h), m, ht]
  · rintro (⟨i, k⟩ | j)
    · exact (cont v i k).sub (.const _)
    · exact ((H.comp v).cont (.e j)).congr fun g => (he ..).symm
  · simpa only [El.a, m, ht, he, det_tri _ (hP v g), det_tri _ (hQ v g), hd] using H.tors v g h

section
variable {f : 𝕃 O F n →ₐ[O] B} (l : 𝔠.loc O n ≤ RingHom.ker f)
include l
theorem eqn {r} (h : 𝔠.Eqn O (uL O F n) r) : f r = 0 := l (Ideal.mem_sup_right h.mem)
theorem y_tri (v g) : ((uL O F n).c v g).y.map f ∈ tri n B (up v.1) := fun i k o => eqn l (.tri v g i k o)
theorem y_diag (v g i) : f (((uL O F n).c v g).y i i) = f ((uL O F n).δ v g i) := sub_eq_zero.1 ((map_sub ..).symm.trans (eqn l (.chr v g i)))

variable [IsCNL B] [IsLocalHom f]
theorem isLoc : IsLoc ((uL O F n).map f) := (locs_le_ker_iff_isLoc f).1 (le_sup_left.trans l)
theorem y_one (v) : ((uL O F n).c v 1).y.map f = 1 := congrArg El.y ((isLoc l).comp v).one
theorem y_mul (v g h) : ((uL O F n).c v (g * h)).y.map f = ((uL O F n).c v g).y.map f * ((uL O F n).c v h).y.map f :=
  (congrArg El.y (((isLoc l).comp v).mul g h)).trans (triangularAlgebraMul_eq_mul_of_triangular _ (y_tri l v g) (y_tri l v h))
theorem y_cont (v i k) : IsCont B fun g => f (((uL O F n).c v g).y i k) :=
  ((((isLoc l).comp v).cont (.y i k)).add (.const ((1 : Mat n B) i k))).congr fun _ => sub_add_cancel ..
def chr (v : WildPrime F) (i : Fin (n + 1)) : Dec v.1 →* B :=
  ⟨⟨fun g => f ((uL O F n).δ v g i), (y_diag l ..).symm.trans ((congrFun₂ (y_one l v) i i).trans (Matrix.one_apply_eq i))⟩, ((isLoc l).chr v i).mul⟩
theorem chr_apply (v i g) : chr l v i g = f ((uL O F n).δ v g i) := rfl
theorem chr_cont (v i) : IsCont B (chr l v i) := ((isLoc l).chr v i).cont

theorem exists_tan_y {d} (hd : d ∈ Tan f (𝔠.loc O n)) (hδ : ∀ v g i, d ((uL O F n).δ v g i) = 0) (Z : ∀ v : WildPrime F, Dec v.1 → Mat n B)
    (mul : ∀ v g h, Z v (g * h) = ((uL O F n).c v g).y.map f * Z v h + Z v g * ((uL O F n).c v h).y.map f)
    (cont : ∀ v i k, IsCont B fun g => Z v g i k) (sup : ∀ v g i k, Z v g i k ≠ 0 → i ≠ k ∧ ¬ Out (up v.1) i k ∧ 𝔠.cut v = ∅ ∧ v ∉ 𝔠.tie) :
    ∃ d' ∈ Tan f (𝔠.loc O n), (∀ j, d' ((uL O F n).t j) = d ((uL O F n).t j)) ∧ ∀ v g i k, d' (((uL O F n).c v g).y i k) = Z v g i k := by
  have := analyticLocalRing_of_isLocalHom f
  have := isCNL_dualNumber (B := B)
  obtain ⟨d', hd', e⟩ := Ser.exists_tan f fun | .c v g (.y i k) => Z v g i k | a => d (Ser.X O a)
  have ey (v g i k) : d' (((uL O F n).c v g).y i k) = Z v g i k := by
    simp only [uL, Loc.of, ElementCoordinate.of, Matrix.add_apply, Matrix.of_apply]
    rw [map_add, e, Matrix.one_apply]; split_ifs <;> simp [tan_one hd']
  have eδ (v g i) : d' ((uL O F n).δ v g i) = d ((uL O F n).δ v g i) := by
    change d' (1 + Ser.X O _) = d (1 + Ser.X O _)
    rw [map_add, map_add, e, tan_one hd, tan_one hd']
  have z (v g i) : Z v g i i = 0 := by_contra fun h => (sup _ _ _ _ h).1 rfl
  have zt {v} (m : v ∈ 𝔠.tie) (g i k) : Z v g i k = 0 := by_contra fun h => (sup _ _ _ _ h).2.2.2 m
  obtain ⟨φ, _, φ1, φ2⟩ := exists_dual hd
  obtain ⟨ψ, _, ψ1, ψ2⟩ := exists_dual hd'
  have lφ : 𝔠.loc O n ≤ RingHom.ker φ := fun r m => TrivSqZeroExt.ext ((φ1 r).trans (l m)) ((φ2 r).trans (hd.2 r m))
  have eq {r} (h : d' r = d r) : ψ r = φ r := TrivSqZeroExt.ext (by rw [φ1, ψ1]) (by rwa [φ2, ψ2])
  have k {r} (h : 𝔠.Eqn O (uL O F n) r) : ψ r = 0 := by
    refine TrivSqZeroExt.ext ((ψ1 r).trans (eqn l h)) ((ψ2 r).trans (?_ : d' r = 0))
    have o := hd.2 r (Ideal.mem_sup_right h.mem)
    cases h with
    | w => exact (e _).trans o
    | tri v g i k a => exact (ey ..).trans (by_contra fun h => (sup _ _ _ _ h).2.1 a)
    | chr v g i => rw [map_sub, ey, eδ, hδ, z, sub_self]
    | tors v g j _ => exact (e _).trans o
    | wt v g i h _ _ => rw [map_sub, eδ, hδ, epow, tan_const hd', sub_self]
    | zero j _ => exact (e _).trans o
    | cut v g i k a => exact (ey ..).trans (by_contra fun h => by simp [(sup _ _ _ _ h).2.2.1, Across] at a)
    | half v g i k a _ => rw [ey, zt a]
    | tie v g i k a => rw [map_sub, ey, ey, zt a, zt a, sub_self]
    | modp a _ _ => exact tan_const hd' a
  suffices 𝔠.loc O n ≤ RingHom.ker ψ from ⟨d', ⟨hd'.1, fun r m => (ψ2 r).symm.trans (congrArg snd (this m))⟩, fun j => e _, ey⟩
  refine sup_le ((locs_le_ker_iff_isLoc ψ).2 (isLoc_congr (isLoc lφ) (y_tri lφ) (fun v g i j o => k (.tri v g i j o)) (fun v g i => eq (eδ v g i))
    (fun j => eq (e _)) (fun v g j => eq (e _)) (fun v g i => ?_) (fun v => ?_) (fun v g h => ?_) fun v i j => ?_)) (Ideal.span_le.2 fun r => k)
  · exact (sub_eq_zero.1 ((map_sub ..).symm.trans (k (.chr v g i)))).trans ((eq (eδ ..)).trans (y_diag lφ v g i).symm)
  · have z : Z v 1 = 0 := by simpa [y_one l] using mul v 1 1
    ext i j
    · exact (ψ1 _).trans ((congrFun₂ (y_one l v) i j).trans (by simp [Matrix.one_apply, apply_ite fst]))
    · simp [ψ2, ey, z, Matrix.one_apply, apply_ite snd]
  · ext i j
    · simpa [Matrix.mul_apply, fst_sum, ψ1] using congrFun₂ (y_mul l v g h) i j
    · simp [Matrix.mul_apply, snd_sum, ψ1, ψ2, ey, mul, Finset.sum_add_distrib]
  · have : IsLocalHom (inlHom B B) := ⟨fun _ => isUnit_iff_isUnit_fst.1⟩
    refine (((y_cont l v i j).localHom (inlHom B B)).add (((cont v i j).localHom (inlHom B B)).mul (.const DualNumber.eps))).congr fun g => ?_
    ext <;> simp [ψ1, ψ2, ey]
end

end ArtinAllFields.EF.RankInduction₂.FlaggedLoci
