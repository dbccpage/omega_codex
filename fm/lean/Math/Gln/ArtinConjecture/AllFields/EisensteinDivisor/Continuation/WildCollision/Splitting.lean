import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.SchurNormalForm
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Reflection
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LiftingObstruction
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  {A Λ ι : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Fintype ι] [DecidableEq ι] {m : ℕ}
open Matrix

theorem null_of_fixed {ρ : MatRep F.G ι A} (f : A →+* Λ) {t} {B : Matrix (Fin m) (Fin m) A} {u s} (h : ArrowsBy S ρ t B u s) {K} (le : K ≤ maximalIdeal Λ)
    {v w} (hv : v ∈ S.primes) (hw : w ∈ S.primes) (ne : w ≠ v) (uv : up v = t) (uw : up w = t) {e : ι → A} {i} (one : e i = 1)
    (fix : ∀ g ∈ Dec v, ∃ c, ρ g *ᵥ e = c • e ∧ f c - 1 ∈ K) : Null K (B.map f) := by
  let q := Ideal.Quotient.mk K
  let _ := (q.comp f).toAlgebra
  obtain ⟨⟨x, y⟩, ⟨hx, -, hs⟩, -⟩ := (h (Λ ⧸ K)).2 0 (Pi.single v (q.comp f ∘ e)) ⟨zero_mem _, fun v' _ _ g hg => by
    rcases eq_or_ne v' v with rfl | ne
    · obtain ⟨c, a, b⟩ := fix g hg
      rw [Pi.single_eq_same]
      refine (sub_eq_zero.2 (funext fun l => ((q.comp f).map_mulVec (ρ g) e l).symm.trans ?_)).symm
      simp [a, q, Ideal.Quotient.eq.2 b]
    · simp [ne]⟩
  obtain ⟨x, rfl⟩ : ∃ x', q ∘ x' = x := Ideal.Quotient.mk_surjective.comp_left x
  have mv {κ : Type} (M : Matrix κ (Fin m) A) (l) : mvec M (q ∘ x) l = q ((M.map f *ᵥ x) l) := (q.map_mulVec (M.map f) x l).symm
  refine ⟨x, fun l => Ideal.Quotient.eq_zero_iff_mem.1 ((mv B l).symm.trans (congrFun hx l)), ?_⟩
  have a := congrFun (hs v hv uv) i
  have b := congrFun (hs w hw uw) i
  simp [ne, one, mv] at a b
  have : q (((s v).map f *ᵥ x) i - ((s w).map f *ᵥ x) i) = q 1 := by rw [map_sub, map_one]; linear_combination b - a
  by_contra! c
  simpa [mulVec, dotProduct, c, -residue_eq_zero_iff] using (residue_eq_zero_iff _).2 (le (Ideal.Quotient.eq.1 this))

theorem exists_eigen {P : GPt F n A} (h : IsFlagged S A P) {v} (w : Wild v) : ∃ e : Fin (n + 1) → A, e (.last n) = 1 ∧
    ∀ g ∈ Dec v, (bif up v then (P.mat g)ᵀ else P.mat g) *ᵥ e = P.δ v (.last n) g • e := by
  obtain ⟨u, l, -⟩ := (h.uni v).uinv (t := P.t)
  replace l : toMat P.t (P.k v) * toMat P.t (uinv P.t (P.k v)) = 1 := by
    rw [mul_eq_one_comm, ← toMat_orderMul, ← toMat_one (t := P.t)]; exact congrArg (toMat P.t ·.y) l
  have e (g) : toMat P.t (P.loc v g).y = toMat P.t (uinv P.t (P.k v)) * P.mat g * toMat P.t (P.k v) := by
    rw [GPt.mat, ← toMat_orderMul, ← toMat_orderMul]; rfl
  have tri := h.tri v w
  cases s : up v <;> rw [s] at tri
  · refine ⟨fun i => toMat P.t (P.k v) i (.last n), by simp [toMat_apply, (h.uni v).2], fun g hg => funext fun i => ?_⟩
    have : P.mat g * toMat P.t (P.k v) = toMat P.t (P.k v) * toMat P.t (P.loc v g).y := by simp [e, ← mul_assoc, l]
    refine (congrFun₂ this i (.last n)).trans (mul_apply.trans <| (Fintype.sum_eq_single (Fin.last n) fun k ne => ?_).trans ?_)
    · simp [toMat_apply, tri g hg k (.last n) (Fin.lt_last_iff_ne_last.2 ne)]
    · simp [toMat_apply, GPt.δ, mul_comm]
  · refine ⟨toMat P.t (uinv P.t (P.k v)) (.last n), by simp [toMat_apply, u.2], fun g hg => (mulVec_transpose ..).trans (funext fun i => ?_)⟩
    have : toMat P.t (uinv P.t (P.k v)) * P.mat g = toMat P.t (P.loc v g).y * toMat P.t (uinv P.t (P.k v)) := by simp [e, mul_assoc, l]
    refine (congrFun₂ this (.last n) i).trans (mul_apply.trans <| (Fintype.sum_eq_single (Fin.last n) fun k ne => ?_).trans ?_)
    · simp [toMat_apply, tri g hg (.last n) k (Fin.lt_last_iff_ne_last.2 ne)]
    · simp [toMat_apply, GPt.δ]

theorem null {σ : Spot Th S j} (fam : σ.Family b) {v : S.primes} (wild : Wild v.1) {B : Matrix (Fin m) (Fin m) (Iwasawa fam.A S.LevelClassGroup)} {u}
    (h : Presents (fam.M.H1 (Iwasawa fam.A S.LevelClassGroup) S.set (S.set \ E.P)) B u) {K} (le : K ≤ maximalIdeal σ.Λ) (coll : σ.coll v j.castSucc ≤ K.comap σ.π) :
    Null K (bif up v.1 then (B.map fam.f + σ.eis.q • (B.map fam.Δ).map fam.f)ᵀ else B.map fam.f) := by
  obtain ⟨w, hw, ne, -, uw⟩ := (Pres.exists_primes fam.base wild).1 (up v.1)
  obtain ⟨e, one, eig⟩ := exists_eigen fam.pt.toIsFlagged wild
  let ι := algebraMap fam.A (Iwasawa fam.A S.LevelClassGroup)
  replace one : (ι ∘ e) (.last j) = 1 := by simp [one]
  have fix (g) (hg : g ∈ Dec v.1) : ∃ c, (bif up v.1 then (fam.M g)ᵀ else fam.M g) *ᵥ ι ∘ e = c • ι ∘ e ∧ fam.f c - 1 ∈ K := by
    refine ⟨Iwasawa.of fam.A (S.toCl g) * ι (fam.P.δ v (.last j) g), funext fun i => ?_, ?_⟩
    · have := congrArg (fun x => Iwasawa.of fam.A (S.toCl g) * ι (x i)) (eig g hg)
      generalize up v.1 = t at this
      cases t <;> simpa [fam.M_apply, fam.ρ_eq, mulVec, dotProduct, Finset.mul_sum, mul_assoc, ι] using this
    have a := (fam.torus.chars fam.pt.p_mem).1.wild v wild g hg (.last j)
    rw [Pt.coe_chr_map, Pt.chr_pull, Sh.head_emb (by omega), GPt.δ_map] at a
    have b : fam.f (Iwasawa.of fam.A (S.toCl g)) = σ.π (σ.δ.chr (S.glob j.succ (S.toCl g))⁻¹) := by
      have := RingHom.congr_fun fam.twist (Iwasawa.of O (S.toCl g))
      rw [RingHom.comp_apply, mapCoeff_of] at this
      exact this.trans (congrArg (fun x : σ.Bˣ => σ.π x) (σ.δ.chr_pull (S.glob j.succ)⁻¹ (S.toCl g)))
    have c := π_unit σ (a := S.sec (S.toCl g) / S.loc v.1.place g) (S.mem_U.2 (by rw [map_div, fam.hypU.artin_section, S.artin_loc (S.mem_primes.1 v.2) g hg, div_self']))
    have d := (coll_le σ).1 coll (cl _ _ g)
    rw [← S.loc_place, Ideal.mem_comap, map_sub, map_one] at d
    convert d using 2
    rw [map_mul, b, ← RingHom.comp_apply fam.f, ← a, ← mul_one (_ * _), ← c]
    simp only [← map_mul, ← Units.val_mul]
    refine congrArg (fun x => σ.π (σ.δ.chr x)) ?_
    rw [map_div, inv_mul_eq_div]; exact div_mul_div_cancel ..
  cases t : up v.1 <;> rw [t] at fix uw
  · obtain ⟨_, _, H⟩ := exists_arrowsBy fam.isRep h
    exact null_of_fixed fam.f H le v.2 (hw.mem S) ne t uw one fix
  · obtain ⟨_, _, H⟩ := exists_arrowsBy_dual fam.isRep fam.M₁_eq_smul (fam.presents₁ h)
    rw [fam.map_add_smul]
    exact null_of_fixed fam.f H le v.2 (hw.mem S) ne t uw one fun g hg => fix g⁻¹ (inv_mem hg)

end ArtinAllFields.EisensteinContinuation₃.WildCollision
