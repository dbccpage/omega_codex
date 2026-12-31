import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Above
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Hull
import Gln.ArtinConjecture.AllFields.GaloisPoints.Restriction
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {B : Type} [CommRing B] [CA.IsCNL B] [IsLocalRing R] {b : Frame F} {S T : F.Lev}
namespace Tr
open Polynomial
variable {P : GPt F n B} {P' : GPt F' n B} {ι : O →+* B} {f : B →+* R} {x : Pt O (S.Tor (n + 1)) R}
  (h : IsLocPt b S P) (hx : P.ToTorus b S ι f x)
include h hx

theorem toTorus_pull {b' : Frame F'} {S' : F'.Lev} (φ : S'.Tor (n + 1) →ₜ* S.Tor (n + 1))
    (c : (P'.map f).HasChars b' S' (x.pull φ).chr) : P'.ToTorus b' S' ι f (x.pull φ) := by
  obtain ⟨C, _, _, j, g, δ, fin, rfl, -, sm, rfl⟩ := hx
  have hp : (p : C) ∈ maximalIdeal C := by
    rw [← map_natCast j, ← Ideal.mem_comap, eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' j fin.to_isIntegral _)]
    exact h.p_mem
  obtain ⟨D, _, _, q, r, su, inj, rfl⟩ : ∃ (D : Type) (_ : CommRing D) (_ : CA.IsCNL D) (q : C →+* D) (r : D →+* R),
      Function.Surjective q ∧ Function.Injective r ∧ g = r.comp q :=
    ⟨_, _, CollisionDescent.isCompleteNoetherianLocal_quotient₂ (le_maximalIdeal (RingHom.ker_ne_top g)), _, _, Ideal.Quotient.mk_surjective, g.kerLift_injective, rfl⟩
  have := IsLocalHom.of_surjective q su
  have s : Pt.Small p δ := .of_radical _ (Ideal.le_radical hp) fun a => Ideal.le_radical (sm a)
  obtain ⟨y, hy⟩ : ∃ y, y = ((Pt.ofChr (j.comp ι) δ).map q).pull φ := ⟨_, rfl⟩
  rw [show ((Pt.ofChr (j.comp ι) δ).map (r.comp q)).pull φ = y.map r from hy ▸ rfl] at c ⊢
  have sm (a) : (y.chr a : D) - 1 ∈ maximalIdeal D := by simpa [hy, Pt.chr_ofChr _ s] using map_nonunit q _ (sm (φ a))
  change ((P'.map (q.comp j)).map r).HasChars _ _ _ at c
  refine ⟨D, _, ‹_›, q.comp j, r, y.chr, (RingHom.Finite.of_surjective q su).comp fin, rfl, ?_, sm, ?_⟩
  · generalize P'.map (q.comp j) = Q at c
    exact ⟨fun v a g d i => inj (by simpa using c.wild v a g d i),
      fun w a d => map_injective r inj (by simpa [Matrix.charpoly_map, Polynomial.map_prod] using c.roots w a d),
      fun w a d i => inj (by simpa using c.chart w a d i)⟩
  · congr 1
    refine Pt.ofChr_eq _ (p := p) (.of_radical (maximalIdeal D) (Ideal.le_radical (by simpa using map_nonunit q _ hp)) fun a => Ideal.le_radical (sm a))
      (fun a => ?_) fun _ => rfl
    simp [hy, Pt.pull, Pt.map, Pt.ofChr_algebraMap]

theorem toTorus_flat {η} (hη : ∀ w, (P.mat (frob w)).charpoly ∣ chartPolynomial (η w) X - chartPolynomial (P.η w) (X ^ b.deg w)) :
    GPt.ToTorus (.std F A) S { P with η := η } ι f x := by
  have c := (hx.chars h.p_mem).1
  rw [← x.pull_id]
  refine toTorus_pull h hx _ ?_
  rw [x.pull_id]
  refine ⟨c.wild, c.roots, fun w a d i => ?_⟩
  have := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f (x.chr (S.emb i (S.loc w.place (frob w)))) (hη w) (by
    rw [← eval_map, ← Matrix.charpoly_map, ← GPt.mat_map, c.roots w a d, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  rw [c.chart w a d i]; symm
  simpa [chartPolynomial, eval₂_finset_sum, eval₂_pow, sub_eq_zero] using this

variable (hS : S.IsDeep) (ht : ∀ j, f (P.t j) ∈ maximalIdeal R) (ho : (P.map f).InOrder S x.chr (maximalIdeal R))
  (sep : ∀ w ∈ S.primes, Deep w → (P.map f).Sep w)
include hS ht ho sep

theorem deep_chars {w} (hw : w ∈ S.primes) (d : Deep w) {u} (hu : IsEigen b w (P.mat (frob w)).charpoly (P.η w) u) {g} (hg : g ∈ Dec w) :
    ((P.map f).mat g).charpoly = ∏ i, (X - Polynomial.C (x.chr (S.emb i (S.loc w.place g)) : R)) ∧
      ∀ i, (u g).eval₂ f (x.chr (S.emb i (S.loc w.place (frob w)))) = x.chr (S.emb i (S.loc w.place g)) := by
  obtain ⟨k, uni, tr⟩ := h.exists_deep_flag hS hx ht ho hw d (sep w hw d)
  have inv {t} {a c : Mat n R} (e : groupLaw₂ t ⟨a, 0⟩ ⟨c, 0⟩ = 1) : toMat t a * toMat t c = 1 := by
    rw [← toMat_orderMul, show triangularAlgebraMul t a c = 1 from congrArg El.y e, toMat_one]
  let K : (Mat n R)ˣ := ⟨toMat (P.map f).t (uinv (P.map f).t k), toMat (P.map f).t k,
    inv (uni.uinv (t := (P.map f).t)).2.1, inv (uni.uinv (t := (P.map f).t)).2.2⟩
  let Θ : Ot P.t →+* Mat n R := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct K)).comp (f.mapMatrix.comp (Ot.mat P.t).toRingHom)
  have e (g) : Θ (Ot.of _ (P.x g).y) = K.1 * (P.map f).mat g * K⁻¹.1 := by rw [GPt.mat_map]; rfl
  have tr (g) (hg : g ∈ Dec w) : (Θ (Ot.of _ (P.x g).y)).BlockTriangular id ∧
      ∀ i, Θ (Ot.of _ (P.x g).y) i i = x.chr (S.emb i (S.loc w.place g)) := by
    rw [show Θ (Ot.of _ (P.x g).y) = toMat (P.map f).t (unipotentConj (P.map f).t k ((P.map f).x g)).y by
      rw [e, unipotentConj, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, toMat_orderMul, toMat_orderMul]; rfl]
    exact ⟨fun i l lt => mul_eq_zero_of_right _ ((tr g hg).1 i l lt), fun i => by rw [toMat_apply, wt_self, one_mul, (tr g hg).2]⟩
  constructor
  · simp only [← (tr g hg).2]
    rw [← Matrix.charpoly_of_upperTriangular _ (tr g hg).1, e, Matrix.charpoly_mul_comm, K.inv_mul_cancel_left]
  intro i
  rw [← (tr g hg).2, ← h.aeval_eigen d hu hg, ← (tr _ (frob_mem w)).2]
  have t := (tr _ (frob_mem w)).1
  have sc (a) : Θ (algebraMap _ _ a) = .diagonal fun _ => f a := by
    show K.1 * (Ot.mat P.t (algebraMap _ _ a)).map f * K⁻¹.1 = _
    rw [AlgHom.commutes, Units.mul_inv_eq_iff_eq_mul]; ext; simp [Matrix.algebraMap_eq_diagonal, mul_comm]
  generalize Ot.of P.t (P.x (frob w)).y = y at t
  refine And.right (a := (Θ (aeval y (u g))).BlockTriangular id) ?_
  induction u g using Polynomial.induction_on with
  | C a => rw [aeval_C, sc]; exact ⟨Matrix.blockTriangular_diagonal _, by simp⟩
  | add _ _ a c => rw [map_add, map_add, eval₂_add, a.2, c.2]; exact ⟨a.1.add c.1, rfl⟩
  | monomial _ _ a =>
    rw [pow_succ, ← mul_assoc, map_mul, Θ.map_mul, aeval_X, eval₂_mul, a.2, eval₂_X, Matrix.mul_apply]
    refine ⟨a.1.mul t, .symm (Fintype.sum_eq_single i fun l ne => ?_)⟩
    exact ne.lt_or_gt.elim (fun lt => mul_eq_zero_of_left (a.1 lt) _) fun lt => mul_eq_zero_of_right _ (t lt)

theorem toTorus_res {le : F' ≤ F} (r : IsRes le b P P') :
    P'.ToTorus (.std F' A) (S.above le) ι f (x.pull ((S.above le).toTor S _ le)) := by
  refine toTorus_pull h hx _ ?_
  have mv (v : F'.Prime) (m : v ∈ (S.above le).primes) : ∃ a : F.G, (a : 𝔾 p) • (F.prime v.place).place = v.place ∧ ∀ g ∈ Dec v,
      a⁻¹ * Fld.res le g * a ∈ Dec (F.prime v.place) ∧ ∀ i,
      (x.pull ((S.above le).toTor S _ le)).chr ((S.above le).emb i ((S.above le).loc v.place g)) =
        x.chr (S.emb i (S.loc (F.prime v.place).place (a⁻¹ * Fld.res le g * a : F.G))) := by
    refine ⟨⟨_, F.mover_mem v.place⟩⁻¹, inv_smul_eq_iff.2 (F.mover_smul _).symm, fun g hg => ?_⟩
    rw [inv_inv, Dec, ← F.mover_smul]
    refine ⟨Place.conj_mem_D_smul.2 hg, fun i => ?_⟩
    simp [S.loc_smul (F.mover_mem _), (S.above le).levelNormHom_loc S le ((S.above le).mem_primes.1 m) g.2]; rfl
  generalize (x.pull ((S.above le).toTor S _ le)).chr = δ at mv
  have low {w : F'.Prime} (m : w ∈ (S.above le).primes) (d : Deep w) : F.prime w.place ∈ S.primes ∧ Deep (F.prime w.place) := by
    rw [Fld.Lev.mem_primes] at m
    rw [Deep, ← F.mover_smul]
    exact ⟨S.prime_mem_primes.2 m, ((hS _ m).resolve_left d.not_wild).smul (F.mover_mem _)⟩
  refine ⟨fun v hv g hg i => ?_, fun w m d => ?_, fun w m d i => ?_⟩
  · obtain ⟨a, e, mv⟩ := mv v (hv.mem _)
    have w : Wild (F.prime v.place) := by rwa [Wild, ← F.mover_smul, Place.smul_mem_pPlaces]
    rw [(mv g hg).2, (hx.chars h.p_mem).1.wild _ w _ (mv g hg).1, GPt.δ_map, GPt.δ_map,
      ← (h.unipotentConj_flagAt w (mv g hg).1 (a := a) (e.symm ▸ r.k v hv)).2.1]
    simp [GPt.δ, GPt.loc, r.t, r.x, mul_assoc]
  all_goals
    obtain ⟨a, e, mv⟩ := mv w m
    obtain ⟨-, u, hu, dv⟩ := r.η w d
    have dc {g} := deep_chars h hx hS ht ho sep (low m d).1 (low m d).2 hu (g := g)
    have φ := mv _ (frob_mem w)
    simp only [φ.2]
  · have mul (g g') : P.mat (g * g') = P.mat g * P.mat g' := by rw [GPt.mat, h.mul, groupMul_y_eq_algebraMul, toMat_orderMul]; rfl
    rw [← (dc φ.1).1, GPt.mat_map, GPt.mat_map, Matrix.charpoly_map, Matrix.charpoly_map, mul, Matrix.charpoly_mul_comm, ← mul,
      mul_inv_cancel_left, GPt.mat, r.t, r.x]; rfl
  · have τ := mv _ (tau_mem d.not_wild)
    have := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f (x.chr (S.emb i (S.loc (F.prime w.place).place (frob (F.prime w.place))))) (dv a e) (by
      rw [← eval_map, ← Matrix.charpoly_map, ← GPt.mat_map, (dc (frob_mem _)).1, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    rw [τ.2, ← (dc τ.1).2, ← (dc φ.1).2]
    simpa [chartPolynomial, eval₂_finset_sum, eval₂_pow, sub_eq_zero] using this

end Tr
end ArtinAllFields.EisensteinLadder
