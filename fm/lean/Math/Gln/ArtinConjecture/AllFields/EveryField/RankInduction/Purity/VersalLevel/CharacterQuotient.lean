import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.Codimension
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.BlockDiagonal
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
open Polynomial (X)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n c k : ℕ} {S : D.K.Lev}
  {𝔶 : Ideal (𝒰 O D.K n)} {C : Cut n} {𝔠 : Cond D.K} {R K : Type} [CommRing R] [Field K]

variable (O) in
def dg (i : Fin (n + 1)) (g : D.K.G) : 𝒰 O D.K n := ((uS O D.K n).x g).y i i

variable (O C) in
def ratio (g : D.K.G) : Mat C.k (𝒰 O D.K n) := dg O (sh C.c' (0 : Fin 1) : Fin (n + 1)) g⁻¹ • ((uS O D.K n).sub C.c C.k).mat g

theorem universalSolution_summand_diag (g i) : ((uS O D.K n).sub c k).mat g i i = dg O (sh c i) g := by rw [Sol.mat, toMat_apply, wt_self, one_mul]; rfl

theorem quot_eq (g : D.K.G) : quot O C g = bif C.first then ratio O C g else (ratio O C g⁻¹).transpose := by
  simp only [quot, ratio, universalSolution_summand_diag, inv_inv, Matrix.transpose_smul]

theorem sub_mat (f : 𝒰 O D.K n →+* R) (h : c + k ≤ n) (g) :
    (f.comp (subMap O D.K n c k).toRingHom).mapMatrix ((uS O D.K k).mat g) = f.mapMatrix (((uS O D.K n).sub c k).mat g) := by
  rw [← map_subMap h]; exact congrArg f.mapMatrix (map_toMat (uS O D.K k).t (subMap O D.K n c k).toRingHom ((uS O D.K k).x g).y)

theorem eqn_mem {r} (h : 𝔠.Eqn O (uS O D.K n).toLoc r) : r ∈ 𝔠.all O n S := Ideal.mem_sup_right h.mem

theorem sh_ne (i : Fin (C.k + 1)) : (sh C.c i : Fin (n + 1)) ≠ sh C.c' (0 : Fin 1) := by
  have := DirectSums.spec C
  rw [Fin.ne_iff_vne, Summands₂.sh_val (Summands₂.cut_le C), Summands₂.sh_val (k := 0) (by omega)]; omega

variable (n c k 𝔠) in
def Off : Prop := c + k ≤ n ∧ ∀ j < n, j ∈ ends c k → j ∈ 𝔠.zero

theorem off (e : C.k' = 0) (z : C.edge ∈ 𝔠.zero) : Off n C.c C.k 𝔠 ∧ Off n C.c' 0 𝔠 :=
  have {c k} (H : DirectSums.Half C c k) : Off n c k 𝔠 := ⟨H.le, fun j a b => H.edge j a b ▸ z⟩
  ⟨this (DirectSums.half₁ C), this (.inr ⟨rfl, e.symm⟩)⟩

section
variable {f : 𝒰 O D.K n →+* R} (l : 𝔠.all O n S ≤ RingHom.ker f)
include l

theorem Off.le (h : Off n c k 𝔠) : (𝔠.shift c).all O k S ≤ RingHom.ker (f.comp (subMap O D.K n c k).toRingHom) :=
  fun _ m => l (Cond.all_le_summand h.1 h.2 m)

theorem Off.one (h : Off n c k 𝔠) {g : D.K.G} (m : ↑g ∈ EisensteinLadder.pKer S) : f.mapMatrix (((uS O D.K n).sub c k).mat g) = 1 := by
  rw [← sub_mat f h.1, InnerPoints.rep_ker (le_sup_left.trans (h.le l)) m]

theorem Off.chr (h : Off n c 0 𝔠) : ∃ χ : D.K.G →* R, ∀ g, f (dg O (sh c (0 : Fin 1)) g) = χ g :=
  ⟨Matrix.detMonoidHom.comp (InnerPoints.rep (le_sup_left.trans (h.le l))), fun g => by
    rw [MonoidHom.comp_apply, InnerPoints.rep_apply, sub_mat f h.1, ← universalSolution_summand_diag, Matrix.coe_detMonoidHom, Matrix.det_fin_one]; rfl⟩

theorem ratio_one (e : C.k' = 0) (z : C.edge ∈ 𝔠.zero) {g : D.K.G} (m : ↑g ∈ EisensteinLadder.pKer S) : f.mapMatrix (ratio O C g) = 1 := by
  have : f (((uS O D.K n).sub C.c' 0).mat g⁻¹ 0 0) = 1 := congrFun₂ ((off e z).2.one l (g := g⁻¹) (inv_mem m)) 0 0
  rw [ratio, InnerPoints.map_smul', (off e z).1.one l m, ← universalSolution_summand_diag, this, one_smul]

theorem charpoly_wild (v : WildPrime D.K) (g : Dec v.1) : (f.mapMatrix ((uS O D.K n).mat g)).charpoly = ∏ i, (X - .C (f ((uS O D.K n).δ v g i))) := by
  obtain ⟨u, hu⟩ := (InnerPoints.frame_unit (O := O) (n := n) v).map f.mapMatrix
  have := InnerPoints.rep_frame (le_sup_left.trans l) v g
  rw [← hu, InnerPoints.rep_apply, SemiconjBy, ← Units.mul_inv_eq_iff_eq_mul] at this
  rw [← this, Matrix.charpoly_mul_comm, Units.inv_mul_cancel_left, RingHom.mapMatrix_apply, map_toMat,
    charpoly_tri (y := ((uS O D.K n).c v g).y.map f) _ fun i k o => l (eqn_mem (.tri v g i k o))]
  exact Finset.prod_congr rfl fun i _ => by rw [Matrix.map_apply, (RingHom.sub_mem_ker_iff f).1 (l (eqn_mem (.chr v g i)))]

theorem Off.wild (h : Off n c k 𝔠) (v : WildPrime D.K) (g : Dec v.1) :
    (f.mapMatrix (((uS O D.K n).sub c k).mat g)).charpoly = ∏ i : Fin (k + 1), (X - .C (f ((uS O D.K n).δ v g (sh c i)))) := by
  rw [← sub_mat f h.1, charpoly_wild (h.le l)]
  exact congrArg (fun P : Sol D.K k (𝒰 O D.K n) => ∏ i, (X - Polynomial.C (f (P.δ v g i)))) (map_subMap (O := O) h.1)
end

section
variable {f : 𝒰 O D.K n →+* K} (l : 𝔠.all O n S ≤ RingHom.ker f) (e : C.k' = 0) (z : C.edge ∈ 𝔠.zero)
include l e z

theorem det_ne {g} {a : Fin (C.k + 1) → K} (h : (f.mapMatrix (((uS O D.K n).sub C.c C.k).mat g)).charpoly = ∏ i, (X - .C (a i)))
    (ne : ∀ i, a i ≠ f (dg O (sh C.c' (0 : Fin 1)) g)) : f (ratio O C g - 1).det ≠ 0 := by
  obtain ⟨χ, hχ⟩ := (off e z).2.chr l
  rw [RingHom.map_det, map_sub, map_one, ratio, InnerPoints.map_smul', hχ, map_inv]
  refine EisensteinContinuation₃.PlainPoints.det_sub_one ((Group.isUnit g).map χ).ne_zero ?_
  rw [h, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  exact fun i _ => by simpa [sub_eq_zero, hχ] using (ne i).symm

theorem exists_wild [CharP K p] (av : (uS O D.K n).Avoids O 0 (RingHom.ker f)) (v : WildPrime D.K) : ∃ g ∈ Dec v.1, f (ratio O C g - 1).det ≠ 0 := by
  have pr (i) : IsPr f fun g => (uS O D.K n).δ v g i := ⟨fun g => Ideal.Quotient.eq.2 (Summands₂.universalSolution_coord_mem (O := O) (.loc (.par (.δ v g i)))), fun g h => by
    rw [← map_mul, ← RingHom.sub_mem_ker_iff]
    exact l (Ideal.mem_sup_left (Ideal.Quotient.eq.1 (((InnerPoints.sol_mk (le_refl (sols O n S))).chr v i).mul g h)))⟩
  obtain ⟨g, h⟩ := exists_avoid p f (fun i : Fin (C.k + 1) => pr (sh C.c i)) (fun _ => pr (sh C.c' (0 : Fin 1))) fun i => by
    simpa only [epow, zpow_zero, Units.val_one, map_one, one_mul, RingHom.sub_mem_ker_iff] using av v (sh_ne i)
  have : f (dg O (sh C.c' (0 : Fin 1)) g.1) = f ((uS O D.K n).δ v g (sh C.c' (0 : Fin 1))) := by
    have := (off e z).2.wild l v g
    rwa [Matrix.charpoly, Matrix.det_fin_one, Fin.prod_univ_one, Matrix.charmatrix_apply_eq, sub_right_inj, Polynomial.C_inj, RingHom.mapMatrix_apply,
      Matrix.map_apply, universalSolution_summand_diag] at this
  exact ⟨g, g.2, det_ne l e z ((off e z).1.wild l v g) fun i a => (h i).2 (a.trans this)⟩
end

variable (y : IsBase A 𝔶)
include y

variable (C) in
theorem exists_base : ∃ (K : Type) (_ : Field K) (_ : CharP K p) (f : 𝒰 O D.K n →+* K) (S : _), RingHom.ker f = 𝔶 ∧
    Cond.all O n (.diag { zero := .univ, modp := True }) S ≤ 𝔶 ∧
    ∀ g, (((uS O D.K n).sub C.c C.k).mat g).charpoly.map f = ∏ i : Fin (C.k + 1), (X - .C (f (dg O (sh C.c i) g))) := by
  have := y.prime
  obtain ⟨K, _, f, rfl⟩ : ∃ (K : Type) (_ : Field K) (f : 𝒰 O D.K n →+* K), RingHom.ker f = 𝔶 := ⟨_, _, _, 𝔶.ker_algebraMap_residueField⟩
  obtain ⟨S, l⟩ := y.level
  refine ⟨K, _, (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_, f, S.1, rfl, le_sup_left.trans l, fun g =>
    EisensteinContinuation₃.PlainPoints.charpoly_zero f (t := blockParameter₂ C.c C.k (uS O D.K n).t) (fun j => ?_) _⟩
  · exact (map_natCast (f.comp (algebraMap O _)) p).symm.trans (l (FlaggedLoci.mem_core (.modp (p : O) trivial (IsScal.p_mem (O := O)))))
  · rw [Summands₂.blockParameter_eq (Summands₂.cut_le C)]; exact l (FlaggedLoci.mem_core (.zero _ trivial))

variable (e : C.k' = 0)
include e

theorem det_frob {v : D.K.Prime} (a : v.place ∈ A.set) : (ratio O C (frob v) - 1).det ∉ 𝔶 := by
  obtain ⟨K, _, -, f, S, rfl, l, ch⟩ := exists_base C y
  exact det_ne l e trivial ((Matrix.charpoly_map _ f).trans (ch _)) fun i => (RingHom.sub_mem_ker_iff f).not.1 (y.sep a (sh_ne i))

theorem plain [IsAlgClosed K] {f : 𝒰 O D.K n →+* K} (l : 𝔠.all O n S ≤ RingHom.ker f) (z : C.edge ∈ 𝔠.zero) (le : RingHom.ker f ≤ 𝔶)
    (t : ∀ j : Fin n, j.1 ≠ C.edge → (uS O D.K n).t j ∉ RingHom.ker f) {M : MatRep D.K.G (Fin (C.k + 1)) K} (hM : ∀ g, M g = f.mapMatrix (ratio O C g)) : Plain M := by
  have cl := Summands₂.cut_le C
  constructor
  · obtain ⟨χ, hχ⟩ := (off e z).2.chr l
    obtain ⟨u, hu, sp⟩ := InnerPoints.exists_span (y.summand cl).prime (y.summand cl).spans
    have := InnerPoints.span_top (f.comp (subMap O D.K n C.c C.k).toRingHom) (t := (uS O D.K C.k).t)
      (InnerPoints.wt_notMem (q := RingHom.ker_isPrime (f.comp (subMap O D.K n C.c C.k).toRingHom)) fun j m => t (Summands₂.ed cl j) (by have := DirectSums.spec C; rw [Summands₂.ed_val_eq_add]; omega) (by
        have : subMap O D.K n C.c C.k ((uS O D.K C.k).t j) = blockParameter₂ C.c C.k (uS O D.K n).t j := congrArg (·.t j) (map_subMap (O := O) (D := D) cl)
        rw [← Summands₂.blockParameter_eq cl (uS O D.K n).t, ← this]; exact m)) (fun m => hu (le m)) sp
    refine top_unique (this.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)))
    refine (Submodule.smul_mem_iff _ ((Group.isUnit g.1⁻¹).map χ).ne_zero).1 (Submodule.subset_span ⟨g.1, g.2, ?_⟩)
    rw [hM, ratio, InnerPoints.map_smul', hχ, ← sub_mat f cl]; rfl
  obtain ⟨K', _, _, f', S', rfl, l', -⟩ := exists_base C y
  have (i : Fin (n + 1)) : ∃ χ : D.K.G →* K', ∀ g, f' (dg O i g) = χ g := by
    simpa [sh] using Off.chr (c := i) l' ⟨i.is_le, fun _ _ _ => trivial⟩
  choose χ hχ using this
  have pr (a : Fin (C.k + 1) → Fin (n + 1)) (s : {s : Finset (Fin (C.k + 1)) // s.Nonempty}) : IsPr f' fun g : D.K.ε.ker => ∏ i ∈ s.1, dg O (a i) g.1 :=
    ⟨fun g => (map_prod ..).trans (Finset.prod_eq_one fun i _ => Ideal.Quotient.eq.2 (by
      simpa only [Sol.co, ElementCoordinate.val, Matrix.sub_apply, Matrix.one_apply_eq, dg] using Summands₂.universalSolution_coord_mem (O := O) (.x g.1 (.y (a i) (a i))))),
      fun g h => by simp only [map_prod, hχ, Subgroup.coe_mul, map_mul, Finset.prod_mul_distrib]⟩
  obtain ⟨g, hg⟩ := exists_avoid p f' (pr (sh C.c)) (pr fun _ => sh C.c' (0 : Fin 1)) fun s => by
    obtain ⟨v, a, -⟩ := StableLevel.exists_frob A S (map_one D.K.ε)
    have k (a : Fin (C.k + 1) → Fin (n + 1)) (g) : ∏ j, ((uS O D.K n).x g).y j j ^ {i ∈ s.1 | a i = j}.card = ∏ i ∈ s.1, dg O (a i) g := by
      simp only [← Finset.prod_const]; exact Finset.prod_fiberwise' s.1 a fun j => dg O j g
    obtain ⟨g, m, h⟩ := y.indep v a (i := fun j => {i ∈ s.1 | sh C.c i = j}.card) (j := fun j => {_i ∈ s.1 | sh C.c' (0 : Fin 1) = j}.card) fun z => by
      simpa [sh_ne, s.2.ne_empty] using (congrFun z (sh C.c' (0 : Fin 1))).symm
    rw [k, k, RingHom.sub_mem_ker_iff] at h
    exact ⟨⟨g, (deep_of_mem a).2 ⟨m, g.2⟩⟩, h⟩
  obtain ⟨a, ch, fin⟩ := exists_roots f f' le (ratio O C g.1).charpoly_monic (d := fun i : Fin (C.k + 1) => dg O (sh C.c' (0 : Fin 1)) g.1⁻¹ * dg O (sh C.c i) g.1) (by
    rw [show ratio O C g.1 = toMat (blockParameter₂ C.c C.k (uS O D.K n).t) _ from ((toMatLin _).map_smul _ _).symm]
    refine EisensteinContinuation₃.PlainPoints.charpoly_zero f' (fun j => ?_) _
    rw [Summands₂.blockParameter_eq cl]; exact l' (eqn_mem (.zero _ trivial)))
  refine ⟨g, a, g.2, by rw [hM, RingHom.mapMatrix_apply, Matrix.charpoly_map, ch], fun s ne z => (hg ⟨s, ne⟩).1 ?_⟩
  simpa only [map_mul, map_prod, hχ, map_inv, inv_mul_eq_div, Finset.prod_div_distrib] using fin s z

end ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
