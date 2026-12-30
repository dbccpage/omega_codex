import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.LeadingPart
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Torus
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Algebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Arithmetic
import Gln.ArtinConjecture.AllFields.GaloisPoints.Cone
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']

theorem orderMul_apply_diag {t : Fin n → R} {i : Fin (n + 1)} (h : ∀ l : Fin n, l.1 + 1 = i ∨ l.1 = i → t l = 0) (x y) : triangularAlgebraMul t x y i i = x i i * y i i := by
  rw [orderMul_apply, Fintype.sum_eq_single i fun a ne => ?_]; · simp
  rw [show cst t i a i = 0 from ?_]; · simp
  obtain c | c := ne.lt_or_gt
  · exact Finset.prod_eq_zero (Finset.mem_univ (⟨i - 1, by omega⟩ : Fin n)) ((if_pos (by dsimp only; omega)).trans (h _ (by dsimp only; omega)))
  · exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, by omega⟩ : Fin n)) ((if_pos (by dsimp only; omega)).trans (h _ (.inr rfl)))

theorem uconj_iff {t : Fin n → R} {s k g y} (h : IsUni s k) : (unipotentConj t k g).y = y ↔ triangularAlgebraMul t g.y k = triangularAlgebraMul t k y := by
  have e : triangularAlgebraMul t k (uinv t k) = 1 := congrArg El.y (h.uinv (t := t)).2.2
  refine ⟨by rintro rfl; simp [unipotentConj, ← orderMul_assoc, e], fun e => ?_⟩
  simp only [unipotentConj, groupMul_y_eq_algebraMul]
  rw [orderMul_assoc, e, ← orderMul_assoc, EisensteinLadder.Lo.omul_uinv_eq_one h]; simp

theorem uconj_diag {t : Fin n → R} {i : Fin (n + 1)} (h : ∀ l : Fin n, l.1 + 1 = i ∨ l.1 = i → t l = 0) {s k} (u : IsUni s k) (g) :
    (unipotentConj t k g).y i i = g.y i i := by
  simpa [orderMul_apply_diag h, u.2] using (congrFun₂ ((uconj_iff (t := t) (g := g) u).1 rfl) i i).symm

structure Cut (l : m + 1 ≤ n + 1) (Q : GPt F m R) (P : GPt F n R) : Prop where
  zero : ∀ i : Fin n, m ≤ i → P.t i = 0
  t : ∀ i, Q.t i = P.t (i.castLE (Nat.le_of_succ_le_succ l))
  y : ∀ g a c, (Q.x g).y a c = (P.x g).y (a.castLE l) (c.castLE l)
  k : ∀ v a c, Q.k v a c = P.k v (a.castLE l) (c.castLE l)

theorem exists_cut {P : GPt F n A} (h : IsLocPt b S P) (l : m ≤ n) (z : ∀ i : Fin n, m ≤ i → P.t i = 0) :
    ∃ Q, IsLocPt b S Q ∧ Cut (Nat.succ_le_succ l) Q P := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨P, h, z, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n l ih =>
    obtain ⟨Q, a, c⟩ := ih (h.trunc (z _ l)) fun i => z i.castSucc
    exact ⟨Q, a, z, c.t, c.y, c.k⟩

theorem cut_trunc {P : GPt F (n + 1) R} (z : P.t (.last n) = 0) : Cut (Nat.le_succ _) (P.trunc b) P :=
  ⟨fun i h => by rwa [show i = .last n from i.le_last.antisymm h], fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable {P : GPt F n R} {x : Pt O (S.Tor (n + 1)) R}
namespace Cut
variable {l : m + 1 ≤ n + 1} {Q : GPt F m R} (h : Cut l Q P)
include h

theorem map (f : R →+* R') : Cut l (Q.map f) (P.map f) :=
  ⟨fun i a => (congrArg f (h.zero i a)).trans f.map_zero, fun _ => congrArg f (h.t _), fun _ _ _ => congrArg f (h.y ..), fun _ _ _ => congrArg f (h.k ..)⟩

theorem sep {w} (s : P.Sep w) : Q.Sep w := fun a c ne => by
  simpa only [GPt.χ, h.y] using s ((Fin.castLE_injective l).ne ne)

theorem omul_eq_omul_castLE {x y : Mat m R} {x' y' : Mat n R} (hx : ∀ a c, x a c = x' (a.castLE l) (c.castLE l)) (hy : ∀ a c, y a c = y' (a.castLE l) (c.castLE l)) (a c) :
    triangularAlgebraMul Q.t x y a c = triangularAlgebraMul P.t x' y' (a.castLE l) (c.castLE l) := by
  simp only [orderMul_apply, hx, hy]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective l) _ _ (fun i hi => ?_) fun i => ?_
  · have : m < i := by simpa using hi
    rw [cst, Finset.prod_eq_zero (Finset.mem_univ (⟨m, by omega⟩ : Fin n)), zero_mul, zero_mul]
    exact (if_pos (by dsimp; omega)).trans (h.zero _ le_rfl)
  congr 2
  refine Fintype.prod_of_injective _ (Fin.castLE_injective (Nat.le_of_succ_le_succ l)) _ _ (fun r hr => if_neg ?_) fun r => by simp [h.t]
  have : m ≤ r := by simpa using hr
  dsimp; omega

theorem uconj_eq {s} {k : Mat n R} {k' : Mat m R} (u : IsUni s k) (e : ∀ a c, k' a c = k (a.castLE l) (c.castLE l)) :
    IsUni s k' ∧ ∀ g, (unipotentConj Q.t k' (Q.x g)).y = (unipotentConj P.t k (P.x g)).y.submatrix (Fin.castLE l) (Fin.castLE l) := by
  have u' : IsUni s k' := ⟨fun a c o => (e ..).trans (u.1 _ _ o), fun a => (e ..).trans (u.2 _)⟩
  refine ⟨u', fun g => (uconj_iff u').2 <| Matrix.ext fun a c => ?_⟩
  rw [h.omul_eq_omul_castLE (h.y g) e, (uconj_iff u).1 rfl]
  exact (h.omul_eq_omul_castLE e (fun _ _ => rfl) a c).symm

theorem above (u : ∀ v, IsUni (!up v) (P.k v)) (a : P.Above x) : Q.Above (x.pull (head S (m + 1) _)) where
  t_mem i := h.t i ▸ a.t_mem _
  span := by
    rw [show (fun g => (Q.x g).y) = fun g => (P.x g).y.submatrix (Fin.castLE l) (Fin.castLE l) by ext; exact h.y ..]
    exact EisensteinLadder.Lo.span_surj a.span ⟨⟨fun y => y.submatrix (Fin.castLE l) (Fin.castLE l), fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun y =>
      ⟨y.submatrix (Function.invFun (Fin.castLE l)) (Function.invFun (Fin.castLE l)), 
        congrArg (fun f => y.submatrix f f) (Function.invFun_comp (Fin.castLE_injective l))⟩
  wild v w g hg i := by
    rw [GPt.δ, GPt.loc, (h.uconj_eq (u v) (h.k v)).2, Pt.chr_pull, Sh.head_emb l]; exact a.wild v w g hg _
  tame v hv w := by
    obtain ⟨k, u, H⟩ := a.tame v hv w
    obtain ⟨u', e⟩ := h.uconj_eq (k' := k.submatrix (Fin.castLE l) (Fin.castLE l)) u fun _ _ => rfl
    refine ⟨_, u', fun g hg => ?_⟩
    simp only [e, Pt.chr_pull, Sh.head_emb l]
    exact ⟨fun a c o => (H g hg).1 _ _ o, fun i => (H g hg).2 _⟩
  diag g i := by
    rw [GPt.χ, h.y, Pt.chr_pull, show head S _ _ (S.glob i _) = _ from Sh.head_emb l i _]; exact a.diag g _
end Cut

theorem above_map (a : P.Above x) (f : R →+* R') (t : ∀ j, ¬ IsUnit (f (P.t j)))
    (d : ∀ g i, ¬ IsUnit (f (P.χ i g - x.chr (S.glob i (S.toCl g))))) : (P.map f).Above (x.map f) :=
  ⟨t, EisensteinLadder.Lo.span_map a.span f, fun v w g m i => by simp [a.wild v w g m],
    fun v m w => let ⟨_, u, H⟩ := a.tame v m w; ⟨_, EisensteinLadder.Lo.uni_map u f, fun g m => EisensteinLadder.Lo.Tri.map (H g m) f⟩, by simpa using d⟩

theorem above_local (a : P.Above x) (f : R →+* R') [IsLocalHom f] : (P.map f).Above (x.map f) :=
  above_map a f (fun j u => a.t_mem j (.of_map f _ u)) fun g i u => a.diag g i (.of_map f _ u)

theorem above_loc (a : P.Above x) (u : ∀ v, IsUni (!up v) (P.k v)) (f : R →+* R') {i : Fin (n + 1)} (h : ∀ l : Fin n, l.1 + 1 = i ∨ l.1 = i → f (P.t l) = 0)
    {v g} (hv : v ∈ S.primes) (hg : g ∈ Dec v) : f (x.chr (S.emb i (S.loc v.place g))) = f (P.χ i g) := by
  have key {s k} (u : IsUni s k) : f ((unipotentConj P.t k (P.x g)).y i i) = f (P.χ i g) :=
    (congrArg (·.y i i) (map_uconj P.t f k (P.x g))).trans (uconj_diag h (EisensteinLadder.Lo.uni_map u f) _)
  by_cases w : Wild v
  · rw [← a.wild v w g hg]; exact key (u v)
  obtain ⟨k, u, H⟩ := a.tame v hv w
  rw [← (H g hg).2, key u]

theorem χ_sub_one {P : GPt F n A} (h : IsLocPt b S P) (i g) : P.χ i g - 1 ∈ maximalIdeal A := by
  simpa [GPt.coord, Frame.o, GPt.χ] using h.3 (.y g i i)

theorem above_last (hU : S.HasSplitArtinAndInjectiveUnits) {P : GPt F (n + 1) A} (h : IsLocPt b S P) (z : P.t (.last n) = 0) {f : A →+* R} {x : Pt O (S.Tor (n + 2)) R}
    (a : (P.map f).Above x) (g) : f (P.χ (.last _) g) = x.chr (S.glob (.last _) (S.toCl g)) := by
  obtain ⟨χ, e⟩ := h.exists_last z
  replace e g := (e g).1
  have has : S.Has χ := S.has_of_adic (maximalIdeal A) h.2 (fun g => e g ▸ χ_sub_one h _ g)
    (isCont_char_iff.1 ((h.cont_y _ _).congr fun g => (e g).symm)) fun w n g m => Units.ext (by simp [e, GPt.χ, h.unr g ⟨w, n, m⟩])
  have : (Units.map f.toMonoidHom).comp ((S.desc χ).comp S.art.toMonoidHom) = (x.pull (S.emb (.last _))).chr := MonoidHom.ext fun t => by
    obtain ⟨c, m, rfl⟩ := S.exists_prod_loc t
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun v _ => Units.ext ?_
    show f (S.desc χ (S.art _)) = _
    rw [S.artin_loc (S.mem_primes.1 v.2) ⟨c v, (m v).2⟩ (m v).1, S.desc_toCl has, e, Pt.chr_pull]
    exact (above_loc a (fun v => EisensteinLadder.Lo.uni_map (h.uni v) f) (.id R) (i := .last _) (g := ⟨c v, (m v).2⟩)
      (fun l e => ((cut_trunc (b := b) z).map f).zero l (by dsimp at e; omega)) v.2 (m v).1).symm
  have : f (S.desc χ (S.art (S.sec (S.toCl g)))) = _ := congrArg Units.val (DFunLike.congr_fun this (S.sec (S.toCl g)))
  rwa [hU.artin_section, S.desc_toCl has, e, Pt.chr_pull] at this

section
variable [IsLocalRing R] {P : GPt F n A} {ι : O →+* A} {f : A →+* R} (h : IsLocPt b S P) (hx : P.ToTorus b S ι f x)
  (ht : ∀ j, f (P.t j) ∈ maximalIdeal R) (ho : (P.map f).InOrder S x.chr (maximalIdeal R))
include h hx ht ho

theorem residue_chr (hS : S.IsDeep) (i) {a g} (e : S.art a = S.toCl g) : residue R (x.chr (S.emb i a)) = residue R (f (P.χ i g)) :=
  CollisionDescent.chr_sum h hS (f := (residue R).comp f) (fun j => (residue_eq_zero_iff _).2 (ht j)) (hx.map _) (fun w m d i => Ideal.Quotient.eq.2 (ho w m d i)) i e

variable (c : EisensteinLadder.IsChainPt x.centre)
include c

theorem sep_of_chain {w} (m : w ∈ S.primes) (d : Deep w) : (P.map f).Sep w := fun i l ne => by
  obtain ⟨g, hg, u⟩ := EisensteinLadder.FlagFilling.exists_sep c m ne
  have A := residue_chr h hx ht ho c.deep
  have B (i) {g} (hg : g ∈ Dec w) := A i (S.artin_loc (S.mem_primes.1 m) g hg)
  have C (i) : residue R (EisensteinLadder.FlagFilling.globalCharacterAt x i g) = _ := A i ((BaseChange₃.hypU_of_full c.large.toFull).artin_section (S.toCl g))
  simp only [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero, C, ← B _ hg, GPt.χ_map, ← B _ (frob_mem w)] at u ⊢
  exact fun e => u (congrArg Units.val <| CollisionDescent.chr_loc_eq_of_rt_eq h (hx.map (residue R)) m d e hg)

end
end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
