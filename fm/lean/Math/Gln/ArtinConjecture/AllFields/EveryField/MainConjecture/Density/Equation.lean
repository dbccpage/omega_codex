import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Generators
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Word
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {B B' ι : Type} [CommRing B] [CommRing B'] {t : Fin n → B}
open DensityLemmas

namespace ParallelSolutionModel

theorem exists_par {a b : ℕ} (t) (y : Fin a ⊕ Fin b → Mat n B) : ∃ eq : Fin a × Sym2 (Fin (n + 1)) ⊕ Fin b × {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag} → B,
    ∀ (B' : Type) [CommRing B'] (z : B →+* B'), (∀ k, z (eq k) = 0) ↔ ∀ i, if i.isLeft then triangularAlgebraMul (z ∘ t) ((y i).map z)ᵀ ((y i).map z) = 1 else ((y i).map z)ᵀ = (y i).map z := by
  let P (i) := triangularAlgebraMul t (y i)ᵀ (y i) - 1
  refine ⟨Sum.elim (fun e => P (.inl e.1) e.2.inf e.2.sup) fun e => y (.inr e.1) e.2.1.sup e.2.1.inf - y (.inr e.1) e.2.1.inf e.2.1.sup, fun B' _ z => ?_⟩
  simp only [Sum.forall, Prod.forall, Sum.isLeft, if_true, Bool.false_eq_true, if_false, Sum.elim_inl, Sum.elim_inr, map_sub, sub_eq_zero]
  refine and_congr (forall_congr' fun x => ?_) (forall_congr' fun x => ⟨fun h => Matrix.ext fun i k => ?_, fun h e => congrFun₂ h _ _⟩)
  · refine Iff.trans (b := (P (.inl x)).map z = 0) ⟨fun h => Matrix.ext fun i k => ?_, fun h e => congrFun₂ h _ _⟩ (by simp [P, Matrix.map_sub, Gal.map_orderMul, sub_eq_zero, Matrix.transpose_map])
    have sy : (P (.inl x))ᵀ = P (.inl x) := by simp [P, Gal.orderMul_transpose]
    rcases le_total i k with l | l
    · simpa [l] using h s(i, k)
    rw [← sy]; simpa [l] using h s(i, k)
  by_cases e : i = k
  · rw [e]; rfl
  have := h ⟨s(i, k), e⟩
  rcases le_total i k with l | l
  exacts [by simpa [l] using this, by simpa [l] using this.symm]

theorem jacobian {σ κ : Type} [Fintype σ] [Fintype κ] [IsDomain B] [Algebra ℤ_[p] B] (f : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] B) (y : κ → MvPowerSeries σ ℤ_[p])
    (h : ∀ d, Flag.Der f.toRingHom d → (∀ k, d (y k) = 0) → ∀ i, d (.X i) = 0) : Fintype.card σ ≤ Fintype.card κ ∧
    (Fintype.card κ ≤ Fintype.card σ → ∃ u ≠ 0, ∀ i, ∃ d, Flag.Der f.toRingHom d ∧ d (y i) = u ∧ ∀ k ≠ i, d (y k) = 0) := by
  classical
  choose δ der dual _ using fun i : σ => SerAux.exists_tan f (Pi.single i 1)
  let J : Matrix κ σ B := .of fun k i => δ i (y k)
  have ex (a) : ∃ d, Flag.Der f.toRingHom d ∧ (∀ i, d (.X i) = a i) ∧ ∀ k, d (y k) = (J *ᵥ a) k :=
    ⟨(∑ i, a i • δ i).toAddMonoidHom, ((Tan f ∅).sum_mem fun i _ => Submodule.smul_mem _ _ (der i)).1, by simp [dual, Pi.single_apply], by simp [J, Matrix.mulVec, dotProduct, mul_comm]⟩
  choose d der dX dy using ex
  have inj (a) (e : J *ᵥ a = 0) : a = 0 := funext fun i => (dX a i).symm.trans (h _ (der a) (by simp [dy, e]) i)
  have le := card_le_of_injective B J.mulVecLin ((injective_iff_map_eq_zero _).2 inj)
  refine ⟨le, fun ge => ?_⟩
  have e := Fintype.equivOfCardEq (le.antisymm ge)
  let K := J.submatrix e id
  refine ⟨K.det, fun h => ?_, e.surjective.forall.2 fun i => ?_⟩
  · obtain ⟨a, n, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    exact n (inj a (funext (e.surjective.forall.2 (congrFun h))))
  have this (k) := (dy (K.adjugate · i) (e k)).trans (congrFun₂ K.mul_adjugate k i)
  exact ⟨_, der (K.adjugate · i), by simp [this], e.surjective.forall.2 (by simp +contextual [this])⟩

theorem exists_quot [Algebra ℤ_[p] B] [Algebra ℤ_[p] B'] (f : B →ₐ[ℤ_[p]] B') {y : ι → B} (h : ∀ i, f (y i) = 0) :
    ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra ℤ_[p] Q) (z : B →+* Q) (g : Q →ₐ[ℤ_[p]] B'), Function.Surjective z ∧ (∀ a, g (z a) = f a) ∧ (∀ i, z (y i) = 0) ∧
      ∀ d, Flag.Der f.toRingHom d → (∀ i, d (y i) = 0) → ∃ δ, Flag.Der g.toRingHom δ ∧ ∀ a, δ (z a) = d a := by
  let I := Ideal.span (.range y)
  have le : ∀ a ∈ I, f a = 0 := (span_range_le (I := RingHom.ker f)).2 h
  have su := Ideal.Quotient.mk_surjective (I := I)
  refine ⟨B ⧸ I, _, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.liftₐ I f le, su, fun _ => rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩),
    fun d der k => ⟨QuotientAddGroup.lift I.toAddSubgroup d fun a (m : a ∈ Submodule.span _ _) => ?_, su.forall₂.2 der, fun _ => rfl⟩⟩
  rw [AddMonoidHom.mem_ker]
  induction m using Submodule.span_induction with
  | mem a h => obtain ⟨i, rfl⟩ := h; exact k i
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul c x m a => simp [der c x, a, le x m]

variable [IsCNL B] [IsCNL B'] {y : ι → Mat n B} {H : Subgroup (𝔾 p)}

theorem map_word {T b g W} (h : Word H T t b y g W) (z : B →+* B') [IsLocalHom z] : Word H T (z ∘ t) b (fun i => (y i).map z) g (W.map z) := by
  have e (l : List ι) : (l.map fun i => (y i).map z).foldr (triangularAlgebraMul (z ∘ t)) 1 = ((l.map y).foldr (triangularAlgebraMul t) 1).map z := by induction l <;> simp [Gal.map_orderMul, *]
  exact ⟨h.1, fun G _ _ f a b m => (h.2 G f a b m).imp fun l k => ⟨k.1, e l ▸ fun i j => map_cong z (k.2 i j)⟩⟩

theorem stage_mem {s} (h : ofSeq p s ∈ D.k) : ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m) ∈ D.k := by
  have k : ofSeq p ((fun _ => toAbsoluteGalois p (ofSeq p s))⁻¹ * s) ∈ D.K.G := D.fixed_K _ (by rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one]; exact toAbsGaloisRat_ofAbsGaloisRat _)
  refine ((DeterminantLimit.ofSeq_mem D.fixed_K).1 k).mono fun m a => ?_
  rw [Pi.mul_apply] at a; rw [map_mul] at k a
  exact (mul_mem_cancel_left ((mul_mem_cancel_right h).1 (D.K_le_k k))).1 (D.K_le_k a)

variable [PComplete p B] [Finite (ResidueField B)] [Finite ι]

variable (M t) in
theorem exists_words {b : ι → ℕ → GQ} (gen : IsGens D.k S.set fun i => ofSeq p (b i)) (hy : ∀ i, Near (y i)) : ∃ (X : ℕ → (ℕ → GQ) → Mat n B) (L : (ℕ → GQ) → Mat n B),
    (∀ s e, ∀ᶠ m in NatHyperfilter, Cong e (X m s) (L s)) ∧ (∀ s, ofSeq p s ∈ D.k → Word D.k S.set t (fun i => ofSeq p (b i)) y (ofSeq p s) (L s)) ∧
    ∀ᶠ m in NatHyperfilter, ∀ s, ofAbsGaloisRat p (s m) ∈ D.k → Word D.k (M.lev m).set t (fun i => ofAbsGaloisRat p (b i m)) y (ofAbsGaloisRat p (s m)) (X m s) := by
  choose! X hX using fun m (h : IsGens D.k (M.lev m).set fun i => ofAbsGaloisRat p (b i m)) (s : ℕ → GQ) (k : ofAbsGaloisRat p (s m) ∈ D.k) => h.generates.exists_word (t := t) hy k
  choose L hL using fun s i k => exists_conv fun m => X m s i k
  have c (s e) : ∀ᶠ m in NatHyperfilter, Cong e (X m s) (L s) := eventually_all.2 fun i => eventually_all.2 fun k => hL s i k e
  replace hX := (M.isGens gen).mono hX
  refine ⟨X, L, c, fun s k => ⟨k, fun G _ _ f pG q e => ?_⟩, hX⟩
  obtain ⟨f', q, lim⟩ := M.descend pG q
  obtain ⟨m, hX, q, c, k, es, eb⟩ := (hX.and <| q.and <| (c s e).and <| (stage_mem k).and <| (lim s k).and <| eventually_all.2 fun i => lim _ (gen.mem i)).exists
  exact ((hX s k).2 G _ pG q e).imp fun l h => ⟨by simpa only [es, eb] using h.1, fun i k => by simpa using sub_mem (h.2 i k) (c i k)⟩

theorem par_gens {T x} {b : ι → 𝔾 p} (gen : IsGens D.k T b) (h : IsPr D.k T t x) {sg g} (m : g ∈ D.k) (e : IsEig D.k sg g) :
    if sg then triangularAlgebraMul t (x g)ᵀ (x g) = 1 else (x g)ᵀ = x g := by
  obtain ⟨W, w⟩ := gen.generates.exists_word (t := t) (fun i => h.near _ (gen.mem i)) (D.galois_k.conj_mem _ D.c_mem _ (inv_mem m))
  have w' : Word D.k T t b _ (if sg then g⁻¹ else g) W := ⟨by cases sg; exacts [m, inv_mem m], fun G _ _ f pG q k => (w.2 G f pG q k).imp fun l a => ⟨.trans (by
    have inv {g} (m : g ∈ D.k) : f g⁻¹ = (f g)⁻¹ := (MonoidHom.mk' (fun g : D.k.toSubgroup => f g) fun g h => q.mul g g.2 h h.2).map_inv ⟨g, m⟩
    rw [← conj_inv, inv (D.galois_k.conj_mem _ D.c_mem _ m), e G f pG ⟨q.mul, q.lc, by simp⟩]
    cases sg <;> simp [inv m]) a.1, a.2⟩⟩
  have c := transpose_complexConjugation_conj_eq_inv h (inv_mem m)
  rw [inv_inv, w.eq gen.mem h.1 fun _ => rfl, ← w'.eq gen.mem h.1 fun _ => rfl] at c
  cases sg
  · exact c
  nth_rw 1 [if_pos rfl, ← c]; exact omul_inv_eq_one_of_isResiduallyTrivialRep h.1 m

omit [IsCNL B] [PComplete p B] [Finite (ResidueField B)] in
theorem of_chart (η) (y : Mat n B) : Gal.Ot.of t (1 + orderPolyShift t η y) = Polynomial.aeval (Gal.Ot.of t (y - 1)) (1 + RankInduction₂.poly η) := by
  simp [orderPolyShift, RankInduction₂.poly, ← Algebra.smul_def]

theorem solve {T : D.K.Lev} {s : (ℕ → GQ) → 𝔾 p} {b : ι → 𝔾 p} {sg : ι → Bool} (st : IsStable D.F T.set) (sha : ShaVanishes T) (gen : IsGens D.k T.set b) (eig : ∀ i, IsEig D.k (sg i) (b i))
    {w : M.Q → Place p} {q} (cover : ∀ v ∈ tames T, ∃ i, v ∈ (w i).prime D.F) (pair : ∀ i, IsPair D.k (w i) q (s (M.τ i)) (s (M.φ i)))
    {L : M.V → Type} {g : ∀ v, L v → ℕ → GQ} (gl : ∀ v, Generates ((M.w v).D ⊓ D.k) .univ (.range fun a => s (g v a)))
    (U : ParallelSolutionData M n B) {X : (ℕ → GQ) → Mat n B} (word : ∀ r, s r ∈ D.k → Word D.k T.set U.t b y (s r) (X r))
    (ht : ∀ j, U.t j ∈ maximalIdeal B) (hj : ∀ v, Near (U.j v)) (hη : ∀ v i, U.η v i ∈ maximalIdeal B) (hy : ∀ i, Near (y i))
    (par : ∀ i, if sg i then triangularAlgebraMul U.t (y i)ᵀ (y i) = 1 else (y i)ᵀ = y i) (loc : ∀ v, IsTri ((M.w v).D ⊓ D.k) U.t (U.c v))
    (frame : ∀ v a, triangularAlgebraMul U.t (X (g v a)) (U.j v) = triangularAlgebraMul U.t (U.j v) (U.c v (s (g v a))))
    (chart : ∀ v, X (M.τ v) = 1 + orderPolyShift U.t (U.η v) (X (M.φ v))) (di : ∀ v, diamondEquation U.t q (U.η v) (X (M.φ v)) = 0) :
    ∃ x, IsSl { U with x := x } T.set s ∧ (∀ i, x (b i) = y i) ∧ (∀ r, s r ∈ D.k → x (s r) = X r) ∧ ∀ v, opow U.t (x (s (M.τ v))) q = 1 := by
  have mτ (v) := ((pair v).gen.le (.inl rfl)).2
  have mφ (v) := ((pair v).gen.le (.inr rfl)).2
  have mg (v a) := ((gl v).le ⟨a, rfl⟩).2
  have mul {a b} (ha : Near a) (hb : Near b) : Near (triangularAlgebraMul U.t a b) := by rw [near_iff] at *; simp [Gal.map_orderMul, ha, hb]
  have near {r} (m : s r ∈ D.k) : Near (X r) := by
    obtain ⟨l, -, c⟩ := (word r m).2 Unit 1 (fun _ => ⟨0, rfl⟩) ⟨by simp, .const _, by simp⟩ 1
    have : Near ((l.map y).foldr (triangularAlgebraMul U.t) 1) := List.rec (by simp [Near]) (fun i _ h => mul (hy i) h) l
    intro i k; simpa only [Matrix.sub_apply, sub_add_sub_cancel] using add_mem ((pow_one (maximalIdeal B)).le (c i k)) (this i k)
  have pw (v) : opow U.t (X (M.τ v)) q = 1 := (Gal.Ot.of U.t).injective <| by
    have := congrArg (Polynomial.aeval (Gal.Ot.of U.t (X (M.φ v) - 1))) (di v)
    rwa [diamondEquation, Polynomial.aeval_modByMonic_eq_self_of_root (Gal.Ot.aeval_charpoly ..), map_sub, map_pow, ← of_chart, ← chart, map_zero, sub_eq_zero, map_one] at this
  refine (present st (sha.solves st) gen eig hy par fun u m => ?_).imp fun x ⟨h, e⟩ => ?_
  · by_cases wild : u ∈ pPlaces p
    · obtain ⟨v, h⟩ := M.wild.surj u wild
      obtain ⟨k, a, b⟩ : ∃ k, triangularAlgebraMul U.t (U.j v) k = 1 ∧ triangularAlgebraMul U.t k (U.j v) = 1 := isUnit_iff_exists.1 (show IsUnit (Gal.Ot.of U.t (U.j v)) by
        rw [Gal.Ot.isUnit_iff, ← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, Gal.map_toMat, near_iff.1 (hj v)]; simp)
      have nk : Near k := near_iff.2 (by simpa [Gal.map_orderMul, near_iff.1 (hj v)] using congrArg (Matrix.map · (residue B)) a)
      refine ⟨_, h, fun g => triangularAlgebraMul U.t (triangularAlgebraMul U.t (U.j v) (U.c v g)) k, _, ⟨fun g m => mul (mul (hj v) ((loc v).near g m)) nk, fun g x h y => ?_, fun i j => ?_, by simp⟩, gl v, ?_⟩
      · simp only [(loc v).mul g x h y, Gal.orderMul_assoc]; rw [← Gal.orderMul_assoc _ k, b, Gal.one_orderMul]
      · refine isCont_self_iff.2 fun e g => (eventually_all.2 fun i => eventually_all.2 fun j => isCont_self_iff.1 ((loc v).cont i j) e g).mono fun h c => cong_iff.2 ?_ i j
        simp only [Gal.map_orderMul, cong_iff.1 c]
      rintro _ ⟨i, rfl⟩
      simpa only [← frame, Gal.orderMul_assoc, a, Gal.orderMul_one] using word _ (mg v i)
    obtain ⟨v, h⟩ := cover u ⟨m, wild⟩
    obtain ⟨c, hc, a, b⟩ := (pair v).exists_hom (near (mτ v)) (near (mφ v)) ((Gal.Ot.of U.t).injective (by
      have := (Commute.all (1 + RankInduction₂.poly (U.η v)) (.X + 1)).map (Polynomial.aeval (Gal.Ot.of U.t (X (M.φ v) - 1)))
      rw [← of_chart, ← chart] at this; simpa using this.eq)) (pw v)
    exact ⟨_, h, c, _, hc, (pair v).gen, by rintro _ (rfl | rfl); exacts [a ▸ word _ (mτ v), b ▸ word _ (mφ v)]⟩
  have val (r m) := (word r m).eq gen.mem h.1 e
  refine ⟨⟨h, ht, hj, hη, loc, fun v => (gl v).frame (isResiduallyTrivialRep_mono h.1 inf_le_right) (loc v).1 ?_, fun v => ?_⟩, e, val, fun v => val _ (mτ v) ▸ pw v⟩
  · rintro _ ⟨a, rfl⟩; simp only [val _ (mg v a), frame]
  simp only [val _ (mτ v), val _ (mφ v), chart]

end ParallelSolutionModel

end ArtinAllFields.EF.MC.ParallelDensity
