import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Sum
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Lo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open Summands₂ (sm)
open scoped Classical Matrix
variable {n c k : ℕ} {R : Type} [CommRing R]

def frac (I : Ideal R) : R →+* FractionRing (R ⧸ I) := (algebraMap _ _).comp (Ideal.Quotient.mk I)
theorem frac_eq (I : Ideal R) {x y} : frac I x = frac I y ↔ x - y ∈ I := (IsFractionRing.injective (R ⧸ I) _).eq_iff.trans Ideal.Quotient.eq
theorem frac_zero (I : Ideal R) {x} : frac I x = 0 ↔ x ∈ I := by rw [← (frac I).map_zero, frac_eq, sub_zero]

def Indep (x : Fin (n + 1) → R) : Prop := Function.Injective fun a : Fin (n + 1) → ℕ => ∏ i, x i ^ a i

theorem Indep.inj {x : Fin (n + 1) → R} (h : Indep x) : Function.Injective x := fun i k e => by
  simpa using (congrFun (@h (if · = i then 1 else 0) (if · = k then 1 else 0) (by simpa using e)) i).symm

theorem Indep.sub {R' : Type} [CommRing R'] (f : R' →+* R) {I : Ideal R} {x : Fin (n + 1) → R} {y : Fin (k + 1) → R'} (h : c + k ≤ n)
    (e : ∀ i, f (y i) = x (sh c i)) (ind : Indep fun i => frac I (x i)) : Indep fun i => frac (I.comap f) (y i) := fun a b eq => by
  have P (a : Fin (k + 1) → ℕ) : f (∏ i, y i ^ a i) = ∏ i, x i ^ Function.extend (sh c) a 0 i := by
    rw [map_prod]
    exact Fintype.prod_of_injective _ (Summands₂.sh_inj h) _ _ (fun i a => by rw [Function.extend_apply' _ _ _ a]; exact pow_zero _)
      fun i => by rw [map_pow, e, (Summands₂.sh_inj h).extend_apply]
  refine Function.extend_injective (Summands₂.sh_inj h) 0 (ind ?_)
  simp only [← map_pow, ← map_prod, frac_eq] at eq ⊢
  rwa [Ideal.mem_comap, map_sub, P, P] at eq

theorem regular_of_indep {I : Ideal R} (_ : I.IsPrime) {t : Fin n → R} {y : Mat n R} (z : frac I ∘ t = 0) (h : Indep fun i => frac I (y i i)) :
    (vandermondeDiagonals t y).det ∉ I ∧ ∀ l, (toMat (frac I ∘ t) (scale (0 : Exp Empty n) l (y.map (frac I)))).charpoly.Separable := by
  rw [← frac_zero, map_det_vdm, z, vdm_zero_eq_vandermonde]
  refine ⟨Matrix.det_vandermonde_ne_zero_iff.2 (sub_left_injective.comp h.inj), fun l => ?_⟩
  rw [Matrix.charpoly_of_upperTriangular, Polynomial.separable_prod_X_sub_C_iff]
  · simpa [toMat_apply, scale] using h.inj
  · intro i k (l : k < i)
    rw [toMat_apply, wt, Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩), zero_mul]
    exact if_pos ⟨le_rfl, l⟩

theorem single_zero {i k : Fin (n + 1)} (ne : i ≠ k) : triangularAlgebraMul (0 : Fin n → R) (.single i k 1) (.single k i 1) = 0 := by
  ext a b
  rw [orderMul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun c _ => by simp only [Matrix.single_apply, cst_zero]; split_ifs <;> first | ring1 | omega

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {𝔠 𝔠' : Cond D.K} {X X' Y : Set (WildPrime D.K)}
  {𝔶 𝔮 : Ideal (PlainUniversalRing O D Empty n)}

variable (O D) in
@[irreducible] def sb (n c k : ℕ) : PlainUniversalRing O D Empty k →ₐ[O] PlainUniversalRing O D Empty n := ((uP O D Empty n).sub c k).hom O

theorem uP_co (a) : (uP O D Empty n).co a ∈ maximalIdeal _ := by rw [uP, Pl.co_of]; exact Ser.X_mem a

variable (c) in
structure IsSub (P : Pl D Empty n R) (Q : Pl D Empty k R) : Prop where
  t : Q.t = blockParameter₂ c k P.t
  y : ∀ v g, (Q.c v g).y = sm c k (P.c v g).y
  r : ∀ g, Q.r g = sm c k (P.r g)
  j : ∀ v, (Q.j v).y = sm c k (P.j v).y

theorem atP_t_eq_zero_of_le (l : parallelDiagonalIdeal O 0 X S ≤ 𝔶) : (atP 𝔶).t = 0 :=
  funext fun j => (frac_zero 𝔶).2 (l (Ideal.mem_sup_left (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j trivial)))))

variable (S 𝔮) in
def Sep : Prop := ∀ v : TamePrime D.K, v.1 ∈ S.primes → (vandermondeDiagonals (uP O D Empty n).t ((uP O D Empty n).r (frob v.1))).det ∉ 𝔮

theorem sep_of (h : IsPBase 0 A 𝔶 X) (lev : D.IsLevel A.set S) (l : 𝔮 ≤ 𝔶) : Sep S 𝔮 := fun v m e =>
  (regular_of_indep (t := (uP O D Empty n).t) (y := (uP O D Empty n).r (frob v.1)) h.prime (atP_t_eq_zero_of_le h.level.choose_spec)
    (h.indep v.1 ((lev.mem _ (S.mem_primes.1 m)).resolve_left v.2))).1 (l e)

theorem locus_akin (h : IsPBase 0 A 𝔶 X) (h' : IsPBase 0 A 𝔮 X') (a : IsParallelAkin 0 A 𝔶 𝔮 Y) :
    ∀ᶠ S in far A, ∀ 𝔠, IsPar 𝔠 n → 𝔠.ideal O (uP O D Empty n).toLoc ≤ parallelDiagonalIdeal O 0 Y S → parallelLocus 0 𝔶 𝔠 S = parallelLocus 0 𝔮 𝔠 S := by
  obtain ⟨T, 𝔯, pr, l, le⟩ := a
  rw [le_inf_iff] at le
  filter_upwards [eventually_far_un h, eventually_far_un h', far_core isAssociativeExponents_zero T l] with S U U' l 𝔠 c i
  have d := diag_le (le_sup_left.trans l) (i.trans l)
  rw [parallelLocus, parallelLocus, ← (U.reg_diag c (i.trans (l.trans le.1))).sat_eq pr d le.1, (U'.reg_diag c (i.trans (l.trans le.2))).sat_eq pr d le.2]

variable (h : c + k ≤ n)
include h

theorem universalSolution_map_eq_sub : (uP O D Empty k).map (sb O D n c k) = (uP O D Empty n).sub c k := by
  rw [sb, Pl.map_hom]
  have m := uP_co (O := O) (D := D) (n := n)
  generalize uP O D Empty n = P at m
  rintro (a | a | ⟨g, i, j⟩)
  · exact Summands₂.sub_mem (P := P.toSol) (fun a => m (.inl a)) h a
  · exact a.elim
  · rw [Pl.co, ← Summands₂.submatrix_block_one h]; exact m (.inr (.inr (g, sh c i, sh c j)))

theorem isSub (f : PlainUniversalRing O D Empty n →+* R) : IsSub c ((uP O D Empty n).map f) (((uP O D Empty k).map (sb O D n c k)).map f) := by
  rw [universalSolution_map_eq_sub h]; exact ⟨Summands₂.map_blockParameter f _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem toLoc_map_sb : (uP O D Empty k).toLoc.map (sb O D n c k) = (uP O D Empty n).toLoc.sub c k := congrArg (fun P : Pl D _ _ _ => P.toLoc) (universalSolution_map_eq_sub (O := O) h)

theorem avoids_sub (av : (uP O D Empty n).Avoids O 1 𝔮) : (uP O D Empty k).Avoids O 1 (𝔮.comap (sb O D n c k)) :=
  (avoids_comap (toLoc_map_sb h)).2 fun v _ _ ne => av v ((Summands₂.sh_inj h).ne ne)

theorem pall_le_comap_sb (t : ∀ j : Fin n, j.1 ∈ ends c k → j.1 ∈ 𝔠.zero) (wt : ∀ v i h, 𝔠'.wt v i = some h → 𝔠.wt v (c + i) = some h) (zero : ∀ j ∈ 𝔠'.zero, c + j ∈ 𝔠.zero)
    (cut : ∀ v, ∀ j ∈ 𝔠'.cut v, c + j ∈ 𝔠.cut v) (tie : ∀ v, v ∉ 𝔠'.tie) (modp : 𝔠'.modp → 𝔠.modp) : conditionSolutionIdeal O 0 D.F 𝔠' S ≤ (conditionSolutionIdeal O 0 D.F 𝔠 S).comap (sb O D n c k) := by
  refine sup_le (by rw [sb]; exact plainSolutionIdeal_sub std h le_sup_left fun j e => Ideal.mem_sup_right (Cond.Eqn.mem (.zero j (t j e))))
    (Ideal.map_le_iff_le_comap.1 (le_sup_of_le_right ?_))
  rw [Cond.map_ideal, toLoc_map_sb h]
  generalize (uP O D Empty n).toLoc = P
  have m {r} (h : 𝔠.Eqn O P r) := h.mem
  refine Ideal.span_le.2 fun r (e : Cond.Eqn O _ _ r) => SetLike.mem_coe.2 ?_
  cases e with
  | w => exact m .w
  | tors v g j a => exact Ideal.mul_mem_right _ _ (by rw [Summands₂.blockParameter_eq h]; exact m (.tors v g _ a))
  | tri v g i j o => exact m (.tri v g (sh c i) (sh c j) (by simpa only [Out, Fin.lt_def, Summands₂.sh_val h, add_lt_add_iff_left] using o))
  | chr v g i => exact m (.chr v g _)
  | wt v g i k a b => exact m (.wt v g (sh c i) k (by rw [Summands₂.sh_val h, wt v i k a]) b)
  | zero j a => exact Set.mem_of_eq_of_mem (Summands₂.blockParameter_eq h P.t j) (m (.zero _ (zero j a)))
  | cut v g i j a =>
    obtain ⟨e, a, b⟩ := a
    exact m (.cut v g (sh c i) (sh c j) ⟨_, cut v e a, by simp only [Summands₂.sh_val h]; omega⟩)
  | half v _ _ _ a | tie v _ _ _ a => exact (tie v a).elim
  | modp a b d => exact m (.modp a (modp b) d)

theorem core_sub : parallelDiagonalIdeal O 0 X S ≤ (parallelDiagonalIdeal O 0 X S).comap (sb O D n c k) := by
  refine sup_le (le_trans ?_ (Ideal.comap_mono le_sup_left)) (Ideal.span_le.2 ?_)
  · exact pall_le_comap_sb h (fun _ _ => trivial) nofun (fun _ => id) (fun _ _ => id) nofun id
  rintro _ ⟨v, m, g, i, rfl⟩
  refine Ideal.mem_comap.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨v, m, g, sh c i, ?_⟩))
  rw [map_sub, map_one]
  exact congrArg (·.δ v g i - 1) (toLoc_map_sb (O := O) h)

theorem base_sub (b : IsPBase 0 A 𝔶 X) : IsPBase 0 A (𝔶.comap (sb O D n c k)) X := by
  have pr := b.prime
  obtain ⟨T, l⟩ := b.level
  have l := (core_sub h).trans (Ideal.comap_mono l)
  have e (g i j) : sb O D n c k ((uP O D Empty k).r g i j) = (uP O D Empty n).r g (sh c i) (sh c j) := congrArg (·.r g i j) (universalSolution_map_eq_sub (O := O) (D := D) h)
  have ind (v : D.K.Prime) (m) := Indep.sub (I := 𝔶) (x := fun i => (uP O D Empty n).r (frob v) i i) (sb O D n c k).toRingHom h (fun i => e _ i i) (b.indep v m)
  exact ⟨⟨pr.comap _, Summands₂.spansAt_sub (sb O D n c k).toRingHom h (fun g => e g.1) b.spans, fun v m =>
    (regular_of_indep (t := (uP O D Empty k).t) (y := (uP O D Empty k).r (frob v)) (pr.comap (sb O D n c k)) (atP_t_eq_zero_of_le l) (ind v m)).2 _⟩, ⟨T, l⟩, ind⟩
end ArtinAllFields.EF.LocalAtP.Lo
