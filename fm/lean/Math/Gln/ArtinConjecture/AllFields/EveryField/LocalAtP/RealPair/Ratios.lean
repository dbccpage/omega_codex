import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.PairDefinition
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Secant
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open Lo (TriangularComponentFamily)
open Summands₂ (sm)
open scoped Classical Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {O B B' : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing B'] {D : Setting p} {n k b m : ℕ} {S : D.K.Lev}
  {H H' : Subgroup (𝔾 p)} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {V : ℕ → Ideal (𝔹 O D)}

theorem block_map (f : B →+* B') (P : Loc D.K n B) : (P.block D b).map f = (P.map f).block D b := by
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  rw [Blk.map_c, block_c, block_c, tw_map, map_toMat, Summands₂.map_blockParameter, ← Matrix.submatrix_map, nrm, tw_map]; rfl

theorem blk_co (f : 𝔹 O D →+* B) (a) : ((uB O D).map f).co a = f (Ser.X O a) := by
  cases a <;> simp [uB, Blk.of, Blk.co, Matrix.one_apply]

theorem map_blockP (le : b + 2 * D.b ≤ n) : (uB O D).map (blockP O D n b) = (uP O D Empty n).block D b := 
  Blk.map_hom (Rep.block_mem D (fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n) (.inl (.loc a))) le)

theorem map_block [Algebra O B] (le : b + 2 * D.b ≤ n) (f : PlainUniversalRingEmpty O D n →ₐ[O] B) :
    (uB O D).map (f.comp (blockP O D n b)) = ((uP O D Empty n).toLoc.map f).block D b :=
  ((congrArg (Blk.map f) (map_blockP (O := O) (D := D) le)).trans (block_map f.toRingHom _) :)

theorem map_toK_eq_toK : (uP O D Empty n).map (toK O D Empty n) = (uP O D Empty n).toK := Pl.map_hom (Pl.plain_mem (fun a => Pl.uP_mem' (.inl a)) nofun)

theorem toK_comp_subSolutionHom_zero : (toK O D Empty _).comp (subSolutionHom O D (n + n + 1) 0 n) = (subSolutionHom O D _ 0 n).comp (toK O D Empty n) := by
  have s : (uP O D Empty n).map (subSolutionHom O D (n + n + 1) 0 n) = _ := Pl.map_hom (Pl.sub_mem Pl.uP_mem' (by omega))
  have e {B : Type} [CommRing B] (P : Pl D Empty (n + n + 1) B) : P.toK.sub 0 n = (P.sub 0 n).toK := by
    have z (y) : submatrixElement 0 n P.t ⟨y, 0⟩ = ⟨sm 0 n y, 0⟩ := El.ext rfl (funext fun _ => by simp [submatrixElement, blockParameter₂])
    refine Pl.ext rfl rfl rfl (funext₂ fun _ _ => z _) (funext fun _ => z _) rfl (funext fun _ => z _) rfl (funext fun g => ?_)
    simp only [Pl.sub, Pl.toK, plain, Pl.push, Function.id_comp]; split
    exacts [rfl, Summands₂.submatrix_block_one (by omega)]
  have : ((uP O D Empty n).map (subSolutionHom O D (n + n + 1) 0 n)).map (toK O D Empty _).toRingHom =
      ((uP O D Empty n).map (toK O D Empty n)).map (subSolutionHom O D (n + n + 1) 0 n).toRingHom := by
    rw [s, map_toK_eq_toK, Pl.sub_map _ ⟨(Ser.isLocalHom_ser (toK O D Empty _)).1⟩, Pl.toK, Pl.plain_map]
    exact (congrArg (Pl.sub 0 n) map_toK_eq_toK).trans ((e _).trans (congrArg Pl.toK s).symm)
  exact Ser.hom_ext _ _ fun a => by have := congrArg (·.co a) this; simp only [Pl.co_map, uP, Pl.co_of] at this; exact this

variable (V m b) in
structure CriticalPointLocus (P : Loc D.K n R) : Prop extends Tri b P where
  le : b + 2 * D.b ≤ n
  blk : ∃ y : Tay E (𝔹 O D) R, V m ≤ y.ker ∧ (uB O D).map y.f = P.block D b

section
variable {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} {x : Tay E (PlainUniversalRingEmpty O D n) R}
theorem block_eq (le : b + 2 * D.b ≤ n) (l : IsLocalHom x.pt) {y : Tay E _ R} (e : (uB O D).map y.f = x.sol.block D b) : x.comp (blockP O D n b) = y :=
  jet_ext (loc_comp l _) fun a => (blk_co (x.f.comp _).toRingHom a).symm.trans ((congrArg (·.co a) ((map_block le x.f).trans e.symm)).trans (blk_co y.f.toRingHom a))

theorem Sols.onC (l : IsLocalHom z) (h : Sols S D.K.G R x z) (o : CriticalPointLocus b m V x.sol.toLoc) : onC V S m n b ≤ x.ker := by
  obtain ⟨y, m, e⟩ := o.blk
  obtain rfl := block_eq o.le (h.pt ▸ l) e
  exact sup_le (sup_le h.le (Ideal.span_le.2 fun _ => Tri.eqn (P := (uP O D Empty n).toLoc) (f := x.f.toRingHom) o.1)) (Ideal.map_le_iff_le_comap.2 m)

theorem Loose.onC (l : IsLocalHom z) (h : Loose S R x z) (o : CriticalPointLocus b m V x.sol.toLoc) : onC V S m n b ≤ (x.comp (LocalAtP.toK O D Empty n)).ker :=
  h.toK.onC (loc_comp l _) (by rwa [h.toSol])
theorem Sols.parallelPartIdeal_le_ker (l : IsLocalHom z) (h : Sols S D.F R x z) (o : CriticalPointLocus b m V x.sol.toLoc) : parallelPartIdeal V S m n b ≤ x.ker :=
  sup_le h.le (Ideal.map_le_iff_le_comap.2 ((h.loose l std_zero_F).onC l o))

theorem noW_co (P : Pl D Empty n B) (a) : Pl.co { P with w := 0 } a = if a = .inl (.loc (.par .w)) then 0 else P.co a := by
  split_ifs with h
  · rw [h]; rfl
  rcases a with (((_ | _) | _) | _) | _ <;> first | rfl | cases h rfl
theorem noW_mem (a) : Pl.co { uP O D Empty n with w := 0 } a ∈ maximalIdeal _ := by rw [noW_co]; split; exacts [zero_mem _, Pl.uP_mem' a]
theorem sol_noW : (x.comp (noW O D n)).sol = { x.sol with w := 0 } := (sol_comp x noW_mem).trans (Pl.ext (map_zero x.f) rfl rfl rfl rfl rfl rfl rfl rfl)

theorem Sols.noW (l : IsLocalHom z) (st : Std D (0 : Exp Empty n) H) (h : Sols S H R x z) (w : R.r x.sol.w = 0) : Sols S H R (x.comp (noW O D n)) z := by
  refine .sols_of_isPl l st ((pt_ext (x := x) (h.pt ▸ l) fun a => ?_).symm.trans h.pt) ?_
  · rw [← sol_co, ← sol_co, sol_noW, noW_co]; split_ifs with e
    exacts [by rw [e, map_zero]; exact w, rfl]
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h.isPlainSolution_of_sols l st
  rw [sol_noW]; exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
end

def fst (P : Loc D.K (n + n + 1) B) (w : B) : Loc D.K n B := ⟨⟨w, fun v g i => P.δ v g (sh 0 i)⟩, blockParameter₂ 0 n P.t, fun v g => ⟨sm 0 n (P.c v g).y, 0⟩⟩
theorem fst_block (le : b + 2 * D.b ≤ n) (P : Loc D.K (n + n + 1) B) (w) : (fst P w).block D b = { P.block D b with w := w } := by
  simp only [Loc.block, fst, Summands₂.blockParameter_blockParameter le, Matrix.submatrix_submatrix, Function.comp_def, Summands₂.sh_sh le, zero_add]

variable (n b) in
abbrev leg (i : Fin 2) : ℕ := ![b, n + 1 + b] i
theorem leg_cases (i : Fin 2) : i.1 = 0 ∧ leg n b i = b ∨ i.1 = 1 ∧ leg n b i = n + 1 + b := by fin_cases i <;> simp
theorem sh_leg (le : b + m ≤ n) (i) (a : Fin (m + 1)) : sh (leg n b i) a = ix (n := n) i (sh b a) := by rw [ix, Summands₂.sh_sh le]; fin_cases i <;> simp [leg]

variable {C : Loc D.K (n + n + 1) E.Λ} {c : TwoLegCoordinates R} {i : Fin 2} {z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ}
theorem pow_eq_zero_of_ok (ok : c.Ok k) (lt : k < m) (i j) : c.T i j ^ m = 0 := pow_eq_zero_of_le lt (ok.T.le (Ideal.pow_mem_pow (Form.mem_ent c.T i j) _))
theorem crit_m (pos : 0 < k) (h : c.Crit k i) (j : Fin 2) : c.m j j = c.T j j ^ k := by
  obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
  exacts [h.arc, by rw [h.other.1, h.other.2, zero_pow pos.ne']]
theorem crit_tr (h : c.Crit k i) : c.T 0 0 + c.T 1 1 = c.T i i := by fin_cases i <;> simpa using h.other.1
theorem crit_corner (pos : 0 < k) (t y : R) (i) : (TwoLegCoordinates.corner t y).Crit k i := by fin_cases i <;> constructor <;> simp [TwoLegCoordinates.corner, pos.ne']
theorem crit_secant (pos : 0 < k) (t ζ y : R) : (TwoLegCoordinates.secant k t ζ y).Crit k 0 ∧ ((TwoLegCoordinates.secant k t ζ y).act ζ).Crit k 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 pos
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp [TwoLegCoordinates.secant, Form.turn_eq] <;> ring

def firstSummandJet (i : Fin 2) (x : Tay E (PlainUniversalRingEmpty O D (n + n + 1)) R) : Tay E (PlainUniversalRingEmpty O D n) R := if i = 0 then x.comp (subSolutionHom O D _ 0 n) else (x.comp (subSolutionHom O D _ 0 n)).comp (noW O D n)

variable (R) in
def val {W : Type} [AddCommGroup W] [Module E.κ W] (ℓ : W →ₗ[E.κ] E.κ) : R ⊗[E.κ] W →ₗ[E.κ] R := (TensorProduct.rid _ _).toLinearMap ∘ₗ ℓ.lTensor R
theorem val_nat {W : Type} [AddCommGroup W] [Module E.κ W] (ℓ : W →ₗ[E.κ] E.κ) (f : R →ₐ[E.κ] R') {a a'} (h : a' = f.toLinearMap.rTensor W a) :
    val R' ℓ a' = f (val R ℓ a) := by
  subst h
  induction a with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp [val]

namespace Arc
variable (A : Arc k H C)

def W : TriangularComponentFamily D n A.U := fun v g => .of fun a b => A.o v g a b • A.w ^ k + A.V v g a b

theorem t_mid {P : Loc D.K _ R} (e : P = A.loc c) (t : c.t = 0) {j : Fin (n + n + 1)} (h : j.1 = n) : P.t j = 0 := by simp [e, loc, near, mid, h, t]

theorem summand (l : IsLocalHom z) (st : ∀ {n}, Std D (0 : Exp Empty n) H') {x} (h : Sols S H' R x z) (e : x.sol.toLoc = A.loc c) (ok : c.Ok k) (t : c.t = 0)
    (o : c.T (i + 1) (i + 1) = 0) : Sols S H' R (firstSummandJet i x) (z.comp (subSolutionHom O D _ 0 n)) ∧ (firstSummandJet i x).sol.toLoc = fst (A.loc c) (c.T 0 0) := by
  have s : Sols S H' R (x.comp (subSolutionHom O D _ 0 n)) (z.comp (subSolutionHom O D _ 0 n)) :=
    ⟨by rw [Tay.comp_pt, h.pt], plainSolutionIdeal_sub (c := 0) (k := n) st (by omega) h.le fun j m => A.t_mid e t (by simpa [ends] using m)⟩
  have k : (x.comp (subSolutionHom O D _ 0 n)).sol.toLoc = fst (A.loc c) (A.loc c).w := by
    have z (v g j) : x.f (((uP O D Empty _).c v g).e j) = 0 := congrArg (fun P => (P.c v g).e j) e
    rw [subSolutionHom, sol_comp x (Pl.sub_mem Pl.uP_mem' (by omega)), ← e]
    refine Loc.ext rfl rfl (Summands₂.map_blockParameter _ _) (funext₂ fun v g => El.ext rfl (funext fun j => (map_mul x.f _ _).trans (mul_eq_zero_of_left ?_ _)))
    rw [Summands₂.blockParameter_eq (by omega), z]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ⟨s, k.trans (congrArg _ (add_eq_left.2 o))⟩
  replace o : c.T 0 0 = 0 := o
  refine ⟨s.noW (loc_comp l _) st ?_, ?_⟩
  · rw [k]; simpa [fst, loc, near, o] using (IsNilpotent.map ⟨_, pow_eq_zero_of_ok ok (lt_add_one _) 1 1⟩ R.r).eq_zero
  · rw [firstSummandJet, if_neg one_ne_zero, sol_noW, o]; exact (congrArg (fun P : Loc D.K n R => { P with w := 0 }) k :)

variable (V b) in
structure Over (y : Tay E (𝔹 O D) A.U) : Prop where
  pos : 0 < k
  le : b + 2 * D.b ≤ n
  ribbonData : IsRibbon (uB O D).w V (ordinaryBlockComponent O D)
  mem : V (k + 1) ≤ y.ker
  eq : (uB O D).map y.f = ⟨A.w, fun v g i => algebraMap _ _ (C.δ v g (sh b i)), fun v g => tw v.1 (sm b _ (A.W v g))⟩
  low : ∀ v ∈ DistinguishedWildPrimes D, ∀ g (i j : Fin (n + 1)), j ≤ i → j.1 < b ∨ b + 2 * D.b < i.1 → A.W v g i j = algebraMap _ _ (sm 0 n (nrm C v g) i j)

theorem block_loc (le : b + 2 * D.b ≤ n) (low : c.T 1 0 = 0) {f : A.U →ₐ[E.κ] R} (e : f A.w = c.T i i) : (A.loc c).block D (leg n b i) =
    ⟨c.T 0 0 + c.T 1 1, fun v g a => algebraMap _ _ (C.δ v g (sh b a)), fun v g => tw v.1 (sm b _ (.of fun x y => A.o v g x y • c.m i i + f (A.V v g x y)))⟩ := by
  have := leg_cases (n := n) (b := b) i
  rw [loc, block_near (by omega) (funext fun j => (Summands₂.blockParameter_eq (by omega) _ j).trans (if_neg (by rw [Summands₂.ed_val_eq_add]; omega)))]
  refine Blk.ext rfl (funext₃ fun v g a => congrArg (algebraMap _ _) ?_) (funext₂ fun v g => congrArg (tw v.1) (Matrix.ext fun x y => ?_))
  · rw [sh_leg le, A.delta_halfIndex v.2, ← A.delta_halfIndex v.2 g 0, ← sh_leg le]; rfl
  · simp only [Matrix.submatrix_apply, sh_leg le, Y, kronecker_halfIndex, A.jt.el_diag_entry_eq low e, Matrix.of_apply]

namespace Over
variable {A} {y} (o : A.Over b V y)
include o

theorem blk (ok : c.Ok k) (cr : c.Crit k i) (j) (z : c.T j j ^ m = 0) :
    ∃ y : Tay E (𝔹 O D) R, V m ≤ y.ker ∧ (uB O D).map y.f = { (A.loc c).block D (leg n b j) with w := c.T j j } := by
  obtain ⟨f, e⟩ := A.jt.exists_hom (pow_eq_zero_of_ok ok (lt_add_one k) j j)
  refine ⟨y.map f, fun r h => ?_, (congrArg (Blk.map f) o.eq).trans ?_⟩
  · obtain l | l := le_total (k + 1) m
    · exact ker_map y f (o.mem (o.ribbonData.anti l h))
    have w : y.f (uB O D).w = A.w := congrArg Blk.w o.eq
    have := (o.ribbonData.pow_mul (k + 1 - m) m r).2 h
    rw [Nat.sub_add_cancel l] at this
    have := map_dvd f (A.jt.dvd_of_mul (a := y.f r) (Nat.sub_add_cancel l) (by rw [← w, ← map_pow, ← map_mul]; exact o.mem this))
    rwa [map_pow, e, z, zero_dvd_iff] at this
  rw [A.block_loc o.le cr.low.1 e]
  exact Blk.ext e (funext₃ fun _ _ _ => hom_const f _) (funext₂ fun v g => (tw_map _ _).trans (congrArg (tw v.1) (by ext; simp [W, e, crit_m o.pos cr])))

theorem tri (ok : c.Ok k) (cr : c.Crit k i) : Tri (leg n b i) (A.loc c) := A.isFlaggedDatum₂.tri fun v m g x y l out => by
  obtain ⟨j, a, rfl⟩ := exists_ix_eq x; obtain ⟨j', a', rfl⟩ := exists_ix_eq y
  have := halfIndex_cases j a; have := halfIndex_cases j' a'; have := leg_cases (n := n) (b := b) i
  rw [Y, kronecker_halfIndex, A.tied.c v m]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : j = 1 ∧ j' = 0 ∨ i = j ∧ i = j' ∨ j = i + 1 ∧ j' = i + 1 := by omega
  · simp [A.jt.el_lower_entry_eq_zero cr.low]
  · obtain ⟨f, e⟩ := A.jt.exists_hom (pow_eq_zero_of_ok ok (lt_add_one k) i i)
    rw [A.jt.el_diag_entry_eq cr.low.1 e, if_pos rfl, ← hom_const f, ← o.low v m g a a' (by omega) (by omega)]; simp [W, e, cr.arc]
  · rw [A.jt.el_diag_entry_eq cr.low.1 (f := (Algebra.ofId _ _).comp A.U.r) (by simp [A.jt.r_w, cr.other])]
    simp [cr.other, A.res v m, top, ← IsScalarTower.algebraMap_apply]

theorem onV (ok : c.Ok k) (cr : c.Crit k i) (z : c.T i i ^ m = 0) : CriticalPointLocus (leg n b i) m V (A.loc c) :=
  ⟨o.tri ok cr, by have := leg_cases (n := n) (b := b) i; have := o.le; omega, by have := o.blk ok cr i z; rwa [← crit_tr cr] at this⟩

theorem criticalPointLocus_fst (ok : c.Ok k) (cr : c.Crit k i) (z : c.T 0 0 ^ m = 0) : CriticalPointLocus b m V (fst (A.loc c) (c.T 0 0)) := by
  refine ⟨⟨fun _ _ => rfl, fun v g x y l out => ?_⟩, o.le, by rw [fst_block o.le]; exact o.blk ok cr 0 z⟩
  have s := Summands₂.sh_val (show 0 + n ≤ n + n + 1 by omega)
  have := s x; have := s y; have := leg_cases (n := n) (b := b) i
  rw [nrm, fst, placeTwist_subBlock]
  exact ((o.tri ok cr).low v g (sh 0 x) (sh 0 y) (by omega) fun m => by have := out m; omega).trans (if_congr (by omega) rfl rfl)

variable (l : IsLocalHom z) (h : A.Fits (Loose S · · z) (Sols S D.F · · z)) {ρ : Ratio O D} {α : E.Λ}
include l

theorem onC (x : A.Pt R (Loose S · · z)) (cr : x.co.Crit k i) (e : x.co.T i i ^ m = 0) : onC V S m _ (leg n b i) ≤ (x.jet.comp (toK O D Empty _)).ker :=
  x.mem.onC l (x.loc ▸ o.onV x.ok cr e)

theorem onC_le_ker_firstSummandJet (x : A.Pt R (Loose S · · z)) (t : x.co.t = 0) (cr : x.co.Crit k i) (e : x.co.T 0 0 ^ m = 0) :
    LocalAtP.onC V S m n b ≤ (firstSummandJet i (x.jet.comp (toK O D Empty _))).ker :=
  have s := A.summand (loc_comp l _) std_zero_K_G x.mem.toK ((congrArg Sol.toLoc x.mem.toSol).trans x.loc) x.ok t cr.other.1
  s.1.onC (loc_comp (loc_comp l _) _) (by rw [s.2]; exact o.criticalPointLocus_fst x.ok cr e)

omit o in
theorem _root_.ArtinAllFields.EF.LocalAtP.RealPair.Arc.Fits.two (x : A.Pt R (Loose S · · z)) {ζ} (n : IsNilpotent ζ) : ∃ u : Tay E (PlainUniversalRing O D Unit _) R, IsLocalHom u.pt ∧
    u.sol = ⟨(x.jet.comp (toK O D Empty _)).sol.toSol, fun _ => angle C ζ, (x.jet.comp (toK O D Empty _)).sol.r⟩ ∧
    u.comp (((uP O D Unit _).toChain 0).hom O) = x.jet.comp (toK O D Empty _) ∧
    u.comp (((uP O D Unit _).turn ((uP O D Unit _).l ())).hom O) = (h.turn n x).jet.comp (toK O D Empty _) := by
  obtain ⟨u, l, e⟩ := exists_isLocalHom_sol_eq_of_isNilpotent (x := x.jet.comp (toK O D Empty _)) (loc_comp (h.loc x) _) (angle_nil C n)
  refine ⟨u, l, e, sol_ext (loc_comp l _) ?_, sol_ext (loc_comp l _) ?_⟩
  · rw [sol_comp u (Pl.toChain_mem isAssociativeExponents_zero Pl.uP_mem'), Pl.toChain_map]
    show u.sol.toChain 0 = _
    rw [Pl.toChain, show scale 0 u.sol.l = id by ext; simp [scale], e, sol_comp_toK]
    exact Pl.ext rfl rfl rfl rfl rfl rfl rfl (Subsingleton.elim _ _) rfl
  · rw [sol_turnHom, e, sol_comp_toK, sol_comp_toK, Fits.turn, h.sol_turn x n]; rfl

variable (lt : k < m) (tie : ρ.RootInFirstSummand V S m b z α)
include lt tie

theorem swap (x : A.Pt R (Loose S · · z)) {t ζ y} (nil : IsNilpotent ζ) (e : x.co = .secant k t ζ y) :
    ρ.G (n + 1 + b) ((h.turn nil x).jet.comp (toK O D Empty _)) α = ρ.G b (x.jet.comp (toK O D Empty _)) α := by
  obtain ⟨u, lu, su, e₁, e₂⟩ := h.two l x nil
  rw [← e₁, ← e₂]
  refine tie.swap u ((congrArg Tay.pt e₁).trans x.mem.toK.pt) (by rw [su]; exact angle_nil C nil) (Ideal.span_le.2 ?_)
  rintro r ⟨N, hr⟩
  have ok := e ▸ x.ok
  obtain ⟨M₁, (h₁ : t ^ _ = 0)⟩ := ok.t
  obtain ⟨M₂, h₂⟩ := id nil
  obtain ⟨U, j, π, a, sec, za, can⟩ := exists_trunc R ((M₁ + M₂) * N)
  have nl {s : R} (n : IsNilpotent s) : IsNilpotent (j s - a) := Form.nil_of_r (by rw [← Lat.r_map π, map_sub, sec, za, sub_zero, (n.map _).eq_zero])
  have dv {s : R} {M} (n : s ^ M = 0) : j s - a ∣ a ^ (M : ℕ) := by simpa [← map_pow, n] using sub_dvd_pow_sub_pow (j s) a M
  obtain ⟨M, hM⟩ := nl ⟨_, h₁⟩
  have y0 : y ^ (k + 1) = 0 := by simpa [TwoLegCoordinates.secant] using pow_eq_zero_of_ok ok (lt_add_one k) 0 1
  obtain ⟨x, (co : x.co = _), rfl⟩ := h.pair.lift π (fun _ => ⟨_, sec _⟩) (.secant k (j t - a) (j ζ - a) (j y)) x
    (Form.Bd.of_dvd (N := M) o.pos (pow_eq_zero_of_le M.le_succ hM) (j y) (by rw [← map_pow, y0, map_zero]) (fun _ _ => ⟨_, rfl⟩) fun _ _ => (dvd_mul_right _ _).mul_right _).ok
    (.trans (by simp [TwoLegCoordinates.secant, TwoLegCoordinates.map, ← Matrix.ext_iff, sec, za]) e.symm)
  obtain ⟨u', -, su', f₁, f₂⟩ := h.two l x (nl nil)
  have cr := crit_secant o.pos (j t - a) (j ζ - a) (j y)
  rw [← co] at cr
  have c₁ := o.onC l x cr.1 (pow_eq_zero_of_ok x.ok lt _ _)
  have c₂ := o.onC l (h.turn (nl nil) x) cr.2 (pow_eq_zero_of_ok (Pt.ok _) lt _ _)
  rw [← f₁] at c₁; rw [← f₂] at c₂
  have z : u'.f _ = 0 := sup_le (c := u'.ker) (Ideal.map_le_iff_le_comap.2 c₁) (Ideal.map_le_iff_le_comap.2 c₂) hr
  have d : u'.sol.l () * ∏ j, u'.sol.t j ∣ a ^ (M₁ + M₂) := by
    simp only [su', x.mem.toSol, x.loc, loc, near, Pi.mul_apply, Finset.prod_mul_distrib, ← mul_assoc, angle_mul]
    rw [Fintype.prod_eq_single (f := mid n x.co.t) ⟨n, by omega⟩ fun _ h => if_neg (Fin.val_ne_of_ne h), mid, if_pos rfl, co, neg_mul, neg_dvd, mul_comm, pow_add]
    exact mul_dvd_mul (dv h₁) (dv h₂)
  obtain rfl : u = u'.map π := sol_ext lu (by
    rw [sol_map, su, su']
    exact Pl.ext rfl rfl rfl rfl rfl rfl rfl (funext fun _ => .symm ((angle_map C π _).trans (by rw [map_sub, sec, za, sub_zero]))) rfl)
  refine can (u'.f r) (zero_dvd_iff.1 ?_)
  rw [← z, map_mul, map_pow, map_mul, map_prod, pow_mul]
  exact mul_dvd_mul_right (pow_dvd_pow_of_dvd d N) _

theorem face (x : A.Pt R (Loose S · · z)) (t : x.co.t = 0) (cr : x.co.Crit k i) :
    ρ.G (leg n b i) (x.jet.comp (toK O D Empty _)) α = ρ.G b (firstSummandJet i (x.jet.comp (toK O D Empty _))) α := by
  have c := o.onC l x cr (pow_eq_zero_of_ok x.ok lt _ _)
  have s := o.onC_le_ker_firstSummandJet (m := 1) l x t cr
  have t := A.t_mid ((congrArg Sol.toLoc x.mem.toSol).trans x.loc) t (j := ⟨n, by omega⟩) rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [tie.face₁ _ x.mem.toK.pt c t, tie.face₂ _ x.mem.toK.pt c t (s ((pow_one _).trans cr.other.1))]

theorem far (ag : ρ.Agree V S 1 b (z.comp (subSolutionHom O D _ 0 n)) α) {x} (s : Sols S D.F R x z) (e : x.sol.toLoc = A.loc c) (ok : c.Ok k) (t : c.t = 0)
    (T : c.T 0 0 = 0) (v : CriticalPointLocus b 1 V (fst (A.loc c) (c.T 0 0))) : ρ.Γ x α = ρ.G b (firstSummandJet 1 (x.comp (toK O D Empty _))) α := by
  obtain ⟨s', e'⟩ := A.summand (i := 1) l std_zero_F s e ok t T
  have : firstSummandJet 1 (x.comp (toK O D Empty _)) = (firstSummandJet 1 x).comp (toK O D Empty n) := by
    simp only [firstSummandJet, if_neg one_ne_zero]
    rw [show (x.comp (toK O D Empty _)).comp (subSolutionHom O D _ 0 n) = (x.comp (subSolutionHom O D _ 0 n)).comp (toK O D Empty n) from congrArg x.comp toK_comp_subSolutionHom_zero]
    exact sol_ext (loc_comp (loc_comp (loc_comp (s.pt ▸ l) _) _) _) (by rw [sol_noW, sol_comp_toK, sol_comp_toK, sol_noW]; rfl)
  rw [this, ag _ s'.pt (s'.parallelPartIdeal_le_ker (loc_comp l _) (e' ▸ v)), tie.face x s.pt s.le (A.t_mid e t rfl),
    tie.reg.Γ (.id _ _) (x.comp (subSolutionHom O D _ 0 n)) (firstSummandJet 1 x) (by rw [Tay.comp_pt, s.pt]) s'.pt
      (le_inf (plainSolutionIdeal_sub (c := 0) (k := n) std_zero_F (by omega) s.le fun j m => A.t_mid e t (by simpa [ends] using m)) s'.le) (congrArg Pl.r (sol_noW (x := x.comp _)) :)]
  simp

omit o l lt in
theorem _root_.ArtinAllFields.EF.LocalAtP.RealPair.nat_Γ (ℓ) (f : R →ₐ[E.κ] R') {x y} (s : Sols S D.F R x z) (s' : Sols S D.F R' y z) (e : y.sol.r = (x.map f).sol.r) :
    val R' ℓ (ρ.Γ y α) = f (val R ℓ (ρ.Γ x α)) := val_nat ℓ f (tie.reg₁.Γ f x y s.pt s'.pt (le_inf s.le s'.le) e)

theorem nat_G (ℓ) (f : R →ₐ[E.κ] R') (x : A.Pt R (Loose S · · z)) (cr : x.co.Crit k i) :
    val R' ℓ (ρ.G (leg n b i) ((x.jet.map f).comp (toK O D Empty _)) α) = f (val R ℓ (ρ.G (leg n b i) (x.jet.comp (toK O D Empty _)) α)) :=
  have r : ∀ i, ρ.Reg V S m (leg n b i) z α := Fin.forall_fin_two.2 ⟨tie.reg₁, tie.reg₂⟩
  have e (g : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] _) : (x.jet.map f).comp g = (x.jet.comp g).map f := rfl
  val_nat ℓ f (by rw [e]; exact (r i).G f _ x.mem.toK.pt (o.onC l x cr (pow_eq_zero_of_ok x.ok lt _ _)))

theorem ord (x : A.Pt R (Loose S · · z)) {t y} (e : x.co = .corner t y) : ρ.G (n + 1 + b) (x.jet.comp (toK O D Empty _)) α = ρ.G b (x.jet.comp (toK O D Empty _)) α :=
  have c (i) := o.onC (m := 1) (i := i) l x (by rw [e]; exact crit_corner o.pos t y i) (by rw [e]; exact pow_one _)
  tie.ord _ x.mem.toK.pt (sup_le (c 0) (c 1))

omit lt tie in
theorem ind (ag : ρ.Agree V S k (leg n b i) z α) {Q} (x : A.Pt R Q) (s : Sols S D.F R x.jet z) (cr : x.co.Crit k i) (e : x.co.m i i = 0) :
    ρ.G (leg n b i) (x.jet.comp (toK O D Empty _)) α = ρ.Γ x.jet α := ag _ s.pt (s.parallelPartIdeal_le_ker l (by rw [x.loc]; exact o.onV x.ok cr (cr.arc.symm.trans e)))

omit o l lt in
theorem _root_.ArtinAllFields.EF.LocalAtP.RealPair.turn_Γ (ℓ) {x y ζ} (s : Sols S D.F R x z) (s' : Sols S D.F R y z) (e : y.sol = x.sol.turn ζ) : val R ℓ (ρ.Γ y α) = val R ℓ (ρ.Γ x α) := by
  rw [nat_Γ tie ℓ (.id _ _) s s' (by rw [e, sol_map]; generalize x.sol = P; rfl), AlgHom.id_apply]

theorem ratios (ag : ∀ i, ρ.Agree V S k (leg n b i) z α) (ℓ : ρ.W E →ₗ[E.κ] E.κ) :
    h.pair.Ratios (fun i R x => val R ℓ (ρ.G (leg n b i) (x.jet.comp (toK O D Empty _)) α)) fun R x => val R ℓ (ρ.Γ x.jet α) := by
  refine ⟨fun i _ _ f x cr => ?_, fun f x a => ?_, fun R ζ x n a => ?_, fun i R x a cr => ?_, fun R x t y e => ?_, fun R x t ζ y n e => ?_⟩
  · exact o.nat_G l lt tie ℓ f x cr
  · exact nat_Γ tie ℓ f (y := x.jet.map f) a.2 (h.par.map a.2 f) rfl
  · have := (h.pair.par_act R ζ x n a).2
    rw [h.act_eq n] at this ⊢
    exact turn_Γ tie ℓ a.2 this (h.sol_turn x n)
  · exact congrArg (val R ℓ) (o.ind l (ag i) x a.2 cr (congrFun₂ a.1 i i))
  · exact congrArg (val R ℓ) (o.ord l lt tie x e)
  · rw [h.act_eq n]; exact congrArg (val R ℓ) (o.swap l h lt tie x n e)

end Over
end Arc
end ArtinAllFields.EF.LocalAtP.RealPair
