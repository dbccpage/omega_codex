import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.ComplementaryJets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open LocalAtP.Smo (prt partMatrix_partMatrix)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O J B B' Λ : Type} [CommRing O] {D : Setting p} {A : D.Cls} {n k k' : ℕ} {S : D.K.Lev} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)}
  {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {e' : Fin (k' + 1) → Fin (n + 1)} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} [CommRing B] [CommRing B'] [CommRing Λ]
  {I : Set (Fin (n + 1))} {t : Fin n → B} {l : J → B} {τ : Fin n ⊕ J → B}

theorem sol_comp_figureAlgHom [IsScal p O] (h : IsFigure d Q Z e) (c : Tay E (PlainUniversalRing O D J n) R) : (c.comp (figureAlgHom O D d Q e)).sol = figureAux d Q e c.sol := h.map_eq c.f
theorem sol_e [IsScal p O] (h : Std D d H) (c : Tay E (PlainUniversalRing O D J n) R) [IsLocalHom c.pt] (m : plainSolutionIdeal O d H S ≤ c.ker) : ∀ v g, (c.sol.c v g).e = 0 := ((h.jet_iff c).1 m).c_e

namespace Two
variable (h : Two d Q Z e e')

def ix : Fin (n + 1) → Fin (k + 1) ⊕ Fin (k' + 1) := (Equiv.ofBijective _ h.co).symm
@[simp] theorem ix_eq_inl (i) : h.ix (e i) = .inl i := Equiv.ofBijective_symm_apply_apply _ h.co (.inl i)
@[simp] theorem ix_eq_inr (i) : h.ix (e' i) = .inr i := Equiv.ofBijective_symm_apply_apply _ h.co (.inr i)

variable (τ) in
def bd (y : Mat k B) (y' : Mat k' B) : Mat n B := .of fun i j => Ring.inverse (mon d Qᶜ τ i j) * Matrix.fromBlocks y 0 0 y' (h.ix i) (h.ix j)

variable (t l) in
def loc (L : RankInduction₂.Loc D.K k B) (L' : RankInduction₂.Loc D.K k' B) : RankInduction₂.Loc D.K n B :=
  ⟨⟨L.w, fun v g i => (h.ix i).elim (L.δ v g) (L'.δ v g)⟩, t, fun v g => ⟨h.bd (Sum.elim t l) (L.c v g).y (L'.c v g).y, 0⟩⟩

section
variable (u : ∀ q ∉ Q, IsUnit (τ q))
include u
theorem unit (i j) : IsUnit (mon d Qᶜ τ i j) := IsUnit.prod_iff.2 fun q m => (u q (by simpa using m)).pow _
theorem left_bd (y y') : figureMatrix d Q e τ (h.bd τ y y') = y := by ext; simp [figureMatrix, bd, Ring.mul_inverse_cancel_left _ _ (unit u _ _)]
theorem right_bd (y y') : figureMatrix d Q e' τ (h.bd τ y y') = y' := by ext; simp [figureMatrix, bd, Ring.mul_inverse_cancel_left _ _ (unit u _ _)]
theorem bd_figureMatrix_eq_prt (x) : h.bd τ (figureMatrix d Q e τ x) (figureMatrix d Q e' τ x) = prt (.range e') 1 x := by
  ext i j
  obtain ⟨i | i, rfl⟩ := h.co.2 i <;> obtain ⟨j | j, rfl⟩ := h.co.2 j <;> simp [figureMatrix, bd, prt, h.ne', Ring.inverse_mul_cancel_left _ _ (unit u _ _)]
theorem prt_one_bd_eq_bd (y y') : prt (.range e') 1 (h.bd τ y y') = h.bd τ y y' := by rw [← h.bd_figureMatrix_eq_prt u, h.left_bd u, h.right_bd u]
theorem bd_one : h.bd τ 1 1 = 1 := by simpa only [h.left.one, h.right.one, prt_one_one] using h.bd_figureMatrix_eq_prt u 1
theorem map_bd (f : B →+* B') {y : Mat k B} {y' : Mat k' B} {x τ'} (et : f ∘ τ = τ') (a : y.map f = figureMatrix d Q e τ' x) (b : y'.map f = figureMatrix d Q e' τ' x) :
    (h.bd τ y y').map f = prt (.range e') 1 x := by
  subst et
  have k := h.bd_figureMatrix_eq_prt (τ := f ∘ τ) fun q m => (u q m).map f
  rw [← h.prt_one_bd_eq_bd u, map_partMatrix, map_one, ← k, ← map_figureMatrix, ← map_figureMatrix, h.left_bd u, h.right_bd u, a, b, k]
end

theorem bd_transpose (s : Symm d Q) (y y') : (h.bd τ y y')ᵀ = h.bd τ yᵀ y'ᵀ := by
  ext i j
  have : mon d Qᶜ τ j i = mon d Qᶜ τ i j := Finset.prod_congr rfl fun q m => by rw [s q (by simpa using m)]
  simp only [bd, Matrix.transpose_apply, Matrix.of_apply, this]
  cases h.ix i <;> cases h.ix j <;> rfl

theorem bd_cont [Algebra Λ B] {T : Type} [TopologicalSpace T] {y : T → Mat k B} {y' : T → Mat k' B} (a : ∀ i j, IsCont Λ (y · i j)) (b : ∀ i j, IsCont Λ (y' · i j)) (i j) :
    IsCont Λ fun g => h.bd τ (y g) (y' g) i j := by
  refine .mul (.const _) ?_
  cases h.ix i <;> cases h.ix j
  exacts [a _ _, .const 0, .const 0, b _ _]

variable (sy : H = D.K.G ∨ H = D.F ∧ Symm d Q)
include sy

theorem sum [Algebra Λ B] (u : ∀ q ∉ Q, IsUnit (Sum.elim t l q)) (z : ∀ q ∈ Z, Sum.elim t l q = 0) {P : Pl D Empty k B} {P' : Pl D Empty k' B}
    (s : IsPlainSolution 0 H Λ S P) (s' : IsPlainSolution 0 H Λ S P') (un : P.Units 0) (un' : P'.Units 0) (et : P.t = figureParam d Q e (Sum.elim t l)) (et' : P'.t = figureParam d Q e' (Sum.elim t l)) :
    Pre Λ S d H (h.loc t l P.toLoc P'.toLoc) l (fun g => h.bd (Sum.elim t l) (P.r g) (P'.r g)) fun v => h.bd (Sum.elim t l) (P.j v).y (P'.j v).y := by
  have mul (x x' y y') : scaledMul d t l (h.bd (Sum.elim t l) x x') (h.bd (Sum.elim t l) y y') = h.bd (Sum.elim t l) (scaledMul 0 P.t P.l x y) (scaledMul 0 P'.t P'.l x' y') := by
    rw [← h.prt_one_bd_eq_bd u x, ← h.prt_one_bd_eq_bd u y, ← (h.split z).mul₁, ← h.bd_figureMatrix_eq_prt u]
    simp only [h.left.mul z, h.right.mul z, h.left_bd u, h.right_bd u, dmul_zero_exp_eq_omul, et, et']
  have one := h.bd_one u
  have st {g} (m : g ∈ H) {y y'} (a : IsScaledMulUnit 0 P.t P.l y) (b : IsScaledMulUnit 0 P'.t P'.l y') :
      star D d t l g (h.bd (Sum.elim t l) y y') = h.bd (Sum.elim t l) (star D 0 P.t P.l g y) (star D 0 P'.t P'.l g y') := by
    by_cases c : g ∈ D.E.E
    · simp only [star_of_mem c]
    · exact h.left.ok.star_eq c (by rw [h.bd_transpose (sy.resolve_left fun e => c (D.K.le (e.le m))).2, mul, isAssociativeExponents_zero.mul_star c a, isAssociativeExponents_zero.mul_star c b, one])
  have q := pre isAssociativeExponents_zero s
  have q' := pre isAssociativeExponents_zero s'
  refine ⟨⟨fun v a b i => ?_, fun v i => ?_, fun v g i m => ?_, fun _ _ => rfl, fun v => ?_, fun v a b => ?_, fun v => h.bd_cont (s.c_cont v) (s'.c_cont v), fun v m a b c => ?_⟩,
    fun g m => by rw [s.junk g m, s'.junk g m, one], fun a i b j => ?_, h.bd_cont s.cont s'.cont, fun g m => by rw [s.unr g m, s'.unr g m, one],
    fun v => ?_, fun v g => ?_, fun v m => ?_⟩ <;> dsimp only [loc]
  · cases h.ix i; exacts [s.δ_mul .., s'.δ_mul ..]
  · cases h.ix i; exacts [s.δ_cont .., s'.δ_cont ..]
  · cases h.ix i; exacts [s.δ_tors v g _ m, s'.δ_tors v g _ m]
  · rw [s.c_one, s'.c_one, one]
  · rw [s.c_mul, s'.c_mul, mul]
  · simp only [s.link v m a b c, s'.link v m a b c, st m (un.c _ _) (un'.c _ _), and_self]
  · rw [st i (un.r _) (un'.r _), mul, q.mul a i b j, q'.mul a i b j]
  · rw [mul, mul, q.comm, q'.comm]
  · rw [mul, mul, q.frame, q'.frame]
  · rw [st m (un.j _) (un'.j _), mul, q.j_link v m, q'.j_link v m]

include h in
theorem link [IsScal p O] (lev : D.IsLevel A.set S) (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) [lz : IsLocalHom z] (mem : plainSolutionIdeal O d H S ≤ RingHom.ker z)
    (sep : ∀ v ∈ S.primes, ¬ Wild v → ((atP (RingHom.ker z)).charpoly d (frob v)).Separable) (fr : FreeAcross d H S (.range e') (RingHom.ker z))
    (ne : ∀ q ∉ Q, z (parameters₂ (uP O D J n) q) ≠ 0) (sp : SplitAt e ((uP O D J n).map z).toLoc)
    (τ : Fin n ⊕ J → R) (res : ∀ q, R.r (τ q) = algebraMap _ _ (z (parameters₂ (uP O D J n) q))) (zero : ∀ q ∈ Z, τ q = 0)
    (x : Tay E (PlainUniversalRingEmpty O D k) R) (x' : Tay E (PlainUniversalRingEmpty O D k') R) (pt : x.pt = z.comp (figureAlgHom O D d Q e)) (pt' : x'.pt = z.comp (figureAlgHom O D d Q e'))
    (s : plainSolutionIdeal O 0 H S ≤ x.ker) (s' : plainSolutionIdeal O 0 H S ≤ x'.ker) (et : x.sol.t = figureParam d Q e τ) (et' : x'.sol.t = figureParam d Q e' τ) (w : x'.sol.w = x.sol.w) :
    ∃ y : Tay E (PlainUniversalRing O D J n) R, y.pt = z ∧ plainSolutionIdeal O d H S ≤ y.ker ∧ parameters₂ y.sol = τ ∧ SplitAt e y.sol.toLoc ∧ y.comp (figureAlgHom O D d Q e) = x ∧
      (figureAux d Q e' y.sol).toLoc = x'.sol.toLoc ∧ IsTwist (figureAux d Q e' y.sol) x'.sol := by
  have u (q) (m : q ∉ Q) : IsUnit (τ q) := Lat.unit_iff_r.2 ((res q).trans_ne (mt (FaithfulSMul.algebraMap_eq_zero_iff E.Λ E.κ).1 (ne q m)))
  have std : Std D d H := ⟨h.left.ok, sy.imp_right (·.1)⟩
  obtain ⟨c, rfl, hc, rt, sp⟩ : ∃ c : Tay E _ (Form.base E.κ), c.pt = z ∧ plainSolutionIdeal O d H S ≤ c.ker ∧ R.r.toRingHom ∘ τ = parameters₂ c.sol ∧ SplitAt e c.sol.toLoc :=
    ⟨Lo.cj _ z, rfl, mem.trans (Lo.ker_le_cj_ker z), funext fun q => (res q).trans (by cases q <;> rfl), fun v g i m k => (sp v g i m k).imp (Lo.ker_le_cj_ker (R := Form.base E.κ) z ·) (Lo.ker_le_cj_ker (R := Form.base E.κ) z ·)⟩
  obtain ⟨t, l, rfl⟩ : ∃ t l, Sum.elim t l = τ := ⟨_, _, Sum.elim_comp_inl_inr τ⟩
  have key {k e} (h : IsFigure d Q Z e) (x : Tay E (PlainUniversalRingEmpty O D k) R) (pt : x.pt = c.pt.comp (figureAlgHom O D d Q e)) (s : plainSolutionIdeal O 0 H S ≤ x.ker) :
      IsPlainSolution 0 H E.Λ S x.sol ∧ x.sol.Units 0 ∧ x.sol.map R.r = figureAux d Q e c.sol :=
    have : IsLocalHom x.pt := pt ▸ RealPair.loc_comp lz _
    ⟨(Std.jet_iff ⟨isAssociativeExponents_zero, std.grp⟩ x).1 s, (isAssociativeExponents_zero.units Pl.uP_mem').map x.f.toRingHom,
      .trans (congrArg (uP O D Empty k).map (funext fun a => (x.res a).trans (by rw [pt]; exact (c.res _).symm))) (sol_comp_figureAlgHom h c)⟩
  obtain ⟨s, un, r⟩ := key h.left x pt s
  obtain ⟨s', un', r'⟩ := key h.right x' pt' s'
  have sc := sol_e std c hc
  obtain ⟨y, rfl, hy, eL, el, yr, yj⟩ := h.lift sy c lz hc sep lev fr r_onto (h.sum sy u zero s s' un un' et et') zero (by
      generalize c.sol = C, x.sol = P, x'.sol = P' at r r' sc sp rt
      refine RankInduction₂.Loc.ext (congrArg (·.w) r :) (funext₃ fun v g => (h.all _).2 ?_) (congrArg (· ∘ Sum.inl) rt :) (funext₂ fun v g => El.ext ?_ ?_)
      · simp only [RankInduction₂.Loc.map, Par.map, loc, ix_eq_inl, ix_eq_inr]
        exact ⟨fun i => (congrArg (·.δ v g i) r :), fun i => (congrArg (·.δ v g i) r' :)⟩
      · refine (h.map_bd u _ rt (congrArg (fun P => (P.c v g).y) r :) (congrArg (fun P => (P.c v g).y) r' :)).trans (Matrix.ext fun i j => ?_)
        have := fun i j => sp v g i (e' j) (by simp [h.ne])
        obtain ⟨i | i, rfl⟩ := h.co.2 i <;> obtain ⟨j | j, rfl⟩ := h.co.2 j <;> simp [prt, h.ne', this]
      · rw [sc]; exact funext fun _ => map_zero R.r)
    (congrArg (· ∘ Sum.inr) rt :) (fun g => h.map_bd u _ rt (congrArg (·.r g) r :) (congrArg (·.r g) r' :))
    fun v => h.map_bd u _ rt (congrArg (fun P => (P.j v).y) r :) (congrArg (fun P => (P.j v).y) r' :)
  have ly : IsLocalHom y.pt := lz
  have sol := (std.jet_iff y).1 hy
  have eq := fun z => h.comp_eq sy y ly hy sep z s
  refine ⟨y, rfl, hy, ?_⟩
  generalize y.sol = Y at eL el yr yj sol eq
  have pr : parameters₂ Y = Sum.elim t l := by rw [parameters₂, eL, el]; rfl
  simp only [figureAux, Pl.push, pr, eL, comp_apply] at eq ⊢
  refine ⟨trivial, fun v g i => (h.all _).2 (by simp [loc, bd]), eq zero ?_ (fun g => (h.figureMatrix_eq_of_prt_eq (yr g)).trans (h.left_bd u _ _)) fun v => (h.figureMatrix_eq_of_prt_eq (yj v)).trans (h.left_bd u _ _),
    ?_, et'.symm, fun g => ?_, fun v => ?_⟩
  · exact RankInduction₂.Loc.ext rfl (funext₃ fun v g i => congrArg (Sum.elim _ _) (h.ix_eq_inl i)) et.symm (funext₂ fun v g => El.ext (h.left_bd u _ _) (s.c_e v g).symm)
  · exact RankInduction₂.Loc.ext w.symm (funext₃ fun v g i => congrArg (Sum.elim _ _) (h.ix_eq_inr i)) et'.symm (funext₂ fun v g => El.ext (h.right_bd u _ _) (s'.c_e v g).symm)
  · simpa only [sol.x, s'.x, h.right_bd u] using exists_figureMatrix_eq_smul_of_prt_eq (d := d) (Q := Q) (τ := Sum.elim t l) (yr g)
  · simpa only [h.right_bd u] using exists_figureMatrix_eq_smul_of_prt_eq (d := d) (Q := Q) (τ := Sum.elim t l) (yj v)
end Two
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
