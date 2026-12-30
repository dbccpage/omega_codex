import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreePointsSmooth
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.OffDiagonalEntries
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.UniqueChart
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Jet
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open LocalAtP.Smo (prt partMatrix_partMatrix)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O J B B' Λ : Type} [CommRing O] {D : Setting p} {A : D.Cls} {n k k' : ℕ} {S : D.K.Lev} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)}
  {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {e' : Fin (k' + 1) → Fin (n + 1)} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} [CommRing B] [CommRing B'] [CommRing Λ]
  {I : Set (Fin (n + 1))} {t : Fin n → B} {l : J → B} {τ : Fin n ⊕ J → B}

theorem map_partMatrix {F : Type} [FunLike F B B'] [RingHomClass F B B'] (f : F) (a y) : (prt I a y).map f = prt I (f a) (y.map f) := by ext; simp [prt, apply_ite f]
theorem prt_one_one : prt I (1 : B) 1 = 1 := by ext i j; by_cases h : i = j <;> simp [prt, h, Matrix.one_apply]

theorem sep_of_map {f : R →ₐ[E.κ] R'} (o : Surjective f) {F : Polynomial R} : (F.map f.toRingHom).Separable → F.Separable := by
  rintro ⟨a, b, h⟩
  obtain ⟨a, rfl⟩ := Polynomial.map_surjective f.toRingHom o a
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective f.toRingHom o b
  have nil {G : Polynomial R} (z : G.map f.toRingHom = 0) : IsNilpotent G :=
    Polynomial.isNilpotent_iff.2 fun i => Form.nil_of_r (by simpa [Lat.r_map] using congrArg (fun G => R'.r (G.coeff i)) z)
  obtain ⟨u, e⟩ := (nil (G := a * F + b * F.derivative - 1) (by simpa [sub_eq_zero] using h)).isUnit_add_one.exists_left_inv
  exact ⟨u * a, u * b, by linear_combination e⟩

theorem map_charpoly (P : Pl D J n B) (f : B →+* B') (g) : (P.charpoly d g).map f = (P.map f).charpoly d g := TwistedMatrixFreeness.map_charpoly _ _ f _

theorem r_onto : Surjective R.r := fun a => ⟨_, R.r.commutes a⟩

theorem exists_frac [Algebra O B] (x : Tay E B R) : ∃ f : FractionRing (B ⧸ x.prime) →+* E.κ, ∀ a, f (algebraMap _ _ (Ideal.Quotient.mk x.prime a)) = R.r (x.f a) :=
  have i : Injective ((algebraMap E.Λ E.κ).comp (Ideal.kerLiftAlg x.pt).toRingHom) := (FaithfulSMul.algebraMap_injective E.Λ E.κ).comp (Ideal.kerLiftAlg_injective x.pt)
  have := RingHom.ker_isPrime x.pt
  ⟨IsFractionRing.lift (K := FractionRing (B ⧸ x.prime)) i, fun a => (IsFractionRing.lift_algebraMap i _).trans (x.res a).symm⟩

theorem sep_jet (x : Tay E (PlainUniversalRing O D J n) R) {g} (s : ((atP x.prime).charpoly d g).Separable) : (x.sol.charpoly d g).Separable := by
  obtain ⟨f, e⟩ := exists_frac x
  refine sep_of_map (R' := Form.base E.κ) r_onto ?_
  rw [map_charpoly, show x.sol.map R.r.toRingHom = (atP x.prime).map f from congrArg (uP O D J n).map (funext e).symm, ← map_charpoly]
  exact s.map

variable (Λ S d H) in
structure Pre [Algebra Λ B] (L : RankInduction₂.Loc D.K n B) (l : J → B) (r : 𝔾 p → Mat n B) (j : WildPrime D.K → Mat n B) : Prop where
  loc : IsPlainLocalData d H Λ L l
  junk : ∀ g, g ∉ H ∨ g = 1 ∨ g = complexConjugation p → r g = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, r (g * h) = scaledMul d L.t l (r g) (star D d L.t l g (r h))
  cont : ∀ i k, IsCont Λ fun g : H => r g i k
  unr : ∀ g ∈ inertiaOff D.K.G S.set, r g = 1
  comm : ∀ v : TamePrime D.K, scaledMul d L.t l (r (frob v.1)) (r (tau v.1)) = scaledMul d L.t l (r (tau v.1)) (r (frob v.1))
  frame : ∀ (v : WildPrime D.K) (g : Dec v.1), scaledMul d L.t l (r g.1) (j v) = scaledMul d L.t l (j v) (L.c v g).y
  j_link : ∀ v, carry D v ∈ H → j v = scaledMul d L.t l (r (carry D v)) (star D d L.t l (carry D v) (j (base D v)))

theorem pre [Algebra Λ B] (ok : d.Ok) {P : Pl D J n B} (s : IsPlainSolution d H Λ S P) : Pre Λ S d H P.toLoc P.l P.r fun v => (P.j v).y :=
  ⟨s.1, s.junk, s.mul, s.cont, s.unr, fun v => chart_comm ok (s.chart v), s.frame, s.j_link⟩

theorem figureMatrix_prt_right_eq_smul (a y) : figureMatrix d Q e' τ (prt (.range e') a y) = a • figureMatrix d Q e' τ y := by ext; simp [figureMatrix, prt, mul_left_comm]

theorem exists_figureMatrix_eq_smul_of_prt_eq {x y} (h : ∃ a, prt (.range e') 1 x = prt (.range e') a y) : ∃ a : B, figureMatrix d Q e' τ x = a • figureMatrix d Q e' τ y :=
  h.imp fun a h => by rw [← figureMatrix_prt_right_eq_smul, ← h, figureMatrix_prt_right_eq_smul, one_smul]

theorem scaledStructureConst_zero (h : IsFigure d Q Z e) (z : ∀ q ∈ Z, Sum.elim t l q = 0) (i j) {m} (hm : m ∉ Set.range e) : scaledStructureConst d t l (e i) m (e j) = 0 := by
  obtain ⟨q, hq, a, b⟩ := h.cut.resolve_left fun o => hm (o m)
  rw [scaledStructureConst_eq]
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  have := b.imp (· i m hm) (· j m hm)
  rw [z q hq, a, zero_pow (by omega)]

variable (d Q Z e e') in
structure Two : Prop where
  left : IsFigure d Q Z e
  right : IsFigure d Q Z e'
  co : Bijective (Sum.elim e e')

namespace Two
variable (h : Two d Q Z e e')
include h

theorem ne (i j) : e i ≠ e' j := h.co.1.ne (Sum.inl_ne_inr (a := i) (b := j))
theorem ne' (i j) : e' j ≠ e i := (h.ne i j).symm
theorem all (P : Fin (n + 1) → Prop) : (∀ i, P i) ↔ (∀ i, P (e i)) ∧ ∀ i, P (e' i) := h.co.2.forall.trans Sum.forall

theorem figureMatrix_prt_left {Q} (a y) : figureMatrix d Q e τ (prt (.range e') a y) = figureMatrix d Q e τ y := by ext; simp [figureMatrix, prt, h.ne']
theorem figureMatrix_eq_of_prt_eq {x y} : (∃ a, prt (.range e') 1 x = prt (.range e') a y) → figureMatrix d Q e τ x = figureMatrix d Q e τ y := fun ⟨a, k⟩ => by rw [← h.figureMatrix_prt_left 1 x, k, h.figureMatrix_prt_left]

theorem split (z : ∀ q ∈ Z, Sum.elim t l q = 0) : LocalAtP.Smo.Split d (.range e') t l := fun i m j => by
  obtain ⟨i | i, rfl⟩ := h.co.2 i <;> obtain ⟨m | m, rfl⟩ := h.co.2 m <;> obtain ⟨j | j, rfl⟩ := h.co.2 j <;>
    simp [h.ne, h.ne', scaledStructureConst_zero h.left z, scaledStructureConst_zero h.right z]

theorem charpoly (z : ∀ q ∈ Z, Sum.elim t l q = 0) (y) :
    (toMat t (scale d l y)).charpoly = (figureMatrix d ∅ e (Sum.elim t l) y).charpoly * (figureMatrix d ∅ e' (Sum.elim t l) y).charpoly := by
  obtain ⟨q, hq, -, b⟩ := h.left.cut.resolve_left fun o => (o (e' 0)).elim (h.ne · 0)
  have zero {i j} (p : 0 < ex d q i j) : figureMatrix d ∅ id (Sum.elim t l) y i j = 0 := mul_eq_zero_of_left (zero_dvd_iff.1 (z q hq ▸ dvd_mon (by simp) p)) _
  have key (M : Matrix (Fin (k + 1) ⊕ Fin (k' + 1)) (Fin (k + 1) ⊕ Fin (k' + 1)) B) (c : M.toBlocks₁₂ = 0 ∨ M.toBlocks₂₁ = 0) :
      M.charpoly = M.toBlocks₁₁.charpoly * M.toBlocks₂₂.charpoly := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]
    obtain c | c := c <;> simp [c]
  rw [← figureMatrix_empty, ← Matrix.charpoly_reindex (Equiv.ofBijective _ h.co).symm]
  exact key _ (b.imp (fun b => Matrix.ext fun i j => zero (b i (e' j) (by simp [h.ne]))) fun b => Matrix.ext fun j i => zero (b i (e' j) (by simp [h.ne])))

variable [IsScal p O] (sy : H = D.K.G ∨ H = D.F ∧ Symm d Q) (x : Tay E (PlainUniversalRing O D J n) R') (loc : IsLocalHom x.pt) (hx : plainSolutionIdeal O d H S ≤ x.ker)
  (sep : ∀ v ∈ S.primes, ¬ Wild v → ((atP x.prime).charpoly d (frob v)).Separable)
include sy loc hx sep

theorem lift (lev : D.IsLevel A.set S) (fr : FreeAcross d H S (.range e') x.prime) {f : R →ₐ[E.κ] R'} (o : Surjective f) {L} {l : J → R} {r j}
    (s : Pre E.Λ S d H L l r j) (z : ∀ q ∈ Z, Sum.elim L.t l q = 0) (eL : L.map f = x.sol.toLoc) (el : f ∘ l = x.sol.l)
    (er : ∀ g, (r g).map f = prt (.range e') 1 (x.sol.r g)) (ej : ∀ v, (j v).map f = prt (.range e') 1 (x.sol.j v).y) :
    ∃ y : Tay E (PlainUniversalRing O D J n) R, y.map f = x ∧ plainSolutionIdeal O d H S ≤ y.ker ∧ y.sol.toLoc = L ∧ y.sol.l = l ∧
      (∀ g, ∃ a, prt (.range e') 1 (y.sol.r g) = prt (.range e') a (r g)) ∧ ∀ v, ∃ a, prt (.range e') 1 (y.sol.j v).y = prt (.range e') a (j v) := by
  have (v : TamePrime D.K) : ∃ η : Fin (n + 1) → R, (v.1 ∉ S.primes → η = 0) ∧ r (tau v.1) = 1 + ∑ i, η i • (scaledMul d L.t l (r (frob v.1) - 1))^[i] 1 := by
    by_cases m : v.1 ∈ S.primes
    · refine (exists_chart h.left.ok (sep_of_map o ?_) (s.comm v)).imp fun _ e => ⟨absurd m, e⟩
      have z' (q) (m : q ∈ Z) : Sum.elim (f ∘ L.t) (f ∘ l) q = 0 := by rw [← Sum.comp_elim, comp_apply, z q m, map_zero]
      have := sep_jet x (sep v.1 m v.2)
      rw [Pl.charpoly, ← eL, ← el] at this
      rwa [TwistedMatrixFreeness.map_charpoly, show ⇑f.toRingHom = f from rfl, er, h.charpoly z', h.figureMatrix_prt_left, figureMatrix_prt_right_eq_smul, one_smul, ← h.charpoly z']
    · exact ⟨0, fun _ => rfl, by simpa using s.unr (tau v.1) ⟨_, mt S.mem_primes.2 m, (isTau_tau v.2).1.1.1⟩⟩
  choose η η0 ch using this
  have mp {y : Mat n R} {y'} (e : y.map f = prt (.range e') 1 y') : (prt (.range e') 1 y).map f = prt (.range e') 1 y' := by rw [map_partMatrix, e, partMatrix_partMatrix, map_one, mul_one]
  refine FreeAcross.lift ⟨h.left.ok, sy.imp_right (·.1)⟩ lev (RingHom.ker_isPrime x.pt)
    (fun a m => (FaithfulSMul.algebraMap_eq_zero_iff E.Λ E.κ).1 (by rw [← x.res, show x.f a = 0 from hx m, map_zero])) sep fr o x rfl hx
    (Q := ⟨⟨L, fun g => ⟨r g, 0⟩, η, fun v => ⟨j v, 0⟩⟩, l, r⟩) ⟨s.loc, s.junk, s.mul, s.cont, fun _ => rfl, s.unr, ch, η0, fun _ => rfl, s.frame, s.j_link⟩
    (fun i m j a b => ?_) (fun g => mp (er g)) (fun v => mp (ej v)) s.loc rfl (fun _ _ => rfl) eL el
  refine Matrix.ext fun u v => (dmul_apply_eq_sum u v).trans (Finset.sum_eq_zero fun w _ => ?_)
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩ ⟨rfl, -⟩
  exact h.split z i m j a b

theorem comp_eq (z : ∀ q ∈ Z, parameters₂ x.sol q = 0) {y : Tay E (PlainUniversalRingEmpty O D k) R'} (s' : IsPlainSolution 0 H E.Λ S y.sol) (l : (figureAux d Q e x.sol).toLoc = y.sol.toLoc)
    (r : ∀ g, (figureAux d Q e x.sol).r g = y.sol.r g) (j : ∀ v, ((figureAux d Q e x.sol).j v).y = (y.sol.j v).y) : x.comp (figureAlgHom O D d Q e) = y := by
  refine RealPair.sol_ext (RealPair.loc_comp loc _) (Eq.trans (b := figureAux d Q e x.sol) (h.left.map_eq x.f) ?_)
  have s : IsPlainSolution 0 H E.Λ S (figureAux d Q e x.sol) :=
    h.left.isPlainSolution_figure ((Std.jet_iff ⟨h.left.ok, sy.imp_right (·.1)⟩ x).1 hx) ((h.left.ok.units Pl.uP_mem').map x.f.toRingHom) z sy
  have u (v : TamePrime D.K) (m : v.1 ∈ S.primes) : (toMat (figureAux d Q e x.sol).t ((figureAux d Q e x.sol).r (frob v.1))).charpoly.Separable :=
    (sep_jet x (sep v.1 m v.2)).of_dvd ((h.left.charpoly_eq _).dvd.trans ⟨_, h.charpoly z _⟩)
  generalize figureAux d Q e x.sol = P, y.sol = P' at s s' u l r j
  refine Pl.ext (by rw [l]) (by rw [l]) (by rw [l]) (by rw [l]) (funext fun g => by rw [s.x, s'.x, r]) (funext fun v => ?_)
    (funext fun v => El.ext (j v) (by rw [s.j_e, s'.j_e])) (Subsingleton.elim _ _) (funext r)
  by_cases m : v.1 ∈ S.primes
  · have := (s.chart v).symm.trans ((r _).trans (s'.chart v))
    simp only [Pl.mul, ← r, ← l, Subsingleton.elim P'.l P.l] at this
    exact chart_inj isAssociativeExponents_zero (by convert u v m; ext; simp [scale]) this
  · rw [s.η_zero v m, s'.η_zero v m]
end Two
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
