import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RealTripod.LocalData
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function
open Form (tmul_assoc tmul_one one_tmul lowInv lowInv_mul)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} (S : D.K.Lev) {E : Scal O} (z : U₃ O D →ₐ[O] E.Λ)
  (o : Lo.TriangularComponentFamily D (2 * D.b) E.κ) (X : Set (WildPrime D.K)) (μ : WildPrime D.K → ℤ) (R : ArtinLocalAlgebra E.κ) {R' : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B]

@[ext] structure Pt where
  s : Fin 3 → R
  m : Mat 2 R
  jet : Tay E (U₃ O D) R
  nil : IsNilpotent s
  res : m.map R.r = 0
  sq : tmul s m m = 0
  pt : jet.pt = z
  mem : plainSolutionIdeal O (d₃ D) D.K.G S ≤ jet.ker
  loc : jet.sol.toLoc = loc z o s m
  l : jet.sol.l = par (un z) s ∘ .inr

structure Ok : Prop where
  sh : Shape μ z
  sm : SmoothAt (plainLocalToUniversal O D _ _) (plainLocalIdeal O D (d₃ D) D.K.G) (plainSolutionIdeal O (d₃ D) D.K.G S) (RingHom.ker z)
  wt : ∀ v ∈ X, μ v = 0
  off : ∀ v ∉ X, o v = 0
  isCocycle₄ : Coc z o

variable {S z o X μ R}
theorem std₃ : Std D (d₃ D) D.K.G := ⟨ok₃, .inl rfl⟩
theorem sq_of {s : Fin 3 → B} {m : Mat 2 B} (h : ∀ i j a b, m i j * m a b = 0) : tmul s m m = 0 := by ext; simp [tmul, mul_assoc, h]
theorem res_of {m : Mat 2 R} (h : ∀ i j a b, m i j * m a b = 0) : m.map R.r = 0 := by ext i j; simpa using congrArg R.r (h i j i j)

theorem lift_loc {J n H} [Fintype J] {d : Exp J n} (st : Std D d H) (x : Tay E (PlainUniversalRing O D J n) R') (lo : IsLocalHom x.pt)
    (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d H) (plainSolutionIdeal O d H S) (RingHom.ker x.pt)) (h : plainSolutionIdeal O d H S ≤ x.ker) {f : R →ₐ[E.κ] R'} (onto : Surjective f)
    {L l} (k : IsPlainLocalData d H E.Λ L l) (e : L.map f = x.sol.toLoc) (el : f ∘ l = x.sol.l) :
    ∃ y : Tay E _ R, plainSolutionIdeal O d H S ≤ y.ker ∧ y.map f = x ∧ y.sol.toLoc = L ∧ y.sol.l = l := by
  have co {R} (x : Tay E (PlainUniversalRing O D J n) R) (a) : x.f (plainLocalToUniversal O D J n (Ser.X O a)) = Sum.elim x.sol.toLoc.co x.sol.l a := by
    rw [plainLocalToUniversal, Ser.ev_X (by exact fun | .inl a => Pl.uP_mem' (.inl (.loc a)) | .inr a => Ser.X_mem _)]
    obtain a | a := a
    exacts [(Pl.co_map x.f (uP O D J n) (.inl (.loc a))).symm, rfl]
  have eq (a) : f (Sum.elim L.co l a) = x.f (plainLocalToUniversal O D J n (Ser.X O a)) := by rw [co, ← e, ← el]; cases a <;> simp [Rep.loc_co_map]
  have i := RealPair.loc_comp lo (plainLocalToUniversal O D J n)
  obtain ⟨u, ⟨pt, hu⟩, -⟩ := Tay.existsUnique (x.pt.comp (plainLocalToUniversal O D J n)) (fun a => by rw [← Lat.r_map f, eq]; exact x.res _) k.fg
  rw [← pt] at i
  obtain ⟨y, le, m, rfl⟩ := x.lift sm h onto ((st.jet_loc_iff u).2 (by simpa only [uQ, Rep.loc_map_of, hu, Sum.elim_inl, Sum.elim_inr, Rep.loc_of_co] using k))
    (RealPair.jet_ext i fun a => (congrArg f (hu a)).trans (eq a))
  have this (a) := (co y a).symm.trans (hu a)
  exact ⟨y, le, m, by rw [← Rep.loc_of_co y.sol.toLoc, ← Rep.loc_of_co L]; exact congrArg _ (funext fun a => this (.inl a)), funext fun a => this (.inr a)⟩

namespace Pt
variable (sh : Shape μ z) (x : Pt S z o R)

def map (f : R →ₐ[E.κ] R') : Pt S z o R' where
  s := f ∘ x.s
  m := x.m.map f
  jet := x.jet.map f
  nil := x.nil.map (f.compLeft _)
  res := (Matrix.ext fun _ _ => Lat.r_map f _).trans x.res
  sq := by simp [← map_tmul, x.sq]
  pt := x.pt
  mem := x.mem.trans (RealPair.ker_map _ f)
  loc := by rw [← map_loc, ← x.loc]; rfl
  l := funext fun a => (congrArg f (congrFun x.l a)).trans (map_par f _)

omit [IsScal p O] in
theorem mul : x.jet.sol.mul (d₃ D) = mu (un z) x.s := by rw [Pl.mul, x.loc, x.l]; rfl
omit [IsScal p O] in
theorem parameters_jet : parameters₂ x.jet.sol = par (un z) x.s := by rw [TripodSolutions.parameters₂, x.loc, x.l]; exact Sum.elim_comp_inl_inr (par (un z) x.s)

include sh
theorem isLocal : IsLocalHom x.jet.pt := x.pt.symm ▸ sh.loc
theorem isPlainSolution_tripod_jet : IsPlainSolution (d₃ D) D.K.G E.Λ S x.jet.sol := have := x.isLocal sh; (std₃.jet_iff _).1 x.mem
theorem parameters_jet_sIx (a) : TripodSolutions.parameters₂ x.jet.sol (sIx D a) = x.s a := by rw [x.parameters_jet, par_s sh]
theorem isAt (u : Upper x.m) : At S (d₃ D) z x.jet :=
  have : Flagged 1 x.jet.sol.toLoc := x.loc ▸ isFlaggedInOrder_of_upper sh (fun _ _ => rfl) injective_id u u
  ⟨x.pt, (fl_le_ker_iff _).2 ⟨x.mem, fun _ => False.elim, this⟩, fun _ _ _ => by rw [x.loc]; rfl⟩
end Pt

def skip (i : Fin 2) (m : Mat 2 B) : Mat 2 B := if i = 0 then !![0, 0, m 0 2; 0, 0, m 1 2; 0, 0, 0] else !![0, m 0 1, m 0 2; 0, 0, 0; 0, 0, 0]
def nl (i : Fin 2) (a : B) : Mat 2 B := if i = 0 then !![0, 0, 0; a, 0, 0; 0, 0, 0] else !![0, 0, 0; 0, 0, 0; 0, a, 0]
theorem skip_sq (s i) (m : Mat 2 B) : tmul s (skip i m) (skip i m) = 0 := by rw [skip, zero_three]; split <;> legs
theorem skip_upper (i) (m : Mat 2 B) : Upper (skip i m) := by rw [upper_iff, skip]; split <;> rfl
theorem upper_skip_submatrix (m : Mat 2 B) : Upper ((skip 0 m).submatrix ba ba) := upper_iff.2 (Matrix.eta_fin_three _)
theorem tmul_nl_self (s i) (a : B) : tmul s (nl i a) (nl i a) = 0 := by rw [nl, zero_three]; split <;> legs
theorem tmul_nl_skip_nl_and_upper_commutator (s i) (a : B) (m) : tmul s (nl i a) (tmul s (skip i m) (nl i a)) = 0 ∧ Upper (tmul s (nl i a) (skip i m) - tmul s (skip i m) (nl i a)) := by
  rw [nl, skip, zero_three, upper_iff]; split <;> simp [Form.tmul_eq, funext_iff, Fin.forall_fin_succ]
theorem nil_single (i) {a} (nil : IsNilpotent a) : IsNilpotent (Pi.single i a : Fin 3 → B) :=
  let ⟨k, e⟩ := nil; ⟨k + 1, by ext; simp only [Pi.pow_apply, Pi.single_apply]; split <;> simp [pow_succ, e]⟩
theorem low_single (s i) (a r : B) : low (Pi.single i.castSucc (a * r)) = (1 : B) • 1 + a • nl i r ∧
    lowInv s (Pi.single i.castSucc (a * r)) = (1 : B) • 1 - a • nl i r := by
  rw [Matrix.one_fin_three]; fin_cases i <;> simp [low, lowInv, nl]

theorem exists_swap (s : Fin 3 → B) (m : Mat 2 B) {r} (e : r = s 0 * s 1 * m 0 2 * m 1 2) : ∃ N, tmul s N N = 0 ∧ (∀ a, tmul s N (dg a) = tmul s (dg a) N) ∧
    tmul s N (skip 0 m) = tmul s (skip 0 m) N ∧ ∀ M : Mat 2 B, M 1 0 = 0 → M 2 0 = 0 → M 2 1 = 0 → ∀ a b, b ≤ a →
      tmul s (r • 1 - (1 : B) • N) (tmul s M (r • 1 + (1 : B) • N)) (ba a) (ba b) = r ^ 2 * M a b := by
  refine ⟨!![r, -(s 0 * m 0 2 ^ 2), 0; s 1 * m 1 2 ^ 2, -r, 0; 0, 0, 0], by rw [zero_three, e]; legs, fun a => by rw [dg]; legs,
    by rw [skip, if_pos rfl, e]; legs, fun M a b c => ?_⟩
  rw [M.eta_fin_three, a, b, c, Matrix.one_fin_three]
  simp only [one_smul, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, Matrix.of_add_of, Matrix.of_sub_of, Matrix.cons_add_cons, Matrix.cons_sub_cons,
    Matrix.empty_add_empty, Matrix.empty_sub_empty, Form.tmul_eq]
  simp [Fin.forall_fin_succ, ba]
  rw [e]; and_intros <;> ring

namespace Ok
variable (h : Ok S z o X μ) (x : Pt S z o R) {n : Fin 3 → R}
include h
theorem isPlLoc [Algebra E.κ B] [Algebra E.Λ B] [IsScalarTower E.Λ E.κ B] {s} {m : Mat 2 B} (sq : tmul s m m = 0) :
    IsPlainLocalData (d₃ D) D.K.G E.Λ (loc z o s m) (par (un z) s ∘ .inr) :=
  have := h.sh.loc; h.isCocycle₄.isPlLoc h.sh h.wt h.off ((std₃.plainSolutionIdeal_le z).1 h.sm.mem) sq

theorem exists_act (n) : ∃ y : Pt S z o R, IsNilpotent n → y.s = x.s ∧ y.m = cj x.s n x.m ∧ y.jet.sol = turn z X x.s n x.jet.sol := by
  by_cases nil : IsNilpotent n; swap; exact ⟨x, (absurd · nil)⟩
  have k := x.isPlainSolution_tripod_jet h.sh
  have sq : tmul x.s (cj x.s n x.m) (cj x.s n x.m) = 0 := by
    simp only [cj, tmul_assoc]; rw [← tmul_assoc _ (low n), mul_lowInv, one_tmul, ← tmul_assoc _ x.m, x.sq, zero_tmul, tmul_zero]
  have e : (turn z X x.s n x.jet.sol).toLoc = loc z o x.s (cj x.s n x.m) := by simp only [turn, x.loc, loc, cm_conj h.sh h.wt h.off]
  have l := h.isPlLoc sq
  rw [← e, ← x.l] at l
  have pl : IsPlainSolution (d₃ D) D.K.G E.Λ S (turn z X x.s n x.jet.sol) := by
    have m := x.mul
    generalize x.jet.sol = P at k l m
    refine ⟨l, k.junk, k.mul, k.cont, k.x, k.unr, k.chart, k.η_zero, fun _ => rfl, fun v g => ?_, fun v c => ?_⟩
    · have i : mu (un z) x.s (fr z X x.s n v) (rf z X x.s n v) = 1 := by rw [fr, rf, mu_sw_sw, mul_lowInv, oneTensorSwitch_one]
      have f := k.frame v g
      simp only [turn, ← m, Pl.mul] at i f ⊢
      rw [ok₃.assoc, ← ok₃.assoc (x := fr z X x.s n v), i, ok₃.one_mul, ← ok₃.assoc, f, ok₃.assoc]
    · rw [carry, base_eq_of_carry c, if_pos rfl, star_of_mem (one_mem _), show (turn z X x.s n P).r 1 = 1 from k.junk 1 (.inr (.inl rfl))]
      exact ok₃.one_mul.symm
  have lo := h.sh.loc
  obtain ⟨y, ⟨pt, sol⟩, -⟩ := std₃.exists_jet z pl (by
    rw [map_turn, show R.r ∘ n = R.r ∘ (0 : Fin 3 → R) from ((nil.map (R.r.compLeft _)).eq_zero).trans (map_zero (R.r.compLeft _)).symm, ← map_turn, turn_zero k.c_e k.j_e]
    exact congrArg (u₃ O D).map (funext fun a => (x.jet.res a).trans (by rw [x.pt]; rfl) : R.r ∘ x.jet.f = algebraMap _ _ ∘ z))
  rw [← pt] at lo
  exact ⟨⟨x.s, _, y, x.nil, by simp [cj, map_tmul, x.res], sq, pt, (std₃.jet_iff y).2 (sol ▸ pl), sol ▸ e, by rw [sol]; exact x.l⟩, fun _ => ⟨rfl, rfl, sol⟩⟩

def act (n : Fin 3 → R) (x : Pt S z o R) : Pt S z o R := (h.exists_act x n).choose
theorem act_eq (nil : IsNilpotent n) : (h.act n x).s = x.s ∧ (h.act n x).m = cj x.s n x.m ∧ (h.act n x).jet.sol = turn z X x.s n x.jet.sol :=
  (h.exists_act x n).choose_spec nil

def fam (i : Fin 2) (u : Upper x.m) (e : x.m i.castSucc i.succ = 0) : Fam (d₃ D) x.jet (Fin 3 ⊕ Fin 3 × Fin 3) where
  L := loc z o (.X ∘ .inl) (skip i (.of fun a b => .X (.inr (a, b))))
  l := par (un z) (.X ∘ .inl) ∘ .inr
  f := MvPolynomial.aeval (Form.pack x.s x.m)
  nil a := by rw [MvPolynomial.aeval_X]; obtain a | a := a; exacts [x.nil.map (Pi.evalRingHom _ a), Form.nil_of_r (congrFun₂ x.res a.1 a.2)]
  loc := h.isPlLoc (skip_sq ..)
  flag := isFlaggedInOrder_of_upper h.sh (fun _ _ => rfl) injective_id (skip_upper i _) (skip_upper i _)
  map := by
    rw [map_loc, x.loc]; refine congrArg₂ _ (funext fun _ => MvPolynomial.aeval_X ..) (.trans ?_ (upper_iff.1 u).symm)
    rw [Matrix.eta_fin_three (.map _ _)]; fin_cases i <;> simpa [skip, Form.pack] using e.symm
  map_l := by rw [x.l]; ext; simp [map_par, comp_def, Form.pack]

theorem exists_fam (i : Fin 2) (u : Upper x.m) (e : x.m i.castSucc i.succ = 0) : ∃ (F : Fam (d₃ D) x.jet (Fin 3 ⊕ Fin 3 × Fin 3)) (s : _) (m : _),
    F.L = loc z o s (skip i m) ∧ F.l = par (un z) s ∘ .inr ∧ (∀ a, s a ≠ 0) ∧ ∀ a b, m a b ≠ 0 :=
  ⟨h.fam x i u e, .X ∘ .inl, .of fun a b => .X (.inr (a, b)), by rw [fam], by rw [fam], by simp, by simp⟩

theorem turns {i : Fin 2} {a} (nil : IsNilpotent a) (u : Upper x.m) (e : x.m i.castSucc i.succ = 0) :
    Turns (d₃ D) x.jet (h.act (Pi.single i.castSucc a) x).jet := by
  have this (v) : ∃ r : ℕ, mask X (Pi.single i.castSucc a) v = Pi.single i.castSucc (a * r) ∧ (μ v = 0 ∨ i = 0 ∨ r = 0) := by
    by_cases m : v ∈ X
    · exact ⟨1, by simp [mask, m], .inl (h.wt v m)⟩
    refine ⟨if v ∈ DistinguishedWildPrimes D ∧ i = 0 then 1 else 0, ?_⟩
    fin_cases i <;> simp [mask, m, funext_iff, Fin.forall_fin_succ]
  choose r mk c using this
  have comm {B : Type} [CommRing B] [Algebra E.κ B] (s v) (g : D.K.G) :
      tmul s (dg (ep E B g (μ v))) (nl i (r v)) = tmul s (nl i (r v)) (dg (ep E B g (μ v))) := by
    obtain c | c | c := c v
    · rw [c, dg_ep_zero, one_tmul, tmul_one]
    all_goals simp [c, nl, dg, Form.tmul_eq]
  have key {B : Type} [CommRing B] [Algebra E.κ B] (s) (m : Mat 2 B) {L l} (eL : L = loc z o s (skip i m)) (el : l = par (un z) s ∘ .inr) (v : WildPrime D.K) :
      letI N : Mat _ B := oneTensorSwitch (un z) (up v.1) (nl i (r v)) (-nl i (r v : B)); letI M := scaledMul (d₃ D) L.t l
      M N N = 0 ∧ ∀ g, M N (M (L.c v g).y N) = 0 ∧ ∀ j k, Out (up v.1) j k ∨ j = k → M N (L.c v g).y j k = M (L.c v g).y N j k := by
    subst eL el; dsimp only [loc]; rw [← mu]
    refine ⟨by rw [mu_sw_sw]; simp [neg_tmul, tmul_neg, tmul_nl_self, oneTensorSwitch], fun g => ⟨eq_of_forall_bl_eq (un z) (up v.1) fun j k => ?_, fun j k l => ?_⟩⟩
    · rw [bl_mu_sw_left, bl_mu_sw_right, bl_cm_eq_smul_add_smul h.sh, map_zero]
      cases up v.1 <;> simp [neg_tmul, tmul_neg, tmul_assoc, tmul_add, add_tmul, tmul_smul, smul_tmul, comm, (tmul_nl_skip_nl_and_upper_commutator ..).1,
        ← tmul_assoc s (nl i (r v)) (nl i (r v)), tmul_nl_self]
    rw [← sub_eq_zero, ← Matrix.sub_apply]
    refine of_upper (u := un z) (fun j k a b l => ?_) j k l
    rw [bl_sw_commutator]; simp [bl_cm_eq_smul_add_smul h.sh, tmul_add, add_tmul, tmul_smul, smul_tmul, comm, sub_eq_zero.1 ((tmul_nl_skip_nl_and_upper_commutator s i (r v) m).2 a b l)]
  obtain ⟨F, s, m, eL, el, -⟩ := h.exists_fam x i u e
  have k := key s m eL el
  refine ⟨_, inferInstance, F, fun v => oneTensorSwitch (un z) (up v.1) (nl i (r v)) (-nl i (r v : MvPolynomial _ E.κ)), a, nil, (Pt.pt _).trans x.pt.symm, ?_, k⟩
  generalize F.f = f
  have (k : ℕ) : (nl i (k : MvPolynomial _ E.κ)).map f = nl i (k : R) := by rw [Matrix.eta_fin_three (.map _ _), nl, nl]; split <;> simp
  rw [(h.act_eq x (nil_single _ nil)).2.2]
  simp only [turn, reframe, x.mul, fr, rf, mk, map_oneTensorSwitch, Matrix.map_neg f (map_neg f), this, low_single x.s, ← smul_one_add_smul_sw, ← smul_one_sub_smul_sw]
  simp only [one_smul]

theorem swaps (u : Upper x.m) (e : x.m 0 1 = 0) : Swaps (d₃ D) (swapFirstTwoBlocks D) x.jet := by
  have key {B : Type} [CommRing B] [Algebra E.κ B] (s : Fin 3 → B) (m : Mat 2 B) {r} (e : r = s 0 * s 1 * m 0 2 * m 1 2)
      {L l} (eL : L = loc z o s (skip 0 m)) (el : l = par (un z) s ∘ .inr) (v : WildPrime D.K) : letI M := scaledMul (d₃ D) L.t l;
      ∃ N, M N N = 0 ∧ (∀ g, M N (L.c v g).y = M (L.c v g).y N) ∧ ∀ y ∈ tri _ B (up v.1),
        letI y' := (M (r • 1 - N) (M y (r • 1 + N))).submatrix (swapFirstTwoBlocks D) (swapFirstTwoBlocks D); y' ∈ tri _ B (up v.1) ∧ ∀ i, y' i i = r ^ 2 * y i i := by
    subst eL el; dsimp only [loc]; rw [← mu]
    obtain ⟨N, sq, c, c', k⟩ := exists_swap s m e
    refine ⟨oneTensorSwitch (un z) (up v.1) N (-N), by rw [mu_sw_sw]; simp [neg_tmul, tmul_neg, sq, oneTensorSwitch], fun g => sub_eq_zero.1 (eq_of_forall_bl_eq (un z) (up v.1) fun i j => ?_), fun y t => ?_⟩
    · rw [bl_sw_commutator]; simp [bl_cm_eq_smul_add_smul h.sh, tmul_add, add_tmul, tmul_smul, smul_tmul, c, c']
    · have := swap_tri (u := un z) k t
      rwa [← smul_one_add_smul_sw, ← smul_one_sub_smul_sw, one_smul] at this
  obtain ⟨F, s, m, eL, el, hs, hm⟩ := h.exists_fam x 0 u e
  obtain ⟨r, er⟩ : ∃ r, r = s 0 * s 1 * m 0 2 * m 1 2 := ⟨_, rfl⟩
  choose N k using key s m er eL el
  refine ⟨_, inferInstance, F, N, r, ?_, by simp [er, hs, hm], fun q => ?_, k⟩ <;> rw [eL]
  · exact isFlaggedInOrder_of_upper h.sh swapFirstTwoBlocks_vx (by decide) (skip_upper 0 m) (upper_skip_submatrix m)
  rw [el, loc, Sum.elim_comp_inl_inr, par]
  exact mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.2 fun a _ => by split <;> simp [hs])

def tripod {G G₂} (r : IsRatio S z G G₂) : Tripod E.κ where
  X := Pt S z o
  map f x := x.map f
  map_id _ := rfl
  map_map _ _ _ := rfl
  s := Pt.s
  m := Pt.m
  s_map _ _ := rfl
  m_map _ _ := rfl
  lift f onto a b x nil sq ea eb := by
    replace sq := Form.ent_sq.1 sq
    obtain ⟨y, mem, e, lo, l⟩ := lift_loc std₃ x.jet (x.isLocal h.sh) (x.pt.symm ▸ h.sm) x.mem onto (h.isPlLoc (sq_of (s := a) sq))
      (by rw [map_loc, ea, eb, x.loc]) (by rw [x.l, ← ea]; exact funext fun _ => map_par f _)
    exact ⟨⟨a, b, y, nil, res_of sq, sq_of sq, (congrArg Tay.pt e).trans x.pt, mem, lo, l⟩, rfl, rfl, Pt.ext ea eb e⟩
  act := h.act
  act_zero x := by
    refine Pt.ext ?_ ?_ (RealPair.sol_ext (Pt.isLocal h.sh _) ?_) <;>
      simp only [h.act_eq x .zero, cj, low_zero, lowInv_zero, tmul_one, one_tmul, turn_zero (x.isPlainSolution_tripod_jet h.sh).c_e (x.isPlainSolution_tripod_jet h.sh).j_e]
  act_act {R} a b c x na nb e := by
    have nc : IsNilpotent c := by
      have k {a : Fin 3 → R} (n : IsNilpotent a) : R.r ∘ a = 0 := (n.map (R.r.compLeft _)).eq_zero
      have := congrArg (Matrix.map · R.r) e.symm
      simp only [map_tmul, map_low, k na, k nb, low_zero, one_tmul] at this
      have this (i) : IsNilpotent (c i) := Form.nil_of_r (by fin_cases i; exacts [congrFun₂ this 1 0, congrFun₂ this 2 1, congrFun₂ this 2 0])
      choose k e using this
      exact ⟨Finset.univ.sup k, funext fun i => pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (e i)⟩
    refine Pt.ext ?_ ?_ (RealPair.sol_ext (Pt.isLocal h.sh _) ?_) <;>
      simp only [h.act_eq _ na, h.act_eq _ nb, h.act_eq _ nc, turn_turn e, cj, ← e, ← lowInv_lowInv e, tmul_assoc]
  map_act f n x nil := by
    have k := h.act_eq (n := f ∘ n) (x.map f) (nil.map (f.compLeft _))
    refine .symm (Pt.ext (k.1.trans ?_) (k.2.1.trans ?_) (RealPair.sol_ext (Pt.isLocal h.sh _) (k.2.2.trans ?_))) <;>
      simp only [Pt.map, RealPair.sol_map, h.act_eq x nil, map_turn, cj, map_tmul, map_low, map_lowInv]
  s_act n x nil := (h.act_eq x nil).1
  m_act n x nil := by rw [(h.act_eq x nil).2.1, cj, ← tmul_assoc, mul_lowInv, one_tmul]
  G R x := G R x.jet
  nat f x u := r.nat f _ (x.isAt h.sh u)
  flag R x i a nil u e := by
    refine r.turn _ _ (x.isAt h.sh u) (Pt.isAt h.sh _ ?_) (h.turns x nil u e)
    rw [(h.act_eq x (nil_single _ nil)).2.1, upper_iff.1 u, upper_iff]
    revert e; fin_cases i <;> simp +contextual [cj, lowInv, low, Form.tmul_eq]
  good R x u := Or.rec (fun e => r.a _ (x.isAt h.sh u) ((x.parameters_jet_sIx h.sh 0).trans e))
    fun e => r.b _ (x.isAt h.sh u) ((x.parameters_jet_sIx h.sh 1).trans e.1) (h.swaps x u e.2)
end Ok

end ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
