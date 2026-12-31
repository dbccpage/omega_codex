import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.LocalData
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.ComplementarySummands
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.GenericSummand
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.GeneralClosedPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.TripodDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RootAndOrigins
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open Lo (TriangularComponentFamily ys flag par)
open scoped Classical Matrix ArtinAllFields.EF.LocalAtP.Lo
variable {p n k k' : ℕ} [Fact p.Prime] {O B J : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  {e : Fin (k + 1) → Fin (n₃ D + 1)} {e' : Fin (k' + 1) → Fin (n₃ D + 1)} {τ : Fin (n₃ D) ⊕ Fin 3 → B} {y : TriangularComponentFamily D (2 * D.b) B} {P : Pl D (Fin 3) (n₃ D) B}

theorem plainLocalToUniversal_X (c) : plainLocalToUniversal O D J n (Ser.X O c) = Sum.elim (uP O D J n).toLoc.co (uP O D J n).l c := by
  rw [plainLocalToUniversal, Ser.ev_X]
  exact Sum.forall.2 ⟨fun a => Pl.uP_mem' (.inl (.loc a)), fun a => Pl.uP_mem' (.inr (.inl a))⟩
theorem map_plainLocalToUniversal : (uQ O D J n).map (plainLocalToUniversal O D J n) = (uP O D J n).toLoc := loc_of_X fun _ => plainLocalToUniversal_X _
theorem loc_plainLocalToUniversal [Algebra O B] (f : PlainUniversalRing O D J n →ₐ[O] B) : (uQ O D J n).map (f.comp (plainLocalToUniversal O D J n)) = ((uP O D J n).map f).toLoc := by rw [Lo.map_comp, map_plainLocalToUniversal]; rfl

variable (O D) in
abbrev tp : L₃ O D →ₐ[O] U₃ O D := plainLocalToUniversal O D (Fin 3) (n₃ D)
variable (O S) in
@[irreducible] def TripleSolutionIdeal : Ideal (U₃ O D) := plainSolutionIdeal O (d₃ D) D.F S ⊔ (I₃ O D).map (tp O D)

theorem tp_pr_eq_prm (q) : tp O D (pr O D q) = parameters₂ (u₃ O D) q := by rw [pr, plainLocalToUniversal_X]; cases q <;> rfl
theorem tripleSolutionIdeal_le_iff {K} : TripleSolutionIdeal O S ≤ K ↔ plainSolutionIdeal O (d₃ D) D.F S ≤ K ∧ I₃ O D ≤ K.comap (tp O D) := by rw [TripleSolutionIdeal, sup_le_iff, Ideal.map_le_iff_le_comap]
theorem noeth [Fintype J] {d : Exp J n} (s : Std D d D.F) {K} (l : plainSolutionIdeal O d D.F S ≤ K) : IsNoetherianRing (_ ⧸ K) :=
  FlaggedLoci.noeth l (have := s.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S); inferInstance)

variable (e y) in
def tripleBlockSubmatrix : TriangularComponentFamily D k B := fun v g => (bd3 (y v g)).submatrix e e
theorem tripleBlockSubmatrix_vx (a) : tripleBlockSubmatrix (vx D a) y = y := by ext; simp [tripleBlockSubmatrix]
theorem ab_emb (s i) : ab D (Lo.emb s i) = vx D (cond s 1 0) i := Fin.ext (by cases s <;> simp [Lo.emb_val])
theorem tripleBlockSubmatrix_ab : tripleBlockSubmatrix (ab D) y = Lo.bdY fun _ => y := funext₂ fun v g => Lo.ext_emb fun s i s' k => by cases s <;> cases s' <;> simp [tripleBlockSubmatrix, Lo.bdY, ab_emb]

theorem fig_toLoc_eq_flag_of_trip (h : P.toLoc = tripleLocalData (parameters₂ P) y) : (figureAux (d₃ D) (Q₂ D) e P).toLoc = flag (figureParam (d₃ D) (Q₂ D) e (parameters₂ P)) (tripleBlockSubmatrix e (sc (parameters₂ P) y)) := by
  simp only [figureAux, Pl.push, h]
  exact Loc.ext rfl (funext₃ fun v g i => by simp [flag, tripleLocalData, tripleBlockSubmatrix, bd3_sc_apply, mon₂]) rfl (funext₂ fun v g => El.ext (Matrix.ext fun i k => (bd3_sc_apply v g _ _).symm) rfl)

def Whole (I : Set (Fin (n₃ D + 1))) : Prop := ∀ a i k, vx D a i ∈ I → vx D a k ∈ I

theorem single_zero [Fintype J] {d : Exp J n} {P : Pl D J n B} {i m k} (q) (z : parameters₂ P q = 0) (h : ex d q i k < ex d q i m + ex d q m k) :
    P.mul d (.single i m 1) (.single m k 1) = 0 := by
  have : scaledStructureConst d P.t P.l i m k = 0 := by rw [scaledStructureConst_eq]; exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [← parameters₂, z, zero_pow (by omega)])
  ext a b
  refine (dmul_apply_eq_sum a b).trans (Fintype.sum_eq_zero _ fun c => ?_)
  simp only [Matrix.single_apply]; split_ifs <;> simp_all

theorem ex_s (a b c i k) : ex (d₃ D) (sIx D a) (vx D b i) (vx D c k) = if (if a = 0 then c = a ∧ b ≠ a else b = a ∧ c ≠ a) then 1 else 0 := by
  have h (b i) : ((vx D b i).1 ≤ 2 * D.b ↔ b = 0) ∧ ((swapFirstTwoBlocks D (vx D b i)).1 ≤ 2 * D.b ↔ b = 1) ∧ ((vx D b i).1 ≤ 4 * D.b + 1 ↔ b ≠ 2) := by
    have v : (vx D b i).1 = b.1 * (2 * D.b + 1) + i := rfl
    rw [swapFirstTwoBlocks_val]
    obtain e | e | e : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by omega
    all_goals rw [e] at v; split_ifs <;> omega
  have h1 := h b i
  have h2 := h c k
  fin_cases a <;> refine if_congr ?_ rfl rfl <;> simp only [← not_le, h1, h2] <;> simp [and_comm]

theorem Whole.splits {I} (h : Whole (D := D) I) (s : ∀ a, parameters₂ P (sIx D a) = 0) : P.Splits (d₃ D) I := all_vx₂ fun b i a m => forall_of_forall_vx fun c k same ne => by
  have n1 : b ≠ a := by rintro rfl; exact ne ⟨h _ _ _, h _ _ _⟩
  have n2 : c ≠ a := by rintro rfl; exact ne (same.trans ⟨h _ _ _, h _ _ _⟩)
  refine single_zero _ (s a) ?_
  simp only [ex_s]; grind

variable (e e') in
structure Pair (σ : Fin k → Fin (n₃ D)) : Prop where
  figureAux : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) e
  isFig' : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) e'
  card : k + k' + 1 = 6 * D.b + 2
  sep : ∀ a i m j j', e j = vx D a i → e' j' = vx D a m → False
  leg : ∃ a, ∀ i, vx D a i ∈ Set.range e
  inj : Injective σ
  t : ∀ {R : Type} [CommRing R] (τ : _ → R), (∀ a, τ (sIx D a) = 0) → ∀ j, figureParam (d₃ D) (Q₂ D) e τ j = τ (.inl (σ j))

variable {σ : Fin k → Fin (n₃ D)}

theorem Pair.bij (h : Pair e e' σ) : Bijective (Sum.elim e e') := (Fintype.bijective_iff_injective_and_card _).2
  ⟨h.figureAux.inj.sumElim h.isFig'.inj fun j j' q => forall_of_forall_vx (Φ := (e j ≠ ·)) (fun a i x => h.sep a i i j j' x (q ▸ x)) _ rfl, by have := h.card; simp [n₃]; omega⟩
theorem Pair.whole (h : Pair e e' σ) : Whole (.range e') := fun a i m ⟨j', x⟩ => by
  obtain ⟨j | j, q⟩ := h.bij.2 (vx D a m)
  exacts [(h.sep a m i j j' q x).elim, ⟨j, q⟩]
theorem Pair.split (h : Pair e e' σ) : SplitAt e (tripleLocalData τ y) := fun v g j => forall_of_forall_vx fun b m n => by
  obtain ⟨⟨a, i⟩, (x : vx D a i = _)⟩ := (legs D).surjective (e j)
  obtain ⟨j' | j', q⟩ := h.bij.2 (vx D b m)
  · exact (n ⟨j', q⟩).elim
  have ne : a ≠ b := by rintro rfl; exact h.sep a i m j j' x.symm q
  simp [tripleLocalData, flag, ← x, ne, ne.symm]

theorem Pair.loc_eq (h : Pair e e' σ) (u : ∀ q ∉ Q₂ D, IsUnit (parameters₂ P q)) (sp : SplitAt e P.toLoc) (z : ∀ v g, (P.c v g).e = 0) {t t'}
    (a : (TripodSolutions.figureAux (d₃ D) (Q₂ D) e P).toLoc = flag t (tripleBlockSubmatrix e (sc (parameters₂ P) y))) (b : (TripodSolutions.figureAux (d₃ D) (Q₂ D) e' P).toLoc = flag t' (tripleBlockSubmatrix e' (sc (parameters₂ P) y))) :
    P.toLoc = tripleLocalData (parameters₂ P) y := by
  have key {k} {e : Fin (k + 1) → _} {t} (a : (TripodSolutions.figureAux (d₃ D) (Q₂ D) e P).toLoc = flag t (tripleBlockSubmatrix e (sc (parameters₂ P) y))) (v g i) :
      P.δ v g (e i) = bd3 (y v g) (e i) (e i) ∧ ∀ j, (P.c v g).y (e i) (e j) = bd3 (y v g) (e i) (e j) := by
    refine ⟨by simpa [TripodSolutions.figureAux, Pl.push, flag, tripleBlockSubmatrix, bd3_sc_apply, mon₂] using congrArg (·.δ v g i) a, fun j => ?_⟩
    have c := congrArg (fun P => (P.c v g).y i j) a
    have u : IsUnit (mon (d₃ D) (Q₂ D)ᶜ (parameters₂ P) (e i) (e j)) := by rw [mon₂]; exact ((u _ (·.1 rfl)).pow _).mul ((u _ (·.2 rfl)).pow _)
    exact u.mul_left_cancel (c.trans (bd3_sc_apply v g _ _))
  have no (j : Fin (k' + 1)) : e' j ∉ Set.range e := fun ⟨i, x⟩ => nomatch h.bij.1 (a₁ := .inl i) (a₂ := .inr j) x
  refine Loc.ext (congrArg (·.w) a :) (funext₃ fun v g => h.bij.2.forall.2 (Sum.forall.2 ⟨(key a v g · |>.1), (key b v g · |>.1)⟩)) rfl
    (funext₂ fun v g => El.ext (Matrix.ext (h.bij.2.forall₂.2 ?_)) (z v g))
  rintro (i | i) (j | j)
  exacts [(key a v g i).2 j, (sp v g i _ (no j)).1.trans (h.split v g i _ (no j)).1.symm, (sp v g j _ (no i)).2.trans (h.split v g j _ (no i)).2.symm, (key b v g i).2 j]

theorem pair_ab : Pair (ab D) (vx D 2) (Fin.castLE (by unfold n₃; omega)) := by
  refine ⟨isFigure_ab ⟨_, rfl⟩ s_sub, isFigure_vx ⟨_, rfl⟩ s_sub, by omega, fun a i m j j' => by fin_cases a <;> simp [Fin.ext_iff] <;> omega,
    ⟨0, fun i => ⟨_, ab_emb false i⟩⟩, Fin.castLE_injective _, fun τ s j => (figureParam_ab τ (j' := Fin.castLE (by unfold n₃; omega) j) rfl).trans ?_⟩
  split_ifs with h
  · rw [show Sum.inl (Fin.castLE _ j) = sIx D 0 from congrArg _ (Fin.ext h), s, zero_mul]
  · rw [mul_one]

theorem exists_pair_vx {a} (h : a = 0 ∨ a = 2) : ∃ (e' : Fin (2 * D.b + 2 * D.b + 1 + 1) → _) (σ : _), Pair (vx D a) e' σ ∧ ∀ j b, .inl (σ j) ≠ sIx D b := by
  obtain ⟨e', f, s⟩ : ∃ e' : Fin (2 * D.b + 2 * D.b + 1 + 1) → _, IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) e' ∧ ∀ b i m j j', vx D a j = vx D b i → e' j' = vx D b m → False := by
    obtain rfl | rfl := h
    · exact ⟨_, isFigure_bc ⟨_, rfl⟩ s_sub, fun b i m j j' x => by rw [← (tripodIndex_inj.1 x).1]; simp [Fin.ext_iff]; omega⟩
    · exact ⟨_, pair_ab.figureAux, fun b i m j j' x y => pair_ab.sep b m i j' j y x⟩
  exact ⟨e', fun j => ⟨vx D a j.castSucc, by obtain rfl | rfl := h <;> simp [n₃] <;> omega⟩, ⟨isFigure_vx ⟨_, rfl⟩ s_sub, f, by omega, s, ⟨a, fun i => ⟨i, rfl⟩⟩,
    fun i j => by simp [Fin.ext_iff], fun τ _ j => figureParam_vx τ rfl⟩, fun j b => by obtain rfl | rfl := h <;> fin_cases b <;> simp [sIx] <;> omega⟩

variable [Algebra O B] {f : U₃ O D →ₐ[O] B}

theorem prm_map_eq_comp_tp (f : U₃ O D →ₐ[O] B) : parameters₂ ((u₃ O D).map f) = f.comp (tp O D) ∘ pr O D := funext fun q => by rw [comp, AlgHom.comp_apply, tp_pr_eq_prm]; cases q <;> rfl
theorem exists_isTripleLocalPoint_of_le_ker (l : TripleSolutionIdeal O S ≤ RingHom.ker f) : conditionLocalIdeal₂ O _ (c₁ D) ≤ RingHom.ker ((f.comp (tp O D)).comp (kap O D)) ∧ ∃ τ y, IsTripleLocalPoint τ y (f.comp (tp O D)) :=
  ((I₃_le (f := f.comp (tp O D))).1 (tripleSolutionIdeal_le_iff.1 l).2).2
theorem IsTripleLocalPoint.leg_eq (h : IsTripleLocalPoint τ y (f.comp (tp O D))) {Z} (F : IsFigure (d₃ D) (Q₂ D) Z e) :
    ((uP O D Empty k).map (f.comp (leg O D e))).toLoc = flag (figureParam (d₃ D) (Q₂ D) e τ) (tripleBlockSubmatrix e (sc τ y)) := by
  obtain rfl := (prm_map_eq_comp_tp f).trans h.comp_parameters_eq
  rw [F.map_eq, fig_toLoc_eq_flag_of_trip ((loc_plainLocalToUniversal f).symm.trans h.loc)]

variable (A S) in
structure Fine (𝔮 : Ideal (U₃ O D)) : Prop where
  lev : D.IsLevel A.set S
  mem : TripleSolutionIdeal O S ≤ 𝔮
  big : IsBig (d₃ D) A 𝔮
  ne : ∀ q ∉ Q₂ D, parameters₂ (u₃ O D) q ∉ 𝔮
  smooth : SmoothAt (tp O D) (plainLocalIdeal O D (d₃ D) D.F) (plainSolutionIdeal O (d₃ D) D.F S) 𝔮
  free : ∀ I, Whole I → FreeAcross (d₃ D) D.F S I 𝔮

variable {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem Pair.exists_unscaled_components (h : Pair e e' σ) {τ₀ : _ → R} {y₀ Y t} (s : ∀ a, τ₀ (sIx D a) = 0) (ne : ∀ q ∉ Q₂ D, R.r (τ₀ q) ≠ 0) (z : ∀ j a, .inl (σ j) = sIx D a → t j = 0)
    (r : (flag t (tripleBlockSubmatrix e Y)).map R.r = (flag (figureParam (d₃ D) (Q₂ D) e τ₀) (tripleBlockSubmatrix e (sc τ₀ y₀))).map R.r) : ∃ τ y, (∀ a, τ (sIx D a) = 0) ∧ (∀ q ∉ Q₂ D, IsUnit (τ q)) ∧
      t = figureParam (d₃ D) (Q₂ D) e τ ∧ sc τ y = Y ∧ R.r ∘ τ = R.r ∘ τ₀ ∧ mapY R.r y = mapY R.r y₀ := by
  obtain ⟨τ, hit, off⟩ : ∃ τ : Fin (n₃ D) ⊕ Fin 3 → R, (∀ j, τ (.inl (σ j)) = t j) ∧ ∀ q, (∃ j, .inl (σ j) = q) ∨ τ q = τ₀ q :=
    ⟨extend (.inl ∘ σ) t τ₀, (Sum.inl_injective.comp h.inj).extend_apply t τ₀, fun q => (em _).imp_right (extend_apply' _ _ _)⟩
  have s' (a : Fin 3) : τ (sIx D a) = 0 := (off _).elim (fun ⟨j, x⟩ => (congrArg τ x.symm).trans ((hit j).trans (z j a x))) (·.trans (s a))
  have rτ (q : Fin (n₃ D) ⊕ Fin 3) : R.r (τ q) = R.r (τ₀ q) := by
    obtain ⟨j, rfl⟩ | x := off q
    · rw [hit, ← h.t τ₀ s]; exact (congrArg (·.t j) r :)
    · rw [x]
  have u (q) (n : q ∉ Q₂ D) : IsUnit (τ q) := Lat.unit_iff_r.2 ((rτ q).trans_ne (ne q n))
  have um : ∀ i k, IsUnit (mu τ i k) := mu_mem (IsUnit.submonoid _) u
  obtain ⟨y, rfl⟩ : ∃ y, sc τ y = Y := ⟨fun v g => .of fun i k => Ring.inverse (mu τ i k) * Y v g i k,
    funext₂ fun v g => Matrix.ext fun i k => Ring.mul_inverse_cancel_left _ _ (um i k)⟩
  refine ⟨τ, y, s', u, funext fun j => by rw [h.t τ s', hit], rfl, funext rτ, funext₂ fun v g => Matrix.ext fun i k => ((um i k).map R.r).mul_left_cancel ?_⟩
  choose a ι x using h.leg
  simpa [flag, tripleBlockSubmatrix, x, sc, mapY, map_mu, show R.r ∘ τ = R.r ∘ τ₀ from funext rτ] using congrArg (fun P => (P.c v g).y (ι i) (ι k)) r

theorem Fine.jet {z : U₃ O D →ₐ[O] E.Λ} [lz : IsLocalHom z] (H : Fine A S (RingHom.ker z)) (h : Pair e e' σ) (x : Tay E (PlainUniversalRingEmpty O D k) R) (pt : x.pt = z.comp (leg O D e))
    (sol : plainSolutionIdeal O 0 D.F S ≤ x.ker) {Y} (F : Lo.Flag (c₁ D) O E.Λ 0 Y) (pa : par Y = Y) (loc : x.sol.toLoc = flag x.sol.t (tripleBlockSubmatrix e Y))
    (zero : ∀ j a, .inl (σ j) = sIx D a → x.sol.t j = 0) : ∃ y : Tay E _ R, y.pt = z ∧ TripleSolutionIdeal O S ≤ y.ker ∧ y.comp (leg O D e) = x := by
  obtain ⟨c, cp, ck⟩ : ∃ c : Tay E _ R, c.pt = z ∧ RingHom.ker z ≤ c.ker := ⟨Lo.cj R z, rfl, Lo.ker_le_cj_ker z⟩
  obtain ⟨-, τ₀, y₀, I⟩ := exists_isTripleLocalPoint_of_le_ker (H.mem.trans ck)
  have r0 (q : Fin (n₃ D) ⊕ Fin 3) : R.r (τ₀ q) = algebraMap _ _ (z (parameters₂ (u₃ O D) q)) := by rw [← I.comp_parameters_eq, comp, AlgHom.comp_apply, tp_pr_eq_prm, c.res, cp]
  obtain ⟨τ, y, s, u, t, rfl, rτ, ry⟩ := h.exists_unscaled_components (Y := Y) (y₀ := y₀) I.s (fun q n => (r0 q).trans_ne (Lo.bar_ne (H.ne q n))) zero (by
    rw [← loc, ← I.leg_eq h.figureAux]
    change (x.sol.map R.r).toLoc = ((c.comp (leg O D e)).sol.map R.r).toLoc
    rw [Lo.sol_r, Lo.sol_r, pt, Tay.comp_pt, cp])
  have L := isPlainLocalData_trip F pa s (mu_mem _ fun q n => (u q n).mem_nonZeroDivisors)
  obtain ⟨w, ws, wp, W⟩ : ∃ w : Tay E _ R, plainSolutionIdeal O (d₃ D) D.F S ≤ w.ker ∧ w.pt = z ∧ IsTripleLocalPoint τ y (w.f.comp (tp O D)) := by
    have r (a : L₃ O D) : algebraMap _ _ (z.comp (tp O D) a) = R.r (c.f.comp (tp O D) a) := by rw [← cp]; exact (c.res _).symm
    obtain ⟨l, ⟨lp, lx⟩, -⟩ := Tay.existsUnique (z.comp (tp O D)) (a := Sum.elim (tripleLocalData τ y).co (τ ∘ .inr)) (Sum.forall.2 ⟨fun a => by
      rw [r, X_inl, I.loc, Sum.elim_inl, ← RankInduction₂.Rep.loc_co_map, ← RankInduction₂.Rep.loc_co_map, trip_map_eq_trip_comp _ (map_zero _), trip_map_eq_trip_comp _ (map_zero _), rτ, ry],
      fun a => by rw [r, I.l]; exact congrFun rτ _⟩) L.fg
    have J : IsTripleLocalPoint τ y l.f := ⟨loc_of_X fun _ => lx _, fun _ => lx _, s⟩
    have : IsLocalHom l.pt := lp ▸ inferInstance
    exact (Lo.lift_jet z H.smooth l (by rwa [std₃.jet_loc_iff, J.loc, funext J.l]) lp).imp fun w ⟨a, b, c⟩ => ⟨a, b, by rwa [c]⟩
  have W' : (w.comp (leg O D e')).sol.toLoc = _ := W.leg_eq h.isFig'
  obtain ⟨-, _, _, Z⟩ := exists_isTripleLocalPoint_of_le_ker H.mem
  obtain ⟨j, jp, js, jτ, sp, jx, jl, -⟩ := link h.figureAux h.isFig' h.bij (.inr ⟨rfl, symm₂⟩) H.lev z H.smooth.mem
    (fun v m w => H.big.sep v ((H.lev.mem _ (S.mem_primes.1 m)).resolve_left w)) (H.free _ h.whole) H.ne (by rw [← loc_plainLocalToUniversal, Z.loc]; exact h.split)
    τ (fun q => (congrFun rτ q).trans (r0 q)) (Set.forall_mem_range.2 s) x (w.comp (leg O D e')) pt (by rw [Tay.comp_pt, wp]) sol
    (h.isFig'.plainSolutionIdeal_le ws (Set.forall_mem_range.2 fun a => by rw [← tp_pr_eq_prm]; exact (congrFun W.comp_parameters_eq _).trans (s a)) (.inr ⟨rfl, symm₂⟩) :)
    t (by rw [W']; rfl) (by rw [W', loc]; rfl)
  have : IsLocalHom j.pt := jp ▸ lz
  have J : IsTripleLocalPoint τ y (j.f.comp (tp O D)) := by
    subst jτ
    rw [← jx, Tay.sol, Tay.comp_f, h.figureAux.map_eq] at loc
    exact ⟨(loc_plainLocalToUniversal _).trans (h.loc_eq u sp ((std₃.jet_iff j).1 js).c_e loc (jl.trans W')), fun a => (congrFun (prm_map_eq_comp_tp j.f) (.inr a)).symm, s⟩
  have : IsLocalHom ((j.comp (tp O D)).comp (kap O D)).pt := by rw [Tay.comp_pt, Tay.comp_pt]; infer_instance
  refine ⟨j, jp, tripleSolutionIdeal_le_iff.2 ⟨js, (I₃_le (f := j.f.comp (tp O D))).2 ⟨fun _ m => js (H.smooth.le m), ?_, _, _, J⟩⟩, jx⟩
  rw [conditionLocalIdeal₂, sup_le_iff, Lo.ideal_le_ker, J.kap_eq]
  exact ⟨(Lo.std.jet_loc_iff ((j.comp (tp O D)).comp (kap O D))).2 (by rw [Tay.comp_f, Tay.comp_f, J.kap_eq]; exact F.isPlLoc pa), F.ideal⟩

theorem Fine.generic {𝔮 : Ideal (U₃ O D)} (H : Fine A S 𝔮) (h : Pair e e' σ) (ch : (p : U₃ O D) ∉ 𝔮) {K} (sol : plainSolutionIdeal O 0 D.F S ≤ K)
    (ge : K ≤ 𝔮.comap (leg O D e)) (le : 𝔮 ≤ sat (TripleSolutionIdeal O S ⊔ K.map (leg O D e)) 𝔮)
    (fl : ∀ {E : Scal O} {R} (x : Tay E (PlainUniversalRingEmpty O D k) R), IsLocalHom x.pt → K ≤ x.ker → ∃ Y, Lo.Flag (c₁ D) O E.Λ 0 Y ∧ par Y = Y ∧
      x.sol.toLoc = flag x.sol.t (tripleBlockSubmatrix e Y) ∧ ∀ j a, .inl (σ j) = sIx D a → x.sol.t j = 0) : 𝔮.comap (leg O D e) ∈ K.minimalPrimes := by
  have q := H.big.prime
  have := noeth std₃ H.smooth.mem
  obtain ⟨E, z, _, rfl, -⟩ := exists_scal ch Polynomial.monic_one
  refine ⟨⟨q.comap _, ge⟩, fun P a l => Lo.le_of_jets a.1 (noeth Lo.std (sol.trans a.2)) (z.comp (leg O D e)) l fun R x pt m r hr => ?_⟩
  obtain ⟨Y, F, pa, loc, t⟩ := fl x (pt ▸ inferInstance) (a.2.trans m)
  obtain ⟨y, rfl, hy, rfl⟩ := H.jet h x pt (sol.trans (a.2.trans m)) F pa loc t
  obtain ⟨u, hu, w⟩ := (mem_sat q).1 (le (x := leg O D e r) hr)
  exact (Lo.unit_of_r ((y.res u).trans_ne (Lo.bar_ne hu))).mul_right_eq_zero.1
    ((map_mul y.f _ _).symm.trans (SetLike.le_def.1 (sup_le hy (Ideal.map_le_iff_le_comap.2 fun _ k => m (a.2 k))) w))

end ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents

end

noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open Lo (TriangularComponentFamily ys flag par)
open scoped Classical Matrix ArtinAllFields.EF.LocalAtP.Lo
variable {p n : ℕ} [Fact p.Prime] {O B J σ τ : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {A : D.Cls} {S : D.K.Lev} [Fintype J] {d : Exp J n}

theorem exists_over {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 I 𝔭} (h : SmoothAt f 𝔠 I 𝔭) (m : 𝔭.comap f = maximalIdeal _) {𝔮 : Ideal _} (q : 𝔮.IsPrime) (ch : (p : Ser O σ) ∉ 𝔮) (l : 𝔠 ≤ 𝔮) :
    ∃ 𝔔 : Ideal _, 𝔔.IsPrime ∧ I ≤ 𝔔 ∧ 𝔔 ≤ 𝔭 ∧ 𝔔.comap f = 𝔮 ∧ (p : Ser O τ) ∉ 𝔔 ∧ sat (I ⊔ 𝔮.map f) 𝔭 = 𝔔 ∧
      ∀ {𝔯 : Ideal _}, 𝔯.IsPrime → I ≤ 𝔯 → 𝔯 ≤ 𝔭 → 𝔮 ≤ 𝔯.comap f → 𝔔 ≤ 𝔯 := by
  have le := (le_maximalIdeal q.ne_top).trans m.ge
  have s := h.sup le
  rw [sup_eq_right.2 l] at s
  have e := s.comap_sat.trans (Lo.sat_self q (h.prime.comap _) le)
  exact ⟨_, s.isPrime_sat q ch m, le_sup_left.trans (le_sat h.prime), sat_le h.prime s.mem le_rfl, e, fun k => ch (e.le (by simpa using k)), rfl,
    fun a b c d => sat_le a (sup_le b (Ideal.map_le_iff_le_comap.2 d)) c⟩

theorem exists_multiple {𝔭 : Ideal B} (_ : 𝔭.IsPrime) {a b} (ha : a ∉ 𝔭) (hb : b ∉ 𝔭) (c : J → B) : ∃ r ∉ 𝔭, ∀ K : Ideal B, r ∉ K → a ∉ K ∧ b ∉ K ∧ ∀ q, c q ∈ K → c q ∈ 𝔭 :=
  ⟨a * b * ∏ q with c q ∉ 𝔭, c q, 𝔭.primeCompl.mul_mem (𝔭.primeCompl.mul_mem ha hb) (𝔭.primeCompl.prod_mem fun _ m => (Finset.mem_filter.1 m).2),
    fun K h => ⟨fun m => h (K.mul_mem_right _ (K.mul_mem_right _ m)), fun m => h (K.mul_mem_right _ (K.mul_mem_left _ m)),
      fun q m => by_contra fun n => h (K.mul_mem_left _ (K.mem_of_dvd (Finset.dvd_prod_of_mem c (by simpa using n)) m))⟩⟩

theorem sat_le_sat {I K 𝔭 𝔮 : Ideal B} (_ : 𝔮.IsPrime) (l : 𝔮 ≤ 𝔭) (h : I ≤ sat K 𝔮) : sat I 𝔭 ≤ sat K 𝔮 :=
  Ideal.span_le.2 fun _ ⟨_, a, b⟩ => Smo.sat_cancel (mt (l ·) a) (h b)

theorem low_core {𝔯} (l : parallelDiagonalIdeal O d .univ S ≤ 𝔯) : plainSolutionIdeal O d D.F S ≤ 𝔯 ∧ (d.Ok → Low (𝔯.comap (plainLocalToUniversal O D J n))) := by
  simp only [parallelDiagonalIdeal, conditionSolutionIdeal, sup_le_iff, Cond.ideal, Ideal.span_le] at l
  obtain ⟨⟨s, e⟩, o⟩ := l
  refine ⟨s, fun ok => ⟨fun a m => by rw [Ideal.mem_comap, AlgHom.commutes]; exact e (Cond.Eqn.modp a trivial m), fun a => ?_⟩⟩
  have st : Std D d D.F := ⟨ok, .inr rfl⟩
  rw [Ideal.mem_comap, plainLocalToUniversal_X, Sum.elim_inl]
  obtain (_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, k⟩ | j⟩ := a
  · exact e Cond.Eqn.w
  · exact o ⟨v, trivial, g, i, rfl⟩
  · exact e (Cond.Eqn.zero j trivial)
  · obtain rfl | ne := eq_or_ne i k
    · simpa [Loc.co, ElementCoordinate.val] using 𝔯.add_mem (e (Cond.Eqn.chr v g i)) (o ⟨v, trivial, g, i, rfl⟩)
    · simpa [Loc.co, ElementCoordinate.val, ne] using e (Cond.Eqn.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne)))
  · exact Lo.mem_of_forall_isLocalHom_eq_zero (noeth st s) fun B _ _ _ f _ l => congrFun (((st.plainSolutionIdeal_le f).1 (s.trans l)).c_e v g) j

theorem closed_core (ok : d.Ok) {𝔯} (l : parallelDiagonalIdeal O d .univ S ≤ 𝔯) (q : 𝔯.IsPrime) (z : ∀ a, (uP O D J n).l a ∈ 𝔯) : 𝔯.comap (plainLocalToUniversal O D J n) = maximalIdeal _ :=
  have h := (low_core l).2 ok
  (le_maximalIdeal (q.comap _).ne_top).antisymm (max_le h.1 (Sum.forall.2 ⟨h.2, fun a => by rw [Ideal.mem_comap, plainLocalToUniversal_X]; exact z a⟩))

theorem root_l (r : Roots O A) (a) : (uP O D J n).l a ∈ rootOf n J r := by
  rw [rootOf, Ideal.mem_comap, show (uP O D J n).l a = Ser.X O (.inr (.inl a)) from rfl, Pl.hom, Ser.ev_X]
  · exact zero_mem _
  · rintro (c | c | c)
    exacts [Pl.uP_mem' (.inl c), zero_mem _, Pl.uP_mem' (.inr (.inr c))]

theorem charpoly_map {R : Type} [CommRing R] (P : Pl D J n R) (f : R →+* B) (g) : (P.charpoly d g).map f = (P.map f).charpoly d g := by
  rw [Pl.charpoly, ← Matrix.charpoly_map, map_toMat, map_scale]; rfl

open Polynomial in
theorem spread_root {R : Type} [CommRing R] [IsDomain B] (P : Pl D (Fin 3) (n₃ D) R) (φ : R →+* B) {𝔯} (k : RingHom.ker φ = 𝔯) (l : P.l 0 ∈ 𝔯) {g}
    (h : Lo.Indep fun i => Lo.frac 𝔯 (P.r g i i)) : Spread ((P.charpoly (d₃ D) g).map φ) := by
  replace l : φ (P.l 0) = 0 := k.ge l
  have e : (P.charpoly (d₃ D) g).map φ = ((Finset.univ.1.map fun i => φ (P.r g i i)).map (X - C ·)).prod := by
    rw [charpoly_map, Multiset.map_map]
    refine (congrArg Matrix.charpoly (Matrix.ext fun i k => ?_)).trans (Matrix.charpoly_diagonal _)
    by_cases e : i = k
    · simp [toMat_apply, scale, e, ok₃.self]
    · simp [toMat_apply, scale, e, Fin.prod_univ_three, l, show d₃ D 0 i k = 1 from if_neg e]
  rw [e]
  refine ⟨.multisetProd (Multiset.forall_mem_map_iff.2 fun _ _ => .X_sub_C _), fun m pos => ?_⟩
  rw [roots_multiset_prod_X_sub_C, Multiset.map_map]
  refine Finset.univ.2.map fun i j e => ?_
  replace e := (Lo.frac_eq 𝔯).2 (k.le ((RingHom.sub_mem_ker_iff φ).2 ((map_pow φ _ m).trans (e.trans (map_pow φ _ m).symm))))
  simpa [pos.ne'] using congrFun (h (a₁ := fun x => if x = i then m else 0) (a₂ := fun x => if x = j then m else 0) (by simpa using e)) i

theorem s_mem {𝔮} (l : TripleSolutionIdeal O S ≤ 𝔮) : ∀ q ∈ Set.range (sIx D), parameters₂ (u₃ O D) q ∈ 𝔮 := Set.forall_mem_range.2 fun a => by
  rw [← tp_pr_eq_prm]; exact (tripleSolutionIdeal_le_iff.1 l).2 (by rw [I₃]; exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)))

theorem far_free {𝔯} (h : IsPBase (d₃ D) A 𝔯 .univ) (l : (u₃ O D).l 0 ∈ 𝔯) {v : D.K.Prime} (hv : v.place ∈ A.set) (s : ∀ a, parameters₂ (u₃ O D) (sIx D a) ∈ 𝔯) :
    ∀ᶠ S in far A, ∀ I, Whole I → ∀ 𝔮 ≤ 𝔯, 𝔮.IsPrime → TripleSolutionIdeal O S ≤ 𝔮 → FreeAcross (d₃ D) D.F S I 𝔮 := by
  obtain ⟨T, c⟩ := h.level
  have no : D.F.toSubgroup ≠ D.K.G := fun e => D.c_notMem (D.K_le_k (e.le D.c_mem))
  have z {𝔮 q} (m : parameters₂ (u₃ O D) q ∈ (𝔮 : Ideal _)) : parameters₂ (atP 𝔮) q = 0 := by cases q <;> exact (Lo.frac_zero 𝔮).2 m
  refine Filter.eventually_all.2 fun I => Filter.eventually_imp_distrib_left.2 fun w => ?_
  refine (IsBig.freeAcross std₃ T.2 h.toIsBig (low_core c).1 (absurd · no) (w.splits fun a => z (s a))
    (fun i k ne => single_zero (.inr 0) (z l) (by simp [ex, d₃, disc, ne])) (absurd · no) ⟨frob v, A.split _ hv (frob_mem v), h.indep v hv⟩ (absurd · no)).mono
    fun S ⟨u, hu, k⟩ 𝔮 le q ge => k 𝔮 q (tripleSolutionIdeal_le_iff.1 ge).1 (fun m => hu (le m)) (w.splits fun a => z (s_mem ge _ ⟨a, rfl⟩))

variable [Algebra O B]

def noT (P : Loc D.K n B) : Loc D.K n B := { P with t := 0 }
theorem noT_mem {P : Loc D.K n B} {K : Ideal B} (h : ∀ a, P.co a ∈ K) : ∀ a, (noT P).co a ∈ K
  | .par a => h (.par a) | .t _ => K.zero_mem | .c v g a => h (.c v g a)
theorem noT_map {R : Type} [CommRing R] [Algebra O R] (P : Loc D.K n R) (f : R →ₐ[O] B) : (noT P).map f = noT (P.map f) := Loc.ext rfl rfl (funext fun _ => map_zero f) rfl

theorem map_comps : (uQ O D Empty n).map (comps O D n) = noT (uP O D Empty n).toLoc := by
  rw [comps, loc_plainLocalToUniversal, Pl.map_hom]; · rfl
  intro a
  have := Pl.uP_mem' (O := O) a
  generalize uP O D Empty n = P at *
  obtain ((_ | _ | _) | _ | _ | _) | _ := a
  exacts [this, zero_mem _, this, this, this, this, this]
theorem loc_comps (f : PlainUniversalRingEmpty O D n →ₐ[O] B) : (uQ O D Empty n).map (f.comp (comps O D n)) = noT ((uP O D Empty n).map f).toLoc := by rw [Lo.map_comp, map_comps, noT_map]; rfl

theorem leg_comps (a r) : leg O D (vx D a) (comps O D _ r) - tp O D (kap O D r) ∈ TripleSolutionIdeal O S := Lo.mem_of_forall_isLocalHom_eq_zero (noeth std₃ (tripleSolutionIdeal_le_iff.1 le_rfl).1) fun B _ _ _ f _ l => by
  obtain ⟨-, τ, y, I⟩ := exists_isTripleLocalPoint_of_le_ker l
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have e : (f.comp (leg O D (vx D a))).comp (comps O D _) = (f.comp (tp O D)).comp (kap O D) :=
    plainLocal_algHom_ext (by rw [loc_comps, I.leg_eq (isFigure_vx (Set.mem_range_self a) s_sub), tripleBlockSubmatrix_vx, I.kap_eq]; rfl) nofun
  rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun e r

theorem fibre_le {𝔶 𝔯 𝔔 : Ideal (PlainUniversalRingEmpty O D n)} (U : Lo.IsUnobstructedBasePoint 𝔶 .univ S) (q : 𝔯.IsPrime) (c : parallelDiagonalIdeal O 0 .univ S ≤ 𝔯) (le : 𝔯 ≤ 𝔶) {𝔮 : Ideal _}
    (min : 𝔔 ∈ (plainSolutionIdeal O 0 D.F S ⊔ 𝔮.map (comps O D n)).minimalPrimes) (ch : (p : PlainUniversalRingEmpty O D n) ∉ 𝔔) (l : 𝔔 ≤ 𝔶) : 𝔔 ≤ 𝔯 := by
  obtain ⟨g, e⟩ : ∃ g, comps O D n = (plainLocalToUniversal O D Empty n).comp g := ⟨Ser.ev O (Sum.elim (noT (uQ O D Empty n)).co Empty.elim), plainLocal_algHom_ext (by
    rw [map_comps, Lo.map_comp, Lo.map_ev (noT_mem (P := uQ O D Empty n) (Pl.uQ_map_co_mem_maximalIdeal (AlgHom.id O _))), noT_map, map_plainLocalToUniversal]) nofun⟩
  obtain ⟨a, b⟩ := sup_le_iff.1 min.1.2
  obtain ⟨P, pr, ge, -, co, -, -, least⟩ := exists_over U.smooth (closed_core isAssociativeExponents_zero U.core U.smooth.prime nofun) (min.1.1.comap (plainLocalToUniversal O D Empty n)) (by simpa using ch)
    fun _ m => a (U.smooth.le m)
  refine (min.2 ⟨pr, sup_le ge ?_⟩ (least min.1.1 a l le_rfl)).trans (least q (low_core c).1 le ?_)
  · rw [Ideal.map_le_iff_le_comap, e, ← Ideal.comap_comapₐ] at b ⊢; rwa [co]
  · rw [closed_core isAssociativeExponents_zero c q nofun]; exact le_maximalIdeal (min.1.1.comap _).ne_top

variable {𝔔 𝔶 : Ideal (U₃ O D)}

theorem Fine.fibre (H : Fine A S 𝔔) (ch : (p : U₃ O D) ∉ 𝔔) {𝔮} (co : 𝔔.comap ((tp O D).comp (kap O D)) = 𝔮) (l : 𝔔 ≤ 𝔶)
    (e : sat (TripleSolutionIdeal O S ⊔ 𝔮.map ((tp O D).comp (kap O D))) 𝔶 = 𝔔) {a} (h : a = 0 ∨ a = 2) :
    𝔔.comap (leg O D (vx D a)) ∈ (plainSolutionIdeal O 0 D.F S ⊔ 𝔮.map (comps O D _)).minimalPrimes := by
  obtain ⟨e', σ, P, ne⟩ := exists_pair_vx (D := D) h
  refine H.generic P ch le_sup_left (sup_le (P.figureAux.plainSolutionIdeal_le H.smooth.mem (s_mem H.mem) (.inr ⟨rfl, symm₂⟩))
    (Ideal.map_le_iff_le_comap.2 fun r m => (𝔔.sub_mem_iff_left (co.ge m)).1 (H.mem (leg_comps a r))))
    (e.ge.trans (sat_mono (sup_le le_sup_left (Ideal.map_le_iff_le_comap.2 fun r m => Ideal.mem_comap.2 ?_)) l)) fun x _ k => ?_
  · exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m))))).1
      (Ideal.mem_sup_left (leg_comps a r))
  have le : conditionLocalIdeal₂ O _ (c₁ D) ≤ (x.comp (comps O D _)).ker := fun r m => k (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (co.le ((tripleSolutionIdeal_le_iff.1 H.mem).2 (by
    rw [I₃]; exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m))))))))
  have : IsLocalHom (x.comp (comps O D _)).pt := by rw [Tay.comp_pt]; infer_instance
  rw [conditionLocalIdeal₂, sup_le_iff, Lo.std.jet_loc_iff, Tay.ker, Lo.ideal_le_ker, Tay.comp_f, loc_comps] at le
  obtain ⟨F, pa, eq⟩ := Lo.of_isPlLoc le.1 le.2
  exact ⟨_, F, pa, by rw [tripleBlockSubmatrix_vx]; exact (congrArg (fun P : Loc D.K _ _ => { P with t := x.sol.t }) eq.symm :), fun j b x => (ne j b x).elim⟩

variable (D) in
abbrev c₂ : Cond D.K := Bases.zCond D 0 (2 * D.b) 0

theorem ab_le (l : TripleSolutionIdeal O S ≤ 𝔔) : conditionSolutionIdeal O 0 D.F (c₂ D) S ≤ 𝔔.comap (leg O D (ab D)) := by
  rw [conditionSolutionIdeal]
  refine sup_le (pair_ab.figureAux.plainSolutionIdeal_le (tripleSolutionIdeal_le_iff.1 l).1 (s_mem l) (.inr ⟨rfl, symm₂⟩)) fun r m =>
    Ideal.mem_comap.2 (Lo.mem_of_forall_isLocalHom_eq_zero (noeth std₃ (tripleSolutionIdeal_le_iff.1 l).1) fun B _ _ _ f _ k => (Lo.ideal_le_ker (f.comp (leg O D (ab D)))).2 ?_ m)
  obtain ⟨lo, τ, y, I⟩ := exists_isTripleLocalPoint_of_le_ker (l.trans k)
  obtain ⟨t, Y, F, -, e⟩ := Lo.exists_par_flag_of_ploc_le_ker _ lo
  obtain rfl : Y = sc τ y := congrArg ys (e.trans I.kap_eq)
  have G := Lo.flag_sum (a := 0) (b := 0) (t := figureParam (d₃ D) (Q₂ D) (ab D) τ) (y := fun _ => sc τ y) (by omega)
    (fun j h => (pair_ab.t τ I.s j).trans ((congrArg (τ ∘ .inl) (Fin.ext h)).trans (I.s 0))) (fun _ v => (F.loc v).free) (fun v => { F.loc v with }) fun _ _ => rfl
  rw [← Sol.map_toLoc, ← Pl.map_toSol, I.leg_eq pair_ab.figureAux, tripleBlockSubmatrix_ab]
  exact Lo.Flag.ideal (Λ := B) ⟨G.zero, G.modp, fun v => { G.loc v with cut := fun _ _ _ ⟨_, h, _⟩ => h.elim }⟩

theorem ab_diag (l : TripleSolutionIdeal O S ≤ 𝔔) (dg : conditionLocalIdeal₂ O _ (c₁ D).diag ≤ (𝔔.comap (tp O D)).comap (kap O D)) : conditionSolutionIdeal O 0 D.F (c₂ D).diag S ≤ 𝔔.comap (leg O D (ab D)) := by
  rw [conditionSolutionIdeal, FlaggedLoci.diag_ideal, ← sup_assoc, ← conditionSolutionIdeal]
  refine sup_le (ab_le l) (Ideal.span_le.2 ?_)
  rintro _ ⟨v, g, i, k, ne, rfl⟩
  refine Ideal.mem_comap.2 (Lo.mem_of_forall_isLocalHom_eq_zero (noeth std₃ (tripleSolutionIdeal_le_iff.1 l).1) fun B _ _ _ f _ le => ?_)
  obtain ⟨-, τ, y, I⟩ := exists_isTripleLocalPoint_of_le_ker (l.trans le)
  obtain ⟨t, Y, F, -, e⟩ := Lo.exists_par_flag_of_ploc_le_ker ((f.comp (tp O D)).comp (kap O D)) fun _ m => le (dg m)
  obtain rfl : Y = sc τ y := congrArg ys (e.trans I.kap_eq)
  have off (i k) (ne : i ≠ k) := (F.loc v).cut g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne))
  have o : ∀ i k, i ≠ k → bd3 (sc τ y v g) i k = 0 := all_vx₂ (by simp +contextual [tripodIndex_inj, off])
  change (((uP O D Empty _).map (f.comp (leg O D (ab D)))).c v g).y i k = 0
  rw [I.leg_eq pair_ab.figureAux]; exact o _ _ (pair_ab.figureAux.inj.ne ne)

theorem ab_avoids (h : (u₃ O D).Avoids O 1 𝔔) : (uP O D Empty _).Avoids O 1 (𝔔.comap (leg O D (ab D))) := by
  have e := congrArg (·.toLoc) (pair_ab.figureAux.map_eq (AlgHom.id O (U₃ O D)))
  rw [AlgHom.id_comp] at e
  exact (Lo.avoids_comap e).2 fun v i k ne => h v (pair_ab.figureAux.inj.ne ne)

theorem Fine.ab_min (H : Fine A S 𝔔) (ch : (p : U₃ O D) ∉ 𝔔) (le : 𝔔 ≤ sat (TripleSolutionIdeal O S) 𝔔) : 𝔔.comap (leg O D (ab D)) ∈ (conditionSolutionIdeal O 0 D.F (c₂ D) S).minimalPrimes := by
  refine H.generic pair_ab ch (by rw [conditionSolutionIdeal]; exact le_sup_left) (ab_le H.mem) (le.trans (sat_mono le_sup_left le_rfl)) fun x lx k => ?_
  obtain ⟨-, F, -, e⟩ := Lo.of_jet x lx k
  obtain ⟨-, G, pa, -⟩ := Lo.of_jet (x.comp (Lo.sb O D _ (Lo.off (2 * D.b) false) (2 * D.b))) (by rw [Tay.comp_pt]; infer_instance) fun _ m => k (Lo.first_le m)
  have sub : Lo.IsSub _ x.sol (x.comp (Lo.sb O D _ (Lo.off (2 * D.b) false) (2 * D.b))).sol := Lo.isSub (Lo.off_le _ false) x.f.toRingHom
  generalize (x.comp (Lo.sb O D _ (Lo.off (2 * D.b) false) (2 * D.b))).sol = Q at *
  generalize x.sol = P at *
  refine ⟨_, ⟨fun _ _ => rfl, G.modp, fun v => { G.loc v with }⟩, pa, e.symm.trans (congrArg _ ?_), fun j a h => F.zero j (show j.1 = 2 * D.b by
    fin_cases a <;> simp [sIx, Fin.ext_iff] at h <;> omega)⟩
  rw [tripleBlockSubmatrix_ab]
  refine funext₂ fun v g => Lo.ext_emb fun s i s' k => ?_
  have tie : v ∈ (c₂ D).tie := .inr (show 0 + 2 * D.b < 2 * D.b + 1 by omega)
  rw [Lo.bdY, Lo.bd_emb]
  split_ifs with h
  · subst h
    refine .trans ?_ (congrFun₂ (sub.y v g) i k).symm
    cases s
    exacts [rfl, (sub_eq_zero.1 (F.ideal.le (Lo.sub_mem_ideal_of_mem_tie tie g i k))).symm]
  · exact (F.loc v).half g _ _ tie (by rw [show (2 * D.b + 2 * D.b + 1) / 2 = 2 * D.b by omega]; exact Lo.across_emb.2 h)

theorem shape [IsCNL B] [IsDomain B] {z : U₃ O D →ₐ[O] B} [lz : IsLocalHom z] (l : TripleSolutionIdeal O S ≤ RingHom.ker z) (ne : ∀ q, z (parameters₂ (u₃ O D) q) = 0 → q ∈ Set.range (sIx D)) :
    Shape 0 z := by
  obtain ⟨lo, τ, y, I⟩ := exists_isTripleLocalPoint_of_le_ker l
  obtain ⟨t, Y, F, -, e⟩ := Lo.exists_par_flag_of_ploc_le_ker _ lo
  obtain rfl : Y = sc τ y := congrArg ys (e.trans I.kap_eq)
  have L := (loc_plainLocalToUniversal z).symm.trans I.loc
  have c (v g i k) : z (((u₃ O D).c v g).y i k) = bd3 (y v g) i k := (congrArg (fun P => (P.c v g).y i k) L :)
  refine ⟨lz, ?_, fun q => ⟨ne q, s_mem l q⟩, fun v g a b i k => by simp [c, epow]⟩
  rw [L]
  refine ⟨rfl, fun v g => all_vx₂ fun a i b k o => blockDiagThree_tripodIndex.trans (ite_eq_right_iff.2 fun e => ?_), fun _ _ _ => rfl⟩
  refine (mul_left_mem_nonZeroDivisors_eq_zero_iff (mu_mem (τ := τ) _ (fun q n => mem_nonZeroDivisors_of_ne_zero fun e => n (s_sub (ne q ?_))) i k)).1
    ((F.loc v).tri g i k (by simpa [e, Out, vx] using o))
  rw [← tp_pr_eq_prm]; exact (congrFun I.comp_parameters_eq q).trans e

end ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents

end

noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open scoped Classical ArtinAllFields.EF.LocalAtP.Lo
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {Δ₀ ω₀ : Ideal (L₃ O D)} {𝔶 Δ 𝔔 : Ideal (U₃ O D)}
  {v : D.K.Prime} {B : Bases O A}

theorem lt₃ : n₃ D < 3 * D.N := show 6 * D.b + 2 < 3 * (2 * D.b + 1) by omega
theorem root₃ (r : Roots O A) : IsPBase (d₃ D) A (rootOf _ _ r) .univ := isPBase_root (a := 0) ok₃ rfl lt₃ r

theorem plainLocalIdeal_le : plainLocalIdeal O D (d₃ D) D.F ≤ I₃ O D := by simp only [I₃, sup_assoc, le_sup_left]

theorem Diag.origin (h : Diag Δ₀ ω₀) (r : Roots O A) : ∃ ω, IsOrigin (d₃ D) r 0 ω ∧ ∀ᶠ S in far A, ∃ Δ ≤ ω, Δ.IsPrime ∧ TripleSolutionIdeal O S ≤ Δ ∧ Δ.comap (tp O D) = Δ₀ ∧
    ∀ {𝔯 : Ideal _}, 𝔯.IsPrime → plainSolutionIdeal O (d₃ D) D.F S ≤ 𝔯 → 𝔯 ≤ rootOf _ _ r → Δ₀ ≤ 𝔯.comap (tp O D) → Δ ≤ 𝔯 := by
  have R := root₃ r
  have m := R.level.elim fun _ l => closed_core ok₃ l R.prime (root_l r)
  have l := plainLocalIdeal_le.trans h.mem
  obtain ⟨T, s, lev, -⟩ := ((Lo.far_smooth ok₃ R).and far_isLevel).exists
  obtain ⟨ω, q, ge, le, co, ch, -⟩ := exists_over s m h.prime' h.char (l.trans h.le)
  refine ⟨ω, ⟨ok₃, rfl, lt₃, q, ch, ⟨⟨T, lev⟩, ?_⟩, (Lo.avoids_comap map_plainLocalToUniversal).1 (by rw [co]; exact h.avoids), fun a => ?_, le⟩, ?_⟩
  · rw [conditionSolutionIdeal, sup_le_iff, ← map_plainLocalToUniversal, ← Cond.map_ideal, Ideal.map_le_iff_le_comap, co]; exact ⟨ge, h.diag⟩
  · have := co.ge (h.zero (.inr a))
    rwa [Ideal.mem_comap, tp_pr_eq_prm] at this
  filter_upwards [Lo.far_smooth ok₃ R, far_ge lev] with S s TS
  obtain ⟨Δ, a, b, -, c, -, -, least⟩ := exists_over s m h.prime (mt (h.le ·) h.char) l
  exact ⟨Δ, least q ((std₃.anti TS).trans ge) le (h.le.trans co.ge), a, tripleSolutionIdeal_le_iff.2 ⟨b, h.mem.trans c.ge⟩, c, least⟩

variable (B S 𝔶) in
structure Site : Prop where
  fine : ∀ 𝔮 ≤ 𝔶, 𝔮.IsPrime → TripleSolutionIdeal O S ≤ 𝔮 → Fine A S 𝔮
  smooth : SmoothAt ((tp O D).comp (kap O D)) (conditionLocalIdeal₂ O _ (c₁ D)) (TripleSolutionIdeal O S) 𝔶
  closed : 𝔶.comap ((tp O D).comp (kap O D)) = maximalIdeal _
  fibre : ∀ a {𝔮 : Ideal _} {𝔓}, 𝔓 ∈ (plainSolutionIdeal O 0 D.F S ⊔ 𝔮.map (comps O D _)).minimalPrimes → (p : PlainUniversalRingEmpty O D _) ∉ 𝔓 → 𝔓 ≤ 𝔶.comap (leg O D (vx D a)) → 𝔓 ≤ B.pt 0 _
  Z : ∀ {𝔮 : Ideal _}, 𝔮.IsPrime → conditionSolutionIdeal O 0 D.F (c₂ D).diag S ≤ 𝔮 → 𝔮 ≤ 𝔶.comap (leg O D (ab D)) → (uP O D Empty _).Avoids O 1 𝔮 →
    (B.Z 0 (2 * D.b) 0 S).IsPrime ∧ B.Z 0 (2 * D.b) 0 S = sat (conditionSolutionIdeal O 0 D.F (c₂ D) S) 𝔮

theorem Diag.le_base (h : Diag Δ₀ ω₀) (b : IsPBase (d₃ D) A 𝔶 .univ) (s : ∀ a, parameters₂ (u₃ O D) (sIx D a) ∈ 𝔶) :
    Δ₀ ≤ 𝔶.comap (tp O D) ∧ 𝔶.comap ((tp O D).comp (kap O D)) = maximalIdeal _ := by
  obtain ⟨T, c⟩ := b.level
  obtain ⟨R, _, _, _, _, g, _, rfl, -⟩ := exists_point b.prime (noeth std₃ (low_core c).1)
  have lo : Low (RingHom.ker (g.comp (tp O D))) := (low_core c).2 ok₃
  simp only [← tp_pr_eq_prm] at s
  exact ⟨h.low R (g.comp (tp O D)) lo s, (le_maximalIdeal (b.prime.comap _).ne_top).antisymm (lo.is s).2⟩

variable (B) in
theorem Diag.site (h : Diag Δ₀ ω₀) (hv : v.place ∈ A.set) : ∃ 𝔶 ≤ rootOf _ _ B.toRoots, Δ₀ ≤ 𝔶.comap (tp O D) ∧ ∀ᶠ S in far A, Site S 𝔶 B := by
  obtain ⟨𝔶, le, b, τ, F⟩ := exists_base (a := 0) (Q := Q₂ D) ok₃ rfl lt₃ B (by simp [Q₂]) (·.1 rfl) symm₂
  have s (a : Fin 3) := (τ _).2 (s_sub ⟨a, rfl⟩)
  obtain ⟨l, m⟩ := h.le_base b s
  obtain ⟨b₂, k₂⟩ := F _ _ (isFigure_ab (s_sub ⟨_, rfl⟩) subset_rfl)
  choose b₁ k₁ using fun a => F _ _ (isFigure_vx (s_sub ⟨a, rfl⟩) subset_rfl)
  simp only [IsParallelAkin, le_inf_iff] at k₁
  choose T 𝔯 q c l₁ l₂ using k₁
  refine ⟨𝔶, le, l, ?_⟩
  filter_upwards [far_isLevel, Lo.far_smooth ok₃ b, far_free (root₃ B.toRoots) (root_l _ _) hv fun a => le (s a), Lo.eventually_far_un b₂, Lo.locus_akin b₂ (B.isBase 0 _) k₂,
    Filter.eventually_all.2 fun a => (Lo.eventually_far_un (b₁ a)).and (Lo.far_core isAssociativeExponents_zero (T a) (c a))] with S lev sm fr U ak V
  refine ⟨fun 𝔮 l q ge => ⟨lev.1, ge, b.toIsBig.mono q l, fun x n m => n ((τ x).1 (l m)), sm.mono q (tripleSolutionIdeal_le_iff.1 ge).1 l, fun I w => fr I w 𝔮 (l.trans le) q ge⟩, ?_, m,
    fun a _ _ x y z => (fibre_le (V a).1 (q a) (V a).2 (l₁ a) x y z).trans (l₂ a), fun a b c d => ?_⟩
  · have s := sm.sup (h.mem.trans l)
    rw [sup_eq_right.2 plainLocalIdeal_le] at s
    rw [TripleSolutionIdeal]
    exact s.comp (smooth_kap (b.prime.comap _) (h.mem.trans l) fun x n => by rwa [Ideal.mem_comap, tp_pr_eq_prm, τ])
  · have z : IsPar (c₂ D) _ := Lo.par_z (by omega)
    rw [Bases.Z, ← ak _ z (Lo.le_core (fun _ _ _ _ => trivial) fun _ _ => ⟨trivial, 2 * D.b, by omega⟩), U.locus_eq z a b c d]
    exact ⟨((U.abs z a (Lo.pall_le_pall_diag.trans b) c d).regAt FlaggedLoci.reg_coef).isPrime_sat, rfl⟩

theorem genericParallelLegIdeal_spec : (genericParallelLegIdeal O D).IsPrime ∧ conditionLocalIdeal₂ O _ (c₁ D) ≤ genericParallelLegIdeal O D ∧ genericParallelLegIdeal O D ≤ conditionLocalIdeal₂ O _ (c₁ D).diag := by
  have q := Lo.prime_diag (O := O) (par₁ (D := D) (n := 2 * D.b))
  have l : conditionLocalIdeal₂ O (2 * D.b) (c₁ D) ≤ conditionLocalIdeal₂ O _ (c₁ D).diag := by rw [conditionLocalIdeal₂, conditionLocalIdeal₂, FlaggedLoci.diag_ideal]; exact sup_le_sup_left le_sup_left _
  rw [genericParallelLegIdeal]
  exact ⟨((Lo.smooth par₁ q l (Lo.avoids_diag par₁)).regAt FlaggedLoci.reg_coef).isPrime_sat, le_sat q, sat_le q l le_rfl⟩

variable (B S 𝔔) in
structure Fib (𝔮 : Ideal (L₁ O D)) : Prop where
  prime : 𝔔.IsPrime
  mem : TripleSolutionIdeal O S ≤ 𝔔
  comap : 𝔔.comap ((tp O D).comp (kap O D)) = 𝔮
  char : (p : U₃ O D) ∉ 𝔔
  leg : ∀ a, a = 0 ∨ a = 2 → 𝔔.comap (leg O D (vx D a)) ∈ B.fibre S 𝔮

theorem Site.locus (H : Site S 𝔶 B) (q : Δ.IsPrime) (ge : TripleSolutionIdeal O S ≤ Δ) (le : Δ ≤ 𝔶) (co : (Δ.comap (tp O D)).comap (kap O D) = conditionLocalIdeal₂ O _ (c₁ D).diag)
    (av : (u₃ O D).Avoids O 1 Δ) : ∃ 𝔓 ≤ Δ, 𝔓.IsPrime ∧ B.Z 0 (2 * D.b) 0 S = 𝔓.comap (leg O D (ab D)) ∧ ∀ r ∉ 𝔓, ∃ g ∉ genericParallelLegIdeal O D,
    ∀ 𝔮 : Ideal _, 𝔮.IsPrime → (p : L₁ O D) ∉ 𝔮 → genericParallelLegIdeal O D ≤ 𝔮 → g ∉ 𝔮 → ∃ 𝔔 ≤ 𝔶, 𝔓 ≤ 𝔔 ∧ r ∉ 𝔔 ∧ Fib S 𝔔 B 𝔮 := by
  obtain ⟨g1, g2, g3⟩ := genericParallelLegIdeal_spec (O := O) (D := D)
  obtain ⟨𝔓, pr, mem, l, -, ch, e, least⟩ := exists_over H.smooth H.closed g1 (fun m => NeZero.ne (p : O) (diag_char (g3 (by rwa [map_natCast])))) g2
  have lΔ := least q ge le (g3.trans co.ge)
  refine ⟨𝔓, lΔ, pr, ?_, fun r ne => ?_⟩
  · have min := (H.fine 𝔓 l pr mem).ab_min ch (e.ge.trans (sat_le_sat pr l (sup_le (le_sat pr) (Ideal.map_le_iff_le_comap.2 (by
      rw [(H.smooth.mono pr mem l).comap_sat, genericParallelLegIdeal]; exact sat_mono le_rfl fun _ m => co.le (lΔ m))))))
    obtain ⟨z, e⟩ := H.Z (q.comap _) (ab_diag ge co.ge) (Ideal.comap_mono le) (ab_avoids av)
    have k := e.trans_le (sat_le min.1.1 min.1.2 (Ideal.comap_mono lΔ))
    exact k.antisymm (min.2 ⟨z, (le_sat (q.comap _)).trans e.ge⟩ k)
  have s := H.smooth.sup ((le_maximalIdeal g1.ne_top).trans H.closed.ge)
  rw [sup_eq_right.2 g2] at s
  obtain ⟨g, hg, G⟩ := general_fibre s H.closed (r := r) (by rwa [e])
  refine ⟨g, hg, fun 𝔮 a b c d => ?_⟩
  obtain ⟨𝔔, pr, mem, l, co, ch, e, -⟩ := exists_over H.smooth H.closed a b (g2.trans c)
  refine ⟨𝔔, l, least pr mem l (c.trans co.ge), fun m => d (G 𝔮 c (sat_mono (sup_le_sup_right le_sup_left _) le_rfl (e.ge m))), pr, mem, co, ch, fun a h => ?_⟩
  have min := (H.fine 𝔔 l pr mem).fibre ch co l e h
  exact ⟨min, H.fibre a min (by rwa [Ideal.mem_comap, map_natCast]) (Ideal.comap_mono l)⟩

theorem Fib.point {C : Type} [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C] {v₀ : L₁ O D →ₐ[O] C} (H : Fib S 𝔔 B (RingHom.ker v₀)) (fin : Module.Finite O v₀.range)
    (le : 𝔔 ≤ rootOf _ _ B.toRoots) (hv : v.place ∈ A.set) {X : Set _} (c : X.Countable) (dj : ∀ 𝔓 ∈ B.fibre S (RingHom.ker v₀), Disjoint X (𝔓 : Set (PlainUniversalRingEmpty O D (2 * D.b))))
    {r} (ne : r ∉ 𝔔) : ∃ (N : Num O C) (z : U₃ O D →ₐ[O] N.Λ), IsLocalHom z ∧ 𝔔 ≤ RingHom.ker z ∧ r ∉ RingHom.ker z ∧
      Spread (((u₃ O D).map z).charpoly (d₃ D) (frob v)) ∧ ∀ a, a = 0 ∨ a = 2 → B.General S v₀ X (z.comp (TripodSolutions.leg O D (vx D a))) := by
  have R := root₃ B.toRoots
  obtain ⟨N, z, lz, l, e, h, s⟩ := exists_spread (F := (u₃ O D).charpoly (d₃ D) (frob v)) H.prime (noeth std₃ (tripleSolutionIdeal_le_iff.1 H.mem).1) H.char _ fin H.comap.ge
    ((Set.countable_iUnion fun a => c.image (TripodSolutions.leg O D (vx D a))).insert r) (Matrix.charpoly_monic _) R.prime le
    fun _ _ _ φ k => spread_root _ φ k (root_l _ _) (R.indep v hv)
  rw [charpoly_map] at s
  refine ⟨N, z, lz, l, mt (h r (.inl rfl)) ne, s, fun a ha => ⟨AlgHom.ext fun x => ?_,
    fun x m k => Set.disjoint_left.1 (dj _ (H.leg a ha)) m (h _ (.inr (Set.mem_iUnion.2 ⟨a, x, m, rfl⟩)) k), _, H.leg a ha, fun _ m => l m⟩⟩
  simp only [← e, AlgHom.comp_apply, (RingHom.sub_mem_ker_iff z).1 (l (H.mem (leg_comps a x))), Subalgebra.coe_val]

end ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents

end
