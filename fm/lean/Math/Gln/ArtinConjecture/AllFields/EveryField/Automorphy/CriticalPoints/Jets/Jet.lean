import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.DiagonalConjugation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.Finiteness
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {O C : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [Algebra O C] {n : ℕ} {E 𝒦 : PField p}

section
variable {R G : Type} [CommRing R] [Algebra O R] [Group G] [TopologicalSpace G]

theorem cont_mat {x : G → Mat n R} : IsCont O x ↔ ∀ i k, IsCont O (x · i k) :=
  ⟨fun h i k => h.map (Matrix.entryLinearMap O R i k), fun h => IsCont.pi (X := Fin _ → R) fun i => .pi (h i)⟩

variable (O) in
structure IsRep (x : G → Mat n R) : Prop where
  one : x 1 = 1
  mul : ∀ g h, x (g * h) = x g * x h
  cont : IsCont O x

variable (O S) in
structure IsSolO (π : Par D.K n R) (Q : EveryFieldAutomorphy.Sol D.K n R) : Prop where
  δ_mul : ∀ v g h i, π.δ v (g * h) i = π.δ v g i * π.δ v h i
  δ_cont : ∀ v i, IsCont O (π.δ v · i)
  δ_tors : ∀ (v : WildPrime D.K) (g : Dec v.1) i, ↑g ∈ Tors v.1 → π.δ v g i = 1
  rep : IsRep O Q.x
  comp : ∀ v, IsRep O (Q.c v)
  unr : ∀ g ∈ inertiaOff D.K.G S.set, Q.x g = 1
  chart : ∀ v : TamePrime D.K, Q.x (tau v.1) = 1 + ∑ i, Q.η v i • (Q.x (frob v.1) - 1) ^ i.1
  η_zero : ∀ v : TamePrime D.K, v.1 ∉ S.primes → Q.η v = 0
  frame : ∀ (v : WildPrime D.K) (g : Dec v.1), Q.x g * Q.j v = Q.j v * Q.c v g

def ofLast (t : Fin n → R) (u : Mat n R → Mat n R) (π : Par D.K n R) (Q : EveryFieldAutomorphy.Sol D.K n R) : Sol D.K n R :=
  ⟨⟨π, t, fun v g => ⟨u (Q.c v g), 0⟩⟩, fun g => ⟨u (Q.x g), 0⟩, Q.η, fun v => ⟨u (Q.j v), 0⟩⟩

theorem IsSolO.isPlain_plain_ofLast {π : Par D.K n R} {Q} (h : IsSolO O S π Q) {t} {u : Mat n R →ₗ[R] Mat n R} (one : u 1 = 1) (mul : ∀ x y, u (x * y) = triangularAlgebraMul t (u x) (u y)) :
    IsPlainSolution 0 D.K.G O S (plain (ofLast t u π Q) Empty.elim) := by
  set P := plain (ofLast t u π Q) Empty.elim
  have mul (x y) : u (x * y) = P.mul 0 (u x) (u y) := by rw [Pl.mul, dmul_zero_exp_eq_omul]; exact mul x y
  have r (g : D.K.G) : P.r g = u (Q.x g) := dif_pos g.2
  have o {y} (e : y = 1) : u y = 1 := by rw [e, one]
  have r1 : P.r 1 = 1 := (r 1).trans (o h.rep.one)
  have ca {v} (m : carry D v ∈ D.K.G) : carry D v = 1 := if_pos (base_eq_of_carry m)
  refine ⟨⟨h.δ_mul, h.δ_cont, h.δ_tors, fun _ _ => rfl, fun v => o (h.comp v).one, fun v a b => (congrArg u ((h.comp v).mul a b)).trans (mul ..),
    fun v => cont_mat.1 ((h.comp v).cont.map (u.restrictScalars O)), fun v m => ?_⟩, ?_, fun g a k b => ?_,
    by simp only [r]; exact cont_mat.1 (h.rep.cont.map (u.restrictScalars O)), fun g => by rw [r]; rfl, fun g m => (r g).trans (o (h.unr g m)), fun v => ?_, h.η_zero, fun _ => rfl,
    fun v g => by rw [r]; exact (mul ..).symm.trans ((congrArg u (h.frame v g)).trans (mul ..)),
    fun v m => by rw [ca m, r1, Pl.mul, isAssociativeExponents_zero.one_mul, star_of_mem (one_mem _), base_eq_of_carry m]⟩
  · have u := (carry_spec v).1
    have e := base_eq_of_carry m
    generalize base D v = w at *
    subst e
    intro g h e
    obtain rfl : g = h := by simpa [ca m] using e
    exact ⟨(star_of_mem (D.K.le m)).symm, by rw [if_pos u]⟩
  · rintro g (m | rfl | rfl)
    exacts [dif_neg m, r1, dif_neg fun m => D.c_notMem (D.K_le_k m)]
  · rw [star_of_mem (D.K.le a), r ⟨g, a⟩, r ⟨k, b⟩, ← mul, ← h.rep.mul, ← r]; rfl
  · have pow (y) (k : ℕ) : u (y ^ k) = (P.mul 0 (u y))^[k] 1 := by
      induction k with
      | zero => exact o (pow_zero _)
      | succ k ih => rw [iterate_succ_apply', pow_succ', mul, ih]
    simp only [r, h.chart v, map_add, map_sum, map_smul, pow, map_sub, one]; rfl

def blockOf (P : Pl D Empty (2 * D.b) R) : Blk D R :=
  ⟨P.w, fun v => P.δ v, fun v g => if up v.1.1 then toMat P.t (P.c v g).y else (toMat P.t (P.c v g).yᵀ)ᵀ⟩

theorem block_comp (x : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] R) : (uB O D).map (x.comp (blockP O D _ 0)) = blockOf ((uP O D Empty _).map x) := by
  refine (congrArg (Blk.map x) (Blk.map_hom (RankInduction₂.Rep.block_mem D (P := (uP O D Empty _).toLoc) (fun a => Pl.uP_mem' (.inl (.loc a))) (zero_add _).le))).trans ?_
  generalize uP O D Empty _ = P
  have a : (sh 0 : Fin D.N → Fin D.N) = id := by funext; simp [sh]
  have b : blockParameter₂ 0 _ P.t = P.t := by funext; simp [blockParameter₂]
  have c (y) : (toMat P.t y).map x = _ := map_toMat P.t x.toRingHom y
  simp only [Blk.map, Loc.block, a, b, Matrix.submatrix_id_id, apply_ite (Matrix.map · x), Matrix.transpose_map, c]; rfl

theorem universalPlainSolution_map_comp_toK (x : PlainUniversalRingEmpty O D n →ₐ[O] R) : (uP O D Empty n).map (x.comp (toK O D Empty n)) = ((uP O D Empty n).map x).toK :=
  (congrArg (Pl.map x) (Pl.map_hom (O := O) (P := (uP O D Empty n).toK) (Pl.plain_mem (fun a => Pl.uP_mem' (.inl a)) nofun))).trans (Pl.plain_map x.toRingHom ..)

theorem data_comp (x : PlainUniversalRingEmpty O D n →ₐ[O] R) : (uT O D.K n).map (x.comp (plainDataHom O D n)) = ((uP O D Empty n).map x).dat :=
  (congrArg (Dat.map x) (Dat.map_hom (RankInduction₂.Rep.dat_mem (P := (uP O D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)))).trans (Sol.dat_map _ x.toRingHom).symm

def plainSolutionBlock (d : Fin D.N → Rˣ) (π : Par D.K (2 * D.b) R) (Q : EveryFieldAutomorphy.Sol D.K (2 * D.b) R) : Blk D R :=
  ⟨π.w, fun v => π.δ v, fun v g => cj (if up v.1.1 then d else d⁻¹) (Q.c v g)⟩

theorem repAt_plainSolutionBlock (d : Fin D.N → Rˣ) (π Q) {v : DistinguishedWildPrimes D} (e : 𝒦.fixingSubgroup ≃ₜ* Dec v.1.1) (s) : repAt (plainSolutionBlock d π Q) e s = cj d (EveryFieldAutomorphy.side (Q.c v) (e s)) := by
  simp only [repAt, EveryFieldAutomorphy.side, plainSolutionBlock]; split_ifs <;> simp [transpose_diagonal_conj]

theorem parB_le {Y} {U : Pins D Y 𝒦} (hU : Carried U) {y : 𝔹 O D →ₐ[O] R} {P} (e : (uB O D).map y = P) (ρ : InV D → _ → Mat (2 * D.b) R) (δ : InV D → _ → Fin D.N → R)
    (a : ∀ (v : DistinguishedWildPrimes D) s, repAt P (u := v) (U.e v) s = ρ (U.π v) s) (b : ∀ (v : DistinguishedWildPrimes D) s, chrAt P (u := v) (U.e v) s = δ (U.π v) s) : parallelBlockIdeal O D ≤ RingHom.ker y := by
  refine Ideal.span_le.2 ?_
  rintro r ⟨v, u, g, h, eu, c, i, k, hr⟩
  suffices P.δ v g = P.δ u (if up v.1.1 then h else h⁻¹) ∧ P.c v g i k = if up v.1.1 then P.c u h i k else P.c u h⁻¹ k i by
    subst e
    obtain rfl | rfl := hr <;> refine (RingHom.sub_mem_ker_iff y).2 ?_
    exacts [congrFun this.1 i, this.2.trans (apply_ite y ..).symm]
  clear hr
  have uu : up u.1.1 := eu ▸ Lo.up_base _
  have π : U.π v = U.π u := Subtype.ext ((hU v).1.trans (((hU u).1.trans ((congrArg _ eu).trans (Lo.base_base _))).symm))
  obtain ⟨s, rfl⟩ := (U.e v).surjective g
  obtain rfl : h = U.e u s := Subtype.ext <| Subtype.ext <| (mul_left_cancel (c.symm.trans ((hU v).2 s))).trans <|
    congrArg (fun u => (U.e u s).1.1) (Subtype.ext ((hU v).1.trans eu.symm))
  have a (s) := (a v s).trans ((congrArg (ρ · s) π).trans (a u s).symm)
  have b (s) := (b v s).trans ((congrArg (δ · s) π).trans (b u s).symm)
  have key (e : 𝒦.fixingSubgroup ≃ₜ* Dec v.1.1) (f : _ ≃ₜ* Dec u.1.1) (a : ∀ s, repAt P e s = repAt P f s) (b : ∀ s, chrAt P e s = chrAt P f s) :
      P.δ v (e s) = P.δ u (if up v.1.1 then f s else (f s)⁻¹) ∧ P.c v (e s) i k = if up v.1.1 then P.c u (f s) i k else P.c u (f s)⁻¹ k i := by
    simp only [repAt, chrAt, EveryFieldAutomorphy.side, if_pos uu] at a b
    rw [← map_inv]
    split_ifs at a b ⊢ <;> rw [← a, ← b] <;> simp
  exact key _ _ a b
end

variable {R : ArtinLocalAlgebra C} [Algebra O R] [IsScalarTower O C R] {z : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] C}

structure IsJet (M : Model S z) (π : Par D.K (2 * D.b) R) (Q : EveryFieldAutomorphy.Sol D.K (2 * D.b) R) : Prop extends IsSolO O S π Q where
  wt : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) h, (RankInduction₂.blk D 0).wt v i = some h → g.1.1 ∈ v.1.1.place.I → π.δ v g i = epow O g.1 h
  tri : ∀ v ∉ DistinguishedWildPrimes D, ∀ g i, Q.c v g i i = π.δ v g i ∧ ∀ k, Out (up v.1) i k → Q.c v g i k = 0
  par : π.map R.r = M.P.toPar.map fun a => algebraMap _ C a.1
  res : Q.map R.r = M.sol.map (algebraMap _ C)

variable {M : Model S z} {π : Par D.K (2 * D.b) R} {Q : EveryFieldAutomorphy.Sol D.K (2 * D.b) R} (h : IsJet M π Q) {s : Fin (2 * D.b) → R}
include h

theorem IsJet.centre_eq (hs : R.r ∘ s = fun j => algebraMap _ C (M.s j).1) {u} (hu : ∀ y, symLinearMap₃ s (u y) = y) :
    (ofLast (s ^ 2) u π Q).map R.r = M.P.toSol.map fun a => algebraMap _ C a.1 := by
  let ι := (algebraMap _ C).comp (IntegerSubring₂ M.E).subtype
  have key (y : Mat _ R) (a : El _ _) (z : a.e = 0) (e : y.map R.r.toRingHom = (symLinearMap₃ M.s a.y).map ι) : El.map R.r ⟨u y, 0⟩ = a.map ι := by
    refine El.ext ((symLinearMap_bijective (s := ι ∘ M.s) fun j => Ne.isUnit (by simpa [ι] using M.ne j)).1 ?_) (funext fun _ => by simp [z])
    rw [← hu y, symLinearMap_map, symLinearMap_map] at e
    exact (congrArg (symLinearMap₃ · _) hs.symm).trans e
  refine RankInduction₂.Sol.ext (congrArg Par.w h.par) (congrArg Par.δ h.par) (funext fun j => ?_) (funext₂ fun v g => key _ _ (M.isPlainSolution₂.c_e v g) (congrArg (·.c v g) h.res))
    (funext fun g => key _ _ (by rw [M.isPlainSolution₂.x]) (congrArg (·.x g) h.res)) (congrArg EveryFieldAutomorphy.Sol.η h.res) (funext fun v => key _ _ (M.isPlainSolution₂.j_e v) (congrArg (·.j v) h.res))
  change R.r (s j ^ 2) = ι (M.P.t j)
  rw [← M.sq, map_pow, map_pow]; exact congrArg (· j ^ 2) hs

theorem IsJet.isBlk {B : Type} [CommRing B] [Algebra O B] {j : B →ₐ[O] R} (inj : Injective j) {d} {P : Blk D B} (e : P.map j = plainSolutionBlock d π Q)
    (ct : ∀ {X : Type} [TopologicalSpace X] {u : X → B}, (IsCont O fun t => j (u t)) → IsCont B u) : IsBlk O P := by
  have δ (v g i) : j (P.δ v g i) = π.δ v g i := congrArg (·.δ v g i) e
  have c (v g) : j.mapMatrix (P.c v g) = cj _ (Q.c v g) := congrArg (·.c v g) e
  exact ⟨fun v i => ⟨fun _ _ => inj (by simp only [map_mul, δ, h.δ_mul]), ct (by simpa only [δ] using h.δ_cont v i), fun g t => inj (by rw [δ, h.δ_tors _ _ _ t, map_one])⟩,
    fun v g i k a b => inj (by rw [δ, h.wt v g i k a b, FlaggedLoci.map_epow]),
    fun v a b => Matrix.map_injective inj (show j.mapMatrix _ = j.mapMatrix _ by simp only [map_mul, c, (h.comp _).mul]),
    fun v i k => ct ((cont_mat.1 ((h.comp v).cont.map ((cj (if up v.1.1 then d else d⁻¹)).toLinearMap.restrictScalars O)) i k).congr fun g => (congrFun₂ (c v g) i k).symm)⟩

theorem IsJet.blockTri (un : ∀ j, IsUnit (s j)) {u} (hu : ∀ y, symLinearMap₃ s (u y) = y) {B : Type} [CommRing B] [Algebra O B] (x : B →ₐ[O] R) {P : Loc D.K _ B}
    (e : P.map x = (ofLast (s ^ 2) u π Q).toLoc) {r} (m : BlockTri D 0 P r) : x r = 0 := by
  have off {v} {i : Fin D.N} (e : (RankInduction₂.blk D 0).wt v i = none) : v ∉ DistinguishedWildPrimes D := fun m => by
    cases e.symm.trans (Lo.blk_wt.2 ⟨⟨m, Nat.zero_le _, i.2.trans_eq (zero_add _).symm⟩, rfl⟩)
  have c (v g i k) : x ((P.c v g).y i k) = u (Q.c v g) i k := congrArg (fun P => (P.c v g).y i k) e
  cases m with
  | tri v a i k o w => rw [c, ← (isUnit_sw un i k).mul_right_eq_zero, ← symLinearMap_apply, hu, (h.tri v (w.elim off off) a i).2 k o]
  | chr v a i w => rw [map_sub, sub_eq_zero, c, ← symLinearMap_diag s (u _), hu, (h.tri v (off w) a i).1]; exact congrArg (·.δ v a i) e.symm
  | tors v a i => exact congrArg (fun P => (P.c v a).e i) e

omit h in
theorem ofLast_eq {d} (hd : ∀ y, toMat (s ^ 2) y = cj d (symLinearMap₃ s y)) {u} (hu : ∀ y, symLinearMap₃ s (u y) = y) :
    blockOf (plain (ofLast (s ^ 2) u π Q) Empty.elim) = plainSolutionBlock d π Q ∧ (plain (ofLast (s ^ 2) u π Q) Empty.elim).dat = datOf π Q := by
  refine ⟨Blk.ext rfl rfl (funext₂ fun v g => ?_), Dat.ext rfl rfl rfl (funext₂ fun v i => ?_)⟩
  all_goals simp only [blockOf, plainSolutionBlock, datOf, Sol.dat, Sol.mat, plain, Pl.push, ofLast, id]
  · split_ifs <;> simp only [hd, transpose_diagonal_conj, symLinearMap_transpose, Matrix.transpose_transpose, hu]
  · rw [hd, hu, ← charpoly_diagonal_conj (Q.x _ - 1) d, map_sub, map_one]

theorem IsJet.blks_le_ker_comp {B : Type} [CommRing B] [Algebra O B] [IsCNL B] {j : B →ₐ[O] R} (inj : Injective j) {d} (g : 𝔹 O D →ₐ[O] B) (_ : IsLocalHom g)
    (e : (uB O D).map (j.comp g) = plainSolutionBlock d π Q) (ct : ∀ {X : Type} [TopologicalSpace X] {u : X → B}, (IsCont O fun t => j (u t)) → IsCont B u) :
    blks O D ≤ RingHom.ker (j.comp g) := fun _ m =>
  (congrArg j ((blks_le_ker_iff_isBlk g).2 (h.isBlk inj (d := d) (P := (uB O D).map g) e ct) m)).trans (map_zero j)

omit h in
theorem plainSolutionIdeal_le {B : Type} [CommRing B] [Algebra O B] [IsCNL B] {j : B →ₐ[O] R} (inj : Injective j) (g : PlainUniversalRingEmpty O D n →ₐ[O] B) [IsLocalHom g]
    (pl : IsPlainSolution 0 D.K.G O S ((uP O D Empty n).map (j.comp g))) (ct : ∀ {X : Type} [TopologicalSpace X] {u : X → B}, (IsCont O fun t => j (u t)) → IsCont B u) :
    plainSolutionIdeal O 0 D.K.G S ≤ RingHom.ker (j.comp g) := by
  have key (P : Pl D Empty n B) (u : P.Units 0) (pl : IsPlainSolution 0 D.K.G O S (P.map j.toRingHom)) : IsPlainSolution 0 D.K.G B S P :=
    .of_maps (A := fun _ => O) isAssociativeExponents_zero (fun _ : Unit => j.toRingHom) (fun e => inj (e ())) (fun c => ct (c ())) u fun _ => pl
  have st : Std D (0 : Exp Empty n) D.K.G := ⟨isAssociativeExponents_zero, .inl rfl⟩
  have le := (st.plainSolutionIdeal_le g).2 (key ((uP O D Empty n).map g) (isAssociativeExponents_zero.units (Pl.uP_mem g)) pl)
  exact fun _ m => (congrArg j (le m)).trans (map_zero j)

omit h in
theorem exists_plain_jet {z : PlainUniversalRingEmpty O D n →ₐ[O] C} (M : Model S z) (hC : Bounded O C) {P : Pl D Empty n R} (fg : (Submodule.span O (.range P.co)).FG)
    (res : P.map R.r.toRingHom = M.P.toK.map ((algebraMap _ C).comp (IntegerSubring₂ M.E).subtype)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (g : PlainUniversalRingEmpty O D n →ₐ[O] B) (j : B →ₐ[O] R), IsLocalHom g ∧ Injective j ∧ (uP O D Empty n).map (j.comp g) = P ∧
      (∀ a, IsIntegral O (j.comp g a)) ∧ centre (j.comp g) = z.comp (toK O D Empty n) ∧
      ∀ {X : Type} [TopologicalSpace X] {u : X → B}, (IsCont O fun t => j (u t)) → IsCont B u := by
  have sm : ∀ a, M.P.toK.co a ∈ maximalIdeal (IntegerSubring₂ M.E) := Pl.plain_mem (fun a => M.small (.inl a)) (·.elim)
  obtain ⟨B, _, _, _, _, g, j, l, inj, co, ct⟩ := exists_ring hC fg fun a => ⟨(M.P.toK.co a).1, EveryFieldAutomorphy.IntegerSubring₂.not_isUnit.1 (sm a),
    by have := Pl.co_inj.1 res a; rw [Pl.co_map, Pl.co_map] at this; exact this⟩
  have e : (uP O D Empty _).map (j.comp g) = P := Pl.co_inj.2 fun a => by rw [Pl.co_map, uP, Pl.co_of]; exact co a
  have int (a) : IsIntegral O (j.comp g a) := (Algebra.IsIntegral.isIntegral (g a)).map j
  refine ⟨B, _, _, ‹_›, g, j, l, inj, e, int, ?_, ct⟩
  generalize j.comp g = x at e int
  have : (uP O D Empty _).map (centre x) = (uP O D Empty _).map (z.comp (toK O D Empty _)) := by
    rw [universalPlainSolution_map_comp_toK, M.eq]
    rw [Pl.plain_map, ← e] at res
    exact res.trans (congrArg (plain _) (Subsingleton.elim ..))
  exact ser_ext (fun _ => (int _).map R.r) fun a => by simpa only [Pl.co_map, uP, Pl.co_of] using Pl.co_inj.1 this a

omit h in
theorem exists_inv {R : Type} [CommRing R] {s : Fin n → R} (un : ∀ j, IsUnit (s j)) :
    ∃ u : Mat n R →ₗ[R] Mat n R, (∀ y, symLinearMap₃ s (u y) = y) ∧ u 1 = 1 ∧ ∀ x y, u (x * y) = triangularAlgebraMul (s ^ 2) (u x) (u y) := by
  obtain ⟨u, hu⟩ : ∃ u : Mat n R →ₗ[R] Mat n R, ∀ y, symLinearMap₃ s (u y) = y :=
    ⟨(LinearEquiv.ofBijective _ (symLinearMap_bijective un)).symm.toLinearMap, (LinearEquiv.ofBijective _ (symLinearMap_bijective un)).apply_symm_apply⟩
  exact ⟨u, hu, (symLinearMap_bijective un).1 (by rw [hu, symLinearMap_one]), fun _ _ => (symLinearMap_bijective un).1 (by rw [symLinearMap_mul, hu, hu, hu])⟩

theorem IsJet.centre_plain (hs : R.r ∘ s = fun j => algebraMap _ C (M.s j).1) {u} (hu : ∀ y, symLinearMap₃ s (u y) = y) :
    (plain (ofLast (s ^ 2) u π Q) Empty.elim).map R.r.toRingHom = M.P.toK.map ((algebraMap _ C).comp (IntegerSubring₂ M.E).subtype) := by
  rw [Pl.plain_map, Pl.plain_map]; exact congrArg₂ plain (h.centre_eq hs hu) (Subsingleton.elim ..)

theorem IsJet.exists_hom (hC : Bounded O C) (hs : R.r ∘ s = fun j => algebraMap _ C (M.s j).1) (un : ∀ j, IsUnit (s j)) {d} (hd : ∀ y, toMat (s ^ 2) y = cj d (symLinearMap₃ s y)) :
    ∃ x : PlainUniversalRingEmpty O D _ →ₐ[O] R, centre x = z.comp (toK O D Empty _) ∧ (uB O D).map (x.comp (blockP O D _ 0)) = plainSolutionBlock d π Q ∧ blks O D ≤ RingHom.ker (x.comp (blockP O D _ 0)) ∧
      (∀ a, IsIntegral O (x a)) ∧ (uT O D.K _).map (x.comp (plainDataHom O D _)) = datOf π Q ∧
      plainSolutionIdeal O 0 D.K.G S ⊔ .span {r | BlockTri D 0 (uP O D Empty _).toLoc r} ≤ RingHom.ker x := by
  obtain ⟨u, hu, one, mul⟩ := exists_inv un
  have pl := h.toIsSolO.isPlain_plain_ofLast one mul
  obtain ⟨bl, da⟩ := ofLast_eq (π := π) (Q := Q) hd hu
  obtain ⟨B, _, _, _, g, j, _, inj, e, int, c, ct⟩ := exists_plain_jet M hC pl.fg (h.centre_plain hs hu)
  rw [← e] at pl bl da
  rw [← block_comp] at bl
  refine ⟨j.comp g, c, bl, ?_, int, (data_comp _).trans da, sup_le (plainSolutionIdeal_le inj g pl ct) (Ideal.span_le.2 fun r m => ?_)⟩
  · rw [AlgHom.comp_assoc] at bl ⊢
    exact h.blks_le_ker_comp inj _ (RankInduction₂.Rep.local_comp g (blockP O D _ 0)) bl ct
  · exact h.blockTri un hu (j.comp g) (P := (uP O D Empty _).toLoc) (congrArg (·.toLoc) e) m

theorem IsJet.reframe {d} {P : Blk D R} (w : P.w = π.w) (δ : P.δ = (plainSolutionBlock d π Q).δ)
    (c : ∀ v, ∃ γ : Mat _ R, γ.map R.r = 1 ∧ ∀ g, (plainSolutionBlock d π Q).c v g * γ = γ * P.c v g) : ∃ Q', IsJet M π Q' ∧ plainSolutionBlock d π Q' = P ∧ datOf π Q' = datOf π Q := by
  let r : Mat (2 * D.b) R →+* _ := R.r.toRingHom.mapMatrix
  have (v : WildPrime D.K) : ∃ γ : (Mat _ R)ˣ, r γ = 1 ∧ (v ∉ DistinguishedWildPrimes D → γ = 1) ∧ ∀ m g, cj (if up v.1 then d else d⁻¹) (γ⁻¹.1 * (Q.c v g * γ.1)) = P.c ⟨v, m⟩ g := by
    by_cases m : v ∈ DistinguishedWildPrimes D
    swap; exact ⟨1, map_one r, fun _ => rfl, (absurd · m)⟩
    obtain ⟨γ, (o : γ.map R.r.toRingHom = 1), e⟩ := c ⟨v, m⟩
    dsimp only [plainSolutionBlock] at e
    generalize (if up v.1 then d else d⁻¹) = d at *
    have o : r (cj d⁻¹ γ) = 1 := (diagonalConj_map ..).trans (by rw [o, map_one])
    obtain ⟨u, q⟩ : IsUnit (cj d⁻¹ γ) := (Matrix.isUnit_iff_isUnit_det _).2 (unit_of_r ((R.r.toRingHom.map_det _).trans_ne (by rw [o]; simp)))
    refine ⟨u, q ▸ o, absurd m, fun _ g => ?_⟩
    have q : cj d u = γ := by rw [q, diagonalConj_diagonalConj_inv]
    rw [map_mul, map_mul, q, e, ← q, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]
  choose γ o off e using this
  have o' (v) : r ↑(γ v)⁻¹ = 1 := by simpa only [map_mul, o, mul_one, map_one] using congrArg r (γ v).inv_mul
  refine ⟨⟨Q.x, Q.η, fun v => Q.j v * (γ v).1, fun v g => (γ v)⁻¹.1 * (Q.c v g * (γ v).1)⟩, ⟨⟨h.δ_mul, h.δ_cont, h.δ_tors, h.rep, fun v => ?_, h.unr, h.chart, h.η_zero, fun v g => ?_⟩,
    h.wt, fun v m => by simpa [off v m] using h.tri v m, h.par, .trans ?_ h.res⟩, Blk.ext w.symm δ.symm (funext₂ fun v => e v v.2), rfl⟩
  · exact ⟨by simp only [(h.comp v).one, one_mul, Units.inv_mul], fun _ _ => by simp only [(h.comp v).mul, mul_assoc, Units.mul_inv_cancel_left],
      (IsCont.const _).mul ((h.comp v).cont.mul (.const _))⟩
  · simp only [← mul_assoc, h.frame, Units.mul_inv_cancel_right]
  · exact EveryFieldAutomorphy.Sol.ext rfl rfl (funext fun v => show r (_ * _) = r _ by rw [map_mul, o, mul_one])
      (funext₂ fun v g => show r (_ * _) = r _ by rw [map_mul, map_mul, o, o', mul_one, one_mul])

theorem IsJet.onC (hC : Bounded O C) {V} (H : HoldsAt V (z.comp (blockP O D _ 0))) (par : ∀ d (y : 𝔹 O D →ₐ[O] R), (uB O D).map y = plainSolutionBlock d π Q → parallelBlockIdeal O D ≤ RingHom.ker y)
    (tr : ∀ d (u : DistinguishedWildPrimes D), ∃ (𝒦 : PField p) (_ : FiniteDimensional ℚ_[p] 𝒦) (e : 𝒦.fixingSubgroup ≃ₜ* Dec u.1.1), IsPin D e ∧ DetAt C (plainSolutionBlock d π Q) e ∧ PeriodsAt C (plainSolutionBlock d π Q) e) :
    ∃ (m : ℕ) (x : PlainUniversalRingEmpty O D _ →ₐ[O] R), centre x = z.comp (toK O D Empty _) ∧ onC V S m _ 0 ≤ RingHom.ker x ∧ (uT O D.K _).map (x.comp (plainDataHom O D _)) = datOf π Q := by
  obtain ⟨s, hs, un⟩ : ∃ s : _ → R, (R.r ∘ s = fun j => algebraMap _ C (M.s j).1) ∧ ∀ j, IsUnit (s j) :=
    ⟨fun j => algebraMap C R (algebraMap _ C (M.s j).1), funext fun _ => R.r.commutes _, fun j => unit_of_r (by simpa using M.ne j)⟩
  obtain ⟨d, hd⟩ := exists_diag un
  have ext {R : Type} [CommRing R] [Nontrivial R] [Algebra O R] {x y : 𝔹 O D →ₐ[O] R} (e : (uB O D).map x = (uB O D).map y) (int : ∀ a, IsIntegral O (x a)) : x = y :=
    ser_ext (fun _ => int _) fun a => by simpa only [RankInduction₂.Rep.blk_co_map, uB, RankInduction₂.Rep.blk_co_of] using congrArg (·.co a) e
  obtain ⟨x, c, bl, le, int, -⟩ := h.exists_hom hC hs un hd
  have H := H R (x.comp (blockP O D _ 0)) (ext (x := (centre x).comp (blockP O D _ 0)) (by rw [c, block_comp, block_comp, universalPlainSolution_map_comp_toK]; rfl) fun _ => (int _).map R.r) (sup_le le (par d _ bl))
  rw [bl] at H
  obtain ⟨m, y, le, w, δ, γ⟩ := H (tr d)
  obtain ⟨Q', h, e, da⟩ := h.reframe w δ γ
  obtain ⟨x, c, bl, -, int, dx, l⟩ := h.exists_hom hC hs un hd
  obtain rfl := ext (bl.trans e) fun _ => int _
  exact ⟨m, x, c, sup_le l (Ideal.map_le_iff_le_comap.2 le), dx.trans da⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
