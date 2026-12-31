import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RealTripod.MatrixAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function
open Form (tmul_assoc tmul_one one_tmul lowInv lowInv_mul comp_vec comp_nil)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {D : Setting p} {S : D.K.Lev} {E : Scal O} (z : U₃ O D →ₐ[O] E.Λ)
  (B : Type) {B' : Type} [CommRing B] [CommRing B'] [Algebra E.κ B] [Algebra E.κ B'] (o : Lo.TriangularComponentFamily D (2 * D.b) E.κ) (X : Set (WildPrime D.K))
  (s n : Fin 3 → B) (m : Mat 2 B) (v : WildPrime D.K) (g h : Dec v.1)

def un (q : Fin (n₃ D) ⊕ Fin 3) : E.κˣ := if h : z (parameters₂ (u₃ O D) q) = 0 then 1 else .mk0 (algebraMap _ _ (z (parameters₂ (u₃ O D) q))) (by simpa)
def residueValue₂ (a : U₃ O D) : B := algebraMap E.κ B (algebraMap E.Λ E.κ (z a))
def cs : Mat (n₃ D) B := ((u₃ O D).c v g).y.map (residueValue₂ z B)
def top : Mat (2 * D.b) E.κ := .of fun i k => bl (un z) (up v.1) i k (cs z E.κ v g) 0 0
variable {B}
def cm : Mat (n₃ D) B := cs z B v g + tn (un z) (up v.1) (o v g) m
def loc : Loc D.K (n₃ D) B := ⟨⟨0, fun v g i => residueValue₂ z B ((u₃ O D).δ v g i)⟩, par (un z) s ∘ .inl, fun v g => ⟨cm z o m v g, 0⟩⟩
def dg (a : B) : Mat 2 B := !![1, 0, 0; 0, 1, 0; 0, 0, a]
def dd : Mat (2 * D.b) E.κ := if up v.1 then top z v g * o v h + o v g * top z v h else top z v h * o v g + o v h * top z v g

structure Coc : Prop where
  mul : ∀ v g h, o v (g * h) = dd z o v g h
  cont : ∀ v i k, IsCont E.Λ (o v · i k)

def mask : Fin 3 → B := if v ∈ X then n else ![if v ∈ DistinguishedWildPrimes D then n 0 else 0, 0, 0]
def cj : Mat 2 B := tmul s (lowInv s n) (tmul s m (low n))
def fr : Mat (n₃ D) B := oneTensorSwitch (un z) (up v.1) (low (mask X n v)) (lowInv s (mask X n v))
def rf : Mat (n₃ D) B := oneTensorSwitch (un z) (up v.1) (lowInv s (mask X n v)) (low (mask X n v))
def turn (P : Pl D (Fin 3) (n₃ D) B) : Pl D (Fin 3) (n₃ D) B := { P with
  c := fun v g => ⟨mu (un z) s (rf z X s n v) (mu (un z) s (P.c v g).y (fr z X s n v)), 0⟩, j := fun v => ⟨mu (un z) s (P.j v).y (fr z X s n v), 0⟩ }

variable {z o X s n m v g h} (f : B →ₐ[E.κ] B') {P : Pl D (Fin 3) (n₃ D) B}

theorem map_cs : (cs z B v g).map f = cs z B' v g := Matrix.ext fun _ _ => f.commutes _
theorem map_loc : (loc z o s m).map f = loc z o (f ∘ s) (m.map f) :=
  Loc.ext (map_zero f) (funext₃ fun _ _ _ => f.commutes _) (funext fun _ => map_par f _) <| funext₂ fun _ _ =>
    El.ext ((Matrix.map_add f (map_add f) _ _).trans (congrArg₂ _ (map_cs f) (map_tensorMatrix f))) (funext fun _ => map_zero f)

theorem map_mu (x y) : (mu (un z) s x y).map f = mu (un z) (f ∘ s) (x.map f) (y.map f) := by
  rw [mu, mu, ← funext (map_par (u := un z) (s := s) f)]; exact map_scaledMul f.toRingHom
theorem map_mask : f ∘ mask X n v = mask X (f ∘ n) v := by unfold mask; split_ifs <;> simp [comp_vec, comp_nil]
theorem map_turn : (turn z X s n P).map f = turn z X (f ∘ s) (f ∘ n) (P.map f) := by
  refine Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ (funext fun _ => map_zero f)) rfl rfl (funext fun v => El.ext ?_ (funext fun _ => map_zero f))
    rfl rfl <;> simp [turn, map_mu, fr, rf, map_oneTensorSwitch, map_low, map_lowInv, map_mask]

theorem turn_zero (c : ∀ v g, (P.c v g).e = 0) (j : ∀ v, (P.j v).e = 0) : turn z X s 0 P = P := by
  have this (v) : mask X (0 : Fin 3 → B) v = 0 := by simp [mask]
  refine Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ (c v g).symm) rfl rfl (funext fun v => El.ext ?_ (j v).symm) rfl rfl <;>
    simp only [turn, fr, rf, this, low_zero, lowInv_zero, oneTensorSwitch_one, mu, ok₃.one_mul, ok₃.mul_one]

theorem turn_turn {a b c} (e : tmul s (low a) (low b) = low c) : turn z X s b (turn z X s a P) = turn z X s c P := by
  have k (v) : tmul s (low (mask X a v)) (low (mask X b v)) = low (mask X c v) := by
    have : c 0 = a 0 + b 0 := by simpa [low, Form.tmul_eq] using congrFun₂ e.symm 1 0
    simp only [mask, this]; split_ifs; exact e; all_goals legs
  have l (v) : fr z X s c v = mu (un z) s (fr z X s a v) (fr z X s b v) := by simp only [fr, mu_sw_sw, k, lowInv_lowInv (k v)]
  have r (v) : rf z X s c v = mu (un z) s (rf z X s b v) (rf z X s a v) := by simp only [rf, mu_sw_sw, k, lowInv_lowInv (k v)]
  simp only [turn, l, r, mu, ok₃.assoc]

theorem par_off {u : _ → E.κˣ} {q} (h : q ∉ Set.range (sIx D)) : par u s q = algebraMap E.κ B (u q) := by
  rw [par, Finset.prod_eq_one fun a _ => if_neg fun e => h ⟨a, e.symm⟩, mul_one]

variable [IsScal p O] {μ : WildPrime D.K → ℤ} (sh : Shape μ z)
variable (E B) in
def ep (g : D.K.G) (k : ℤ) : B := algebraMap E.κ B (algebraMap E.Λ E.κ (epow O g k))
theorem dg_ep_zero (g : D.K.G) : dg (ep E B g 0) = 1 := by rw [Matrix.one_fin_three]; simp [dg, ep, epow]
theorem epsilonCharacter_mul (g h : D.K.G) (k) : ep E B (g * h) k = ep E B g k * ep E B h k := by simp only [ep, epow, map_mul, mul_zpow, Units.val_mul]

include sh
theorem un_sIx_eq_one (a) : un z (sIx D a) = 1 := dif_pos ((sh.parameterEqZeroIff _).2 ⟨a, rfl⟩)
theorem par_s (a) : par (un z) s (sIx D a) = s a := by simp [par, un_sIx_eq_one sh, sIx_inj.eq_iff]
theorem par_zero : par (un z) 0 = residueValue₂ z B ∘ parameters₂ (u₃ O D) := funext fun q => by
  by_cases m : q ∈ Set.range (sIx D)
  · rw [comp_apply, residueValue₂, (sh.parameterEqZeroIff q).2 m]; obtain ⟨a, rfl⟩ := m; simp [par_s sh]
  · rw [par_off m, un, dif_neg (mt (sh.parameterEqZeroIff q).1 m)]; rfl

theorem cs_tri : cs z B v g ∈ tri _ B (up v.1) := fun i k o => by
  have : z (((u₃ O D).c v g).y i k) = 0 := sh.flag.tri v g i k o
  simp [cs, residueValue₂, this]
theorem cs_low {i k} (l : k < i) (a) : bl (un z) (up v.1) i k (cs z B v g) a a = 0 :=
  (tri_iff _ (y := cs z B v g) (π := id) (σ := id) fun _ _ => rfl).1 (cs_tri sh) i k a a (.inr ⟨rfl, l⟩)

theorem cs_eq : cs z B v g = tn (un z) (up v.1) (top z v g) (dg (ep E B g.1 (μ v))) := eq_of_forall_bl_eq (un z) (up v.1) fun i k => by
  ext a b
  have d : dg (ep E B g.1 (μ v)) a b = if a = b then ep E B g.1 (if a = 2 then μ v else 0) else 0 := by
    fin_cases a <;> fin_cases b <;> simp [dg, ep, epow]
  rw [bl_tn_eq_smul, Matrix.smul_apply, d, top, Matrix.of_apply]
  obtain ne | rfl := ne_or_eq a b
  · cases up v.1 <;> simp [scaledBlock_apply, tr, cs, residueValue₂, sh.c v g a b, sh.c v g b a, ne, ne.symm]
  obtain l | l := lt_or_ge k i
  · rw [cs_low sh l, cs_low sh l, zero_smul]
  rw [scaledBlock_apply, scaledBlock_apply, sc_vx_eq_sc_vx_zero l, smul_assoc]; refine congrArg _ ?_
  cases up v.1 <;> simp only [tr, cs, residueValue₂, sh.c v g a a, ep, if_true, Bool.false_eq_true, if_false, Matrix.transpose_apply, Matrix.map_apply, map_mul,
    Algebra.smul_def, Algebra.algebraMap_self_apply] <;> exact mul_comm _ _

theorem bl_cm_eq_smul_add_smul (i k) : bl (un z) (up v.1) i k (cm z o m v g) = top z v g i k • dg (ep E B g.1 (μ v)) + o v g i k • m := by simp [cm, cs_eq sh]

theorem isFlaggedInOrder_of_upper {π : Equiv.Perm _} {σ} (h : ∀ a i, π (vx D a i) = vx D (σ a) i) (inj : Injective σ) (u : Upper m) (u' : Upper (m.submatrix σ σ)) :
    Flagged π (loc z o s m) := by
  refine ⟨rfl, fun v g => (tri_iff (un z) (y := cm z o m v g) h).2 fun i k a b l => ?_, fun v g x => ?_⟩
  · have : m (σ a) (σ b) = 0 := u' a b (by omega)
    simp only [bl_cm_eq_smul_add_smul sh, Matrix.add_apply, Matrix.smul_apply, this, smul_zero, add_zero]
    obtain l | l := l
    · have (r : B) : ∀ a b, a ≠ b → dg r a b = 0 := by simp [Fin.forall_fin_succ, dg]
      rw [this _ _ _ (inj.ne l.ne'), smul_zero]
    · exact smul_eq_zero_of_left (cs_low sh l.2 0) _
  · refine (add_eq_left.2 (of_upper (u := un z) (e := up v.1) (y := tn _ _ _ m) (fun i k a b l => by simp [u a b l]) x x (.inr rfl))).trans ?_
    exact congrArg (fun a => algebraMap E.κ B (algebraMap E.Λ E.κ a)) (sh.flag.chr v g x)

variable (wt : ∀ v ∈ X, μ v = 0) (off : ∀ v ∉ X, o v = 0)
include wt off in
theorem cm_conj : mu (un z) s (rf z X s n v) (mu (un z) s (cm z o m v g) (fr z X s n v)) = cm z o (cj s n m) v g := eq_of_forall_bl_eq (un z) (up v.1) fun i k => by
  simp only [rf, fr, bl_sw_conj, bl_cm_eq_smul_add_smul sh, add_tmul, tmul_add, smul_tmul, tmul_smul, mask]
  by_cases x : v ∈ X
  · rw [if_pos x, wt v x, dg_ep_zero, one_tmul, lowInv_mul, cj]
  · have (a r : B) : tmul s (lowInv s ![a, 0, 0]) (tmul s (dg r) (low ![a, 0, 0])) = dg r := by rw [dg]; legs
    rw [if_neg x, this, off v x]; simp

variable (pl : IsPlainSolution (d₃ D) D.K.G E.Λ S ((u₃ O D).map z))
include pl
omit [IsScal p O] sh in
theorem cs_one : cs z B v 1 = 1 :=
  (congrArg ((algebraMap E.κ B).comp (algebraMap E.Λ E.κ)).mapMatrix (pl.c_one v)).trans (map_one _)

theorem cs_mul : mu (un z) s (cs z B v g) (cs z B v h) = cs z B v (g * h) := by
  have k {B : Type} [CommRing B] [Algebra E.κ B] (s) : mu (un z) s (cs z B v g) (cs z B v h) =
      tn (un z) (up v.1) (if up v.1 then top z v g * top z v h else top z v h * top z v g) (dg (ep E B (g * h).1 (μ v))) := by
    have (a b : B) : tmul s (dg a) (dg b) = dg (a * b) := by unfold dg; legs
    rw [cs_eq sh, cs_eq sh, mu_tn_tn, this, this, Subgroup.coe_mul, epsilonCharacter_mul, mul_comm (ep E B h.1 _)]; split <;> rfl
  have : cs z E.κ v (g * h) = mu (un z) 0 (cs z E.κ v g) (cs z E.κ v h) := by
    rw [mu, par_zero sh]; exact (congrArg (Matrix.map · (algebraMap E.Λ E.κ)) (pl.c_mul v g h)).trans (map_scaledMul _)
  rw [k, cs_eq sh]; refine congrArg (tn _ _ · _) ?_
  ext i j; rw [top.eq_1 z v (g * h), this, k]; simp [dg]

include wt off
theorem cm_mul (sq : tmul s m m = 0) : mu (un z) s (cm z o m v g) (cm z o m v h) = cs z B v (g * h) + tn (un z) (up v.1) (dd z o v g h) m := by
  rw [cm, cm, mu, dmul_add_left, dmul_add_right, dmul_add_right, ← mu, cs_mul sh pl, add_assoc, add_right_inj]
  simp only [cs_eq sh, mu_tn_tn, sq, dd]
  by_cases x : v ∈ X
  · refine eq_of_forall_bl_eq (un z) (up v.1) fun i k => ?_
    cases up v.1 <;> simp [wt v x, dg_ep_zero, one_tmul, tmul_one, add_smul, add_comm]
  · simp [off v x]

variable [Algebra E.Λ B] [IsScalarTower E.Λ E.κ B]
theorem Coc.isPlLoc (c : Coc z o) (sq : tmul s m m = 0) : IsPlainLocalData (d₃ D) D.K.G E.Λ (loc z o s m) (par (un z) s ∘ .inr) := by
  have k : IsPlainLocalData _ _ E.Λ _ _ := pl.toIsPlainLocalData.map ok₃ ((algebraMap E.κ B).comp (algebraMap E.Λ E.κ)) fun c => by
    rw [← IsScalarTower.algebraMap_eq]; exact c.map (Algebra.linearMap E.Λ B)
  refine ⟨k.δ_mul, k.δ_cont, k.δ_tors, fun _ _ => rfl, fun v => ?_, fun v g h => .trans ?_ (cm_mul sh wt off pl sq).symm,
    fun v i j => (k.c_cont v i j).add ?_, fun v l g h e => ⟨?_, (k.link v l g h e).2⟩⟩
  · have : top z v 1 = 1 := by ext; rw [top, cs_one pl, ← tensorMatrix_one₄ (u := un z) (e := up v.1)]; simp
    have : o v 1 = 0 := by simpa [dd, this] using c.mul v 1 1
    simp [loc, cm, this, cs_one pl]
  · rw [← c.mul]; rfl
  · cases up v.1 <;> exact (c.cont v _ _).map ((LinearMap.toSpanSingleton E.κ B _).restrictScalars E.Λ)
  have b := base_eq_of_carry l
  have u : up v.1 := by rw [← b]; exact Lo.up_base v
  obtain rfl := Lo.pull_iff.2 e
  rw [star_of_mem ((Lo.carry_E v).2 u)]
  exact (Lo.par_base (y := cm z o m) b g).symm.trans (if_pos u)

theorem Coc.of_isPlLoc (ne : m ≠ 0) (sq : tmul s m m = 0) (k : IsPlainLocalData (d₃ D) D.K.G E.Λ (loc z o s m) (par (un z) s ∘ .inr)) : Coc z o := by
  refine ⟨fun v g h => Matrix.ext fun i j => smul_left_injective E.κ ne ?_, fun v i j => ?_⟩
  · simpa only [bl_tn_eq_smul] using congrArg (bl (un z) (up v.1) i j) (add_left_cancel (a := cs z B v (g * h)) ((k.c_mul v g h).trans (cm_mul sh wt off pl sq)))
  obtain ⟨a, b, ne⟩ : ∃ a b, m a b ≠ 0 := by contrapose! ne; exact Matrix.ext ne
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one E.κ ne
  have c (x y) : IsCont E.Λ fun g => tn (un z) (up v.1) (o v g) m x y := by
    simpa [loc, cm, cs, residueValue₂, ← IsScalarTower.algebraMap_apply] using ((pl.c_cont v x y).map (-Algebra.linearMap E.Λ B)).add (k.c_cont v x y)
  have this (e) : IsCont E.Λ fun g => bl (un z) e i j (tn (un z) (up v.1) (o v g) m) a b := by cases e <;> exact (c _ _).const_smul (sc (un z) (vx D a i) (vx D b j))
  simpa [one] using (this (up v.1)).map (l.restrictScalars E.Λ)

end ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
