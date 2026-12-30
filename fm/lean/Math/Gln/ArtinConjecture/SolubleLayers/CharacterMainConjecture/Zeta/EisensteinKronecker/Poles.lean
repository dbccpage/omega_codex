import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic

noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechFormalProperties
open Z.K

section
variable {A I : Type} [CommRing A] {d : ℕ}

def dt (l : List (Fin d → A)) : A := (of fun i : Fin d => l.getD i 0).det

theorem dt_ofFn_eq_det (v : Fin d → Fin d → A) : dt (.ofFn v) = (of v).det := by simp [dt]

theorem coboundary_det_mem {N : Ideal A} {z : Fin d → A} {v : Fin (d + 1) → Fin d → A} (h : ∀ i, v i ⬝ᵥ z - 1 ∈ N) :
    cob dt (.ofFn v) ∈ N := by
  obtain ⟨m, e, h1⟩ : ∃ m : Fin (d + 1) → A, cob dt (.ofFn v) = ∑ i, m i ∧ m ᵥ* of v = 0 := by
    refine ⟨fun i => (-1) ^ i.1 * (of fun j => v (i.succAbove j)).det, by rw [cob_ofFn]; simp [dt_ofFn_eq_det], funext fun l => ?_⟩
    have := det_zero_of_column_eq (M := of fun i => vecCons (v i l) (v i)) (Fin.succ_ne_zero l) fun _ => rfl
    rw [det_succ_column_zero] at this
    refine Eq.trans ?_ this
    simp only [vecMul, dotProduct, submatrix, of_apply, cons_val_zero, cons_val_succ]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, m i * (v i ⬝ᵥ z) = 0 := (dotProduct_mulVec m (of v) z).trans (by rw [h1, zero_dotProduct])
  rw [e]
  simpa [mul_sub, h2] using N.sum_mem (t := .univ) fun i _ => N.mul_mem_left (m i) (h i)

theorem exists_homotopy (N : Ideal A) (z : Fin d → A) (M : List I → Subring A) {t t' : I → Fin d → A}
    (ht : ∀ s, ∀ U ∈ s, ∀ j, t U j ∈ M s ∧ t' U j ∈ M s) : ∃ e : List I → A, (∀ s, e s ∈ M s) ∧
      ∀ U : Fin d → I, (∀ i, t (U i) ⬝ᵥ z - 1 ∈ N ∧ t' (U i) ⬝ᵥ z - 1 ∈ N) →
        (of fun i => t' (U i)).det - (of fun i => t (U i)).det - cob e (.ofFn U) ∈ N := by
  refine ⟨prism t t' dt, fun s => prism_mem fun l h _ => ?_, fun U hU => ?_⟩
  · rw [dt, det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => ?_)
    rw [of_apply]
    rcases lt_or_ge (σ i).1 l.length with k | k
    · rw [List.getD_eq_getElem _ _ k]
      obtain ⟨U, hU, e | e⟩ := h _ (List.getElem_mem k) <;> simp [e, ht s U hU]
    · rw [List.getD_eq_default _ _ k]; exact zero_mem _
  · simp only [cob_prism, List.map_ofFn, dt_ofFn_eq_det, Function.comp_def, sub_sub_cancel]
    refine prism_mem fun l h e => ?_
    obtain ⟨v, rfl⟩ := exists_ofFn (d := d + 1) (s := l) (by simpa using e)
    refine coboundary_det_mem (z := z) fun i => ?_
    obtain ⟨V, hV, e⟩ := h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hV
    rcases e with e | e <;> simp only [e, hU j]

theorem mem_of_eq {N : Ideal A} {a b : A} (h : a ∈ N) (e : b = a) : b ∈ N := e ▸ h

theorem det_vecMul (f : A →+* A) (t : Fin d → Fin d → A) (B : Matrix (Fin d) (Fin d) A) :
    (of fun i => (f ∘ t i) ᵥ* B).det = f (of t).det * B.det := by rw [RingHom.map_det, ← det_mul]; rfl

theorem pull_identity (f : A →+* A) {r : A} (h : f r = r) (a c t e : A) :
    a * f c - (r * (f t * a) + a * f e) = a * f (c - (r * t + e)) := by rw [map_sub, map_add, map_mul, h]; ring

theorem vecMul_mem {M : Subring A} {v : Fin d → A} {B : Matrix (Fin d) (Fin d) A} (h : ∀ i, v i ∈ M) (k : ∀ i j, B i j ∈ M) (j) :
    (v ᵥ* B) j ∈ M := by simp only [vecMul, dotProduct]; exact M.sum_mem fun i _ => mul_mem (h i) (k i j)

def cmp {α β : Type} {l : Filter α} {l' : Filter β} {f : α → β} (h : Tendsto f l l') : Germ l' ℂ →+* Germ l ℂ where
  toFun F := F.compTendsto f h
  map_one' := rfl
  map_zero' := rfl
  map_mul' := by rintro ⟨_⟩ ⟨_⟩; rfl
  map_add' := by rintro ⟨_⟩ ⟨_⟩; rfl
end

variable {J : Type} [Fintype J] [DecidableEq J] {g h : GL J ℂ} {U : ChartCandidate J} {s t : List (ChartCandidate J)} {x : J → ℂ} {F G : Fn J}

def cst : ℂ →+* Fn J := (Germ.coeRingHom _).comp (Pi.constRingHom _ ℂ)

theorem smul_eq (r : ℂ) (F : Fn J) : r • F = cst r * F := by rcases F with ⟨_⟩; rfl

def pb (g : GL J ℂ) : Fn J →+* Fn J := cmp (tendsto_mulVec g)

theorem pullback_const₂ (r) : pb g (cst r) = cst r := rfl
theorem pull_eq : Fn.pull g F = cst g.val.det * pb g F := smul_eq _ _

def pullHom (g : GL J ℂ) : Fn J →+ Fn J := .mk' (Fn.pull g) fun _ _ => by simp only [pull_eq, map_add, mul_add]

theorem pull_coe (f : (J → ℂ) → ℂ) : Fn.pull g (f : Fn J) = ↑fun z => g.val.det * f (g.val *ᵥ z) := rfl
theorem pull_one : Fn.pull 1 F = F := F.inductionOn fun f => by simp [pull_coe]
theorem pull_mul : Fn.pull (g * h) F = Fn.pull h (Fn.pull g F) := F.inductionOn fun f => by
  simp [pull_coe, mul_assoc, mul_left_comm]

theorem index_pull_one : ChartCandidate.pull (1 : GL J ℂ) = id := funext fun U => by simp [ChartCandidate.pull]
theorem chartCandidate_pull_mul : ChartCandidate.pull (g * h) = ChartCandidate.pull h ∘ ChartCandidate.pull g := funext fun U => by simp [ChartCandidate.pull, mul_assoc]
theorem index_pull_inv_pull : (s.map (ChartCandidate.pull g⁻¹)).map (ChartCandidate.pull g) = s := by rw [List.map_map, ← chartCandidate_pull_mul, inv_mul_cancel, index_pull_one, List.map_id]

theorem den_cons : den (U :: s) = U.2 * den s := rfl
theorem den_pull (z) : den (s.map (ChartCandidate.pull g)) z = den s (g.val *ᵥ z) := by
  induction s with
  | nil => rfl
  | cons U s ih => exact congrArg (U.2 _ * ·) ih

theorem analytic_pull {f : (J → ℂ) → ℂ} (h : AnalyticAt ℂ f (g.val *ᵥ x)) : AnalyticAt ℂ (fun z => f (g.val *ᵥ z)) x :=
  h.comp (g.val.mulVecLin.toContinuousLinearMap.analyticAt x)

structure Ok (f : (J → ℂ) → ℂ) : Prop where
  an : ∀ z, AnalyticAt ℂ f z
  ne : ∀ᶠ z in residual _, f z ≠ 0

theorem ok_of_analytic_of_ne_zero {f : (J → ℂ) → ℂ} (an : ∀ z, AnalyticAt ℂ f z) (h : f x ≠ 0) : Ok f := by
  refine ⟨an, residual_of_dense_open (isOpen_ne.preimage (continuous_iff_continuousAt.2 fun z => (an z).continuousAt))
    fun z => mem_closure_iff_frequently.2 fun k => h ?_⟩
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => an z) isPreconnected_univ (Set.mem_univ z)
    (k.mono fun _ => not_not.1) trivial

theorem ok_den_of_forall (h : ∀ U ∈ s, Ok U.2) : Ok (den s) :=
  List.prod_induction Ok (fun _ _ a b => ⟨fun z => (a.an z).mul (b.an z), (a.ne.and b.ne).mono fun _ h => mul_ne_zero h.1 h.2⟩)
    ⟨fun _ => analyticAt_const, by simp⟩ (List.forall_mem_map.2 h)

theorem Ok.frac_add {f : (J → ℂ) → ℂ} (h : Ok f) (a b : (J → ℂ) → ℂ) (m l : ℕ) :
    (↑(a / f ^ m) + ↑(b / f ^ l) : Fn J) = ↑((a * f ^ l + f ^ m * b) / f ^ (m + l)) :=
  Germ.coe_eq.2 (h.ne.mono fun z k => by rw [pow_add]; exact div_add_div _ _ (pow_ne_zero m k) (pow_ne_zero l k))

variable (s x) in
def mer : Subring (Fn J) := .closure (Germ.ofFun '' {f | AnalyticAt ℂ f x ∨ ∃ U ∈ s, f = U.2⁻¹})

theorem meromorphic_mono_of_subset (h : t ⊆ s) : mer t x ≤ mer s x :=
  Subring.closure_mono (Set.image_mono fun _ => Or.imp_right fun ⟨U, k, e⟩ => ⟨U, h k, e⟩)

theorem cst_mem (r) : cst r ∈ mer s x := Subring.subset_closure ⟨_, .inl analyticAt_const, rfl⟩

theorem mem_mer_of_isMeromorphicWithPolesAlong (h : IsMeromorphicWithPolesAlong x s F) : F ∈ mer s x := by
  obtain ⟨m, f, h, rfl⟩ := h
  rw [div_eq_mul_inv, ← inv_pow, Germ.coe_mul, Germ.coe_pow]
  refine mul_mem (Subring.subset_closure ⟨_, .inl h, rfl⟩) (pow_mem ?_ m)
  exact List.prod_induction (fun f : (J → ℂ) → ℂ => (↑(f⁻¹) : Fn J) ∈ mer s x) (fun _ _ a b => by rw [mul_inv]; exact mul_mem a b)
    (by rw [inv_one]; exact one_mem _) (List.forall_mem_map.2 fun U h => Subring.subset_closure ⟨_, .inr ⟨U, h, rfl⟩, rfl⟩)

theorem isMeromorphicWithPolesAlong_coe {f} (h : AnalyticAt ℂ f x) : IsMeromorphicWithPolesAlong x s (Germ.ofFun f) := ⟨0, f, h, by rw [pow_zero, div_one]⟩

theorem isMeromorphicWithPolesAlong_of_mem (hs : ∀ U ∈ s, Ok U.2) (h : F ∈ mer s x) : IsMeromorphicWithPolesAlong x s F := by
  classical
  have ok := ok_den_of_forall hs
  induction h using Subring.closure_induction with
  | mem F h =>
    obtain ⟨f, h | ⟨U, h, rfl⟩, rfl⟩ := h
    · exact isMeromorphicWithPolesAlong_coe h
    · have k : Ok (den (s.erase U)) := ok_den_of_forall fun V h => hs V (List.mem_of_mem_erase h)
      have e : den s = U.2 * den (s.erase U) := ((List.perm_cons_erase h).map Prod.snd).prod_eq
      exact ⟨1, _, k.an x, Germ.coe_eq.2 (k.ne.mono fun z k => by simp [e, div_mul_cancel_right₀ k])⟩
  | zero => exact isMeromorphicWithPolesAlong_coe analyticAt_const
  | one => exact isMeromorphicWithPolesAlong_coe analyticAt_const
  | add _ _ _ _ a b =>
    obtain ⟨m, a, ha, rfl⟩ := a
    obtain ⟨l, b, hb, rfl⟩ := b
    exact ⟨_, _, (ha.mul ((ok.an x).pow l)).add (((ok.an x).pow m).mul hb), ok.frac_add a b m l⟩
  | neg _ _ a => obtain ⟨m, a, ha, rfl⟩ := a; exact ⟨m, _, ha.neg, congrArg Germ.ofFun (funext fun _ => (neg_div _ _).symm)⟩
  | mul _ _ _ _ a b =>
    obtain ⟨m, a, ha, rfl⟩ := a
    obtain ⟨l, b, hb, rfl⟩ := b
    exact ⟨m + l, _, ha.mul hb, by rw [← Germ.coe_mul, div_mul_div_comm, pow_add]⟩

theorem pullback_mem_meromorphic (h : F ∈ mer (s.map (ChartCandidate.pull g⁻¹)) (g.val *ᵥ x)) : pb g F ∈ mer s x := by
  refine (Subring.closure_le (t := (mer s x).comap (pb g))).2 ?_ h
  rintro _ ⟨f, h, rfl⟩
  refine Subring.mem_comap.2 (Subring.subset_closure ⟨fun z => f (g.val *ᵥ z), h.imp analytic_pull ?_, rfl⟩)
  rintro ⟨U, k, rfl⟩
  exact ⟨ChartCandidate.pull g U, index_pull_inv_pull (g := g) (s := s) ▸ List.mem_map_of_mem k, rfl⟩

def near (x : J → ℂ) : Ideal (Fn J) := RingHom.ker (cmp (tendsto_id'.2 (inf_le_right (a := 𝓝 x))))

theorem coe_mem_near {f : (J → ℂ) → ℂ} : (f : Fn J) ∈ near x ↔ ∀ᶠ z in 𝓝 x ⊓ residual _, f z = 0 := Germ.coe_eq

theorem eqNear_iff : EqNear x F G ↔ F - G ∈ near x := by
  unfold EqNear
  refine (F - G).inductionOn fun f => ?_
  rw [coe_mem_near, eventually_inf]
  refine exists_congr fun W => and_congr_right' (Germ.coe_eq.trans ⟨fun h => ⟨_, h, fun z k => by simpa [k.1] using k.2⟩,
    fun ⟨T, h, k⟩ => mem_of_superset h fun z h => ?_⟩)
  by_cases e : z ∈ W
  · simp [k z ⟨e, h⟩]
  · simp [e]

theorem pullback_mem_near : F ∈ near (g.val *ᵥ x) → pb g F ∈ near x := F.inductionOn fun _ h =>
  coe_mem_near.2 ((((continuous_const.matrix_mulVec continuous_id).tendsto x).inf (tendsto_mulVec g)).eventually (coe_mem_near.1 h))

variable {d : ℕ} {o : Fin d ≃ J} {S S' : Set (ChartCandidate J)} {c c' : List (ChartCandidate J) → Fn J} {r r' : ℂ}

variable (x o) in
def zs (j : Fin d) : Fn J := ↑fun z : J → ℂ => (z - x) (o j)

variable (x o S c r) in
def Pole : Prop := ∃ (t : ChartCandidate J → Fin d → Fn J) (e : List (ChartCandidate J) → Fn J), (∀ U j, t U j ∈ mer [U] x) ∧ (∀ s, e s ∈ mer s x) ∧
  (r ≠ 0 → ∀ U ∈ S, t U ⬝ᵥ zs x o - 1 ∈ near x) ∧
  ∀ U : Fin d → ChartCandidate J, (∀ i, U i ∈ S) → c (.ofFn U) - (cst r * (of fun i => t (U i)).det + cob e (.ofFn U)) ∈ near x

theorem pole_of (h : PoleAt o S c x r) (le : S' ⊆ S) : Pole x o S' c r := by
  obtain ⟨t, e, h1, h2, h3, h4⟩ := h
  exact ⟨t, e, fun _ _ => mem_mer_of_isMeromorphicWithPolesAlong (h1 _ _), fun _ => mem_mer_of_isMeromorphicWithPolesAlong (h2 _), fun k U h => eqNear_iff.1 (h3 k U (le h)),
    fun U h => by rw [← smul_eq]; exact eqNear_iff.1 (h4 U fun i => le (h i))⟩

theorem Pole.poleAt (h : Pole x o S c r) (hS : ∀ U ∈ S, Ok U.2) : PoleAt o S c x r := by
  classical
  obtain ⟨t, e, h1, h2, h3, h4⟩ := h
  refine ⟨fun U => if U ∈ S then t U else 0, fun s => if ∀ U ∈ s, U ∈ S then e s else 0, fun U j => ?_, fun s => ?_,
    fun k U h => ?_, fun U h => ?_⟩ <;> beta_reduce
  · split_ifs with h
    exacts [isMeromorphicWithPolesAlong_of_mem (List.forall_mem_singleton.2 (hS U h)) (h1 U j), isMeromorphicWithPolesAlong_coe analyticAt_const]
  · split_ifs with h
    exacts [isMeromorphicWithPolesAlong_of_mem (fun U k => hS U (h U k)) (h2 s), isMeromorphicWithPolesAlong_coe analyticAt_const]
  · rw [if_pos h]; exact eqNear_iff.2 (h3 k U h)
  · rw [cob_congr (c' := e) fun t le _ => if_pos fun V k => List.forall_mem_ofFn_iff.2 h V (le k), eqNear_iff, smul_eq]
    simpa only [if_pos (h _)] using h4 U h

theorem Pole.change (h : Pole x o S c r) {t : ChartCandidate J → Fin d → Fn J} (ht : ∀ U j, t U j ∈ mer [U] x)
    (hz : r ≠ 0 → ∀ U ∈ S, t U ⬝ᵥ zs x o - 1 ∈ near x) : ∃ e : List (ChartCandidate J) → Fn J, (∀ s, e s ∈ mer s x) ∧
      ∀ U : Fin d → ChartCandidate J, (∀ i, U i ∈ S) → c (.ofFn U) - (cst r * (of fun i => t (U i)).det + cob e (.ofFn U)) ∈ near x := by
  obtain ⟨t', e, h1, h2, h3, h4⟩ := h
  rcases eq_or_ne r 0 with rfl | ne
  · exact ⟨e, h2, by simpa using h4⟩
  obtain ⟨e', h5, h6⟩ := exists_homotopy (near x) (zs x o) (mer · x) (t := t) (t' := t')
    fun s U h j => ⟨meromorphic_mono_of_subset (by simpa) (ht U j), meromorphic_mono_of_subset (by simpa) (h1 U j)⟩
  refine ⟨fun s => e s + cst r * e' s, fun s => add_mem (h2 s) (mul_mem (cst_mem r) (h5 s)), fun U h => ?_⟩
  refine mem_of_eq (add_mem (h4 U h) (Ideal.mul_mem_left _ (cst r) (h6 U fun i => ⟨hz ne _ (h i), h3 ne _ (h i)⟩))) ?_
  rw [cob_add, cob_mul]; ring

theorem Pole.sub (h : Pole x o S c r) (h' : Pole x o S c' r') : Pole x o S (c - c') (r - r') := by
  obtain ⟨t, ht, hz⟩ : ∃ t : ChartCandidate J → Fin d → Fn J, (∀ U j, t U j ∈ mer [U] x) ∧
      (r ≠ 0 ∨ r' ≠ 0 → ∀ U ∈ S, t U ⬝ᵥ zs x o - 1 ∈ near x) := by
    obtain ⟨t, -, h1, -, h2, -⟩ := h
    obtain ⟨t', -, h3, -, h4, -⟩ := h'
    by_cases e : r ≠ 0
    exacts [⟨t, h1, fun _ => h2 e⟩, ⟨t', h3, fun k => h4 (k.resolve_left e)⟩]
  obtain ⟨e, h1, h2⟩ := h.change ht fun k => hz (.inl k)
  obtain ⟨e', h3, h4⟩ := h'.change ht fun k => hz (.inr k)
  refine ⟨t, fun s => e s - e' s, ht, fun s => sub_mem (h1 s) (h3 s), fun k => hz ((sub_ne_zero.1 k).ne_or_ne 0), fun U h => ?_⟩
  refine mem_of_eq (sub_mem (h2 U h) (h4 U h)) ?_
  rw [cob_sub, map_sub, Pi.sub_apply]; ring

variable (g x o) in
theorem exists_jacobian : ∃ A : Matrix (Fin d) (Fin d) (Fn J), (∀ s i j, A i j ∈ mer s x) ∧ A.det = cst g.val.det ∧
    A *ᵥ zs x o = pb g ∘ zs (g.val *ᵥ x) o := by
  refine ⟨cst.mapMatrix (g.val.submatrix o o), fun s i j => cst_mem (g.val (o i) (o j)), ?_, funext fun j => ?_⟩
  · rw [← RingHom.map_det, det_submatrix_equiv_self]
  refine (map_sum (Germ.coeRingHom (residual (J → ℂ))) (fun l z => g.val (o j) (o l) * (z - x) (o l)) .univ).symm.trans
    (congrArg Germ.ofFun (funext fun z => ?_))
  change _ = (g.val *ᵥ z - g.val *ᵥ x) (o j)
  rw [Finset.sum_apply, ← mulVec_sub]
  exact o.sum_comp fun l => g.val (o j) l * (z - x) l

theorem Pole.pull (h : Pole (g.val *ᵥ x) o S c r) (le : ∀ U ∈ S', ChartCandidate.pull g⁻¹ U ∈ S) :
    Pole x o S' (fun s => Fn.pull g (c (s.map (ChartCandidate.pull g⁻¹)))) r := by
  obtain ⟨t, e, h1, h2, h3, h4⟩ := h
  obtain ⟨A, hA, dA, hz⟩ := exists_jacobian g x o
  refine ⟨fun U => (pb g ∘ t (ChartCandidate.pull g⁻¹ U)) ᵥ* A, fun s => cst g.val.det * pb g (e (s.map (ChartCandidate.pull g⁻¹))),
    fun U => ?_, fun s => ?_, fun k U h => ?_, fun U h => ?_⟩ <;> beta_reduce
  · exact vecMul_mem (fun l => pullback_mem_meromorphic (s := [U]) (h1 (ChartCandidate.pull g⁻¹ U) l)) (hA _)
  · exact Subring.mul_mem _ (cst_mem _) (pullback_mem_meromorphic (h2 _))
  · have := pullback_mem_near (h3 k _ (le U h))
    rwa [RingHom.map_sub, RingHom.map_one, RingHom.map_dotProduct, ← hz, dotProduct_mulVec] at this
  · rw [cob_mul, ← map_cob (pb g), ← cob_map, det_vecMul, dA, pull_eq, pull_identity _ (pullback_const₂ r), List.map_ofFn]
    exact Ideal.mul_mem_left _ _ (pullback_mem_near (h4 (ChartCandidate.pull g⁻¹ ∘ U) fun i => le _ (h i)))

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechFormalProperties
