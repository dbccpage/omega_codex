import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.GradedOrders
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.KahlerIdentity

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix
open scoped ContDiff

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {x : Point n} {d : ℤ} {ξ : (Fin n → ℂ) → Point n} {a : (Fin n → ℂ) → Fin n → ℂ} {p : Fin n → ℂ}

def hol (e : Bool) : ℂ := if e then 0 else 1

lemma hol_smul {U : Type} [AddCommGroup U] [Module ℂ U] (e) (u : U) : (if e then 0 else u) = hol e • u := by cases e <;> simp [hol]

@[simp] lemma gm_frameAt (η : Point n) : gm (frameAt x η) = gm η * gm x := rfl
@[simp] lemma frameAt_p (η : Point n) : (frameAt x η).2.1 = η.2.1 := rfl
@[simp] lemma frameAt_a (η : Point n) : (frameAt x η).2.2 = η.2.2 ᵥ* gm x := rfl

def SmoothAwayFromZero.invariantVectorField (s : SmoothAwayFromZero ξ) : SmoothVectorField n := .frame ⟨fun x => ξ x.2.1, fun x m => ContDiffAt.comp (g := ξ) x (s _ m.1) contDiffAt_snd.fst⟩

lemma SmoothAwayFromZero.vect_apply_eq_frameAt (s : SmoothAwayFromZero ξ) (x) : s.invariantVectorField x = frameAt x (ξ x.2.1) := rfl

section
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] {H : (Fin n → ℂ) → U}

lemma SmoothAwayFromZero.diff (s : SmoothAwayFromZero H) (h : p ≠ 0) : DifferentiableAt ℝ H p := (s p h).differentiableAt (by simp)

lemma SmoothAwayFromZero.diffAt (s : SmoothAwayFromZero H) (m : x ∈ dom n) : DifferentiableAt ℝ (fun x : Point n => H x.2.1) x :=
  DifferentiableAt.comp (g := H) x (s.diff m.1) differentiableAt_snd.fst

lemma SmoothAwayFromZero.wirtinger_comp_snd_fst (s : SmoothAwayFromZero H) (m : x ∈ dom n) (e u) : wirtingerDeriv e (fun x : Point n => H x.2.1) x u = wirtingerDeriv e H x.2.1 u.2.1 :=
  wirtinger_eq_of_eq_on_line (s.diffAt m) (s.diff m.1) (fun _ => rfl) e

lemma SmoothAwayFromZero.der (s : SmoothAwayFromZero H) (t : SmoothAwayFromZero a) (e) : SmoothAwayFromZero fun p => wirtingerDeriv e H p (a p) := fun p h => by
  have := (s p h).fderiv_right (m := ∞) (by simp)
  exact ((this.clm_apply (t p h)).sub ((this.clm_apply ((t p h).const_smul _)).const_smul _)).const_smul _
end

lemma SmoothAwayFromZero.at (s : SmoothAwayFromZero a) (i) : SmoothAwayFromZero (a · i) := fun p h => contDiffAt_pi.1 (s p h) i

lemma SmoothAwayFromZero.wirtinger_apply_coord (s : SmoothAwayFromZero a) (h : p ≠ 0) (e c i) : wirtingerDeriv e (a · i) p c = wirtingerDeriv e a p c i := wirtinger_clm_comp (.proj i) (s.diff h) e c

lemma SmoothAwayFromZero.wirtinger_dotProduct_self (s : SmoothAwayFromZero a) (z : ∀ p, a p ⬝ᵥ p = 0) (h : p ≠ 0) (e c) : wirtingerDeriv e a p c ⬝ᵥ p = -(hol e * a p ⬝ᵥ c) := by
  have : wirtingerDeriv e (fun p => a p ⬝ᵥ p) p c = 0 := by simp only [z, wirtingerDeriv_const]
  have d (i : Fin n) : DifferentiableAt ℝ (fun p : Fin n → ℂ => p i) p := by fun_prop
  simp only [dotProduct] at this ⊢
  rw [wirtingerDeriv_sum fun i _ => ((s.at i).diff h).fun_mul (d i)] at this
  simp only [wirtingerDeriv_mul ((s.at _).diff h) (d _), s.wirtinger_apply_coord h, fun i => wirtinger_of_affine_on_line (v := c) (u := c i) (d i) fun _ => rfl, hol_smul,
    sum_add_distrib, smul_eq_mul, mul_left_comm _ (hol e), ← mul_sum] at this
  linear_combination this

lemma SmoothAwayFromZero.wirtinger_vect_frameAt (s : SmoothAwayFromZero ξ) (m : x ∈ dom n) (e η) :
    wirtingerDeriv e s.invariantVectorField x (frameAt x η) = frameAt x (hol e • act η (ξ x.2.1) + wirtingerDeriv e ξ x.2.1 η.2.1) := by
  let c (b : CoordinateIndex n) : Point n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := (coord · b), map_add' _ _ := by rcases b with _ | _ | _ <;> rfl, map_smul' _ _ := by rcases b with _ | _ | _ <;> rfl }
  have sum (x ζ : Point n) : frameAt x ζ = ∑ b, c b ζ • frameAt x (axis b) := by
    conv_lhs => rw [← sum_axis ζ]
    simp only [frameAt_sum, frameAt_smul]; rfl
  have d (b : CoordinateIndex n) : DifferentiableAt ℝ (fun x : Point n => c b (ξ x.2.1)) x :=
    DifferentiableAt.comp (g := c b) x ((c b).restrictScalars ℝ).differentiableAt (s.diffAt m)
  have f (ζ : Point n) : DifferentiableAt ℝ (frameAt · ζ) x := (frameV ζ).smooth.diff m
  have l (ζ v : Point n) : wirtingerDeriv e (frameAt · ζ) x v = hol e • act v ζ :=
    (wirtinger_of_affine_on_line (f ζ) (fun t => by simp [frameAt_add_left]; ext <;> simp [act, mul_sum, mul_left_comm]) e).trans (hol_smul ..)
  have k := l (ξ x.2.1) (frameAt x η)
  rw [funext (sum · (ξ x.2.1)), wirtingerDeriv_sum fun b _ => (f _).fun_const_smul _] at k
  rw [show s.invariantVectorField.toFun = _ from funext fun x => sum x (ξ x.2.1), wirtingerDeriv_sum fun b _ => (d b).fun_smul (f _), frameAt_add, frameAt_smul,
    ← act_frameAt, ← k, sum x (wirtingerDeriv ..), ← sum_add_distrib]
  exact sum_congr rfl fun b _ => by rw [wirtingerDeriv_smul (d b) (f _), wirtinger_const_smul (f _), wirtinger_clm_comp (c b) (s.diffAt m), s.wirtinger_comp_snd_fst m]; rfl

lemma SmoothAwayFromZero.act {η : (Fin n → ℂ) → Point n} (s : SmoothAwayFromZero ξ) (t : SmoothAwayFromZero η) : SmoothAwayFromZero fun p => act (ξ p) (η p) := fun p h => by
  have := s p h; have := t p h; unfold Newton.act; fun_prop

lemma SmoothAwayFromZero.parts (s : SmoothAwayFromZero ξ) (h : p ≠ 0) (e c) : wirtingerDeriv e ξ p c =
    (fun i j => wirtingerDeriv e (fun p => (ξ p).1 i j) p c, wirtingerDeriv e (fun p => (ξ p).2.1) p c, wirtingerDeriv e (fun p => (ξ p).2.2) p c) := by
  have a (i j : Fin n) := wirtinger_clm_comp (E := Point n) (E' := ℂ) ⟨⟨⟨fun x => x.1 i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩ (s.diff h) e c
  have b := wirtinger_clm_comp (E := Point n) (E' := Fin n → ℂ) ⟨⟨⟨fun x => x.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩ (s.diff h) e c
  have d := wirtinger_clm_comp (E := Point n) (E' := Fin n → ℂ) ⟨⟨⟨fun x => x.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩ (s.diff h) e c
  exact (Prod.ext (funext₂ a) (Prod.ext b d)).symm

lemma SmoothAwayFromZero.ad (s : SmoothAwayFromZero ξ) (e e' v) : ∃ (ζ : _) (t : SmoothAwayFromZero ζ), ad e' v (wd e s.invariantVectorField) = wd e' t.invariantVectorField ∧ ∀ p, p ≠ 0 →
    ∃ (w σ a b : Fin n → ℂ), w ⬝ᵥ p = 0 ∧ σ ⬝ᵥ p = 0 ∧ ζ p = mk (vecMulVec (gm (ξ p) *ᵥ p - (ξ p).2.1) w + vecMulVec p a) 0 b ∧
      a ⬝ᵥ p = w ⬝ᵥ ((ξ p).2.1 - gm (ξ p) *ᵥ p) ∧ b ⬝ᵥ p = σ ⬝ᵥ ((ξ p).2.1 - gm (ξ p) *ᵥ p) := by
  have g : SmoothAwayFromZero (gen v) := fun _ => contDiffAt_gen' v
  refine ⟨fun p => hol (e != e') • (Newton.act (gen v p) (ξ p) - Newton.act (ξ p) (gen v p)) - wirtingerDeriv (e != e') (gen v) p (ξ p).2.1,
    fun p h => .sub (((g.act s p h).sub (s.act g p h)).const_smul _) (g.der (fun p h => (s p h).snd.fst) _ p h), ?_, fun p h => ?_⟩
  · refine (wd_wd ..).trans (FormOperator.ext fun W x m => ?_)
    simp only [LinearMap.sub_apply, Forms.sub_apply, wd_apply m, SmoothVectorField.der_apply]
    erw [s.wirtinger_vect_frameAt m _ (gen v x.2.1), g.wirtinger_vect_frameAt m _ (ξ x.2.1)]
    have : (gen v x.2.1).2.1 = 0 := rfl
    have (η : Point n) : frameAt x η = frameL x η := rfl
    cases e <;> cases e' <;> simp [SmoothAwayFromZero.vect_apply_eq_frameAt, hol, wirtinger_add_right, wirtinger_sub_right, wirtinger_neg_right, sub_sub, *]
  generalize (e != e') = e
  have o (f : Fin n → ℂ) : SmoothAwayFromZero (proj · f) := fun p h => contDiffAt_pi.2 fun j => smoothAwayFromZero_proj f j p h
  have z (f p : Fin n → ℂ) : proj p f ⬝ᵥ p = 0 := proj_dot ..
  have : wirtingerDeriv e (gen v) p (ξ p).2.1 = mk (hol e • vecMulVec (ξ p).2.1 (proj p (v ∘ .inl)) + vecMulVec p (wirtingerDeriv e (proj · (v ∘ .inl)) p (ξ p).2.1)) 0
      (wirtingerDeriv e (proj · (v ∘ .inr)) p (ξ p).2.1) := by
    refine (g.parts h _ _).trans (Prod.ext (funext₂ fun i j => ?_) (Prod.ext (wirtingerDeriv_const (0 : Fin n → ℂ) _ _) rfl))
    have d : DifferentiableAt ℝ (fun p : Fin n → ℂ => p i) p := by fun_prop
    refine (wirtingerDeriv_mul d (((o (v ∘ .inl)).at j).diff h) _ _).trans ?_
    rw [(o _).wirtinger_apply_coord h, wirtinger_of_affine_on_line (u := (ξ p).2.1 i) d fun _ => rfl, hol_smul]; simp [mk, vecMulVec_apply]; ring
  refine ⟨hol e • proj p (v ∘ .inl), hol e • proj p (v ∘ .inr), -(hol e • proj p (v ∘ .inl) ᵥ* gm (ξ p)) - wirtingerDeriv e (proj · (v ∘ .inl)) p (ξ p).2.1,
    hol e • (((ξ p).2.2 ⬝ᵥ p) • proj p (v ∘ .inl) - proj p (v ∘ .inr) ᵥ* gm (ξ p)) - wirtingerDeriv e (proj · (v ∘ .inr)) p (ξ p).2.1,
    by simp [z], by simp [z], ?_, ?_, ?_⟩
  · have a (y η : Point n) : Newton.act y η = mk (gm η * gm y) 0 (η.2.2 ᵥ* gm y) := rfl
    have b : gm (gen v p) = vecMulVec p (proj p (v ∘ .inl)) ∧ (gen v p).2.2 = proj p (v ∘ .inr) := ⟨rfl, rfl⟩
    apply point_ext₂ <;> simp [this, a, b, mul_vecMulVec, vecMulVec_mul, vecMul_vecMulVec, sub_vecMulVec, vecMulVec_sub]; module
  all_goals simp [(o _).wirtinger_dotProduct_self (z _) h, z, dotProduct_mulVec, smul_vecMul]; ring

lemma smoothAwayFromZero_len : SmoothAwayFromZero fun p : Fin n → ℂ => (len p : ℂ) := fun p h => by
  simpa [Pi.inv_def] using (contDiffAt_len_inv h).inv (by simpa using (len_pos h).ne')

def tauCovector (p : Fin n → ℂ) (i : Fin n) : ℂ := (len p : ℂ)⁻¹ ^ 2 * tw true (p i)

lemma tauCovector_eq_tau : tauCovector x.2.1 = tau x := rfl
lemma tauCovector_dotProduct (h : p ≠ 0) : tauCovector p ⬝ᵥ p = 1 := tau_p (x := mk 1 p 0) ⟨h, (det_one (n := Fin n)).trans_ne one_ne_zero⟩
lemma smoothAwayFromZero_tauCovector : SmoothAwayFromZero (tauCovector (n := n)) := fun _ h => contDiffAt_pi.2 fun _ => ((contDiffAt_len_inv h).pow 2).mul (by fun_prop)

lemma proj_eq (p b : Fin n → ℂ) : proj p b = (len p : ℂ)⁻¹ • (b - (b ⬝ᵥ p) • tauCovector p) := by
  ext j; simp [proj, ell, mul_sub, dotProduct, tauCovector, sum_mul, mul_sum, mul_comm (b j)]; exact sum_congr rfl fun _ _ => by ring

lemma proj_len (h : p ≠ 0) {b} (z : b ⬝ᵥ p = 0) : proj p ((len p : ℂ) • b) = b := by simp [proj_eq, z, (len_pos h).ne']

lemma SmoothAwayFromZero.differentialOrder_flat (s : SmoothAwayFromZero ξ) (k : ∀ p, p ≠ 0 → ∃ a b, a ⬝ᵥ p = 0 ∧ b ⬝ᵥ p = 0 ∧ ξ p = mk (vecMulVec p a) 0 b) : ActsWithDegree derives (-1) s.invariantVectorField := by
  let v (p : Fin n → ℂ) : Flat n := Sum.elim ((len p : ℂ) • tauCovector p ᵥ* gm (ξ p)) ((len p : ℂ) • (ξ p).2.2)
  have (b : Period n) : SmoothAwayFromZero (v · b) := fun p h => by
    have := s p h; have := smoothAwayFromZero_tauCovector p h
    cases b <;> refine (smoothAwayFromZero_len p h).mul ?_ <;> (try simp only [vecMul, dotProduct, gm_apply]) <;> fun_prop
  refine (ActsWithDegree.sum univ fun b => (Tail.differentialOrder_flat (Pi.single b 1)).smul (w := -1) (this b).dg).congr fun x m => ?_
  obtain ⟨a, b, y, z, e⟩ := k _ m.1
  rw [← flatVectorField_eq_sum, flatVectorField_apply, vect_apply_eq_frameAt]; congr 1
  change _ = mk (vecMulVec _ (proj _ (_ • _))) 0 (proj _ (_ • _))
  simp [e, vecMul_vecMulVec, tauCovector_dotProduct m.1, proj_len m.1, y, z]

lemma SmoothAwayFromZero.actsWithDegree_clifford_of_dotProduct_eq_zero (s : SmoothAwayFromZero a) (z : ∀ p, p ≠ 0 → a p ⬝ᵥ p = 0) : ActsWithDegree (cliffordAction true) (-2) fun x : Point n => Sum.elim (a x.2.1) 0 := by
  refine (ActsWithDegree.sum univ fun j => (Cov.perp j).dg.smul (w := -2) (SmoothAwayFromZero.dg fun p h => (smoothAwayFromZero_len p h).mul (s.at j p h))).congr fun x m => ?_
  ext (i | i); swap; simp
  simpa [proj] using congr($(proj_len m.1 (z _ m.1)) i).symm

lemma SmoothAwayFromZero.actsWithDegree_clifford_wedge (s : SmoothAwayFromZero a) : ActsWithDegree (cliffordAction true) (-1) fun x : Point n => Sum.elim (a x.2.1) 0 := by
  have c : SmoothAwayFromZero fun p => a p ⬝ᵥ p := fun p h => by have := s p h; unfold dotProduct; fun_prop
  refine (((SmoothAwayFromZero.actsWithDegree_clifford_of_dotProduct_eq_zero (fun p h => (s p h).sub ((c p h).smul (smoothAwayFromZero_tauCovector p h))) fun p h => by simp [tauCovector_dotProduct h]).congr (k := -1)
    fun _ _ => rfl).add (Cov.along.dg.smul c.dg)).congr fun x _ => ?_
  ext (i | i) <;> simp [tauCovector_eq_tau, tau]

lemma SmoothAwayFromZero.actsWithDegree_clifford_inv_mulVec (s : SmoothAwayFromZero a) : ActsWithDegree (cliffordAction true) 0 fun x : Point n => Sum.elim (0 : Fin n → ℂ) ((gm x)⁻¹ *ᵥ a x.2.1) :=
  (ActsWithDegree.sum univ fun j => (actsWithDegree_clifford_coframe j).smul (w := 0) (s.at j).dg).congr fun x _ => by
    ext (i | i) <;> simp [coframe, mulVec, dotProduct, gm, mul_comm]

lemma rot_mem (e) (E : Mat n) : cliff (rot e E) ∈ ops n := by
  simp only [rot, map_sum, map_smul, map_mul]
  refine sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (mul_mem ?_ ?_) _
  · convert (IsGen.wedge e (.inl j)).mem; exact FormOperator.ext (by simp [wedgeOp_apply, coframe_inl])
  · convert (IsGen.contract e (.inl i)).mem; exact FormOperator.ext (by simp [contractOp_apply, dualFrame_inl])

lemma rot_wedge (e e') (E : Mat n) (w) (h : Flat n) :
    rot e E (clAt true e' w h) = clAt true e' (rot e E w) h + clAt true e' w (hol (e != e') • Sum.elim ((h ∘ .inl) ᵥ* E) 0) := by
  have (b : Period n) : rot e E (wedge (idx e' b) w) = wedge (idx e' b) (rot e E w) +
      ∑ i, ∑ j, if idx e (.inl i) = idx e' b then tw e (E i j) • wedge (idx e (.inl j)) w else 0 := by
    simp only [rot, _root_.sum_apply, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [_root_.smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [eq_sub_of_add_eq (ExteriorFockSpace.contract_wedge _ _ w), map_sub, ExteriorFockSpace.wedge_wedge _ (idx e' b)]; split_ifs <;> simp [add_comm]
  simp only [clAt, cl, ite_true, map_sum, map_smul, this, smul_add, sum_add_distrib, add_right_inj]
  by_cases k : e = e' <;> simp [k, hol, vecMul, dotProduct, sum_smul, smul_sum, mul_smul]; exact sum_comm

lemma SmoothAwayFromZero.deg_of (s : SmoothAwayFromZero ξ) (E : Mat n) (e) (o : 0 ≤ d) (y : ∀ e' v, Deg (d - 1) (Tail.ad e' v (wd e s.invariantVectorField)))
    (k : 1 ≤ d ∨ ∀ p, p ≠ 0 → ∃ c c' : ℂ, (ξ p).2.1 = E *ᵥ p + c • p ∧ gm (ξ p) *ᵥ p = E *ᵥ p + c' • p) :
    Deg d (wd e s.invariantVectorField + cliff (rot e E)) := by
  have c : SmoothAwayFromZero fun p => (ξ p).2.1 := fun p h => (s p h).snd.fst
  refine .of o (add_mem ?_ (rot_mem e E)) (fun e' v => ?_) fun w h e' t => ⟨1, ?_⟩
  · have g (i : Fin n) : SmoothAwayFromZero fun p => (ξ p).1 i := fun p h => contDiffAt_pi.1 (s p h).fst i
    exact wd_mem e _ _ _ (fun i j => ((g i).at j).steady.1) (fun i => (c.at i).steady.1)
      (fun i => (SmoothAwayFromZero.at (fun p h => (s p h).snd.snd) i).steady.1) fun _ _ => rfl
  · convert y e' v using 1; simp only [Tail.ad, mul_add, add_mul, flatDeriv, wd_cliff]; abel
  refine ActsWithDegree.deg (L := cliffordAction true) (F := fun x => (fun b => (h b).der (e != e') s.invariantVectorField x) +
    hol (e != e') • Sum.elim (((h · x) ∘ .inl) ᵥ* E) 0) ?_ e' fun W x m => by
      have := congr($(wd_clOp e true e' s.invariantVectorField h) W x)
      change (_ * clOp true e' h - _ • (clOp true e' h * _) : FormOperator n) W x = _
      simp only [one_smul, mul_add, add_mul, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, Forms.sub_apply,
        Forms.add_apply, cliff_apply, clOp_apply, rot_wedge, cliffordAction, clAt_add] at this ⊢
      rw [← this]; abel
  generalize (e != e') = e
  have zero (x : Point n) : (0 : Coef n).der e s.invariantVectorField x = 0 := wirtingerDeriv_const (0 : ℂ) _ _
  have first {a} (u : SmoothAwayFromZero a) : ActsWithDegree (cliffordAction true) (d - w) (fun x : Point n => Sum.elim (wirtingerDeriv e a x.2.1 (ξ x.2.1).2.1 + hol e • a x.2.1 ᵥ* E) 0) →
      ActsWithDegree (cliffordAction true) (d - w) fun x => (fun b => (Sum.elim (fun i => (u.at i).coef) 0 b : Coef n).der e s.invariantVectorField x) + hol e • Sum.elim (a x.2.1 ᵥ* E) 0 := by
    refine fun f => f.congr fun x m => ?_
    ext (i | i)
    · exact congrArg (· + _) (((u.at i).wirtinger_comp_snd_fst m _ _).trans (u.wirtinger_apply_coord m.1 ..))
    · simp [zero]
  have next {a} (u : SmoothAwayFromZero a) : SmoothAwayFromZero fun p => wirtingerDeriv e a p (ξ p).2.1 + hol e • a p ᵥ* E := fun p h =>
    (u.der c e p h).add (by have := u p h; unfold vecMul dotProduct; fun_prop)
  rcases t with j | _ | _
  · have u : SmoothAwayFromZero (ell · j) := fun p h => contDiffAt_pi.2 (contDiffAt_ell h j)
    refine first u ?_
    rcases k with k | k
    · exact (next u).actsWithDegree_clifford_wedge.congr fun _ _ => rfl
    refine ((next u).actsWithDegree_clifford_of_dotProduct_eq_zero fun p h => ?_).congr fun _ _ => rfl
    obtain ⟨_, _, k, -⟩ := k p h
    have z (p : Fin n → ℂ) : ell p j ⬝ᵥ p = 0 := ell_dot ..
    simp [u.wirtinger_dotProduct_self z h, k, z, dotProduct_mulVec]
  · exact first smoothAwayFromZero_tauCovector ((next smoothAwayFromZero_tauCovector).actsWithDegree_clifford_wedge.congr fun _ _ => rfl)
  have u : SmoothAwayFromZero fun p => hol e • ((ξ p).2.1 - gm (ξ p) *ᵥ p) := fun p h => by
    have := s p h; unfold mulVec dotProduct; simp only [gm_apply]; fun_prop
  refine ActsWithDegree.congr (d := d - 1) (F := fun x => Sum.elim (0 : Fin n → ℂ) ((gm x)⁻¹ *ᵥ (hol e • ((ξ x.2.1).2.1 - gm (ξ x.2.1) *ᵥ x.2.1)))) ?_ fun x m => ?_
  · rcases k with k | k
    · exact u.actsWithDegree_clifford_inv_mulVec.congr fun _ _ => rfl
    refine (Cov.nu.dg.smul (w := -1) (SmoothAwayFromZero.dg (H := fun p => tauCovector p ⬝ᵥ (hol e • ((ξ p).2.1 - gm (ξ p) *ᵥ p)))
      fun p h => .sum fun i _ => (smoothAwayFromZero_tauCovector.at i p h).mul (u.at i p h))).congr fun x m => ?_
    obtain ⟨_, _, k, l⟩ := k _ m.1
    ext (i | i) <;> simp [k, l, tauCovector_dotProduct m.1, mulVec_smul, mulVec_sub, piC_apply]; ring
  ext (i | i)
  · simp [zero, vecMul, dotProduct]
  have := HasDerivAt.fun_sum (u := univ) fun j _ => (line_inv m (s.invariantVectorField x) i j).fun_mul ((hasDerivAt_mul_const ((ξ x.2.1).2.1 j)).const_add (x.2.1 j))
  simp only [zero_smul, zero_mul, add_zero, sum_add_distrib, neg_mul, sum_neg_distrib] at this
  refine (congrArg (· + _) (wirtinger_of_hasDerivAt_line (c := -(((gm x)⁻¹ * (gm (s.invariantVectorField x) * (gm x)⁻¹)) *ᵥ x.2.1) i + ((gm x)⁻¹ *ᵥ (ξ x.2.1).2.1) i)
    ((piC i).smooth.diff m) (by simp only [piC_apply]; exact this) e)).trans ?_
  simp [hol_smul, vect_apply_eq_frameAt, Matrix.mul_assoc, gm_inv m, mulVec_smul, mulVec_sub, neg_add_eq_sub]

theorem SmoothAwayFromZero.deg_zero (s : SmoothAwayFromZero ξ) (E : Mat n) (e)
    (k : ∀ p, p ≠ 0 → ∃ c c' : ℂ, (ξ p).2.1 = E *ᵥ p + c • p ∧ gm (ξ p) *ᵥ p = E *ᵥ p + c' • p) : Deg 0 (wd e s.invariantVectorField + cliff (rot e E)) := by
  refine s.deg_of E e le_rfl (fun e' v => ?_) (.inr k)
  obtain ⟨ζ, t, q, z⟩ := s.ad e e' v
  refine q ▸ (t.differentialOrder_flat fun p h => ?_).wd e'
  obtain ⟨w, σ, a, b, w0, s0, q, a0, b0⟩ := z p h; obtain ⟨c, c', k, l⟩ := k p h
  exact ⟨(c' - c) • w + a, b, by simp [w0, a0, k, l], by simp [s0, b0, k, l], by simp [q, k, l, vecMulVec_add, ← sub_smul]⟩

lemma SmoothAwayFromZero.actsWithDegree_derives_zero (s : SmoothAwayFromZero ξ) (k : ∀ p, p ≠ 0 → ∃ c c' : ℂ, (ξ p).2.1 = c • p ∧ gm (ξ p) *ᵥ p = c' • p) : ActsWithDegree derives 0 s.invariantVectorField :=
  fun e => ⟨wd e s.invariantVectorField, by simpa using s.deg_zero 0 e (by simpa using k), fun _ _ m => wd_apply m ..⟩

theorem SmoothAwayFromZero.actsWithDegree_derives_one (s : SmoothAwayFromZero ξ) : ActsWithDegree derives 1 s.invariantVectorField := fun e => ⟨wd e s.invariantVectorField, by
  simpa using s.deg_of (d := 1) 0 e (by omega) (fun e' v => by
    obtain ⟨ζ, t, q, z⟩ := s.ad e e' v
    refine q ▸ (t.actsWithDegree_derives_zero fun p h => ?_).wd e'
    obtain ⟨w, σ, a, b, w0, -, q, -⟩ := z p h
    exact ⟨0, a ⬝ᵥ p, by simp [q, add_mulVec, outer_mulVec, w0]⟩) (.inl le_rfl), fun _ _ m => wd_apply m ..⟩

def wt (j : Option (Fin n)) : ℤ := j.elim 0 fun _ => 1
def uV (j : Option (Fin n)) (p : Fin n → ℂ) : Fin n → ℂ := j.elim p (Pi.single · 1)
def wV (j : Option (Fin n)) (p : Fin n → ℂ) : Fin n → ℂ := j.elim (tauCovector p) fun i => Pi.single i 1 - p i • tauCovector p

lemma smoothAwayFromZero_uV (j : Option (Fin n)) : SmoothAwayFromZero (uV j) := fun _ _ => by cases j; exacts [contDiffAt_id, contDiffAt_const]
lemma smoothAwayFromZero_wV (j : Option (Fin n)) : SmoothAwayFromZero (wV j) := fun p h => by
  cases j; exacts [smoothAwayFromZero_tauCovector p h, contDiffAt_const.sub ((contDiffAt_apply ℝ ℂ _ p).smul (smoothAwayFromZero_tauCovector p h))]

lemma w_dot (h : p ≠ 0) (i) : wV (some i) p ⬝ᵥ p = 0 := by simp [wV, tauCovector_dotProduct h]
lemma sum_u (p s : Fin n → ℂ) : ∑ j, (wV j p ⬝ᵥ s) • uV j p = s := by ext; simp [uV, wV, Pi.single_apply]; ring
lemma sum_w (p s : Fin n → ℂ) : ∑ j, (s ⬝ᵥ uV j p) • wV j p = s := by
  ext; simp [uV, wV, Pi.single_apply, mul_sub, dotProduct, sum_mul, mul_assoc]

lemma actsWithDegree_clifford_wV (j) : ActsWithDegree (cliffordAction true) (-1 - wt j) fun x : Point n => Sum.elim (wV j x.2.1) 0 := by
  cases j; exacts [(smoothAwayFromZero_wV _).actsWithDegree_clifford_wedge, (smoothAwayFromZero_wV _).actsWithDegree_clifford_of_dotProduct_eq_zero fun _ h => w_dot h _]

lemma actsWithDegree_clifford_inv_mulVec_uV (j) : ActsWithDegree (cliffordAction true) (wt j - 1) fun x : Point n => Sum.elim (0 : Fin n → ℂ) ((gm x)⁻¹ *ᵥ uV j x.2.1) := by
  cases j; exacts [Cov.nu.dg.congr (fun _ _ => by ext (_ | _) <;> simp [piC_apply, uV]) le_rfl, (smoothAwayFromZero_uV _).actsWithDegree_clifford_inv_mulVec]

lemma actsWithDegree_times_beta_dotProduct_uV (j) : ActsWithDegree times (wt j) fun x : Point n => beta x ⬝ᵥ uV j x.2.1 := by
  rcases j with _ | i; exacts [(actsWithDegree_times_of_mem_steady (steady_base isBase_yCoord)).congr (by simp [uV, beta_p]) le_rfl, (actsWithDegree_times_beta i).congr (by simp [uV]) le_rfl]

lemma actsWithDegree_derives_vecMulVec (i j) : ActsWithDegree derives (wt i - wt j) fun x : Point n => mk (vecMulVec (uV i x.2.1) (wV j x.2.1 ᵥ* gm x)) 0 0 := by
  have s : SmoothAwayFromZero fun p => mk (vecMulVec (uV i p) (wV j p)) 0 0 := fun p h => by
    have := smoothAwayFromZero_uV i p h; have := smoothAwayFromZero_wV j p h; simp only [mk, vecMulVec_apply]; fun_prop
  refine ActsWithDegree.congr (F := s.invariantVectorField) ?_ (fun x _ => by apply point_ext₂ <;> simp [SmoothAwayFromZero.vect_apply_eq_frameAt, vecMulVec_mul]) le_rfl
  rcases i with _ | i <;> rcases j with _ | j
  · exact s.actsWithDegree_derives_zero fun p _ => ⟨0, _, by simp, outer_mulVec ..⟩
  · exact s.differentialOrder_flat fun p h => ⟨_, 0, w_dot h j, by simp, rfl⟩
  · exact s.actsWithDegree_derives_one
  · exact s.actsWithDegree_derives_zero fun p h => ⟨0, 0, by simp [outer_mulVec, w_dot h]⟩

lemma actsWithDegree_derives_uV (j) : ActsWithDegree derives (wt j) fun x : Point n => mk 0 (uV j x.2.1) 0 := by
  have s : SmoothAwayFromZero fun p => mk 0 (uV j p) 0 := fun p h => by have := smoothAwayFromZero_uV j p h; simp only [mk]; fun_prop
  refine ActsWithDegree.congr (F := s.invariantVectorField) ?_ (fun x _ => by apply point_ext₂ <;> simp [SmoothAwayFromZero.vect_apply_eq_frameAt]) le_rfl
  cases j; exacts [s.actsWithDegree_derives_zero fun p _ => ⟨1, 0, by simp [uV]⟩, s.actsWithDegree_derives_one]

lemma actsWithDegree_derives_wV_vecMul (j) : ActsWithDegree derives (-wt j) fun x : Point n => mk 0 0 (wV j x.2.1 ᵥ* gm x) := by
  have s : SmoothAwayFromZero fun p => mk 0 0 (wV j p) := fun p h => by have := smoothAwayFromZero_wV j p h; simp only [mk]; fun_prop
  refine ActsWithDegree.congr (F := s.invariantVectorField) ?_ (fun x _ => by apply point_ext₂ <;> simp [SmoothAwayFromZero.vect_apply_eq_frameAt]) le_rfl
  rcases j with _ | j; exacts [s.actsWithDegree_derives_zero fun p _ => ⟨0, 0, by simp⟩, s.differentialOrder_flat fun p h => ⟨0, _, by simp, w_dot h j, by simp⟩]

lemma deg_neg_one_dd (e) {X : Period n → SmoothVectorField n} (P A : Option (Fin n) → Point n → Point n) (p : ∀ j, ActsWithDegree derives (wt j) (P j))
    (a : ∀ j, ActsWithDegree derives (-wt j) (A j)) (k : ∀ x ∈ dom n, ∀ s t : Fin n → ℂ, ∑ b, Sum.elim s (t ᵥ* gm x) b • X b x =
      ∑ j, ((wV j x.2.1 ⬝ᵥ s) • P j x + (t ⬝ᵥ uV j x.2.1) • A j x)) : Deg (-1) (dd e X) := by
  choose B₁ b₁ k₁ using fun j => actsWithDegree_clifford_wV (n := n) j e; choose B₂ b₂ k₂ using fun j => p j e
  choose B₃ b₃ k₃ using fun j => actsWithDegree_clifford_inv_mulVec_uV (n := n) j e; choose B₄ b₄ k₄ using fun j => a j e
  convert Deg.sum (d := -1) fun j => ((b₁ j).mul (b₂ j)).add ((b₃ j).mul (b₄ j)) using 1
  refine FormOperator.ext fun W x m => ?_
  simp only [differential_apply₂ _ _ _ m, LinearMap.sum_apply, Forms.sum_apply, LinearMap.add_apply, Forms.add_apply, Module.End.mul_apply,
    k₁ _ _ x m, k₂ _ _ x m, k₃ _ _ x m, k₄ _ _ x m, cliffordAction, derives, clAt, ← sum_add_distrib]
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  simp only [cl, ite_true, ← map_smul, ← map_add, ← map_sum, ← wirtinger_smul_right, ← wirtinger_add_right, ← wirtinger_sum_right]
  congr 2
  rcases b with i | i
  · simpa [Pi.single_apply, -Fintype.sum_option] using k x m (Pi.single i 1) 0
  · have := k x m 0 (Pi.single i 1 ᵥ* (gm x)⁻¹)
    simp only [vecMul_vecMul, inv_gm m, ← dotProduct_mulVec] at this
    simpa [Pi.single_apply, -Fintype.sum_option] using this

lemma deg_del (e) : Deg (-1) (del e : FormOperator n) := deg_neg_one_dd e _ _ actsWithDegree_derives_uV actsWithDegree_derives_wV_vecMul fun x _ s t => by
  rw [sum_dir]; apply point_ext₂ <;> simp [Prod.fst_sum, Prod.snd_sum, sum_u, ← smul_vecMul, ← sum_vecMul, sum_w, -Fintype.sum_option]

lemma sum_outer (s t : Fin n → ℂ) (x : Point n) : ∑ j, (t ⬝ᵥ uV j x.2.1) • vecMulVec s (wV j x.2.1 ᵥ* gm x) = vecMulVec s (t ᵥ* gm x) := by
  conv_rhs => rw [← sum_w x.2.1 t]
  ext; simp [vecMulVec_apply, Matrix.sum_apply, sum_vecMul, smul_vecMul, mul_sum, mul_left_comm, -Fintype.sum_option]

lemma deg_theta (e) : Deg (-1) (theta e : FormOperator n) := by
  refine deg_neg_one_dd e (fun j x => mk (vecMulVec (uV j x.2.1) x.2.2) 0 0) _
    (fun i => (ActsWithDegree.sum univ fun j => (actsWithDegree_derives_vecMulVec i j).smul (w := wt i) (actsWithDegree_times_beta_dotProduct_uV j)).congr fun x m => ?_)
    (fun j => (actsWithDegree_derives_vecMulVec none j).congr (fun _ _ => rfl) (by simp [wt])) fun x _ s t => ?_
  · apply point_ext₂ <;> simp [Prod.fst_sum, Prod.snd_sum, sum_outer, beta_gm m, -Fintype.sum_option]
  · rw [sum_slide]; apply point_ext₂ <;> simp [Prod.fst_sum, Prod.snd_sum, sum_add_distrib, sum_outer, -Fintype.sum_option]
    congr 1
    conv_lhs => rw [← sum_u x.2.1 s]
    ext; simp [vecMulVec_apply, Matrix.sum_apply, sum_mul, mul_assoc, -Fintype.sum_option]

theorem deg_d₁ : Deg (-1) (d₁ : FormOperator n) := (deg_del _).add (deg_theta _)
theorem deg_d₂ : Deg (-1) (d₂ : FormOperator n) := (deg_del _).sub (deg_theta _)

lemma wedge_beta : ActsWithDegree (cliffordAction true) (-1) fun x a => (Sum.elim βC 0 a : Coef n) x :=
  (ActsWithDegree.sum univ fun j => (actsWithDegree_clifford_wV j).smul (w := -1) (actsWithDegree_times_beta_dotProduct_uV j)).congr fun x _ => by
    ext (i | i); swap; simp
    simpa [beta_apply] using congr($(sum_w x.2.1 (beta x)) i).symm

lemma actsWithDegree_clifford_wV_vecMul (j) : ActsWithDegree (cliffordAction false) (1 - wt j) fun x : Point n => Sum.elim (0 : Fin n → ℂ) (wV j x.2.1 ᵥ* gm x) :=
  (actsWithDegree_contraction_covector (d := 1 - wt j) (fun i => ((smoothAwayFromZero_wV j).at i).steady) (by
    cases j; exacts [.inl le_rfl, .inr ⟨le_rfl, fun _ m => w_dot m.1 _⟩])).congr fun _ _ => by
      ext (_ | _); rfl; simp only [Sum.elim_inr, timesG_apply]; rfl

lemma deg_lefschetz : Deg 0 (lefschetz : FormOperator n) := .sum fun j =>
  have f := actsWithDegree_contraction_covector (d := 0) (fun i => steady_base (isBase_ellCoef j i)) (.inr ⟨le_rfl, fun _ _ => ell_dot ..⟩)
  (f.cl false).mul (f.cl true)

lemma deg_gauge : Deg 0 (gauge.1 : FormOperator n) ∧ Deg 0 (gauge⁻¹.1 : FormOperator n) := by
  have u (e : Bool) : Deg 0 (tilt e βC (timesG dualP) : FormOperator n) := (wedge_beta.cl e).mul ((actsWithDegree_contraction_covector (d := 1) steady_dual (.inl le_rfl)).cl e)
  have v (e : Bool) : Deg 0 (tilt e dualP (timesG fun j => βC j - yC * dualP j) : FormOperator n) := by
    refine (Cov.along.dg.cl e).mul (k := 1) (ActsWithDegree.cl (o := false) ((ActsWithDegree.sum univ fun j => (actsWithDegree_clifford_wV_vecMul (some j)).smul (w := 1) (actsWithDegree_times_beta j) le_rfl).congr fun x _ => ?_) e)
    have : (fun j => (βC j - yC * dualP j : Coef n) x) = ∑ j, beta x j • wV (some j) x.2.1 := by
      ext; simp [wV, mul_sub, Pi.single_apply, beta_apply, yAt_eq, sum_mul, mul_assoc, tauCovector_eq_tau, tau]
    ext (i | i); simp
    rw [Sum.elim_inr, timesG_apply, this]; simp [sum_vecMul, smul_vecMul]
  have a (e : Bool) : Deg 0 ((gaugeOf e).1 : FormOperator n) := (Deg.one.add (u e)).mul (Deg.one.add (v e))
  have b (e : Bool) : Deg 0 ((gaugeOf e)⁻¹.1 : FormOperator n) := (Deg.one.sub (v e)).mul (Deg.one.sub (u e))
  exact ⟨(a _).mul (a _), (b _).mul (b _)⟩

end FormsAsCovers.Infinity.Tail
