import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.GaussNorms
open PadicHodge Filter Topology UniformSpace
noncomputable section
namespace ArtinSoluble.L.Blk
variable (p : ℕ) [Fact p.Prime] (R : Type) {S T : Type} [NormedCommRing R] [NormedCommRing S] [NormedCommRing T]

class Coef [Algebra (Unr p) R] : Prop where
  ultra : IsUltrametricDist R
  complete : CompleteSpace R
  norm_le : ∀ u, ‖algebraMap (Unr p) R u‖ ≤ 1
  norm_p : ‖(p : R)‖ < 1
  tate : ∃ t : Rˣ, ‖(t : R)‖ < 1 ∧ ∀ x, ‖(t : R) * x‖ = ‖(t : R)‖ * ‖x‖

variable {p} in
theorem norm_unr_le (u : Unr p) : ‖u.1‖ ≤ 1 := by
  refine Algebra.adjoin_induction (p := fun x _ => ‖x‖ ≤ 1) ?_ (fun a => ?_) (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) u.2
  · rintro x ⟨n, hn, e⟩
    by_contra! h
    exact (lt_self_pow₀ h (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)).ne (by rw [← norm_pow, e])
  · rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]; exact (PadicAlgCl.norm_extends p _).le.trans a.2
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  · rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b

instance [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] : Coef p R := by
  have h : ‖algebraMap (PadicAlgCl p) R p‖ < 1 := by
    rw [norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have u := (Ne.isUnit (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map (algebraMap (PadicAlgCl p) R)
  exact ⟨‹_›, ‹_›, fun u => (norm_algebraMap' R u.1).trans_le (norm_unr_le u), by simpa using h, u.unit, h, fun x => by
    rw [u.unit_spec, ← Algebra.smul_def, norm_smul, norm_algebraMap']⟩

variable [Algebra (Unr p) R] [Algebra (Unr p) S] [Algebra (Unr p) T] (J : Ivl)

def PreAnn (_ : Ivl) : Type := Pre p R
instance : SeminormedCommRing (PreAnn p R J) :=
  { (Pre.gauss (p := p) (R := R) J).toSeminormedRing with mul_comm := mul_comm (G := Pre p R) }

def Ann : Type := Completion (PreAnn p R J)
instance : NormedCommRing (Ann p R J) := inferInstanceAs (NormedCommRing (Completion _))
instance : CompleteSpace (Ann p R J) := Completion.completeSpace (PreAnn p R J)

variable {p R} in
def Ann.of : Pre p R →+* Ann p R J := Completion.coeRingHom (α := PreAnn p R J)
instance : Algebra R (Ann p R J) := ((Ann.of J).comp (Pre.inl p)).toAlgebra
variable {p R} in
theorem Ann.norm_of (u : Pre p R) : ‖Ann.of J u‖ = Pre.size J u := Completion.norm_coe (E := PreAnn p R J) u
theorem Ann.dense : DenseRange (Ann.of (p := p) (R := R) J) := Completion.denseRange_coe (α := PreAnn p R J)

instance : UniformSpace (Pre p R) := .comap (Pi.ringHom fun J => Ann.of J) inferInstance
instance : IsUniformAddGroup (Pre p R) := IsUniformAddGroup.comap _
instance : IsTopologicalRing (Pre p R) :=
  { toContinuousMul := continuousMul_induced (Pi.ringHom fun J => Ann.of (p := p) (R := R) J) }

def Per : Type := Completion (Pre p R)
instance : CommRing (Per p R) := inferInstanceAs (CommRing (Completion _))
instance : UniformSpace (Per p R) := inferInstanceAs (UniformSpace (Completion _))
instance : IsUniformAddGroup (Per p R) := inferInstanceAs (IsUniformAddGroup (Completion _))
instance : IsTopologicalRing (Per p R) := inferInstanceAs (IsTopologicalRing (Completion _))
instance : CompleteSpace (Per p R) := inferInstanceAs (CompleteSpace (Completion _))
instance : T2Space (Per p R) := inferInstanceAs (T2Space (Completion _))

variable {R}

structure IsHom (f : R →+* S) : Prop where
  cont : Continuous f
  comm : ∀ u, f (algebraMap (Unr p) R u) = algebraMap _ _ u

variable {p} {f : R →+* S} {g : S →+* T}
theorem IsHom.id : IsHom p (.id R) := ⟨continuous_id, fun _ => rfl⟩
theorem IsHom.comp (k : IsHom p g) (h : IsHom p f) : IsHom p (g.comp f) := ⟨k.cont.comp h.cont, by simp [h.comm, k.comm]⟩

theorem Ann.continuous_of : Continuous (Ann.of (p := p) (R := R) J) :=
  (continuous_apply J).comp (continuous_induced_dom (f := Pi.ringHom fun J => Ann.of (p := p) (R := R) J))

theorem IsHom.holder [Coef p R] (h : IsHom p f) : ∃ M > 0, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ a ∨ ‖f x‖ ≤ M * ‖x‖ ^ b := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  obtain ⟨t, t1, tm, tf⟩ : ∃ t : Rˣ, ‖(t : R)‖ < 1 ∧ (∀ x, ‖(t : R) * x‖ = ‖(t : R)‖ * ‖x‖) ∧ ∀ x, ‖x‖ ≤ ‖(t : R)‖ → ‖f x‖ < 1 := by
    obtain ⟨t, t1, tm⟩ := Coef.tate (p := p) (R := R)
    obtain ⟨e, he, k⟩ := Metric.continuous_iff.1 h.cont 0 1 one_pos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he t1
    have m (n : ℕ) (x) : ‖(t : R) ^ n * x‖ = ‖(t : R)‖ ^ n * ‖x‖ := by induction n <;> simp [pow_succ', mul_assoc, *]
    have e : ‖((t ^ (n + 1) : Rˣ) : R)‖ = ‖(t : R)‖ ^ (n + 1) := by rw [Units.val_pow_eq_pow_val, pow_succ, m, pow_succ]
    use t ^ (n + 1)
    rw [e]
    refine ⟨pow_lt_one₀ (norm_nonneg _) t1 (by simp), m _, fun x hx => ?_⟩
    simpa using k x (by simpa using (hx.trans (pow_le_pow_of_le_one (norm_nonneg _) t1.le n.le_succ)).trans_lt hn)
  have t0 := t.norm_pos
  have ft := tf t le_rfl
  generalize ‖(t : R)‖ = τ at *
  obtain ⟨a, ha, (a0 : 0 < a)⟩ := ((((Real.continuous_const_rpow t0.ne').tendsto' 0 1 (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (le_mem_nhds ft) |>.and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, b0⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ t0 |>.2 t1)).eventually_ge_atTop ‖f ↑t⁻¹‖).and
    (eventually_gt_atTop 0)).exists
  have key (u : Rˣ) (σ c : ℝ) (hσ : 0 < σ) (um : ∀ x, ‖(u : R) * x‖ = σ * ‖x‖) (hu : ‖f u‖ ≤ σ ^ c) (k : ℕ) :
      ∀ x, ‖x‖ ≤ σ ^ k * τ → ‖f x‖ ≤ (σ ^ k) ^ c := by
    induction k with
    | zero => simpa using fun x h => (tf x h).le
    | succ k ih =>
      intro x hx
      obtain ⟨y, rfl⟩ := u.isUnit.dvd (a := x)
      rw [um, pow_succ', mul_assoc, mul_le_mul_iff_right₀ hσ] at hx
      rw [map_mul, pow_succ', Real.mul_rpow hσ.le (by positivity)]
      exact norm_mul_le_of_le hu (ih y hx)
  refine ⟨max ((τ * τ)⁻¹ ^ a) ((τ * τ)⁻¹ ^ (b : ℝ)), by positivity, a, a0, b, by positivity, fun x => ?_⟩
  obtain rfl | hx := eq_or_ne x 0
  · left; rw [map_zero, norm_zero]; positivity
  obtain ⟨k, k1, k2⟩ := exists_mem_Ioc_zpow (div_pos (norm_pos_iff.2 hx) t0) (one_lt_inv₀ t0 |>.2 t1)
  replace k1 : τ⁻¹ ^ (k + 1) ≤ (τ * τ)⁻¹ * ‖x‖ := by
    rw [zpow_add_one₀ (by positivity)]; grw [k1]; apply le_of_eq; ring
  rw [div_le_iff₀ t0] at k2
  obtain ⟨n, e | e⟩ := (k + 1).eq_nat_or_neg <;> rw [e] at k1 k2
  · right
    rw [zpow_natCast] at k1 k2
    grw [key t⁻¹ τ⁻¹ b (by positivity) (fun x => by rw [eq_inv_mul_iff_mul_eq₀ t0.ne', ← tm]; simp) (by simpa using hb) n x k2,
      k1, Real.mul_rpow (by positivity) (by positivity), ← le_max_right]
  · left
    rw [inv_zpow', neg_neg, zpow_natCast] at k1 k2
    grw [key t τ a t0 tm ha n x k2, k1, Real.mul_rpow (by positivity) (by positivity), ← le_max_left]

theorem IsHom.continuous_mor [Coef p R] (h : IsHom p f) (w : Weil p) : Continuous (Pre.mor f w) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp : (0 : ℝ) < p := by linarith
  obtain ⟨M, hM, a, ha, b, hb, k⟩ := h.holder
  refine continuous_induced_rng.2 (continuous_pi fun J => ?_)
  refine continuous_of_continuousAt_zero ((Ann.of J).comp (Pre.mor f w)) ?_
  rw [ContinuousAt, map_zero, Metric.nhds_basis_closedBall.tendsto_right_iff]
  intro ε hε
  have sm {a : ℝ} (ha : 0 < a) : ∀ᶠ e in 𝓝[>] (0 : ℝ), M * e ^ a ≤ ε := nhdsWithin_le_nhds <|
    ((continuous_const.mul (Real.continuous_rpow_const ha.le)).tendsto' 0 0 (by simp [ha.ne'])).eventually (ge_mem_nhds hε)
  obtain ⟨e, ea, eb, (he : 0 < e)⟩ := ((sm ha).and ((sm hb).and self_mem_nhdsWithin)).exists
  let I (a : ℝ) : Ivl := J + .pure (deg w - Real.logb p a)
  filter_upwards [((Ann.continuous_of (p := p) (R := R) (I a ⊔ I b)).norm.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds he)] with u hu
  rw [Ann.norm_of] at hu
  rw [mem_closedBall_zero_iff, RingHom.comp_apply, Ann.norm_of]
  refine ((Pre.le_of_size_lt hu).mor h.comm w fun x ρ hρ H s hs => ?_).size_le hε.le
  have key {c : ℝ} (hc : 0 < c) (hI : I c ≤ I a ⊔ I b) (hx : ‖f x‖ ≤ M * ‖x‖ ^ c) : ‖f x‖ * ρ ^ (p : ℝ) ^ (s + deg w) ≤ M * e ^ c := by
    have := H (s + (deg w - Real.logb p c)) ⟨hI.1.trans (add_le_add hs.1 le_rfl), le_trans (add_le_add hs.2 le_rfl) hI.2⟩
    have := Real.rpow_le_rpow (by positivity) this hc.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ, ← add_sub_assoc, Real.rpow_sub hp,
      Real.rpow_logb hp hp1.ne' hc, div_mul_cancel₀ _ hc.ne'] at this
    grw [hx, mul_assoc, this]
  exact (k x).elim (fun h => (key ha le_sup_left h).trans ea) fun h => (key hb le_sup_right h).trans eb

namespace Per

def of : Pre p R →+* Per p R := Completion.coeRingHom
instance instAlgebra : Algebra R (Per p R) := (of.comp (Pre.inl p)).toAlgebra
instance : ContinuousConstSMul R (Per p R) := ⟨fun _ => continuous_const.mul continuous_id⟩
theorem algebraMap_eq (x : R) : algebraMap R (Per p R) x = of (Pre.inl p x) := rfl
theorem continuous_of : Continuous (of (p := p) (R := R)) := Completion.continuous_coe _
theorem dense : DenseRange (of (p := p) (R := R)) := Completion.denseRange_coe

variable (R) in
def tch : Cfl p →* Per p R := (of.comp (Pre.inr R)).toMonoidHom.comp BoundedDigitWittVectors.tch
variable (R) in
def inf : Ainf p →+* Per p R := (of.comp (Pre.inr R)).comp BoundedDigitWittVectors.inf
theorem of_mon (x : R) (y : Cfl p) (a) : of (Pre.mon x y a) = algebraMap R _ x * (tch R y * inf R a) := by
  simp [Pre.mon, tch, inf, algebraMap_eq]

section
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
def lift (F : Pre p R →+* B) (h : Continuous F) : Per p R →+* B := Completion.extensionHom F h
@[simp] theorem lift_of (F : Pre p R →+* B) (h u) : lift F h (of u) = F u := Completion.extensionHom_coe ..
@[fun_prop] theorem continuous_lift (F : Pre p R →+* B) (h) : Continuous (lift F h) := Completion.continuous_extension
end

theorem hom_ext {B : Type} [CommRing B] [TopologicalSpace B] [T2Space B] (F G : Per p R →+* B) (hF : Continuous F)
    (hG : Continuous G) (l : ∀ x, F (of (Pre.inl p x)) = G (of (Pre.inl p x)))
    (r : ∀ z, F (of (Pre.inr R z)) = G (of (Pre.inr R z))) (x) : F x = G x :=
  dense.induction_on x (isClosed_eq hF hG) fun u => by
    induction u using Pre.ind with
    | mon x y a => simp only [Pre.mon, map_mul, l, r]
    | add u v a b => simp only [map_add, a, b]

def res : Per p R →ₐ[R] Ann p R J := ⟨lift (Ann.of J) (Ann.continuous_of J), fun _ => lift_of _ (Ann.continuous_of J) _⟩
@[simp] theorem res_of (u : Pre p R) : res J (of u) = Ann.of J u := lift_of _ (Ann.continuous_of J) _
@[fun_prop] theorem continuous_res : Continuous (res (p := p) (R := R) J) := continuous_lift _ (Ann.continuous_of J)

variable [Coef p R]

def mor (h : IsHom p f) (w : Weil p) : Per p R →+* Per p S := lift (of.comp (Pre.mor f w)) (continuous_of.comp (h.continuous_mor w))
@[simp] theorem mor_of (h : IsHom p f) (w u) : mor h w (of u) = of (Pre.mor f w u) := lift_of ..
@[fun_prop] theorem continuous_mor (h : IsHom p f) (w) : Continuous (mor h w) := continuous_lift ..
theorem mor_mor [Coef p S] (k : IsHom p g) (h : IsHom p f) (v w x) : mor k v (mor h w x) = mor (k.comp h) (v * w) x :=
  hom_ext ((mor k v).comp (mor h w)) _ ((continuous_mor k v).comp (continuous_mor h w)) (continuous_mor ..) (by simp)
    (by simp [BoundedDigitWittVectors.act_mul]) x

instance : MulSemiringAction (Weil p) (Per p R) where
  smul w := mor .id w
  one_smul := hom_ext (mor .id 1) (.id _) (continuous_mor ..) continuous_id (by simp) (by simp [BoundedDigitWittVectors.act_one])
  mul_smul v w x := (mor_mor .id .id v w x).symm
  smul_zero w := map_zero (mor .id w)
  smul_add w := map_add (mor .id w)
  smul_one w := map_one (mor .id w)
  smul_mul w := map_mul (mor .id w)

theorem smul_eq (w : Weil p) (x : Per p R) : w • x = mor .id w x := rfl
instance : ContinuousConstSMul (Weil p) (Per p R) := ⟨continuous_mor .id⟩
instance : SMulCommClass (Weil p) R (Per p R) := ⟨fun w a x => by simp [smul_eq, Algebra.smul_def, algebraMap_eq]⟩
instance : SMulCommClass R (Weil p) (Per p R) := .symm ..
@[simp] theorem weil_smul_teichmuller (w : Weil p) (y : Cfl p) : w • tch R y = tch R (w • y) := by simp [smul_eq, tch]
@[simp] theorem smul_inf (w : Weil p) (a : Ainf p) : w • inf R a = inf R (actInf w a) := by simp [smul_eq, inf]

def map (h : IsHom p f) : Per p R →+* Per p S := mor h 1
@[fun_prop] theorem continuous_map (h : IsHom p f) : Continuous (map h) := continuous_mor ..
@[simp] theorem map_id (h : IsHom p (.id R)) (x) : map h x = x := one_smul (Weil p) x
@[simp] theorem map_algebraMap (h : IsHom p f) (a) : map h (algebraMap R _ a) = algebraMap S _ (f a) := by simp [map, algebraMap_eq]
@[simp] theorem map_smul (h : IsHom p f) (a : R) (x) : map h (a • x) = f a • map h x := by simp [Algebra.smul_def]
@[simp] theorem map_teichmuller_of_isHom (h : IsHom p f) (y) : map h (tch R y) = tch S y := by simp [map, tch]
@[simp] theorem map_inf (h : IsHom p f) (a) : map h (inf R a) = inf S a := by simp [map, inf, BoundedDigitWittVectors.act_one, -BoundedDigitWittVectors.act_inf]
variable [Coef p S]
@[simp] theorem map_act (h : IsHom p f) (w : Weil p) (x) : map h (w • x) = w • map h x := by
  simp only [map, smul_eq, mor_mor, mul_one, one_mul]
theorem map_map (k : IsHom p g) (h : IsHom p f) (x) : map k (map h x) = map (k.comp h) x := by simp [map, mor_mor]

end Per

attribute [irreducible] Per Ann Ann.of Per.of Per.lift Per.mor Per.res Per.map Per.tch Per.inf

end ArtinSoluble.L.Blk
