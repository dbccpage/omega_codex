import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscIdentity
noncomputable section
namespace ArtinSoluble.C.Mix.PointsOnArcs
open Iwasawa PowerSeries Filter Topology IsLocalRing IsUltrametricDist
open PadicHodge (Qp)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {T : Set (Place p)} {W G H : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W]
  [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem norm_emb (z : Qp p) : ‖emb z‖ = ‖z‖ := (Ultra.norm_const _).trans (PadicComplex.norm_extends p z)
theorem emb_sub (z : Qp p) : ‖emb z - 1‖ = ‖z - 1‖ := by rw [← norm_emb, map_sub, map_one]
theorem le_one {z : Qp p} (h : ‖z - 1‖ < 1) : ‖z‖ ≤ 1 := by simpa [h.le] using norm_add_le_max (z - 1) 1
theorem near_mul {a b : Qp p} {r : ℝ} (r1 : r ≤ 1) (h : ‖a - 1‖ < r) (k : ‖b - 1‖ < r) : ‖a * b - 1‖ < r := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((norm_mul_le_of_le (le_one (h.trans_le r1)) le_rfl).trans_lt (by rwa [one_mul])) h)
theorem root_near {z : (Qp p)ˣ} {n : ℕ} (h : z ^ p ^ n = 1) : ‖z.1 - 1‖ < 1 := P.Disc.norm_lt_of_pow (n := n) (by simpa using congrArg Units.val h)
theorem isIntegral_of_norm_le {z : Qp p} (h : ‖z‖ ≤ 1) : IsIntegral ℤ_[p] z := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  obtain ⟨P, e, -, hP⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((Polynomial.lifts_iff_coeff_lifts (minpoly ℚ_[p] z)).2 fun n => ⟨⟨_, (spectralValue_le_one_iff m).1 h n⟩, rfl⟩) m
  exact ⟨P, hP, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], e, minpoly.aeval]⟩
theorem fin_iff [Group H] [TopologicalSpace H] {χ : H →ₜ* (Qp p)ˣ} : IsOfFinOrder χ ↔ ∃ n, 0 < n ∧ ∀ g, χ g ^ n = 1 := by
  simp [isOfFinOrder_iff_pow_eq_one, DFunLike.ext_iff]
theorem of_fin {χ : G →ₜ* (Qp p)ˣ} (h : IsOfFinOrder χ) : IsOpen {g | χ g = 1} ∧ ∃ n : ℕ, ∀ g, χ g ^ p ^ n = 1 := by
  obtain ⟨N, N0, k⟩ := fin_iff.1 h
  have := NeZero.of_pos N0
  have : Finite χ.toMonoidHom.range := .of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity N (Qp p)) (by rintro _ ⟨g, rfl⟩; exact k g))
  have o := χ.toMonoidHom.ker.isOpen_of_isClosed_of_finiteIndex (isClosed_eq χ.continuous continuous_const)
  exact ⟨o, (IsFiniteZpModule.exists_pow_mem ⟨_, o⟩).imp fun n h g => (map_pow χ _ _).symm.trans (h g)⟩

theorem descend {χ : Z.Twist K} (h : IsPt T χ) : ∃ F : Cl K.toSubgroup T →ₜ* (Qp p)ˣ, ∀ g, F (toCl _ T g) = χ g := by
  let A := χ.toMonoidHom.range
  obtain ⟨r, r1, rp, le⟩ : ∃ r < 1, ‖(p : Qp p)‖ ≤ r ∧ ∀ a : A, ‖a.1.1 - 1‖ ≤ r := by
    obtain ⟨g, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (f := fun g => ‖(χ g).1 - 1‖) (by fun_prop)
    refine ⟨_, max_lt ?_ (h.pro g), le_max_left _ _, ?_⟩
    · rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
    · rintro ⟨_, x, rfl⟩; exact le_max_of_le_right (m (Set.mem_univ x))
  have pw : ∀ (n : ℕ) (a : A), ‖(a ^ p ^ n).1.1 - 1‖ ≤ r ^ n := fun n a => by
    induction n with
    | zero => exact (le _).trans (by simpa using r1.le)
    | succ n ih =>
      rw [pow_succ, pow_mul, pow_succ']
      generalize a ^ p ^ n = b at ih
      push_cast; rw [← geom_sum_mul]
      refine norm_mul_le_of_le ?_ ih
      simpa using (norm_add_le_max _ _).trans (max_le (norm_sum_le_of_forall_le_of_nonneg (s := .range p) ((norm_nonneg _).trans rp) fun i _ => le (b ^ i)) rp)
  obtain ⟨F, e⟩ := Cl.exists_lift (S := T) (A := A) (fun a n => by
    have pos : 0 < ‖a.1.1 - 1‖ := by simpa [sub_eq_zero] using n
    refine ⟨⟨⟨⟨⟨{b | ‖b.1.1 - 1‖ < ‖a.1.1 - 1‖}, near_mul ((le a).trans r1.le)⟩, by simpa using pos⟩, fun {b} m => lt_of_le_of_lt (b := ‖b.1.1 - 1‖) ?_ m⟩,
      isOpen_lt (f := fun b : A => ‖b.1.1 - 1‖) (by fun_prop) continuous_const⟩, lt_irrefl ‖a.1.1 - 1‖, (exists_pow_lt_of_lt_one pos r1).imp fun n l b => (pw n b).trans_lt l⟩
    simpa [mul_sub] using norm_mul_le_of_le (le_one ((le b⁻¹).trans_lt r1)) (norm_sub_rev 1 b.1.1).le)
    ⟨χ.toMonoidHom.rangeRestrict, χ.continuous.subtype_mk _⟩ fun w n g m => Subtype.ext (h.unr w n g m)
  exact ⟨.comp ⟨A.subtype, continuous_subtype_val⟩ F, fun g => congrArg Subtype.val (e g)⟩

theorem exists_twist {χ : Z.Twist K} (h : IsPt T χ) (q : Cl K.toSubgroup T →ₜ* G) (ξ : G →ₜ* (Qp p)ˣ) (fin : IsOfFinOrder ξ) :
    ∃ ψ, IsPt T ψ ∧ IsOfFinOrder (ψ / χ) ∧ ∀ g, ψ g = χ g * ξ (q (toCl _ T g)) :=
  ⟨χ * ξ.comp (q.comp (toCl _ T)), ⟨fun w n g m => by simp [h.unr w n g m, toCl_inertia n m],
    fun g => near_mul le_rfl (h.pro g) (root_near ((of_fin fin).2.choose_spec _))⟩,
    by rw [mul_div_cancel_left]; exact fin_iff.2 ((fin_iff.1 fin).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩), fun _ => rfl⟩

theorem exists_hom {A : Type} [CommRing A] [IsDomain A] [Algebra W A] (fin : Module.Finite W A) (i : A →+* 𝕌 p) (le : ∀ a, ‖i a‖ ≤ 1) (χ : G →* A)
    (h : ∀ g, ‖i (χ g) - 1‖ < 1) : ∃ F : Iwasawa W G →+* A, (∀ a, F (algebraMap W _ a) = algebraMap W A a) ∧ ∀ g, F (of W g) = χ g := by
  have c := CA.isCNL_of_finite_of_isDomain (algebraMap W A) (RingHom.finite_algebraMap.2 fin)
  have nu : ∀ a, ‖i a‖ < 1 → a ∈ maximalIdeal A := fun a l (u : IsUnit a) => l.not_ge (by
    obtain ⟨b, e⟩ := u.exists_right_inv
    simpa [← map_mul, e] using norm_mul_le_of_le (le_refl ‖i a‖) (le b))
  exact exists_ringHom _ (maximalIdeal A) (nu p (by simpa using Coef.lt (p := p) (p : W) (PComplete.mem_maximalIdeal p W))) χ fun g => nu _ (by simpa using h g)

include p in
theorem ext_of_surj {S : Type} [CommRing S] [Nontrivial S] [Algebra W S] {f f' : Iwasawa W G →ₐ[W] S} (s : Function.Surjective f)
    (e : ∀ g, f (of W g) = f' (of W g)) (x) : f x = f' x := by
  have := CA.isCNL_of_surjective_of_nontrivial f.toRingHom s
  have := IsLocalHom.of_surjective f.toRingHom s
  exact DFunLike.congr_fun (ringHom_ext' (F := f.toRingHom) (F' := f'.toRingHom) (maximalIdeal S)
    (by simpa only [map_natCast] using map_nonunit f.toRingHom _ (PComplete.mem_maximalIdeal p _))
    (fun g => by simpa only [map_sub, map_one] using map_nonunit f.toRingHom _ (of_sub_one_mem g)) (by simp) e) x

variable (W) in
theorem exists_pt_mem (χ : G →ₜ* (Qp p)ˣ) (h : ∀ g, ‖(χ g).1 - 1‖ < 1) : ∃ f : Iwasawa W G →ₐ[W] 𝕌 p, (∀ g, f (of W g) = emb (χ g).1) ∧
    (∀ A : Subalgebra W (𝕌 p), (∀ g, emb (χ g).1 ∈ A) → ∀ x, f x ∈ A) ∧
    (∀ x, ‖f x‖ ≤ 1) ∧ ∀ f' : Iwasawa W G →ₐ[W] 𝕌 p, (∀ g, f' (of W g) = emb (χ g).1) → f' = f := by
  obtain ⟨A, fin, mem, min⟩ : ∃ A : Subalgebra W (𝕌 p), Module.Finite W A ∧ (∀ g, emb (χ g).1 ∈ A) ∧ ∀ A' : Subalgebra W (𝕌 p), (∀ g, emb (χ g).1 ∈ A') → A ≤ A' := by
    obtain ⟨s, fin, d⟩ : ∃ s : Set G, s.Finite ∧ Dense (Submonoid.closure s : Set G) := by
      obtain ⟨s, d⟩ := IsFiniteZpModule.fg (G := G)
      exact ⟨_, s.finite_toSet.union s.finite_toSet.inv, by rwa [← Subgroup.closure_toSubmonoid]⟩
    have int := fun g => isIntegral_of_norm_le (le_one (h g))
    have zp : ∀ a, algebraMap W (𝕌 p) (algebraMap ℤ_[p] W a) = emb (algebraMap _ (Qp p) a) := Coef.zp
    refine ⟨Algebra.adjoin W ((fun g => emb (χ g).1) '' s), Algebra.finite_adjoin_of_finite_of_isIntegral (fin.image _)
      (Set.forall_mem_image.2 fun g _ => (int g).map_of_comp_eq _ emb (RingHom.ext zp)), fun g => ?_, fun _ m => Algebra.adjoin_le (Set.image_subset_iff.2 fun g _ => m g)⟩
    have : ContinuousSMul ℤ_[p] (Qp p) := continuousSMul_of_algebraMap _ _ ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)
    have c := (Submodule.isCompact_of_fg (fg_adjoin_of_finite (fin.image fun g => (χ g).1) (Set.forall_mem_image.2 fun g _ => int g))).isClosed
    have : (χ g).1 ∈ Algebra.adjoin ℤ_[p] ((fun g => (χ g).1) '' s) := closure_minimal
      ((Submonoid.closure_le (s := s) (S := (Algebra.adjoin ℤ_[p] ((fun g => (χ g).1) '' s)).toSubmonoid.comap ((Units.coeHom _).comp χ.toMonoidHom))).2
        fun g m => Algebra.subset_adjoin ⟨g, m, rfl⟩) (c.preimage (Units.continuous_val.comp χ.continuous)) (d g)
    generalize (χ g).1 = z at this
    induction this using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨g, m, rfl⟩ := m; exact Algebra.subset_adjoin ⟨g, m, rfl⟩
    | algebraMap a => rw [← zp]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  have le : ∀ a : A, ‖a.1‖ ≤ 1 := fun a => min
    { carrier := {x | ‖x‖ ≤ 1}, mul_mem' := fun a b => (norm_mul_le_of_le a b).trans (one_mul 1).le
      add_mem' := fun a b => (norm_add_le_max _ _).trans (max_le a b), algebraMap_mem' := Coef.le } (fun g => (norm_emb _).trans_le (le_one (h g))) a.2
  obtain ⟨F, F1, F2⟩ := exists_hom (A := A) fin A.val.toRingHom le
    ((emb.toMonoidHom.comp ((Units.coeHom _).comp χ.toMonoidHom)).codRestrict A mem) fun g => (emb_sub _).trans_lt (h g)
  have v : ∀ g, (F (of W g)).1 = emb (χ g).1 := fun g => congrArg Subtype.val (F2 g)
  exact ⟨A.val.comp ⟨F, F1⟩, v, fun A' m x => min A' m (F x).2, fun _ => le _, fun f e => AlgHom.ext fun x => congrArg Subtype.val (ext_of_surj (p := p)
    (f' := (Subalgebra.inclusion (min f.range fun g => ⟨_, e g⟩)).comp ⟨F, F1⟩) f.rangeRestrict_surjective (fun g => Subtype.ext ((e g).trans (v g).symm)) x)⟩

variable (W) in
theorem exists_pt (χ : G →ₜ* (Qp p)ˣ) (h : ∀ g, ‖(χ g).1 - 1‖ < 1) : ∃ f : Iwasawa W G →ₐ[W] 𝕌 p, (∀ g, f (of W g) = emb (χ g).1) ∧
    (∀ x, ‖f x‖ ≤ 1) ∧ ∀ f' : Iwasawa W G →ₐ[W] 𝕌 p, (∀ g, f' (of W g) = emb (χ g).1) → f' = f :=
  (exists_pt_mem W χ h).imp fun _ h => ⟨h.1, h.2.2⟩

variable (W) in
theorem spec {χ : Z.Twist K} (h : IsPt T χ) (hT : IsLevel K T) : (∀ g, ev T W χ (of W (toCl _ T g)) = up χ g) ∧ (∀ x, ‖ev T W χ x‖ ≤ 1) ∧
    ∀ f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] 𝕌 p, (∀ g, f (of W (toCl _ T g)) = up χ g) → f = ev T W χ := by
  have := System.zpFinite hT
  obtain ⟨F, e⟩ := descend h
  have := exists_pt W F
  simp only [(toCl_surjective K.toSubgroup T).forall, e] at this
  obtain ⟨f, k⟩ := this h.pro
  have ex : ∃ f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] 𝕌 p, ∀ g, f (of W (toCl _ T g)) = up χ g := ⟨f, k.1⟩
  rw [ev, dif_pos ex, k.2.2 _ ex.choose_spec]; exact k

theorem norm_lt {f : Iwasawa W G →ₐ[W] 𝕌 p} (le : ∀ x, ‖f x‖ ≤ 1) (h : ∀ g, ‖f (of W g) - 1‖ < 1) {x} (n : ¬ IsUnit x) : ‖f x‖ < 1 := by
  obtain ⟨I, e⟩ : ∃ I : Ideal (Iwasawa W G), ∀ x, x ∈ I ↔ ‖f x‖ < 1 :=
    ⟨⟨⟨⟨{x | ‖f x‖ < 1}, fun {x y} a b => by simpa using (norm_add_le_max (f x) (f y)).trans_lt (max_lt a b)⟩, by simp⟩,
      fun c x a => by simpa using mul_lt_one_of_nonneg_of_lt_one_right (le c) (norm_nonneg (f x)) a⟩, fun _ => .rfl⟩
  have : RingHom.ker (aug W G) ≤ I := by rw [ker_aug, augIdeal_le]; simp [e, h]
  rw [← e, ← sub_add_cancel x (algebraMap W _ (aug W G x))]
  exact add_mem (this (by simp)) (by simpa [e] using Coef.lt (p := p) _ (mt (Iwasawa.isUnit_iff x).2 n))

theorem push_integral [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (s : H →ₜ* G) (h : ∀ g, ∃ a, IsOfFinOrder ((s a)⁻¹ * g)) :
    (push W s).toRingHom.IsIntegral := by
  let φ := s.coprod ⟨(CommGroup.torsion G).subtype, continuous_subtype_val⟩
  have su : Function.Surjective (push W φ) := by apply push_surjective; exact fun g => let ⟨a, k⟩ := h g; ⟨(a, ⟨_, k⟩), mul_inv_cancel_left (s a) g⟩
  have int : (algebraMap (Iwasawa W H) (Iwasawa (Iwasawa W H) (CommGroup.torsion G))).IsIntegral :=
    measure_induction (P := IsIntegral (Iwasawa W H)) ⟨⊥, isOpen_discrete _⟩ (fun _ _ => .add)
      (fun a g => isIntegral_algebraMap.mul (.of_pow (orderOf_pos g) (by rw [← map_pow, pow_orderOf_eq_one, map_one]; exact isIntegral_one)))
      fun r u (e : u = 1) => by simp [e, isIntegral_zero]
  convert int.trans _ _ (((push W φ).toRingHom.comp (prodEquiv W H (CommGroup.torsion G)).symm.toRingHom).isIntegral_of_surjective
    (su.comp (prodEquiv W H _).symm.surjective)) using 1
  refine RingHom.ext fun x => ?_
  have : φ.comp (.inl _ _) = s := DFunLike.ext _ _ fun a => mul_one (s a)
  rw [RingHom.comp_apply, ← prodEquiv_push_inl]; simp [-prodEquiv_push_inl, push_push, this]

variable {σ : Type} [Fintype σ]
theorem eq_zero {a : MvPowerSeries σ (𝕌 p)} (b : P.Bdd a) (χ : P.Chars p σ)
    (h : ∀ ξ, IsOfFinOrder ξ → HasSum (fun m => a.coeff m * m.prod fun i k => emb (P.coord (χ * ξ) i) ^ k) 0) : a = 0 :=
  let _ : NormedAlgebra (Qp p) (𝕌 p) := { toAlgebra := emb.toAlgebra, norm_smul_le := fun a _ => norm_mul_le_of_le (norm_emb a).le le_rfl }
  P.Disc.eq_zero b χ fun ξ f => (h ξ f).tsum_eq

theorem hasSum_pt (f : MvPowerSeries σ W →ₐ[W] 𝕌 p) (le : ∀ x, ‖f x‖ ≤ 1) (lt : ∀ i, ‖f (.X i)‖ < 1) (a : MvPowerSeries σ W) :
    HasSum (fun m => f (.monomial m (a.coeff m))) (f a) := Metric.tendsto_nhds.2 fun ε ε0 => by
  classical
  choose N hN using fun i => exists_pow_lt_of_lt_one ε0 (lt i)
  have : ∀ (s : Finset σ) (a : MvPowerSeries σ W), (∀ m : σ →₀ ℕ, (∀ i ∈ s, m i < N i) → a.coeff m = 0) → ‖f a‖ < ε := fun s => by
    induction s using Finset.induction with
    | empty => intro a h; simpa [show a = 0 from MvPowerSeries.ext (by simpa using h)]
    | insert i s _ ih =>
      intro a h
      obtain ⟨b, e⟩ : ∃ b : MvPowerSeries σ W, ∀ m, b.coeff m = if m i < N i then a.coeff m else 0 := ⟨fun m => if m i < N i then a.coeff m else 0, fun _ => rfl⟩
      obtain ⟨c, k⟩ : MvPowerSeries.X i ^ N i ∣ a - b := MvPowerSeries.X_pow_dvd_iff.2 fun m l => by simp [e, l]
      rw [← sub_add_cancel a b, k, map_add, map_mul]
      exact (norm_add_le_max _ _).trans_lt (max_lt ((norm_mul_le_of_le le_rfl (le c)).trans_lt (by simpa using hN i))
        (ih b fun m l => (e m).trans (ite_eq_right_iff.2 fun k => h m (by simpa [k] using l))))
  refine (eventually_ge_atTop (Finset.Iic (Finsupp.equivFunOnFinite.symm N))).mono fun s l => ?_
  rw [dist_eq_norm, ← map_sum, ← map_sub]
  refine this .univ _ fun m k => ?_
  simp [MvPowerSeries.coeff_monomial, show m ∈ s from l (Finset.mem_Iic.2 fun i => (k i (by simp)).le)]

theorem eq_zero_torus {x : Iwasawa W (Multiplicative (σ → ℤ_[p]))} (χ : P.Chars p σ) (h : ∀ ξ : P.Chars p σ, IsOfFinOrder ξ →
    ∃ f : Iwasawa W (Multiplicative (σ → ℤ_[p])) →ₐ[W] 𝕌 p, (∀ x, ‖f x‖ ≤ 1) ∧ (∀ g, f (of W g) = emb ((χ * ξ) g).1) ∧ f x = 0) : x = 0 := by
  classical
  obtain ⟨Φ, e⟩ := exists_coords W (.refl (Multiplicative (σ → ℤ_[p])))
  have := eq_zero (a := (Φ x).map (algebraMap W (𝕌 p))) ⟨1, fun m => Coef.le ((Φ x).coeff m)⟩ χ fun ξ fin => by
    obtain ⟨f, le, v, z⟩ := h ξ fin
    have k : ∀ i, f (Φ.symm (.X i)) = emb (P.coord (χ * ξ) i) := fun i => by rw [← sub_eq_of_eq_add' (e i)]; simp [v, P.coord]; rfl
    simpa [z, MvPowerSeries.monomial_eq', MvPowerSeries.c_eq_algebraMap, k] using
      hasSum_pt (f.comp Φ.symm.toAlgHom) (fun _ => le _) (fun i => by simpa [k, norm_emb] using P.Disc.coord_lt (χ * ξ) i) (Φ x)
  exact Φ.injective (MvPowerSeries.ext fun m => by simpa using congrArg (MvPowerSeries.coeff m) this)

def graph (t : 𝕌 p) : Subsemiring ((𝕌 p)⟦X⟧ × 𝕌 p) where
  carrier := {a | (∃ M, ∀ n, ‖coeff n a.1‖ ≤ M) ∧ HasSum (fun n => coeff n a.1 * t ^ n) a.2}
  zero_mem' := ⟨⟨0, by simp⟩, by simp⟩
  one_mem' := ⟨⟨1, by rintro (_ | n) <;> simp⟩, (hasSum_ite_eq 0 (1 : 𝕌 p)).congr_fun (by rintro (_ | n) <;> simp)⟩
  add_mem' := fun ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, fun n => norm_add_le_of_le (a n) (b n)⟩, by simpa [add_mul] using h.add k⟩
  mul_mem' := fun {x y} ⟨⟨M, a⟩, h⟩ ⟨⟨N, b⟩, k⟩ => by
    simp only [Set.mem_setOf_eq, Prod.fst_mul, coeff_mul]
    have : NonarchimedeanRing (𝕌 p) := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
    have s := h.mul_of_nonarchimedean k
    refine ⟨⟨M * N, fun n => norm_sum_le_of_forall_le_of_nonempty ⟨(0, n), by simp⟩ fun _ _ => norm_mul_le_of_le (a _) (b _)⟩,
      (s.tsum_fiberwise fun i => i.1 + i.2).congr_fun fun n => ?_⟩
    rw [show (fun i : ℕ × ℕ => i.1 + i.2) ⁻¹' {n} = ↑(Finset.HasAntidiagonal.antidiagonal n) by ext; simp, Finset.sum_mul, ← Finset.tsum_subtype']
    exact tsum_congr fun i => by rw [mul_mul_mul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 i.2]
theorem C_mem (t c : 𝕌 p) : (PowerSeries.C c, c) ∈ graph t :=
  ⟨⟨‖c‖, by rintro (_ | n) <;> simp⟩, (hasSum_ite_eq 0 c).congr_fun (by rintro (_ | n) <;> simp)⟩

theorem eq_zero_one {a : (𝕌 p)⟦X⟧} (h : ∀ ξ : Multiplicative ℤ_[p] →ₜ* (Qp p)ˣ, IsOfFinOrder ξ → (a, 0) ∈ graph (emb (ξ (.ofAdd 1)).1 - 1)) : a = 0 := by
  have s : Function.Surjective (Finsupp.single () : ℕ → _) := fun m => ⟨_, m.unique_single.symm⟩
  refine eq_zero ((h 1 .one).1.imp fun _ => s.forall.2) 1 fun ξ fin => ((Finsupp.single_injective ()).hasSum_iff fun m n => (n (s m)).elim).1 ?_
  refine (h (ξ.comp ⟨(Pi.constAddMonoidHom Unit ℤ_[p]).toMultiplicative, IsFiniteZpModule.continuous _⟩)
    (fin_iff.2 ((fin_iff.1 fin).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩))).2.congr_fun fun n => ?_
  have : ∀ d, @Pi.single Unit (fun _ => ℤ_[p]) _ d () 1 = fun _ => 1 := fun d => funext fun _ => by simp
  rw [Function.comp, Finsupp.prod_single_index (by exact pow_zero _), one_mul, P.coord, map_sub, map_one, this]; rfl

theorem exists_on_arc {f : Iwasawa W G →ₐ[W] 𝕌 p} (le : ∀ x, ‖f x‖ ≤ 1) (l : Dir p G) (ξ : Multiplicative ℤ_[p] →ₜ* (Qp p)ˣ) (lt : ‖emb (ξ (.ofAdd 1)).1 - 1‖ < 1) :
    ∃ F : Iwasawa W G →ₐ[W] 𝕌 p, (∀ x, (ser f l x, F x) ∈ graph (emb (ξ (.ofAdd 1)).1 - 1)) ∧ ∀ g, F (of W g) = f (of W g) * emb (ξ (l g)).1 := by
  generalize ht : emb (ξ (.ofAdd 1)).1 - 1 = t at lt
  have geo := (summable_geometric_of_lt_one (norm_nonneg t) lt).mul_left 1
  have ex : ∀ a : (𝕌 p)⟦X⟧, (∀ n, ‖coeff n a‖ ≤ 1) → (a, ∑' n, coeff n a * t ^ n) ∈ graph t := fun a h =>
    ⟨⟨1, h⟩, (geo.of_norm_bounded fun n => norm_mul_le_of_le (h n) (norm_pow t n).le).hasSum⟩
  obtain ⟨F, k⟩ : ∃ F : _ → 𝕌 p, ∀ x, (ser f l x, F x) ∈ graph t := ⟨_, fun x => ex (ser f l x) fun n => by rw [ser, RingHom.comp_apply, coeff_map]; exact le _⟩
  have u : ∀ {x v}, (ser f l x, v) ∈ graph t → F x = v := fun {x _} h => (k x).2.unique h.2
  have b : ∀ (a : Multiplicative ℤ_[p]) n, ‖coeff n (bin W (𝕌 p) a)‖ ≤ 1 := fun a n => by rw [coeff_bin]; exact Coef.le _
  have ce := (AddMonoidHomClass.isometry_of_norm _ (norm_emb (p := p))).continuous
  have e : (fun a : ℤ_[p] => ∑' n, coeff n (bin W (𝕌 p) (.ofAdd a)) * t ^ n) = fun a => emb (ξ (.ofAdd a)).1 := by
    refine PadicInt.denseRange_natCast.equalizer (continuous_tsum (fun n => Continuous.mul_const ?_ _) geo fun n a => norm_mul_le_of_le (b (.ofAdd a) n) (norm_pow t n).le)
      (ce.comp (Units.continuous_val.comp ξ.continuous)) (funext fun m => ?_)
    · simp only [coeff_bin, Coef.zp]
      exact ce.comp ((continuous_algebraMap ℚ_[p] (Qp p)).comp (continuous_subtype_val.comp (PadicInt.continuous_choose n)))
    simp only [Function.comp, coeff_bin, toAdd_ofAdd, Ring.choose_natCast, map_natCast]
    rw [← nsmul_one (A := ℤ_[p]) m, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, map_pow, eq_add_of_sub_eq ht, add_pow,
      tsum_eq_sum (s := .range (m + 1)) fun n h => by rw [Nat.choose_eq_zero_of_lt (by simpa using h)]; simp]
    simp [mul_comm]
  refine ⟨⟨.mk' ⟨⟨F, u (by simpa using C_mem t 1)⟩, fun x y => u (by simpa using mul_mem (k x) (k y))⟩ fun x y => u (by simpa using add_mem (k x) (k y)),
    fun a => u (by rw [ser_algebraMap]; exact C_mem t _)⟩, k, fun g => u ?_⟩
  rw [ser_of, ← ofAdd_toAdd (l g), ← congrFun e]; simpa only [Prod.mk_mul_mk, ofAdd_toAdd] using mul_mem (C_mem t (f (of W g))) (ex _ (b (l g)))
end ArtinSoluble.C.Mix.PointsOnArcs
