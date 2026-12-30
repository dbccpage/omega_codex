import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.MeasureLift
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.PolynomialRelations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaPoles
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionFaces.FiniteModuleMeasureLift
open CategoryTheory ArtinSoluble.CA Gal RankInduction₂ Purity₃ Filter IsLocalRing
open Pat (OO StageUltrafilter₃ StageIndex₂)
open MC (𝔸 co)
open LocalAtP (meas)
open ArtinAllFields.OperatorCalculus (RankAt)
variable {p : ℕ} [Fact p.Prime] {W A B R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing A] [CommRing B] [IsCNL B] [CommRing R]
  {D : Setting p} {n b : ℕ} {S T T' : D.K.Lev} {𝔱 : ComplexChoices W D} {j : B →+* R} {d : ℤ}

theorem form_in [IsLocalRing A] {g : A →+* B} [IsLocalHom g] (un : IsUnit (p : R)) {Y : ArtinAllFields.OperatorCalculus.Cx A} {Φ : _ →ₛₗ[j.comp g] R} (h : AdicMatrixCoefficients.IsForm Y d Φ) {u : A} {r} (rk : RankAt (.id A) (u • 𝟙 Y) d r)
    (ne : IsUnit (j.comp g u)) (c : ℕ) : ∃ x : Fin r × Fin r → R, ∀ T : Y ⟶ Y, MemPowerSpan j x 0 (Φ (T.f d)) ∧ ∀ e, RankAt (Ideal.Quotient.mk (maximalIdeal A ^ e)) (p ^ c • T) d 0 → MemPowerSpan j x e (Φ (T.f d)) := by
  obtain ⟨Ψ, h, eq, x, sp⟩ := h.finite rk ne
  obtain ⟨q, hq⟩ := (un.pow c).exists_right_inv
  refine ⟨(q * x ·), fun T => ?_⟩
  rw [← eq]
  have zero : MemPowerSpan j (q * x ·) 0 (Ψ (T.f d)) := let ⟨a, e⟩ := sp (T.f d); ⟨fun i => g (a i) * p ^ c, by simp, e.trans (Finset.sum_congr rfl fun i _ => by
    rw [j.map_mul, map_pow, map_natCast, mul_assoc, ← mul_assoc _ q, hq, one_mul, j.comp_apply])⟩
  refine ⟨zero, fun e ⟨w, hw, a, b, s, t, m⟩ => ?_⟩
  obtain rfl | ne := eq_or_ne e 0; exact zero
  have key : ∀ E ∈ maximalIdeal A ^ e • (⊤ : Submodule A _), MemPowerSpan j x e (Ψ E) := fun E m => Submodule.smul_induction_on m
    (fun a m E _ => let ⟨c, k⟩ := sp E; ⟨fun i => g a * g (c i), fun _ => Ideal.mul_mem_right _ _ (Ideal.le_comap_pow g e (Ideal.pow_right_mono (map_nonunit g) e m)), by simp [k, Finset.mul_sum, mul_assoc]⟩)
    fun _ _ ⟨c, m, k⟩ ⟨c', m', k'⟩ => ⟨c + c', fun i => add_mem (m i) (m' i), by simp [k, k', add_mul, Finset.sum_add_distrib]⟩
  rw [Ideal.mk_ker, show s = 0 from ModuleCat.hom_ext (Subsingleton.elim (α := _ →ₗ[A] Fin 0 → A) _ _), Limits.zero_comp, HomologicalComplex.nsmul_f_apply] at m
  obtain ⟨z, m, k⟩ := key _ m
  obtain ⟨v, hv⟩ := (((notMem_maximalIdeal.1 ((Ideal.Quotient.isUnit_mk_pow_iff_notMem _ ne).1 hw))).map g).exists_left_inv
  refine ⟨(v * z ·), fun i => Ideal.mul_mem_left _ _ (m i), ?_⟩
  simp only [map_sub, h.1, h.2, sub_zero, Ψ.map_smulₛₗ, map_nsmul] at k
  calc _ = j (v * g w) * (p ^ c * q) * Ψ (T.f d) := by simp [hv, hq]
    _ = j v * q * ∑ i, j (z i) * x i := by rw [← k]; simp; ring
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [j.map_mul]; ring

attribute [local irreducible] Sh.patchingFunctor Sh.tot

theorem exists_form {C : ℕ → Type} [∀ j, CommRing (C j)] {𝔫 : Sh.Num D.K} {V : Sh.Tower n 𝔫.K C} (x : Sh.StageRingProduct C →+* A) (φ : A →+* R) {x'} (c : Vec ((𝔫.cx S x' ⊥).obj V) d) (eq : x' = φ.comp x) :
    ∃ Φ : _ →ₛₗ[φ] R, AdicMatrixCoefficients.IsForm ((𝔫.cx S x ⊥).obj V) d Φ ∧ ∀ Z, Φ (((𝔫.op x ⊥ Z).app V).f d) = c.val ((𝔫.op x' ⊥ Z).app V) := by
  have f {Y : ArtinAllFields.OperatorCalculus.Cx R} (c : Vec Y d) : ∃ Φ : _ →ₗ[R] R, AdicMatrixCoefficients.IsForm Y d Φ ∧ ∀ T : Y ⟶ Y, Φ (T.f d) = c.val T := by
    refine ⟨⟨⟨fun E => c.ℓ (E.hom c.v), by simp⟩, by simp⟩, ⟨fun i a => ?_, fun i a => ?_⟩, fun _ => rfl⟩
    · obtain rfl | n := eq_or_ne i (d - 1); exact LinearMap.congr_fun c.cocyc _
      simp [Y.shape i d fun h : _ + 1 = _ => by omega]
    · obtain rfl | n := eq_or_ne (d + 1) i; simp [c.cyc]; simp [Y.shape d i n]
  obtain ⟨Φ, h, v⟩ := f c
  obtain ⟨e, k⟩ := InductionComplexes.point S 𝔫 x V φ x' eq
  obtain ⟨Ψ, a, b⟩ := h.tens φ e
  exact ⟨Ψ, a, fun Z => (b _ _ (k Z)).trans (v _)⟩

theorem exists_add {C : ℕ → Type} [∀ j, CommRing (C j)] {𝔫 : Sh.Num D.K} {V : Sh.Tower n 𝔫.K C} (x : Sh.StageRingProduct C →+* A) (φ : A →+* R) {x'} (c : Vec ((𝔫.cx S x' ⊥).obj V) d) (eq : x' = φ.comp x)
    (un : IsUnit (p : R)) : ∃ v : 𝔫.Ops n S C →+ R, (∀ Z, v Z = c.val ((𝔫.op x' ⊥ Z).app V)) ∧ ∀ Z ∈ ModulusChange.negOn S x V, v Z = 0 := by
  obtain ⟨Φ, h, e⟩ := exists_form x φ c eq
  have f {Y : ArtinAllFields.OperatorCalculus.Cx A} {Φ : _ →ₛₗ[φ] R} (h : AdicMatrixCoefficients.IsForm Y d Φ) : ∃ v : End Y →+ R, (∀ T, v T = Φ (T.f d)) ∧ ∀ T ∈ ModulusChange.torsionNullEndomorphisms (p : A) Y, v T = 0 := by
    refine ⟨.mk' (fun T => Φ (T.f d)) fun _ _ => Φ.map_add _ _, fun _ => rfl, fun T m => ?_⟩
    obtain ⟨c, a, b, k⟩ := m d
    have := congrArg Φ k
    rw [Φ.map_add, h.1, h.2, add_zero, Φ.map_smulₛₗ, map_pow, map_natCast] at this
    exact (un.pow c).mul_right_eq_zero.1 this.symm
  obtain ⟨v, a, b⟩ := f h
  exact ⟨v.comp (ModulusChange.opR S x V).toAddMonoidHom, fun Z => (congrArg v (ModulusChange.opR_eq S x V Z)).trans ((a _).trans (e Z)), fun Z m => b _ (ModulusChange.mem_negOn.1 m)⟩

open Polynomial in
theorem euler_dvd {C : Type} [CommRing C] (f : A →+* C) (P : Dat D.K n A) (q) {z w : C} (e : w * z = 1) (s : Bool) :
    (P.Q q).eval₂ f (cond s z w - 1) ∣ ∑ t ∈ .range (n + 2), f (P.rev q (cond s (n + 1 - t) t)) * z ^ t := by
  have deg : ((P.Q q).comp (X - 1)).natDegree ≤ n + 1 := natDegree_comp_le.trans <| (Nat.mul_le_mul (natDegree_add_le_of_degree_le (natDegree_X_pow_le _)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le)) (natDegree_X_sub_C_le 1)).trans (mul_one _).le
  rw [show (P.Q q).eval₂ f (cond s z w - 1) = ((P.Q q).comp (X - 1)).eval₂ f (cond s z w) by simp [eval₂_comp]]
  unfold Dat.rev
  generalize (P.Q q).comp _ = Q at deg
  cases s
  · let _ : Invertible w := ⟨z, mul_comm w z ▸ e, e⟩
    refine ⟨z ^ (n + 1), ?_⟩
    rw [cond_false, ← eval₂_reflect_mul_pow f w _ Q deg, mul_assoc, ← mul_pow, e, one_pow, mul_one, eval₂_eq_sum_range' f (Nat.lt_succ_of_le (natDegree_reflect_le.trans (max_le le_rfl deg)))]; rfl
  · rw [eval₂_eq_sum_range' f (Nat.lt_succ_of_le deg)]
    exact dvd_of_eq (Finset.sum_congr rfl fun t m => by rw [cond_true, cond_true, coeff_reflect, ← revAt_le (Finset.mem_range_succ_iff.1 m), revAt_invol])

theorem rev_unit [IsLocalRing A] (P : Dat D.K n A) {q} (h : ∀ i, P.a q i ∈ maximalIdeal A) : IsUnit (P.rev q (n + 1)) := by
  rw [← residue_ne_zero_iff_isUnit, Dat.rev, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
  simp [-isUnit_map_iff, Dat.Q, RankInduction₂.poly, Polynomial.eval_finset_sum, (residue_eq_zero_iff _).2 (h _)]

theorem rel_val {E : Type*} [Ring E] (v : E →+ R) (σ : E →+* E) {u x : E} {N : ℕ} {a h : ℕ → E} {c : R} {r : ℕ → R} (m : v (σ (x - ∑ t ∈ .range (N + 1), a t * h t) * u) = 0)
    (hu : ∀ y, v (y * u) = c * v y) (hh : ∀ t ≤ N, ∀ y, v (y * (σ (h t) * u)) = r t * v y) : c * v (σ x) = ∑ t ∈ .range (N + 1), r t * v (σ (a t)) := by
  rw [map_sub, sub_mul, map_sub, sub_eq_zero, hu, map_sum, Finset.sum_mul, map_sum] at m
  exact m.trans (Finset.sum_congr rfl fun t k => by rw [σ.map_mul, mul_assoc, hh t (Finset.mem_range_succ_iff.1 k)])

theorem divides_of {G ι : Type} [CommGroup G] [TopologicalSpace G] [Fintype ι] {μ E : 𝔸 B G} {φ : G} {r : ℕ → B} {s : Finset ℕ} (dv : E ∣ ∑ t ∈ s, algebraMap B _ (r t) * ArtinSoluble.Iwasawa.of _ φ ^ t)
    (K : R) (x : ι → R) (ν : ι → 𝔸 B G) (h : ∀ U g k, j (co μ U g k) = K * ∑ t ∈ s, j (r t) * ∑ i, j (co (ν i) U (g / φ ^ t) k) * x i) : Divides j E μ := by
  obtain ⟨w, e⟩ := dv
  rw [Divides, show j ∘ meas μ = ∑ i, (K * x i) • (j ∘ meas (E * (w * ν i))) from funext fun c => ?_]
  · exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, meas, h, ← mul_assoc E, ← e, Finset.sum_mul, MC.Th.co_sum, ← map_pow (ArtinSoluble.Iwasawa.of _), co_shift, map_sum, map_mul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} (dp : S.IsDeep) {t : Test} {g : 𝕋 (OO W) D.K n →+* B} [IsLocalHom g]
  (un : IsUnit (p : R)) {val : (𝔱.fr n S).Ops 𝔱.𝔫 → R} (h : (𝔱.fr n S).Has (t.tower n b S 𝔱) (j.comp g) val) {κ : 𝔷.Kind} (l : 𝔷.X κ ⊔ S ≤ T)
include dp un h

theorem val_add : ∃ v : (𝔱.fr n S).Ops 𝔱.𝔫 →+ R, v = val ∧ (∀ Z Z' : (𝔱.fr n S).Ops 𝔱.𝔫, (∀ᶠ i in StageUltrafilter₃, Z i = Z' i) → v Z = v Z') ∧ ∀ Z Z' : (𝔱.fr n S).Ops 𝔱.𝔫, ModulusChange.Gone Z → v (Z * Z') = 0 := by
  obtain ⟨c, e⟩ := h.2
  obtain ⟨st, _, fin⟩ := AdicMatrixCoefficients.steady 𝔱 n b dp t
  obtain ⟨v, a, z⟩ := exists_add (V := (𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (t.tower n b S 𝔱)) (x' := (j.comp g).comp (𝔱.fr n S).x) (Sh.lim _) ((j.comp g).comp (𝔱.fr n S).ι) c (RingHom.comp_assoc ..).symm un
  exact ⟨v, funext fun Z => (a Z).trans (e Z), fun Z Z' k => sub_eq_zero.1 ((v.map_sub Z Z').symm.trans (z _ (ModulusChange.negOn_ae (Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim _)) k))),
    fun Z Z' k => z _ (ModulusChange.negOn_mul (k.neg fin (InductionComplexes.frame_datum_valid_of_isDeep _ dp) st) _)⟩

include l

theorem tame : ∃ (r : ℕ) (x : Fin r × Fin r → R), FiniteModuleMeasureLift.Tame j x fun U a k => val (𝔷.op n S (κ, ⟨T, U, a, k⟩)) := by
  obtain ⟨c, e⟩ := h.2
  generalize Sh.top (n + 1) 𝔱.𝔫.K = d at c
  obtain ⟨-, _, fin⟩ := AdicMatrixCoefficients.steady 𝔱 n b dp t
  obtain ⟨r, be⟩ := fin.perf (InductionComplexes.frame_datum_valid_of_isDeep _ dp) (InductionComplexes.frame_ae (𝔱.fr n S) (.id _)) (.inl rfl)
  obtain ⟨k, rk⟩ := be d
  obtain ⟨Φ, f, v⟩ := exists_form (V := (𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (t.tower n b S 𝔱)) (x' := (j.comp g).comp (𝔱.fr n S).x) ((RingHom.id _).comp (𝔱.fr n S).x) (j.comp g) c (by rw [RingHom.id_comp])
  obtain ⟨m, pole⟩ := ZetaOperatorFamily.pole (n := n) (b := b) dp t l d
  obtain ⟨x, hx⟩ := form_in un f rk (by rw [RingHom.map_pow, map_natCast]; exact un.pow _) m
  replace v (Z) := (v Z).trans (e Z)
  have key (Z) : MemPowerSpan j x 0 (val Z) ∧ ∀ e, RankAt (Ideal.Quotient.mk (maximalIdeal (𝕋 (OO W) D.K n) ^ e)) (p ^ m • (𝔱.fr n S).op (t.tower n b S 𝔱) (.id _) Z) d 0 → MemPowerSpan j x e (val Z) := by
    rw [← v]; exact hx _
  clear hx v e
  refine ⟨_, x, fun U V s a mem => funext fun k => ?_, fun _ _ _ => (key _).1, fun U a e => (pole U e).elim fun N z =>
    (eventually_lt_atBot (-N : ℤ)).mono fun k lt => (key _).2 e (z a (fun _ => k) fun _ => by omega)⟩
  obtain ⟨v, rfl, ae, -⟩ := val_add dp un h
  rw [Finset.sum_apply, ← map_sum]
  refine ae _ _ ?_
  simp only [Finset.sum_apply]
  exact AdicMatrixCoefficients.op_sum (InductionComplexes.frame_datum_valid_of_isDeep _ dp) l U V s a k mem

theorem val_euler (le : T ≤ T') {q : TamePrime D.K} (nw : q.1 ∉ T.primes) (ins : T'.primes = insert q.1 T.primes) (one : D.K.ε (frob q.1) = 1) : ∃ u : R, IsUnit u ∧ ∀ (U : OpenSubgroup T.LevelClassGroup) c k,
    u * val (𝔷.op n S (κ, ⟨T', U.comap (MC.Th.low le).toMonoidHom (MC.Th.low le).continuous, c, k⟩)) =
      ∑ t ∈ .range (n + 2), j (g ((uT _ D.K n).rev q (cond κ.2 (n + 1 - t) t))) * val (𝔷.op n S (κ, ⟨T, U, MC.Th.low le c / T.toCl (frob q.1) ^ t, k⟩)) := by
  obtain ⟨v, rfl, -, z⟩ := val_add dp un h
  have eig (i Z) := (h.1 q (fun m => nw (MC.Th.le_iff.1 (le_sup_right.trans l) m)) i Z).1
  have nil (j) := ((InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil
  have go := ModulusChange.gone_euler (n := n) l le nw ins one
  have eq (c) : 𝔷.op n S (κ, c) = cond κ.2 ModulusChange.flips (.id _) (𝔷.op₀ n S c κ.1) := by obtain ⟨o, _ | _⟩ := κ <;> rfl
  simp only [eq]
  cases κ.2 <;> simp only [cond_true, cond_false]
  · exact ⟨1, isUnit_one, fun U c k => rel_val v (.id _) (z _ 1 (go U c k)) (fun y => (congrArg v (mul_one y)).trans (one_mul _).symm) fun t _ y => by rw [mul_one]; exact eig t y⟩
  exact ⟨_, (rev_unit (uT (OO W) D.K n) (q := q) fun _ => Ser.X_mem _).map (j.comp g), fun U c k => rel_val v ModulusChange.flips (z _ _ ((go U c k).flip nil)) (eig (n + 1)) fun t l y =>
    .trans (congrArg (fun a => v (y * a)) (funext fun i => Sh.Oper.flip_hecke (𝔱.𝔫.isLev S _) (nil _) _ l)) (eig (n + 1 - t) y)⟩

theorem norm {K : R} (le : T ≤ T') (deep : T.DeepLE T') {q : TamePrime D.K} (new : ∀ v, v ∈ T'.primes ∧ v ∉ T.primes ↔ v = q.1) {μ : 𝔸 B T'.LevelClassGroup}
    (e : ∀ U a k, j (co μ U a k) = K * val (𝔷.op n S (κ, ⟨T', U, a, k⟩))) : Divides j (eulerAt κ.2 g T q) (MC.down le μ) := by
  obtain ⟨m, nw⟩ := (new _).2 rfl
  obtain ⟨_, ⟨u, rfl⟩, eu⟩ := val_euler dp un h l le nw (Finset.ext fun v => by have (m : v ∈ T.primes) := MC.Th.le_iff.1 le m; rw [Finset.mem_insert, ← new]; clear * - this; tauto)
    ((deep.deep _ (T'.mem_primes.1 m) (mt T.mem_primes.2 nw)).2 ⟨(Gal.isFrob_frob q.1).mem_D, (frob q.1).2⟩)
  obtain ⟨r, x, tm⟩ := tame dp un h l
  obtain ⟨ν, rep⟩ := tm.exists_rep
  have dv := euler_dvd ((algebraMap B (𝔸 B T.LevelClassGroup)).comp g) (uT _ D.K n) q (z := ArtinSoluble.Iwasawa.of _ (T.toCl (frob q.1))) (w := ArtinSoluble.Iwasawa.of _ (T.toCl (frob q.1)⁻¹))
    (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]) κ.2
  rw [← Bool.apply_cond (ArtinSoluble.Iwasawa.of _), ← Bool.apply_cond T.toCl, Bool.cond_eq_ite] at dv
  refine divides_of (r := fun t => g ((uT _ D.K n).rev q (cond κ.2 (n + 1 - t) t))) dv (K * u⁻¹.val) x ν fun U a k => ?_
  obtain ⟨c, rfl⟩ : ∃ c, MC.Th.low le c = a := ⟨_, (MC.Th.low_toCl le _).trans (T.toCl_out a)⟩
  simp only [← rep]
  rw [← eu, mul_assoc, u.inv_mul_cancel_left, ← e, ← MC.Th.co_push]; rfl

end ArtinAllFields.EF.Rat.CompressionFaces.FiniteModuleMeasureLift
