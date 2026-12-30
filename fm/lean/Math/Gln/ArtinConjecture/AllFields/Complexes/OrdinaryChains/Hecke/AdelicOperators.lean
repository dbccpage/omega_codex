import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.LocalOperators
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
noncomputable section
open scoped Classical Pointwise
open Matrix NumberField WithZero
namespace ArtinAllFields.Cx.HeckeOperators
open Ch Lc Dvr
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem integralFiniteAdeles₈ val val_eq)
variable {p N i : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} (v : Pl K) {w : Pl K}

theorem exists_discreteValuationRing_completion : ∃ D : Dvr (v.adicCompletion K), D.v = Valued.v ∧ D.π = evU v (Cx.unif v)⁻¹ ∧ Nat.card D.k = Ideal.absNorm v.asIdeal := by
  have := Loc.IwahoriCompletions.finite_res v
  refine ⟨⟨(v.adicCompletionIntegers K).subtype, IsLocalRing.residue _, Valued.v, evU v (Cx.unif v)⁻¹, Subtype.val_injective,
    IsLocalRing.residue_surjective, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩,
    fun a => (Loc.IwahoriCompletions.residue_eq_zero v a).trans (Loc.IwahoriCompletions.norm_lt_one v), ?_⟩, rfl, rfl, Loc.IwahoriCompletions.card_res v⟩
  rw [map_inv, map_units_inv, val_evalUnits, ← val_eq, valuation_unif]; simp
def completionValuationRing : Dvr (v.adicCompletion K) := (exists_discreteValuationRing_completion v).choose
theorem valuationRing_valuation : (completionValuationRing v).v = Valued.v := (exists_discreteValuationRing_completion v).choose_spec.1
theorem valuationRing_uniformizer : (completionValuationRing v).π = evU v (Cx.unif v)⁻¹ := (exists_discreteValuationRing_completion v).choose_spec.2.1
theorem card_residueField_completionValuationRing : Nat.card (completionValuationRing v).k = Ideal.absNorm v.asIdeal := (exists_discreteValuationRing_completion v).choose_spec.2.2

theorem exists_update (a : Af K) (x : v.adicCompletion K) : ∃ y : Af K, ev v y = x ∧ ∀ w ≠ v, ev w y = ev w a := by
  obtain ⟨y, e⟩ : ∃ y : Af K, ev v y = x :=
    ⟨RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) v x, Pi.single_eq_same (M := fun w : Pl K => w.adicCompletion K) v x⟩
  exact ⟨a + idem {v} * (y - a), by simp [ev_idem, e], fun w h => by simp [ev_idem, h]⟩

theorem exists_evalGL_eq_single (g : GL (Fin N) (v.adicCompletion K)) : ∃ a : GA K N, evG v a = g ∧ ∀ w ≠ v, evG w a = 1 := by
  have (x : Matrix (Fin N) (Fin N) (v.adicCompletion K)) : ∃ a : Mat K N N, a.map (ev v) = x ∧ ∀ w ≠ v, a.map (ev w) = 1 := by
    choose a h k using fun i j => exists_update v ((1 : Mat K N N) i j) (x i j)
    exact ⟨.of a, Matrix.ext h, fun w n => .trans (Matrix.ext fun i j => k i j w n) (_root_.map_one (ev w).mapMatrix)⟩
  choose a h k using this
  have : a g.val * a g⁻¹.val = 1 := mat_ext fun w => by
    rcases eq_or_ne w v with rfl | n
    · simp [h]
    · simp [k _ w n]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, Units.ext (h _), fun w n => Units.ext (k _ w n)⟩

theorem ext_at {a b : GA K N} (h : evG v a = evG v b) (k : ∀ w, w ≠ v → evG w a = evG w b) : a = b :=
  ga_ext fun w => (eq_or_ne w v).elim (fun e => e ▸ h) (k w)

def put : GL (Fin N) (v.adicCompletion K) →* GA K N := .mk' (fun g => (exists_evalGL_eq_single v g).choose) fun _ _ =>
  ext_at v (by simp only [map_mul, (exists_evalGL_eq_single v _).choose_spec.1]) fun w n => by simp only [map_mul, (exists_evalGL_eq_single v _).choose_spec.2 w n, mul_one]

variable {v} {g : GL (Fin N) (v.adicCompletion K)} {U : Subgroup (GA K N)} {f : GA K N → W}
@[simp] theorem evG_put_self : evG v (put v g) = g := (exists_evalGL_eq_single v g).choose_spec.1
@[simp] theorem evG_put_of_ne (h : w ≠ v) : evG w (put v g) = 1 := (exists_evalGL_eq_single v g).choose_spec.2 w h
attribute [irreducible] put completionValuationRing

theorem part_singleAt₂ : part S (put v g) = if v ∈ S then put v g else 1 := by split_ifs with h <;> apply ext_at v <;> simp +contextual [h]
theorem put_evG_eq_part_singleton (a : GA K N) : put v (evG v a) = part {v} a := by apply ext_at v <;> simp +contextual
theorem mul_singleAt_comm {a : GA K N} (h : evG v a = 1) (g) : a * put v g = put v g * a := by apply ext_at v <;> simp +contextual [h]
theorem evalUnits_uniformiser_of_ne (h : w ≠ v) : evU w (Cx.unif v) = 1 := by simp [Cx.unif, h]
theorem diag_unif_inv_eq_put_dia : (Cx.diag fun j => if j.1 < i then (Cx.unif v)⁻¹ else 1) = put v ((completionValuationRing v).uniformiserDiagonal₃ N i) := by
  refine ext_at v (Units.ext ?_) fun w n => Units.ext ?_ <;> rw [val_evalGL, Lc.map_diag] <;> simp only [← val_evalUnits, apply_ite (evU _), map_one]
  · simp only [evG_put_self, val_uniformiserDiagonal, valuationRing_uniformizer, apply_ite Units.val, Units.val_one]
  · simp [evalUnits_uniformiser_of_ne n, n]

theorem integral_iff_forall_place {y : Mat K N N} : (∀ i j, y i j ∈ integralFiniteAdeles₈ K) ↔ ∀ v : Pl K, (completionValuationRing v).IsIntegralMatrix₁₅ (y.map (ev v)) := by
  simp only [IsIntegralMatrix₁₅, IsIntegralVector₉, valuationRing_valuation]; exact ⟨fun h v i j => h i j v, fun h i j v => h v i j⟩
theorem mem_one {a : GA K N} : a ∈ cong 1 K N ↔ ∀ v : Pl K, evG v a ∈ (completionValuationRing v).K N := by
  simp only [mem_cong_one, integral_iff_forall_place, mem_K', forall_and]; rfl

variable (v) in
structure IsMax (U : Subgroup (GA K N)) : Prop where
  le : ∀ u ∈ U, evG v u ∈ (completionValuationRing v).K N
  ge : ∀ u ∈ (completionValuationRing v).K N, put v u ∈ U

theorem isMax (h : v ∈ S) (t : v ∉ wild p K) : IsMax v ((cong p K N).map (part S)) := by
  refine ⟨?_, fun u m => ⟨part {v} (put v u), part_mem_cong_of_tame (by simpa) (mem_one.2 fun w => ?_), by simp [part_singleAt₂, h]⟩⟩
  · rintro _ ⟨u, m, rfl⟩; simpa [h] using mem_one.1 (cong_anti (one_dvd p) m) v
  · rcases eq_or_ne w v with rfl | n <;> simp [*]
theorem isMax_one : IsMax v ((cong 1 K N).map (part {v})) := isMax rfl (by simpa [wild] using v.isPrime.one_notMem)
theorem isMax_lev (lev : IsLev p S) (hv : v ∉ S) : IsMax v ((cong p K N).map (part Sᶜ)) := isMax hv fun h => hv (lev.wild h)

theorem IsMax.sum_orbit (h : IsMax v U) (le : i ≤ N) (Φ : GA K N ⧸ U → W) :
    ∑ᶠ x ∈ MulAction.orbit U (put v ((completionValuationRing v).uniformiserDiagonal₃ N i) : GA K N ⧸ U), Φ x = ∑ Z ∈ gr (completionValuationRing v).k N i, Φ (put v (rep Z)) := by
  rw [← finsum_mem_coe_finset]
  refine .symm (finsum_mem_eq_of_bijOn (fun Z => (put v (rep Z) : GA K N ⧸ U)) ⟨fun Z m => ?_, fun Z _ Z' _ e => ?_, ?_⟩ fun _ _ => rfl)
  · obtain ⟨u, k, e⟩ := rep_eq m
    exact ⟨⟨_, h.ge u k⟩, by simp only [e, map_mul]; rfl⟩
  · exact rep_inj (by simpa using h.le _ (QuotientGroup.eq.1 e))
  rintro _ ⟨⟨u, m⟩, rfl⟩
  obtain ⟨Z, a, c⟩ := rep_surj le (h.le u m)
  refine ⟨Z, a, QuotientGroup.eq.2 ?_⟩
  convert mul_mem (h.ge _ (mul_mem c (inv_mem (h.le u m)))) m using 1
  apply ext_at v <;> simp +contextual

theorem apply_out {Y : Type} {Φ : GA K N → Y} (h : ∀ u ∈ U, ∀ a, Φ (a * u) = Φ a) (a : GA K N) : Φ (a : GA K N ⧸ U).out = Φ a := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U a; rw [e, h _ u.2]

theorem IsMax.sum_left (h : IsMax v U) (hf : ∀ u ∈ U, ∀ a, f (a * u) = f a) {u} (m : u ∈ U) (a) :
    ∑ Z ∈ gr (completionValuationRing v).k N i, f (a * u * put v (rep Z)) = ∑ Z ∈ gr (completionValuationRing v).k N i, f (a * put v (rep Z)) := by
  obtain l | le := lt_or_ge N i
  · simp [gr_big l]
  have o := apply_out (U := U) (Φ := fun x => f (a * x)) fun u m x => by rw [← mul_assoc, hf u m]
  have := h.sum_orbit le fun x => f (a * x.out)
  rw [← MulAction.smul_orbit (⟨u, m⟩ : U), ← Set.image_smul, finsum_mem_image (MulAction.injective _).injOn, h.sum_orbit le] at this
  have e (x : GA K N) : (⟨u, m⟩ : U) • (x : GA K N ⧸ U) = (u * x : GA K N) := rfl
  simpa only [e, o, mul_assoc] using this

variable (v) in
def Sph (f : GA K N → W) : Prop := ∀ u ∈ (completionValuationRing v).K N, ∀ a, f (a * put v u) = f a

theorem Sph.inv (h : Sph v f) : ∀ u ∈ (cong 1 K N).map (part {v}), ∀ a, f (a * u) = f a := by
  rintro _ ⟨u, m, rfl⟩; rw [← put_evG_eq_part_singleton]; exact h _ (mem_one.1 m v)
theorem sph_of (lev : IsLev p S) (hv : v ∉ S) (hf : ∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a) : Sph v f := fun u m => by
  obtain ⟨x, k, e⟩ := (isMax_lev lev hv).ge u m; exact e ▸ hf x k

theorem heckeT_out (f : GA K N → W) (a) :
    heckeT v i f a = ∑ Z ∈ gr (completionValuationRing v).k N i, f (a * (put v (rep Z) : GA K N ⧸ (cong 1 K N).map (part {v})).out) := by
  rw [heckeT, diag_unif_inv_eq_put_dia]
  split_ifs with le
  · exact isMax_one.sum_orbit le _
  · simp [gr_big (not_le.1 le)]

variable (R v) in
def hp (i : ℕ) : Module.End R (GA K N → W) :=
  ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 : R) • ∑ Z ∈ gr (completionValuationRing v).k N i, LinearMap.funLeft R W (· * put v (rep Z))
theorem hp_eq (f : GA K N → W) :
    hp R v i f = ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 : R) • ∑ Z ∈ gr (completionValuationRing v).k N i, fun a => f (a * put v (rep Z)) := by
  ext; simp [hp]
theorem hp_apply (f : GA K N → W) (a) :
    hp R v i f a = ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 : R) • ∑ Z ∈ gr (completionValuationRing v).k N i, f (a * put v (rep Z)) := by simp [hp]

theorem Sph.heckeT (h : Sph v f) (a) : heckeT v i f a = ∑ Z ∈ gr (completionValuationRing v).k N i, f (a * put v (rep Z)) :=
  (heckeT_out f a).trans (Finset.sum_congr rfl fun _ _ => apply_out (Φ := fun x => f (a * x)) (fun u m x => by rw [← mul_assoc, h.inv u m]) _)
variable (R) in
theorem Sph.heckeP (h : Sph v f) : heckeP v i f = hp R v i f := by
  ext a; rw [hp_apply, Cx.heckeP, Pi.smul_apply, h.heckeT, ← Int.cast_smul_eq_zsmul R]; simp
theorem Sph.zero (h : Sph v f) : hp R v 0 f = f := by
  obtain ⟨u, m, e⟩ := rep_eq (D := completionValuationRing v) (N := N) (i := 0) (W := ⊥) (by simp)
  ext a; simp [hp_apply, e, uniformiserDiagonal_zero₃, h u m]
theorem Sph.hp (h : Sph v f) : Sph v (hp R w i f) := fun u m a => by
  rw [hp_apply, hp_apply]
  rcases eq_or_ne w v with rfl | n
  · rw [isMax_one.sum_left h.inv (isMax_one.ge u m)]
  · exact congrArg _ (Finset.sum_congr rfl fun Z _ => by rw [mul_assoc, mul_singleAt_comm (evG_put_of_ne n), ← mul_assoc, h u m])

theorem Sph.comm (h : Sph v f) (k : Sph w f) (i j) : Cx.heckeP v i (Cx.heckeP w j f) = Cx.heckeP w j (Cx.heckeP v i f) := by
  rw [h.heckeP ℤ, k.heckeP ℤ, h.hp.heckeP ℤ, k.hp.heckeP ℤ]
  ext a
  simp only [hp_apply, ← Finset.smul_sum]
  rw [smul_comm]
  refine congrArg _ (congrArg _ ?_)
  rcases eq_or_ne w v with rfl | n
  · simpa only [map_mul, mul_assoc] using Dvr.comm (Φ := fun g => f (a * put w g)) (fun u m g => by rw [map_mul, ← mul_assoc, h u m]) i j
  · rw [Finset.sum_comm]; simp only [mul_assoc, mul_singleAt_comm (evG_put_of_ne n)]

variable (X : Side p K) (lev : IsLev p S) (hv : v ∉ S) {π : Submodule R (GA K N → W)} {A A₀ : Set (Pos K)}

theorem heckeP_left (g : GA K N) (f : GA K N → W) : heckeP v i (fun a => f (g * a)) = fun a => heckeP v i f (g * a) := by
  ext a; simp only [heckeP, Pi.smul_apply, heckeT_out, mul_assoc]
theorem heckeP_lin (𝒮 : Submodule R (GA K N → W)) : LinOn 𝒮 (heckeP v i) :=
  ⟨fun _ _ _ _ => by ext; simp only [heckeP, Pi.smul_apply, Pi.add_apply, heckeT_out, Finset.sum_add_distrib, smul_add],
    fun r _ _ => by ext; simp only [heckeP, Pi.smul_apply, heckeT_out, ← Finset.smul_sum, smul_comm r]⟩

include hv
theorem allows_mul_put (hA : X.IsSupp S A) {F} {a : GA K N} (h : X.Allows A F a) (g) : X.Allows A F (a * put v g) :=
  h.imp_right <| .imp_right fun h => hA _ h _ fun w m => by
    rw [show X.pos F (a * put v g) w = X.pos F a w by
      simp only [Side.pos, ← val_evalGL, map_mul, evG_put_of_ne (ne_of_mem_of_not_mem m hv), mul_one]; congr]
    simp

theorem Sph.vanish (h : Sph v f) (hA : X.IsSupp S A) {s} (k : f ∈ vanish R W (X.alive A s)) : Cx.heckeP v i f ∈ vanish R W (X.alive A s) :=
  mem_vanish.2 fun a m => by
    rw [h.heckeP R, hp_apply, Finset.sum_eq_zero fun Z _ => mem_vanish.1 k _ fun F c => allows_mul_put X hv hA (m F c) _, smul_zero]

include lev
theorem heckeP_mem (h : f ∈ coef S (cong p K N) π) : heckeP v i f ∈ coef S (cong p K N) π := by
  obtain ⟨h1, h2, h3, C, c, h4⟩ := h
  rw [(sph_of lev hv h2).heckeP R]
  refine ⟨fun x => ?_, fun u m a => ?_, h3.mono fun x e a => by simp only [hp_apply, mul_assoc, e],
    ⋃ Z ∈ gr (completionValuationRing v).k N i, (· * put v (rep Z)) ⁻¹' C, Finset.isCompact_biUnion _ fun Z _ => (Homeomorph.mulRight _).isCompact_preimage.2 c,
    fun a m => ?_⟩
  · show hp R v i f ∈ π.comap (.funLeft R W fun a => x * part S a)
    rw [hp_eq]
    refine Submodule.smul_mem _ _ (sum_mem fun Z _ => show (fun a => f (x * part S a * _)) ∈ π from ?_)
    simpa only [mul_assoc, fun a : GA K N => mul_singleAt_comm (v := v) (a := part S a) (by simp [hv])] using h1 (x * put v (rep Z))
  · rw [hp_apply, hp_apply, (isMax_lev lev hv).sum_left (by rintro _ ⟨u, m, rfl⟩; exact h2 u m) ⟨u, m, rfl⟩]
  · rw [hp_apply, Finset.sum_eq_zero fun Z k => h4 _ fun c => m (Set.mem_biUnion k (by simpa [part_singleAt₂, hv] using c)), smul_zero]

theorem isMap_sys (hA : X.IsSupp S A) (i) :
    (X.sys (coef S (cong p K N) π) A).IsMap (X.sys (coef S (cong p K N) π) A) id id (heckeP v i) :=
  ⟨fun _ _ => rfl, fun _ _ => heckeP_lin _, fun _ _ _ f _ => heckeP_left _ f, fun _ _ _ => heckeP_mem lev hv,
    fun s _ _ h k => s.map_id.symm ▸ (sph_of lev hv h.2.1).vanish X hv hA k⟩

theorem isMap_rel (h₀ : X.IsSupp S A₀) (hA : X.IsSupp S A) (i) :
    (X.rel (coef S (cong p K N) π) A₀ A).IsMap (X.rel (coef S (cong p K N) π) A₀ A) id id (heckeP v i) :=
  ⟨fun _ _ => rfl, fun _ _ => heckeP_lin _, fun _ _ _ f _ => heckeP_left _ f,
    fun s n f h => ⟨heckeP_mem lev hv h.1, (isMap_sys X lev hv h₀ i).null s n f h.1 h.2⟩, fun s n f h => (isMap_sys X lev hv hA i).null s n f h.1⟩

theorem notMem_P : v ∉ X.P := fun h => by obtain ⟨_, _, -, -, e⟩ := X.quad; exact hv (lev.wild (e.le h).1)

omit lev hv in
theorem isSUnit_det_put_mul_unif_pow (h : (completionValuationRing v).v g.val.det = exp (i : ℤ)) : IsSUnit S ((put v g).det * Cx.unif v ^ i) := fun w _ => by
  rw [Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, valuation_unif, val_eq, ← val_evalUnits, evalUnits_det]
  rcases eq_or_ne w v with rfl | n
  · rw [evG_put_self, if_pos rfl, ← WithZero.exp_nsmul]; simp [← valuationRing_valuation, h, WithZero.exp_neg, -WithZero.inv_exp]
  · simp [n]

theorem char_cls_put_mul_unif_pow_eq_one {χ : (Af K)ˣ →* Rˣ} (hχ : ∀ u, IsSUnit S u → χ (part Sᶜ u) = 1) (h : (completionValuationRing v).v g.val.det = exp (i : ℤ)) :
    (χ (X.cls (put v g)) : R) * (χ (Cx.unif v) : R) ^ i = 1 := by
  have : X.cls (put v g) * Cx.unif v ^ i = part Sᶜ ((put v g).det * Cx.unif v ^ i) := idele_ext fun w => by
    rcases eq_or_ne w v with rfl | n
    · simp [hv, notMem_P X lev hv]
    · simp [n, evalUnits_uniformiser_of_ne n]
  simpa using congrArg Units.val (this ▸ hχ _ (isSUnit_det_put_mul_unif_pow h) : χ (X.cls (put v g) * Cx.unif v ^ i) = 1)

theorem twist {χ : (Af K)ˣ →* Rˣ} (h : IsClassFn S χ) (i) (f : GA K N → W) :
    X.twist (fun x => (χ x : R)) (heckeP v i f) = (χ (Cx.unif v) : R) ^ i • heckeP v i (X.twist (fun x => (χ x : R)) f) := by
  ext a
  simp only [Side.twist, heckeP, Pi.smul_apply, heckeT_out]
  rw [smul_comm, smul_comm (_ ^ i)]
  refine congrArg _ ?_
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun Z m => congrArg (· • _) ?_
  have c {g : GL (Fin N) _} {i} := char_cls_put_mul_unif_pow_eq_one X lev hv (χ := χ) (g := g) (i := i) fun u k => by simpa using h.unram 1 u k
  rw [map_mul, map_mul, Units.val_mul, apply_out (Φ := fun x => (χ (X.cls x) : R))]
  · linear_combination -(χ (X.cls a) : R) * c (v_rep m)
  refine Sph.inv (f := fun x => (χ (X.cls x) : R)) fun u k x => ?_
  simp [show χ (X.cls (put v u)) = 1 by simpa using c (i := 0) (mem_K.1 k).2]

end ArtinAllFields.Cx.HeckeOperators
