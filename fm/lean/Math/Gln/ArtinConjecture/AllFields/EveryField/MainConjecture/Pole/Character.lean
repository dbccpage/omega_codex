import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition.Fn
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [pp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι ι' Λ A : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [CommRing Λ] [IsCNL Λ] [CommRing A] [IsCNL A] {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ} {χ χ' : K.fixingSubgroup →* Λ}

theorem non_iff {a : A} : a ∈ nonunits A ↔ residue A a = 0 := (residue_eq_zero_iff a).symm

theorem one_iff {a : Λ} : f (a - 1) ∈ nonunits A ↔ residue A (f a) = 1 := by rw [non_iff, map_sub, map_sub, map_one, map_one, sub_eq_zero]

theorem cont_pow {X : Type} [TopologicalSpace X] {h : X → Λ} (c : IsCont Λ h) (n : ℕ) (x) : ∀ᶠ y in 𝓝 x, h y - h x ∈ maximalIdeal Λ ^ n := by
  obtain ⟨N, -, -, c⟩ := c
  exact (c n x).mono fun y m => Ideal.pow_right_mono (Ring.jacobson_le_of_isMaximal _) n (Ideal.mul_le_inf m).1

theorem closed_mem {X : Type} [TopologicalSpace X] {h : X → Λ} (c : IsCont Λ h) (I : Ideal Λ) (a) : IsClosed {x | h x - a ∈ I} :=
  isClosed_iff_frequently.2 fun x fr => by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Λ ⧸ I) _ (maximalIdeal.isMaximal Λ).ne_top).le
      ((Submodule.mem_iInf _).2 fun n => ?_))
    obtain ⟨y, m, k⟩ := (fr.and_eventually (cont_pow c n x)).exists
    rw [(Ideal.Quotient.eq (y := (h y - h x) * -1)).2 (by simpa using m)]
    exact Submodule.smul_mem_smul (n := Ideal.Quotient.mk I (-1)) k trivial

theorem recip_congr (c : IsCont Λ χ) {v w : weil K} (e : recip v = recip w) : χ (weilToGalois v) = χ (weilToGalois w) := by
  have m := QuotientGroup.eq.1 (((recip_eq_iff v _).1 e).symm.trans ((recip_eq_iff w _).1 rfl))
  have := Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ.toHomUnits)
    ((congrArg IsClosed (Set.ext fun g => sub_eq_zero.trans (Units.val_eq_one (a := χ.toHomUnits g)))).mp (closed_mem c ⊥ 1)) m
  exact congrArg Units.val (χ.toHomUnits.eq_iff.2 this).symm

theorem torsion (ch : (p : A) ∈ nonunits A) {x : Λ} (m : x - 1 ∈ nonunits Λ) {N : ℕ} (n : N ≠ 0) (e : residue A (f x) ^ N = 1) : residue A (f x) = 1 := by
  have c {B : Type} [CommRing B] [IsCNL B] (h : (p : B) ∈ nonunits B) : CharP (ResidueField B) p :=
    (CharP.charP_iff_prime_eq_zero pp.out).2 (by rwa [non_iff, map_natCast] at h)
  have := c ch
  have := c (B := Λ) fun u => ch (map_natCast f p ▸ u.map f)
  obtain ⟨a, b, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n p pp.out.ne_one
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, ← map_pow, ← map_pow, ← one_iff, ← geom_sum_mul, map_mul] at e
  refine one_iff.1 fun u => e (.mul (.map f ((residue_ne_zero_iff_isUnit _).1 ?_)) u)
  simpa [show residue Λ x = 1 from (one_iff (f := .id Λ)).1 m, CharP.cast_eq_zero_iff _ p]

theorem padicInt_dvd_of_norm_le₅ {a b : ℤ_[p]} (h : ‖b‖ ≤ ‖a‖) : a ∣ b := by
  obtain rfl | n := eq_or_ne a 0
  · simpa using h
  exact ⟨⟨b / a, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel₀ (b : ℚ_[p]) (PadicInt.coe_ne_zero.2 n)).symm⟩

theorem mem_pows (hp : p ≠ 2) {d : ℕ} {g : ℤ_[p]ˣ} (e : (g.1 : ℚ_[p]) = (p + 1) ^ d) {x : ℤ_[p]} (h : ‖x - 1‖ ≤ ‖(d * p : ℤ_[p])‖) :
    x ∈ closure (.range fun n : ℕ => g.1 ^ n) := by
  have (k : ℕ) : ∃ n : ℕ, (p ^ k * (d * p) : ℤ_[p]) ∣ x - g.1 ^ n := by
    induction k with
    | zero => exact ⟨0, by simpa using padicInt_dvd_of_norm_le₅ h⟩
    | succ k ih =>
      obtain ⟨n, h⟩ := ih
      have a : ‖g.1 ^ p ^ k - 1‖ = ‖(p ^ k * (d * p) : ℤ_[p])‖ := by
        rw [PadicInt.norm_def, PadicInt.norm_def]; push_cast
        rw [e, ← pow_mul, StrictBoundaryNorm.norm_pow_sub hp]; congr 1; push_cast; ring
      obtain ⟨b, hb⟩ := (g.isUnit.pow n).mul_right_dvd.2 ((padicInt_dvd_of_norm_le₅ a.ge).trans h)
      obtain ⟨u, hu⟩ := padicInt_dvd_of_norm_le₅ a.le
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (b.appr_spec 1)
      obtain ⟨v, hv⟩ := sq_dvd_add_pow_sub_sub (g.1 ^ p ^ k - 1) 1 (b.appr 1)
      rw [add_sub_cancel, one_pow, one_pow] at hv
      rw [hu] at hb hv
      exact ⟨n + p ^ k * b.appr 1, g.1 ^ n * u * (c - p ^ k * d * u * v), by linear_combination hb - g.1 ^ n * hv + p ^ k * (d * p) * u * g.1 ^ n * hc⟩
  refine Metric.mem_closure_range_iff.2 fun ε pos => ?_
  obtain ⟨k, lt⟩ := PadicInt.exists_pow_neg_lt p pos
  exact (this k).imp fun n h => (dist_eq_norm _ _).trans_lt (((PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.mem_span_singleton.2 (dvd_of_mul_right_dvd h))).trans_lt lt)

variable (f r χ) in
structure Chr : Prop where
  cont : IsCont Λ χ
  one : ∀ g, χ g - 1 ∈ nonunits Λ
  nil : ∀ g i k, f (((r g - χ g • 1) ^ Fintype.card ι) i k) ∈ nonunits A
  ker : ∀ w : weil K, deg w.1 = 0 → cyc w.1 = 1 → f (χ (weilToGalois w) - 1) ∈ nonunits A
  ne : ∃ w : weil K, deg w.1 = 0 ∧ IsUnit (f (χ (weilToGalois w) - 1))

theorem exists_chr (h : AtEdge f r) : ∃ χ, Chr f r χ := h.scalar.imp fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩

variable (K) in
def gen : weil K := (recip_surjective (StrictBoundaryNorm.gen K)).choose

theorem recip_gen : recip (gen K) = StrictBoundaryNorm.gen K := (recip_surjective (StrictBoundaryNorm.gen K)).choose_spec

theorem deg_gen : deg (gen K).1 = 0 := by
  have := (norm_recip (gen K)).symm
  rwa [recip_gen, Pow.norm_of_sub_one StrictBoundaryNorm.gen_lt, one_pow, zpow_eq_one_iff_right₀ (by positivity) (mod_cast pp.out.ne_one), neg_eq_zero] at this

theorem par_iff : IsPar f r T ↔ ∃ χ, Chr f r χ ∧ χ (weilToGalois (gen K)) - 1 = T := exists_congr fun χ =>
  ⟨fun ⟨t, a, b, c, d, e⟩ => ⟨⟨a, b, c, d, e⟩, t _ (by rw [recip_gen, StrictBoundaryNorm.coe_gen])⟩, fun ⟨⟨a, b, c, d, e⟩, t⟩ =>
    ⟨fun w h => by rw [← t, recip_congr a (v := w) (w := gen K) (Units.ext (by rw [h, recip_gen, StrictBoundaryNorm.coe_gen]))], a, b, c, d, e⟩⟩

namespace Chr
variable (h : Chr f r χ)
include h

theorem par : IsPar f r (χ (weilToGalois (gen K)) - 1) := par_iff.2 ⟨χ, h, rfl⟩

theorem unit (hp : p ≠ 2) (ch : (p : A) ∈ nonunits A) : IsUnit (f (χ (weilToGalois (gen K)) - 1)) := by
  by_contra n
  obtain ⟨w, d, u⟩ := h.ne
  have pos : 0 < ‖(Module.finrank ℚ_[p] K * p : ℤ_[p])‖ := norm_pos_iff.2 (mod_cast mul_ne_zero Module.finrank_pos.ne' pp.out.ne_zero)
  obtain ⟨N, hN, lt⟩ := ((eventually_ne_atTop 0).and_frequently ((mapClusterPt_one_atTop_pow (cyc w.1)).frequently
    ((Units.continuous_val.tendsto 1).eventually (eventually_norm_sub_lt (1 : ℤ_[p]) pos)))).exists
  have co : Continuous (cyc (p := p)) := (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp (map_continuous (gal (p := p)))
  have cl := ((closed_mem (h.cont.comp (f := fun v : inertia K => weilToGalois (ofI v)) (by fun_prop)) ((maximalIdeal A).comap f) 1).isCompact.image
    (Units.continuous_val.comp (co.comp continuous_subtype_val))).isClosed
  obtain ⟨v, m, e : (cyc v.1).1 = _⟩ := closure_minimal (Set.range_subset_iff.2 fun k => by
    refine ⟨⟨(gen K).1, mem_inertia.2 ⟨(gen K).2, deg_gen⟩⟩ ^ k, (one_iff (f := f)).2 ?_, by simp⟩
    simp only [map_pow]; exact (congrArg (· ^ k) (one_iff.1 n)).trans (one_pow k)) cl
    (mem_pows hp (g := cyc (gen K).1) (by rw [StrictBoundaryNorm.cyc_eq deg_gen, recip_gen, StrictBoundaryNorm.norm_gen]) lt.le)
  have k := one_iff.1 (h.ker ((ofI v)⁻¹ * w ^ N) (by simp [d]) (by simp [Units.ext e]))
  refine one_iff.2 (torsion ch (h.one _) hN ?_) u
  simpa only [← map_mul, mul_inv_cancel_left, map_pow, mul_one] using congrArg₂ (· * ·) ((one_iff (f := f)).1 m) k

theorem det {g} {b : Λ} (u : IsUnit (f (χ g - b))) : IsUnit (f (r g - b • 1).det) := by
  let ψ := (residue A).comp f
  have n : IsNilpotent (ψ.mapMatrix (r g - χ g • 1)) := ⟨Fintype.card ι, by rw [← map_pow]; exact Matrix.ext fun i k => non_iff.1 (h.nil g i k)⟩
  refine .of_map (residue A) _ (show IsUnit (ψ _) from ?_)
  rw [ψ.map_det, ← Matrix.isUnit_iff_isUnit_det]
  refine (congrArg IsUnit (Matrix.ext fun i k => ?_)).mp
    (n.isUnit_add_right_of_commute ((u.map (residue A)).map (algebraMap _ (Matrix ι ι (ResidueField A)))) (Algebra.commutes _ _).symm)
  by_cases e : i = k <;> simp [Matrix.algebraMap_matrix_apply, e, ψ]

theorem eq_zero {r' : MatRep K.fixingSubgroup ι' Λ} (h' : Chr f r' χ') {X : Matrix ι ι' Λ} {g} (e : r g * X = X * r' g) (u : IsUnit (f (χ' g - χ g))) :
    X.map f = 0 := by
  have c (n : ℕ) : (r g - χ g • 1) ^ n * X = X * (r' g - χ g • 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ← ih, Matrix.mul_assoc, Matrix.mul_assoc]; simp [Matrix.sub_mul, Matrix.mul_sub, e]
  obtain ⟨V, hV⟩ : ∃ V : Matrix ι' ι' A, ((r' g - χ g • 1) ^ Fintype.card ι).map f * V = 1 :=
    ⟨_, Matrix.mul_nonsing_inv (f.mapMatrix _) (by rw [← f.map_det, Matrix.det_pow, map_pow]; exact (h'.det u).pow _)⟩
  have q : X.map f = ((r g - χ g • 1) ^ Fintype.card ι).map f * X.map f * V := by rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
  refine Matrix.ext fun i k => (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le (Ideal.mem_iInf.2 fun n => ?_)
  induction n generalizing i k with
  | zero => simp
  | succ n ih =>
    rw [q, pow_succ']
    exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun b _ => Ideal.mul_mem_mul (h.nil g i b) (ih b a))

end ArtinAllFields.EF.MC.CohomologyPosition.Fn.Chr
