import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaRecurrenceStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Isotypic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Matrix ProP.Family
open ProP.Count (Mat)
open ProP.Reduction.Fock (toReal_apply weyl)
open Forms.Siegel (e e_add)
open Forms.Siegel.Theta (e_eq_one_iff intCast_comp_mulVec)

namespace Koizumi

variable {g : ℕ} {Ω : Mat g ℂ}

theorem sum_e_orthogonality_of_characters (N : ℕ) [NeZero N] (k : Fin g → ℤ) :
    ∑ s : Fin g → Fin N, e ((Int.cast ∘ k) ⬝ᵥ (fun i => ((s i : ℕ) : ℂ)) / N) =
      if ∀ i, (N : ℤ) ∣ k i then (N : ℂ) ^ g else 0 := by
  have hN := NeZero.ne (N : ℂ)
  have pow (z : ℂ) (n : ℕ) : e z ^ n = e (n * z) := by rw [e, e, ← Complex.exp_nat_mul]; ring_nf
  have one (k : ℤ) : ∑ s : Fin N, e (k / N) ^ (s : ℕ) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
    have : e (k / N) = 1 ↔ (N : ℤ) ∣ k :=
      e_eq_one_iff.trans (exists_congr fun n => by rw [div_eq_iff hN, mul_comm]; norm_cast)
    split_ifs with h
    · simp [this.2 h]
    · rw [← Finset.sum_range (e (k / N) ^ ·), geom_sum_eq (mt this.1 h), pow, mul_div_cancel₀ _ hN]
      simp
  trans ∏ i, ∑ s : Fin N, e (k i / N) ^ (s : ℕ)
  · refine .trans (Finset.sum_congr rfl fun s _ => ?_) (Fintype.prod_sum _).symm
    simp only [pow]
    simp only [e, dotProduct, Finset.sum_div, Finset.mul_sum, Complex.exp_sum, Function.comp_apply]
    exact Finset.prod_congr rfl fun i _ => by ring_nf
  · simp [one, Finset.prod_ite_zero]

variable (Ω) in
def term (a b v : Fin g → ℂ) : ℂ := e (((v + a) ⬝ᵥ Ω *ᵥ (v + a) + ((2 : ℂ) • v + a) ⬝ᵥ b) / 2)

variable (Ω) in
def series (a b : Fin g → ℂ) : ℂ := ∑' m : Fin g → ℤ, term Ω a b (Int.cast ∘ m)

theorem theta_eq_series {x : Fin (g + g) → ℝ} (a b : Fin g → ℂ) (ha : ∀ i, x (i.castAdd g) = a i)
    (hb : ∀ i, x (i.natAdd g) = b i) : theta Ω x = series Ω a b :=
  tsum_congr fun m => congrArg _ (by simp only [ha, hb, Function.comp_def]; ring)

theorem hasSum_series (hΩ : IsPeriodMatrix Ω) (a b : Fin g → ℂ) :
    HasSum (fun m : Fin g → ℤ => term Ω a b (Int.cast ∘ m)) (series Ω a b) := by
  refine (((ProP.Reduction.summable_riemannTheta hΩ (Ω *ᵥ a + b)).mul_left (term Ω a b 0)).congr fun m => ?_).hasSum
  have (v : Fin g → ℂ) : a ⬝ᵥ Ω *ᵥ v = v ⬝ᵥ Ω *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΩ.1, dotProduct_comm]
  simp only [term, e, ← Complex.exp_add, Function.comp_def, smul_zero, zero_add, mulVec_add, dotProduct_add,
    add_dotProduct, smul_dotProduct, smul_eq_mul, this fun i => m i]
  ring_nf

theorem term_add (a b p q v : Fin g → ℂ) :
    e ((p ⬝ᵥ b - (a + p) ⬝ᵥ q) / 2) * term Ω (a + p) (b + q) v = e (v ⬝ᵥ q) * term Ω a b (v + p) := by
  simp only [term, ← e_add, mulVec_add, dotProduct_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring_nf

theorem hasSum_weyl (hΩ : IsPeriodMatrix Ω) (x y : Fin (g + g) → ℝ) (p q : Fin g → ℂ)
    (hp : ∀ i, y (i.castAdd g) = p i) (hq : ∀ i, y (i.natAdd g) = q i) :
    HasSum (fun m : Fin g → ℤ => e (p ⬝ᵥ q / 2 + (Int.cast ∘ m) ⬝ᵥ q) *
      term Ω (fun i => x (i.castAdd g)) (fun i => x (i.natAdd g)) (Int.cast ∘ m + p))
      (weyl (riemannForm ℚ g) y (theta Ω) x) := by
  rw [ProP.Reduction.Fock.weyl_apply, theta_eq_series ((fun i => (x (i.castAdd g) : ℂ)) + p)
    ((fun i => (x (i.natAdd g) : ℂ)) + q) (by simp [← hp]) (by simp [← hq])]
  refine ((hasSum_series hΩ _ _).mul_left _).congr_fun fun m => ?_
  rw [e_add, mul_assoc, ← term_add, ← mul_assoc, ← e_add, ProP.Reduction.Fock.phase,
    ProP.Reduction.Rosati.map_riemannForm, ProP.Reduction.dotProduct_riemannForm_mulVec, add_dotProduct,
    dotProduct_comm fun i : Fin g => (x (i.castAdd g) : ℂ)]
  push_cast
  simp only [hp, hq, dotProduct, Finset.sum_sub_distrib]
  ring_nf

def reflect (v : Fin 3 → Fin g → ℂ) (j : Fin 3) : Fin g → ℂ := v j - (2 / 3 : ℂ) • ∑ k, v k

theorem prod_term_reflect (a b v : Fin 3 → Fin g → ℂ) :
    ∏ j, term Ω (reflect a j) (reflect b j) (reflect v j) = ∏ j, term Ω (a j) (b j) (v j) := by
  simp only [Fin.prod_univ_three, term, ← e_add]
  congr 1
  simp only [reflect, Fin.sum_univ_three, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem hasSum_prod {X : Type} : ∀ {n : ℕ} {f : Fin n → X → ℂ} {s : Fin n → ℂ}, (∀ j, HasSum (f j) (s j)) →
    HasSum (fun k : Fin n → X => ∏ j, f j (k j)) (∏ j, s j)
  | 0, _, _, _ => by simp
  | n + 1, f, s, h => by
    have ih := hasSum_prod fun j : Fin n => h j.succ
    have hs := summable_mul_of_summable_norm (h 0).summable.norm ih.summable.norm
    rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
    have := (h 0).mul ih hs
    exact this.congr_fun fun k => by simp [Fin.prod_univ_succ]

theorem series_rotate (hΩ : IsPeriodMatrix Ω) {U : Mat g ℂ} {V : Mat g ℤ} {D : ℕ} [NeZero D] (hU : Uᵀ * U = 1)
    (hV : V.map Int.cast = (D : ℂ) • U) (a b : Fin g → ℂ) :
    series (U * Ω * Uᵀ) a b = ∑ r : Fin g → Fin D, ∑ s : Fin g → Fin (D ^ 2),
      letI p : Fin g → ℂ := fun i => (r i : ℕ)
      letI q : Fin g → ℂ := (D : ℂ)⁻¹ • fun i => ((s i : ℕ) : ℂ)
      (((D : ℂ) ^ 2) ^ g)⁻¹ * e ((p ⬝ᵥ b - (a + p) ⬝ᵥ q) / 2) * series Ω (Uᵀ *ᵥ (a + p)) (Uᵀ *ᵥ (b + q)) := by
  have hD := NeZero.ne (D : ℂ)
  have hU' := mul_eq_one_comm.1 hU
  have rot (a b v) : term Ω (Uᵀ *ᵥ a) (Uᵀ *ᵥ b) v = term (U * Ω * Uᵀ) a b (U *ᵥ v) := by
    obtain ⟨v, rfl⟩ : ∃ w, v = Uᵀ *ᵥ w := ⟨U *ᵥ v, by simp [hU]⟩
    have (x y : Fin g → ℂ) : Uᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ U *ᵥ y := by rw [mulVec_transpose, dotProduct_mulVec]
    simp only [term, ← mulVec_smul, ← mulVec_add, this, mulVec_mulVec, hU', one_mulVec, mul_assoc]
  have inj : Function.Injective ((Int.cast : ℤ → ℂ) ∘ · : (Fin g → ℤ) → _) := Int.cast_injective.comp_left
  have cast (n : Fin g → ℤ) : Int.cast ∘ (D ^ 2 • n) = ((D : ℂ) * D) • (Int.cast ∘ n : _ → ℂ) := by ext; simp [sq]
  have hVV (n) : V *ᵥ Vᵀ *ᵥ n = D ^ 2 • n ∧ Vᵀ *ᵥ V *ᵥ n = D ^ 2 • n := by
    constructor <;> apply inj <;> simp only [intCast_comp_mulVec, cast] <;>
      simp [transpose_map, hV, smul_mulVec, mulVec_smul, hU, hU', smul_smul]
  have cancel : Function.Injective (D ^ 2 • · : (Fin g → ℤ) → _) := nsmul_right_injective (NeZero.ne _)
  have coset (p : Fin g → ℂ) := hasSum_sum (s := .univ) fun (s : Fin g → Fin (D ^ 2)) _ =>
    letI q : Fin g → ℂ := (D : ℂ)⁻¹ • fun i => ((s i : ℕ) : ℂ)
    (hasSum_series hΩ (Uᵀ *ᵥ (a + p)) (Uᵀ *ᵥ (b + q))).mul_left
      ((((D : ℂ) ^ 2) ^ g)⁻¹ * e ((p ⬝ᵥ b - (a + p) ⬝ᵥ q) / 2))
  have char (k : Fin g → ℤ) (s : Fin g → ℂ) :
      U *ᵥ (Int.cast ∘ k) ⬝ᵥ (D : ℂ)⁻¹ • s = (Int.cast ∘ (V *ᵥ k)) ⬝ᵥ s / (D ^ 2 : ℕ) := by
    simp only [intCast_comp_mulVec, hV, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, Nat.cast_pow]
    field_simp
  conv at coset =>
    enter [p, 1, k]
    simp only [rot, mul_assoc _ (e _), term_add, ← Finset.mul_sum, ← Finset.sum_mul, char, sum_e_orthogonality_of_characters]
  have hi : Function.Injective (Vᵀ *ᵥ ·) := fun m n h => cancel ((hVV m).1.symm.trans ((congrArg _ h).trans (hVV n).1))
  have range (k) (h : ∀ i, ((D ^ 2 : ℕ) : ℤ) ∣ (V *ᵥ k) i) : k ∈ Set.range (Vᵀ *ᵥ ·) := by
    choose n hn using h
    exact ⟨n, cancel (by dsimp only; rw [← (hVV k).2, ← mulVec_smul]; exact congrArg _ (funext hn).symm)⟩
  let E : (Fin g → Fin D) × (Fin g → ℤ) ≃ (Fin g → ℤ) := (Equiv.prodComm ..).trans
    ((Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ => (Int.divModEquiv D).symm))
  have fibre (r : Fin g → Fin D) := ((hi.hasSum_iff fun k hk => by
    rw [ite_eq_right (mt (range k) hk), zero_mul, mul_zero]).2 (coset fun i => (r i : ℕ))).congr_fun
      (g := fun n => term (U * Ω * Uᵀ) a b (Int.cast ∘ E (r, n))) fun n => by
        rw [Function.comp_apply, (hVV n).1, ite_eq_left fun i => ⟨n i, rfl⟩, Nat.cast_pow,
          inv_mul_cancel_left₀ (by simp [hD]), intCast_comp_mulVec]
        congr 1
        ext i
        simp [E, transpose_map, hV, smul_mulVec, mulVec_smul, hU', mul_comm]
  have : Summable fun x => term (U * Ω * Uᵀ) a b (Int.cast ∘ E x) :=
    .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun r => (fibre r).summable.norm, .of_finite⟩)
  rw [series, ← E.tsum_eq]
  exact (this.hasSum.prod_fiberwise fibre).unique (hasSum_fintype _)

theorem exists_denominator {U : Mat g ℚ} (h : ∀ i j, ‖(U i j : ℚ_[2])‖ ≤ 1) :
    ∃ (D : ℕ) (V : Mat g ℤ), ‖(D : ℚ_[2])‖ = 1 ∧ ∀ i j, (V i j : ℚ) = D * U i j := by
  choose c hc using fun i j => Finset.dvd_prod_of_mem (fun x : _ × _ => (U x.1 x.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ x : _ × _, (U x.1 x.2).den, of fun i j => (U i j).num * c i j, ?_, fun i j => ?_⟩
  · rw [Nat.cast_prod, norm_prod]
    exact Finset.prod_eq_one fun x _ => PadicInt.isUnit_iff.1 (PadicInt.isUnit_den _ (h x.1 x.2))
  · rw [hc i j]
    simp [mul_right_comm _ _ (U i j)]

end Koizumi
open Koizumi

theorem cubicThetaRelation : CubicThetaRelation₂ := by
  intro g Ω x hΩ
  let a (j : Fin 3) (i : Fin g) : ℂ := x j (i.castAdd g)
  let b (j : Fin 3) (i : Fin g) : ℂ := x j (i.natAdd g)
  let p (r : Fin g → Fin 3) : Fin g → ℂ := (2 / 3 : ℂ) • fun i => ((r i : ℕ) : ℂ)
  let σ (k : Fin 3 → Fin g → ℤ) (j i) := k j i + 2 * (-(k 0 i + k 1 i + k 2 i) / 3)
  have hσ : Function.Involutive σ := fun k => by ext j i; simp only [σ]; omega
  have left (j) : theta Ω (x j - (2 / 3 : ℝ) • ∑ k, x k) = series Ω (reflect a j) (reflect b j) :=
    theta_eq_series _ _ (by simp [reflect, a]) (by simp [reflect, b])
  rw [← (Fin.appendEquiv g g).sum_comp, Fintype.sum_prod_type]
  simp only [left]
  refine ((hσ.toPerm.hasSum_iff.2 (Koizumi.hasSum_prod fun j => hasSum_series hΩ _ _)).mul_left _).unique
    ((hasSum_sum fun r _ => hasSum_sum fun s _ => Koizumi.hasSum_prod fun j =>
      hasSum_weyl hΩ (x j) _ (p r) (p s) (fun i => ?_) fun i => ?_).congr_fun fun k => ?_)
  · simp [toReal_apply, p, mul_div_right_comm]
  · simp [toReal_apply, p, mul_div_right_comm, -Fin.natAdd_eq_addNat]
  have char (r s) : ∏ j, e (p r ⬝ᵥ p s / 2 + (Int.cast ∘ k j) ⬝ᵥ p s) =
      e ((Int.cast ∘ fun i => 2 * (k 0 i + k 1 i + k 2 i + (r i : ℕ))) ⬝ᵥ (fun i => ((s i : ℕ) : ℂ)) / (3 : ℕ)) := by
    simp only [Fin.prod_univ_three, ← e_add, dotProduct, Finset.sum_div, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp [p]; ring)
  obtain ⟨r, hr⟩ : ∃ r : Fin g → Fin 3, ∀ i, ((r i : ℕ) : ℤ) = -(k 0 i + k 1 i + k 2 i) % 3 :=
    ⟨fun i => ⟨(-(k 0 i + k 1 i + k 2 i) % 3).toNat, by omega⟩, fun i => by dsimp only; omega⟩
  have unique (s : Fin g → Fin 3) : (∀ i, ((3 : ℕ) : ℤ) ∣ 2 * (k 0 i + k 1 i + k 2 i + (s i : ℕ))) ↔ s = r := by
    rw [funext_iff]
    exact forall_congr' fun i => by have := hr i; omega
  simp only [Finset.prod_mul_distrib, ← Finset.sum_mul, char, sum_e_orthogonality_of_characters, unique, ite_mul, zero_mul,
    Fintype.sum_ite_eq']
  refine congrArg _ (.trans (Finset.prod_congr rfl fun j _ => congrArg _ (funext fun i => ?_))
    (prod_term_reflect a b _))
  have := congrArg (Int.cast : ℤ → ℂ) ((hr i).trans (Int.emod_def ..))
  simp [reflect, σ, p, Fin.sum_univ_three] at this ⊢
  linear_combination (2 / 3) * this

theorem koizumiFormula (ι : ℂ ≃+* ℂ_[2]) : KoizumiFormula ι := by
  intro g k U x hU hx
  obtain ⟨D, V, hD, hV⟩ := exists_denominator hU.norm_le
  have : NeZero D := ⟨by rintro rfl; simp at hD⟩
  have hD' : ‖(D : ℂ_[2])‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[2] ℂ_[2]), norm_algebraMap', hD]
  let a (i : Fin g) := x (i.castAdd g)
  let b (i : Fin g) := x (i.natAdd g)
  let p (r : Fin g → Fin D) (i) : ℚ := (r i : ℕ)
  let q (s : Fin g → Fin (D ^ 2)) (i) : ℚ := (D : ℚ)⁻¹ * (s i : ℕ)
  have depth (u v : Fin g → ℚ) (hu : ∀ i, ‖(u i : ℚ_[2])‖ ≤ 2 ^ k) (hv : ∀ i, ‖(v i : ℚ_[2])‖ ≤ 1) (i) :
      ‖((Uᵀ *ᵥ (u + v)) i : ℚ_[2])‖ ≤ 2 ^ k := by
    simp only [mulVec, dotProduct, transpose_apply, Pi.add_apply]
    push_cast
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    grw [norm_mul, hU.norm_le, one_mul, Padic.nonarchimedean]
    exact max_le (hu j) ((hv j).trans (one_le_pow₀ one_le_two))
  refine ⟨(Fin g → Fin D) × (Fin g → Fin (D ^ 2)), inferInstance,
    fun j => (((D : ℂ) ^ 2) ^ g)⁻¹ * e ((p j.1 ⬝ᵥ b - (a + p j.1) ⬝ᵥ q j.2) / 2 : ℚ),
    fun j => Fin.append (Uᵀ *ᵥ (a + p j.1)) (Uᵀ *ᵥ (b + q j.2)),
    fun j => ⟨?_, ?_⟩, fun Ω hΩ => ?_⟩
  · have (t : ℚ) : ‖ι (e t)‖ = 1 := ProP.Reduction.Fock.norm_map_e ι.toRingHom t
    rw [map_mul, norm_mul, this]
    simp [hD']
  · simp only [HasDepth, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
    exact ⟨depth a _ (fun _ => hx _) (by simp [p, IsUltrametricDist.norm_natCast_le_one]),
      depth b _ (fun _ => hx _) (by simp [q, hD, IsUltrametricDist.norm_natCast_le_one])⟩
  rw [theta_eq_series (a ·) (b ·) (by simp [toReal_apply, a]) (by simp [toReal_apply, b]), rotate,
    series_rotate hΩ (V := V) (D := D) (by rw [← transpose_map, ← Matrix.map_mul, hU.transpose_mul]; simp)
      (by ext i j; simpa using congrArg (Rat.castHom ℂ) (hV i j)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    congrArg₂ (_ * e · * ·) ?_ (theta_eq_series _ _ (fun i => ?_) fun i => ?_).symm <;>
    simp [toReal_apply, mulVec, dotProduct, p, q, -Fin.natAdd_eq_addNat]

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
