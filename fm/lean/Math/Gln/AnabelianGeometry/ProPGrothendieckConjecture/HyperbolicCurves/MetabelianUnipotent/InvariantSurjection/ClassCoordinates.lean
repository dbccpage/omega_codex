import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.IntertwinerLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem z3_alg {B H I : Type} [CommRing B] [IsDomain B] [Group H] {T : Subring B} {D : Subgroup H} [D.Normal] {g : H → B ≃+* B} {n : ℕ} {M₀ M : H → Matrix (Fin n) (Fin n) B} {R₀ d₀ d}
    (S₀ : m4S T D g M₀ R₀ d₀) (S : m4S T D g M 1 d) (hg : ∀ e f, g e f ∈ T ↔ f ∈ T) (ε₀ : H → Fin n → B) (ε : H → I → B) (m₀ : ∀ e i, ε₀ e i ∈ T) (m : ∀ e i, ε e i ∈ T)
    (R : I → Fin n → B) (R1 : ∀ i, R i ≠ 0 ∧ ∀ k, R i k ∈ T) (dg₀ : ∀ e i k, ε₀ e i * (R₀ * M₀ e) i k = d₀ * g e (R₀ i k)) (dg : ∀ e i k, ε e i * (R i ᵥ* M e) k = d * g e (R i k))
    (C : Matrix (Fin n) (Fin n) B) (C0 : C ≠ 0) (iw : ∀ γ ∈ D, ∃ c c' : B, c ≠ 0 ∧ c • (M₀ γ * C) = c' • (C * M γ))
    (γ : Fin (n * n) → commutator D) (o : (Matrix.of fun k i => M (γ k).1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).det ≠ 0) :
    ∃ z : I → Fin n, ∀ i l, ∃ F ∈ T, ∃ G ∈ T, F ≠ 0 ∧ G ≠ 0 ∧ ∀ e, ε₀ e (z l) * ε e i * g e F * G = ε₀ e (z i) * ε e l * F * g e G := by
  let K := FractionRing T
  let L := FractionRing B
  let α := algebraMap T K
  let j := algebraMap B L
  have ij : Function.Injective j := IsFractionRing.injective B L
  have jn := fun x => (map_ne_zero_iff j ij (x := x)).2
  let ι : K →+* L := IsFractionRing.lift (g := j.comp T.subtype) (ij.comp Subtype.val_injective)
  have hι : ∀ x, ι (α x) = j x := fun x => IsFractionRing.lift_algebraMap _ x
  let g' : H → T ≃+* T := fun e => ⟨(g e).toEquiv.subtypeEquiv fun f => (hg e f).symm, fun x y => Subtype.ext (map_mul (g e) x.1 y.1), fun x y => Subtype.ext (map_add (g e) x.1 y.1)⟩
  let σ : H → K ≃+* K := fun e => IsFractionRing.ringEquivOfRingEquiv (g' e)
  have hσ : ∀ e x, ι (σ e (α x)) = j (g e x) := fun e x => (congrArg ι (IsFractionRing.ringEquivOfRingEquiv_algebraMap (g' e) x)).trans (hι _)
  obtain ⟨ρ, v, U₀, δ₀, n₀, ρ1, ρ2, ρ3⟩ := coords_eq_of_triangular_row_system S₀ α ι j ij hι σ hσ
  obtain ⟨τ, W, U, δ, -, τ1, τ2, τ3⟩ := coords_eq_of_triangular_row_system S α ι j ij hι σ hσ
  let := ι.toAlgebra
  have hw : ∀ e i k, j d * ι (W e i k) = j (M e i k) := fun e i k => by
    simpa using τ3 e i 1 1 0 (M e i) (fun k => by simp [Matrix.one_apply, apply_ite (g e)]) k
  have mi : ∀ {m} (U : (Matrix (Fin m) (Fin m) K)ˣ), U⁻¹.1.map ι * U.1.map ι = 1 ∧ U.1.map ι * U⁻¹.1.map ι = 1 := fun U => by
    constructor <;> rw [← Matrix.map_mul] <;> simp
  have key := z3_fld ρ τ (U₀.1.map ι * C.map j * U⁻¹.1.map ι) σ v W MulAut.conjNormal (fun i k => α ⟨_, (R1 i).2 k⟩) (fun e i => α ⟨_, m₀ e i⟩) (fun e i => α ⟨_, m e i⟩) (fun q => C0 (Matrix.map_injective ij ?_)) (fun x => ?_)
    (eq_top_mono (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (γ k).2, rfl⟩)) (z3_top (fun k => τ (γ k)) (δ • U⁻¹.1) U.1 fun q => jn _ o ?_)) (fun e => Matrix.ext fun i k => ι.injective ?_) ρ1 τ1
    (fun i q => (R1 i).1 (funext fun k => ij ((hι ⟨_, (R1 i).2 k⟩).symm.trans ((congrArg ι (congrFun q k)).trans (by simp))))) fun e i => funext fun k => ι.injective (mul_left_cancel₀ (jn _ S.n.1) ?_)
  · obtain ⟨z, f, h⟩ := key
    refine ⟨z, fun i l => ?_⟩
    obtain ⟨F, G, t, q⟩ := IsFractionRing.div_surjective (A := T) (f l / f i : K)
    have G0 := nonZeroDivisors.ne_zero t
    rw [div_eq_div_iff ((map_ne_zero_iff α (IsFractionRing.injective T K)).2 G0) (f i).ne_zero] at q
    refine ⟨F, F.2, G, G.2, fun u => ?_, fun u => G0 (Subtype.ext u), fun e => ij ?_⟩
    · rw [show F = 0 from Subtype.ext u, map_zero, zero_mul] at q
      exact mul_ne_zero (f l).ne_zero ((map_ne_zero_iff α (IsFractionRing.injective T K)).2 G0) q.symm
    have q1 := congrArg ι q
    have q2 := congrArg (ι ∘ σ e) q
    obtain ⟨c, h⟩ := h e
    have q3 := congrArg ι (h i)
    have q4 := congrArg ι (h l)
    simp only [Function.comp_apply, map_mul] at q1 q2 q3 q4 ⊢
    rw [hι, hι] at q1 q3 q4
    rw [hσ, hσ] at q2
    refine mul_left_cancel₀ ((map_ne_zero ι).2 ((map_ne_zero (σ e)).2 (f i).ne_zero)) ?_
    linear_combination j (ε₀ e (z l)) * j (ε e i) * j G * q2 + j (g e G) * (j (ε e i) * j G * q4 - j (ε e l) * j F * q3 - ι c * j (ε e i) * j (ε e l) * q1)
  · have := congrArg (U₀⁻¹.1.map ι * · * U.1.map ι) q
    simpa only [← Matrix.mul_assoc, (mi U₀).1, Matrix.one_mul, Matrix.mul_assoc (C.map j), (mi U).1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.map_zero _ j.map_zero] using this
  · obtain ⟨s, s', s0, q⟩ := iw x x.2
    have sm : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) {a n} (P : Matrix (Fin a) (Fin n) A), (x • P).map f = f x • P.map f := fun f x _ _ P => Matrix.ext fun _ _ => map_mul f _ _
    have := congrArg (fun Y => (j s * ι δ₀)⁻¹ • (U₀.1.map ι * Y.map j * U⁻¹.1.map ι)) q
    refine ⟨(j s * ι δ₀)⁻¹ * (j s' * ι δ), ?_⟩
    simp only [sm, Matrix.map_mul, ρ2, τ2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero (jn _ s0) ((map_ne_zero ι).2 n₀)), one_smul, Matrix.mul_assoc, (mi U).2, Matrix.mul_one] at this
    rw [← Matrix.mul_assoc, (mi U₀).2, Matrix.one_mul] at this
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
    exact this
  · rw [← map_zero ι, ← q, j.map_det, ι.map_det]
    exact congrArg _ (Matrix.ext fun k i => congrFun (congrFun (τ2 (γ k)) _) _)
  · have := ρ3 e i 1 (ε₀ e i) 1 0 (fun k => by simp [dg₀]) k
    rw [Pi.zero_apply, map_zero, map_one, one_mul, mul_eq_zero, or_iff_right (jn _ S₀.n.1), sub_eq_zero] at this
    rw [Matrix.diagonal_mul, map_mul, hι, this, Matrix.one_apply, apply_ite ι, map_one, map_zero]
  · have := congrArg j (dg e i k)
    simp only [Matrix.vecMul, dotProduct, map_mul, map_sum, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hι, hσ, ← hw] at this ⊢
    rw [← this, mul_left_comm, Finset.mul_sum _ _ (j d)]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} (l : Q → ℂ_[p]) (x : Fin (r + 1) → Q)
def freeClassCoordinates : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧ where
  toFun c j := (ex (l (x 0)) - 1) * c (x j.succ) - (ex (l (x j.succ)) - 1) * c (x 0)
  map_add' a b := by funext j; simp only [Pi.add_apply]; ring
  map_smul' a b := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
omit [TopologicalSpace Q] [Group Q] in
theorem z3_P0 : freeClassCoordinates l x (ex ∘ l - 1) = 0 := by funext j; simp [freeClassCoordinates, mul_comm]
theorem z3_d {a : ℂ_[p]} (x0 : a ≠ 0) : ex a - 1 ≠ 0 := fun o => x0 (expSeries_injective ((sub_eq_zero.1 o).trans expSeries_zero₃.symm))
variable {l x} (U : dp_U p ⊤ x) (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) {F : Fin r → Q → ℂ_[p]⟦X⟧} (hF : ∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = Pi.single k.succ 1)
include U hl hF
theorem z3_T {c} (o : c ∈ formalCocycleModule l) : (ex (l (x 0)) - 1) • c - c (x 0) • (ex ∘ l - 1) = ∑ k, freeClassCoordinates l x c k • F k := by
  have o' := sub_mem (sub_mem ((formalCocycleModule l).smul_mem (ex (l (x 0)) - 1) o) ((formalCocycleModule l).smul_mem (c (x 0)) (exp_sub_one_mem_formalCocycleModule hl))) (sum_mem (t := Finset.univ) fun k _ => (formalCocycleModule l).smul_mem (freeClassCoordinates l x c k) (hF k).1)
  have f : ∀ k j, F k (x j) = Pi.single (M := fun _ => ℂ_[p]⟦X⟧) k.succ 1 j := fun k => congrFun (hF k).2
  rw [← sub_eq_zero]
  generalize e : _ - ∑ k, freeClassCoordinates l x c k • F k = d at o' ⊢
  have z : ∀ j, d (x j) = 0 := fun j => by
    subst e
    rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩ <;> simp [f, freeClassCoordinates, Pi.single_apply, mul_comm, (Fin.succ_ne_zero _).symm]
  have : ∀ n a, coeff n (d a) = 0 := fun n => n.strong_induction_on fun n i a => dp_ext U (cocycle_lowest_coeff_of_mem_formalCocycleModule o' n i) (dp_z0 (cocycle_lowest_coeff_of_mem_formalCocycleModule o' n i)) (fun j => by simp [z]) trivial
  exact funext fun a => PowerSeries.ext fun n => this n a
theorem z3_T' (T : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧) (z : T (ex ∘ l - 1) = 0) {c} (o : c ∈ formalCocycleModule l) (j) : (ex (l (x 0)) - 1) * T c j = ∑ k, T (F k) j * freeClassCoordinates l x c k := by
  simpa [z, map_sum, Finset.sum_apply, mul_comm (freeClassCoordinates _ _ _ _)] using congrFun (congrArg T (z3_T U hl hF o)) j
omit U hl in
theorem z3_t1 {κ : MulAut Q} (t : IsTrivialOnHoms p ⊤ κ) (k) : coeff 1 (freeClassCoordinates l x (F k ∘ κ) k) = l (x 0) := by
  have f : ∀ j, coeff 0 (F k (κ (x j))) = coeff 0 (Pi.single (M := fun _ => ℂ_[p]⟦X⟧) k.succ 1 j) := fun j => (t.2 _ (cocycle_lowest_coeff_of_mem_formalCocycleModule (hF k).1 0 (by simp)) _ trivial).trans (congrArg _ (congrFun (hF k).2 j))
  simp [freeClassCoordinates, (coeff_exp_sub_one_mul _ _).2, f, -coeff_zero_eq_constantCoeff]
variable {P : Type} [Group P] [TopologicalSpace P] {l₀ : P → ℂ_[p]} {x₀ : Fin (r + 1) → P} (U₀ : dp_U p ⊤ x₀) (hl₀ : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l₀) {F₀ : Fin r → P → ℂ_[p]⟦X⟧} (hF₀ : ∀ k, F₀ k ∈ formalCocycleModule l₀ ∧ F₀ k ∘ x₀ = Pi.single k.succ 1)
  (β : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] P → ℂ_[p]⟦X⟧) (b1 : ∀ c, IsFormalCocycle l c → IsFormalCocycle l₀ (β c))
include U₀ hl₀ hF₀ b1
theorem freeClassCoordinates_intertwine (b2 : β (ex ∘ l - 1) = ex ∘ l₀ - 1) {μ : MulAut P} {κ : MulAut Q} (c : Continuous κ) (w : ∀ u, l (κ u) = l u) (w₀ : ∀ u, l₀ (μ u) = l₀ u) {ε : ℂ_[p]⟦X⟧}
    (b3 : ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ε • β c ∘ μ + b • (ex ∘ l₀ - 1)) {M₀ M C : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧} (m₀ : ∀ j k, M₀ j k = freeClassCoordinates l₀ x₀ (F₀ k ∘ μ) j) (m : ∀ j k, M j k = freeClassCoordinates l x (F k ∘ κ) j)
    (hC : ∀ j k, C j k = freeClassCoordinates l₀ x₀ (β (F k)) j) : ((ex (l (x 0)) - 1) * ε) • (M₀ * C) = (ex (l₀ (x₀ 0)) - 1) • (C * M) := by
  ext1 j k
  have t₀ := z3_T' U₀ hl₀ hF₀ (freeClassCoordinates l₀ x₀ ∘ₗ LinearMap.funLeft _ _ μ) ((congrArg (freeClassCoordinates l₀ x₀) (funext fun u => by simp [w₀])).trans (z3_P0 _ _)) (b1 _ (hF k).1) j
  have t := z3_T' U hl hF (freeClassCoordinates l₀ x₀ ∘ₗ β) (by simp [b2, z3_P0]) (c := F k ∘ κ) ⟨fun n => ((hF _).1.1 n).comp c, fun u v => by simp [(hF _).1.2, w]⟩ j
  obtain ⟨b, q⟩ := b3 _ (hF k).1
  simp only [LinearMap.comp_apply, q, map_add, map_smul, z3_P0, smul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at t
  simp only [Matrix.smul_apply, Matrix.mul_apply, m₀, m, hC, smul_eq_mul, ← t]
  change _ * freeClassCoordinates l₀ x₀ (β (F k) ∘ μ) j = ∑ n, freeClassCoordinates l₀ x₀ (F₀ n ∘ μ) j * _ at t₀
  rw [← t₀]
  ring
omit U hl in
theorem z3_C0 (x0 : l (x 0) ≠ 0) (x1 : l₀ (x₀ 0) ≠ 0) (b4 : ∀ c (t : ℂ_[p]), IsFormalCocycle l c → (fun a => coeff 0 (β c a)) = t • l₀ → (fun a => coeff 0 (c a)) = t • l) (k) : freeClassCoordinates l₀ x₀ (β (F k)) ≠ 0 := fun o => by
  have f : ∀ j, F k (x j) = _ := congrFun (hF k).2
  have t := z3_T U₀ hl₀ hF₀ (b1 _ (hF k).1)
  simp only [o, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_eq_zero] at t
  have := congrFun (b4 _ (coeff 0 (β (F k) (x₀ 0)) / l₀ (x₀ 0)) (hF k).1 (funext fun u => by
    have := congrArg (coeff 1) (congrFun t u)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply, Pi.one_apply, mul_comm (β _ _), (coeff_exp_sub_one_mul _ _).2] at this ⊢
    field_simp
    linear_combination this))
  generalize coeff 0 (β (F k) (x₀ 0)) / l₀ (x₀ 0) = s at this
  obtain rfl : s = 0 := by simpa [f, x0] using this (x 0)
  simpa [f] using this (x k.succ)
end ProPGrothendieck.HyperbolicCurves
