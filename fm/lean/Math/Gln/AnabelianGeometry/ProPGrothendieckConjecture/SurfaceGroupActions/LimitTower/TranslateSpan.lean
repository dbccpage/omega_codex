import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial Classical
open scoped Matrix TensorProduct
section
variable {S X : Type} [CommRing S]
theorem orb_mono (n : ℕ) : ∀ d : X →₀ ℕ, d.degree = n → ∃ μ : Fin n → X, (monomial d 1 : MvPolynomial X S) = ∏ i, MvPolynomial.X (μ i) := by
  induction n with
  | zero =>
    intro d hd
    rw [Finsupp.degree_eq_zero_iff] at hd
    exact ⟨Fin.elim0, by simp [hd]⟩
  | succ n ih =>
    intro d hd
    obtain ⟨x, hx⟩ : ∃ x, d x ≠ 0 := by
      by_contra hc
      push Not at hc
      have : d = 0 := Finsupp.ext hc
      simp [this] at hd
    have h1 : d = Finsupp.single x 1 + (d - Finsupp.single x 1) := by
      rw [add_tsub_cancel_of_le]
      rw [Finsupp.single_le_iff]; omega
    obtain ⟨μ, hμ⟩ := ih (d - Finsupp.single x 1) (by
      rw [h1, map_add, Finsupp.degree_single] at hd; omega)
    refine ⟨Fin.cons x μ, ?_⟩
    rw [Fin.prod_univ_succ, h1, monomial_single_add, hμ]
    simp

theorem orb_form [Fintype X] {n : ℕ} {p : MvPolynomial X S} (hp : p.IsHomogeneous n) :
    ∃ v : (Fin n → X) → S, p = ∑ μ, C (v μ) * ∏ i, MvPolynomial.X (μ i) := by
  rw [p.as_sum]
  refine Finset.sum_induction _ (fun q : MvPolynomial X S => ∃ v : (Fin n → X) → S, q = ∑ μ, C (v μ) * ∏ i, MvPolynomial.X (μ i)) ?_ ⟨0, by simp⟩ ?_
  · rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, by simp [add_mul, Finset.sum_add_distrib]⟩
  · intro d hd
    obtain ⟨μ, hμ⟩ := orb_mono (S := S) n d (by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hd))
    refine ⟨Pi.single μ (coeff d p), ?_⟩
    rw [Finset.sum_eq_single μ, ← hμ, C_mul_monomial]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem orb_smul [Fintype X] {n : ℕ} {p : MvPolynomial X S} (hp : p.IsHomogeneous n) (c : S) (z : X → S) :
    eval (c • z) p = c ^ n * eval z p := by
  obtain ⟨v, rfl⟩ := orb_form hp
  simp [Finset.mul_sum, Finset.prod_mul_distrib, mul_left_comm]

theorem orb_parts [Fintype X] [IsDomain S] [Infinite S] {p : MvPolynomial X S} {z : X → S} (h : ∀ c : S, eval (c • z) p = 0) (n : ℕ) :
    eval z (homogeneousComponent n p) = 0 := by
  by_cases hn : p.totalDegree < n
  · rw [homogeneousComponent_eq_zero _ _ hn, map_zero]
  have h0 : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i (eval z (homogeneousComponent i p))) = 0 := by
    apply Polynomial.funext
    intro c
    have := h c
    rw [← sum_homogeneousComponent p, map_sum] at this
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [orb_smul (homogeneousComponent_isHomogeneous i p), Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) h0
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hn] using this
end
section
variable {k G m : Type} [Field k] [Fintype G] [Fintype m] {h : ℕ} (R : ℕ) (ρ : G → Matrix m m k) (F : MvPolynomial (m ⊕ m) k)
def translatesSpanMap (g : Fin h → m → k) : (G × Fin h → k) →ₗ[k] (m → k) := Fintype.linearCombination k fun x => ρ x.1 *ᵥ g x.2
theorem translatesSpanMap_apply (g : Fin h → m → k) (u : G × Fin h → k) : translatesSpanMap ρ g u = ∑ x, u x • ρ x.1 *ᵥ g x.2 := Fintype.linearCombination_apply _ _ _
theorem pb_sumElim_eq_eval_translatesSpanMap (g : Fin h → m → k) (u v : G × Fin h → k) : pb ρ F g (Sum.elim u v) = eval (Sum.elim (translatesSpanMap ρ g u) (translatesSpanMap ρ g v)) F := by
  simp [pb, translatesSpanMap_apply]
def translatesPullback {B : Type} [CommRing B] [Algebra k B] (g : Fin h → m → B) (u : GridIndex G h → B) : B :=
  aeval (fun s : m ⊕ m => Sum.elim (fun j => ∑ x : G × Fin h, ∑ l, ρ x.1 j l • (u (.inl x) * g x.2 l)) (fun j => ∑ x : G × Fin h, ∑ l, ρ x.1 j l • (u (.inr x) * g x.2 l)) s) F
theorem translatesPullback_self (g : Fin h → m → k) (u : GridIndex G h → k) : translatesPullback ρ F g u = pb ρ F g u := by
  unfold translatesPullback pb
  rw [aeval_eq_eval]
  congr 2
  ext (j | j) <;> simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem translatesPullback_map {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (ψ : B →ₐ[k] B') (g : Fin h → m → B) (u : GridIndex G h → B) :
    ψ (translatesPullback ρ F g u) = translatesPullback ρ F (fun i j => ψ (g i j)) (fun x => ψ (u x)) := by
  unfold translatesPullback
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  ext (j | j) <;> simp
variable {R F} in
theorem pb_smul_of_isHomogeneous (hF : F.IsHomogeneous R) (c : k) (g : Fin h → m → k) (u : GridIndex G h → k) : pb ρ F (c • g) u = c ^ R * pb ρ F g u := by
  unfold pb
  rw [← orb_smul hF]
  congr 2
  ext (j | j) <;> simp [Matrix.mulVec_smul, Finset.mul_sum, mul_left_comm]
variable {R F} in
theorem orb_hom_u (hF : F.IsHomogeneous R) (g : Fin h → m → k) : (translatesPullback ρ F (fun i j => C (g i j)) (X : GridIndex G h → MvPolynomial _ k)).IsHomogeneous R := by
  have := hF.aeval (n := 1) (fun s : m ⊕ m => Sum.elim (fun j => ∑ x : G × Fin h, ∑ l, ρ x.1 j l • ((X (.inl x) : MvPolynomial (GridIndex G h) k) * C (g x.2 l)))
    (fun j => ∑ x : G × Fin h, ∑ l, ρ x.1 j l • (X (.inr x) * C (g x.2 l))) s) (by
      rintro (j | j) <;>
      · refine IsHomogeneous.sum _ _ _ fun x _ => IsHomogeneous.sum _ _ _ fun l _ => ?_
        rw [smul_eq_C_mul, mul_comm (X _)]
        exact ((isHomogeneous_X _ _).C_mul _).C_mul _)
  rwa [one_mul] at this
theorem orb_eval_u (g : Fin h → m → k) (u : GridIndex G h → k) : eval u (translatesPullback ρ F (fun i j => C (g i j)) (X : GridIndex G h → MvPolynomial _ k)) = pb ρ F g u := by
  rw [← coe_aeval_eq_eval, RingHom.coe_coe, translatesPullback_map, ← translatesPullback_self]
  simp
variable {R F} in
theorem orb_grid [CharZero k] {m' : Type} [Fintype m'] (ρ' : G → Matrix m' m' k) {F' : MvPolynomial (m' ⊕ m') k} (hF : F.IsHomogeneous R) (hF' : F'.IsHomogeneous R)
    (g : Fin h → m → k) (g' : Fin h → m' → k) (H : ∀ μ : GridIndex G h → Fin (R + 1), pb ρ F g (fun x => (μ x : ℕ)) = pb ρ' F' g' (fun x => (μ x : ℕ))) (u : GridIndex G h → k) :
    pb ρ F g u = pb ρ' F' g' u := by
  have hh := (orb_hom_u ρ hF g).sub (orb_hom_u ρ' hF' g')
  have := eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ.image fun i : Fin (R + 1) => ((i : ℕ) : k)) (fun i => by
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (Nat.cast_injective hab))]
    simpa [Nat.lt_succ_iff] using (degreeOf_le_totalDegree _ i).trans hh.totalDegree_le) (fun x hx => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      choose μ hμ using hx
      obtain rfl : (fun i => ((μ i : ℕ) : k)) = x := funext hμ
      rw [map_sub, orb_eval_u, orb_eval_u, H, sub_self])
  rw [← orb_eval_u, ← orb_eval_u, sub_eq_zero.1 this]
theorem mem_gridRelations_iff (n : ℕ) (v : GridLabelling G h R n → k) : v ∈ GridRelations h R ρ F n ↔ ∀ g : Fin h → m → k, ∑ μ, v μ * ∏ i, pb ρ F g (fun x => (μ i x : ℕ)) = 0 := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span hv⟩
  induction hv using Submodule.span_induction with
  | mem _ hx => exact hx
  | zero => simp
  | add _ _ _ _ h1 h2 => intro g; simp [add_mul, Finset.sum_add_distrib, h1 g, h2 g]
  | smul c _ _ h1 => intro g; simp [mul_assoc, ← Finset.mul_sum, h1 g]
variable (h) in
def gridValuesAlgHom : MvPolynomial (GridIndex G h → Fin (R + 1)) k →ₐ[k] MvPolynomial (Fin h × m) k :=
  aeval fun μ => translatesPullback ρ F (fun i j => X (i, j)) (fun x => ((μ x : ℕ) : MvPolynomial (Fin h × m) k))
theorem gridValuesAlgHom_map {B : Type} [CommRing B] [Algebra k B] (ψ : MvPolynomial (Fin h × m) k →ₐ[k] B) (μ : GridIndex G h → Fin (R + 1)) :
    ψ (gridValuesAlgHom h R ρ F (X μ)) = translatesPullback ρ F (fun i j => ψ (X (i, j))) (fun x => ((μ x : ℕ) : B)) := by
  simp [gridValuesAlgHom, translatesPullback_map]
theorem gridValuesAlgHom_eval (y : Fin h × m → k) (p) : eval y (gridValuesAlgHom h R ρ F p) = eval (fun μ => pb ρ F (fun i j => y (i, j)) (fun x => (μ x : ℕ))) p := by
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply]
  congr 1
  ext μ
  rw [AlgHom.comp_apply, gridValuesAlgHom_map, translatesPullback_self]
  simp
theorem gridValuesAlgHom_eq_zero [Infinite k] (p) : gridValuesAlgHom h R ρ F p = 0 ↔ ∀ g : Fin h → m → k, eval (fun μ => pb ρ F g (fun x => (μ x : ℕ))) p = 0 := by
  rw [MvPolynomial.funext_iff]
  simp only [gridValuesAlgHom_eval, map_zero]
  exact ⟨fun H g => H fun a => g a.1 a.2, fun H _ => H _⟩
theorem gridValuesAlgHom_eq_zero_iff_mem_Jn [Infinite k] (n : ℕ) (v : GridLabelling G h R n → k) : gridValuesAlgHom h R ρ F (∑ μ, C (v μ) * ∏ i, X (μ i)) = 0 ↔ v ∈ GridRelations h R ρ F n := by
  rw [gridValuesAlgHom_eq_zero, mem_gridRelations_iff]
  simp
variable {R F} in
theorem gridValuesAlgHom_parts [IsAlgClosed k] (hF : F.IsHomogeneous R) (hR : 1 ≤ R) {p} (hp : gridValuesAlgHom h R ρ F p = 0) (n : ℕ) : gridValuesAlgHom h R ρ F (homogeneousComponent n p) = 0 := by
  rw [gridValuesAlgHom_eq_zero] at hp ⊢
  intro g
  refine orb_parts (fun c => ?_) n
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hR
  rw [← hp (t • g)]
  simp only [pb_smul_of_isHomogeneous ρ hF]
  rfl
variable {R F} in
theorem gridValuesAlgHom_ker [IsAlgClosed k] {m' : Type} [Fintype m'] (ρ' : G → Matrix m' m' k) {F' : MvPolynomial (m' ⊕ m') k} (hF : F.IsHomogeneous R) (hR : 1 ≤ R)
    (H : ∀ n, GridRelations h R ρ F n ≤ GridRelations h R ρ' F' n) {p} (hp : gridValuesAlgHom h R ρ F p = 0) : gridValuesAlgHom h R ρ' F' p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have := gridValuesAlgHom_parts ρ hF hR hp n
  obtain ⟨v, hv⟩ := orb_form (homogeneousComponent_isHomogeneous n p)
  rw [hv, gridValuesAlgHom_eq_zero_iff_mem_Jn] at this ⊢
  exact H n this
variable {R F} in
theorem orb_rad (hF : IsFormWithoutRadical R F) {g : Fin h → m → k} (hg : Function.Surjective (translatesSpanMap ρ g)) (w : G × Fin h → k) :
    translatesSpanMap ρ g w = 0 ↔ ∀ u v, pb ρ F g (Sum.elim (u + w) v) = pb ρ F g (Sum.elim u v) := by
  simp only [pb_sumElim_eq_eval_translatesSpanMap, map_add]
  refine ⟨fun H u v => by rw [H, add_zero], fun H => hF.2.2.2 _ fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := hg a
  obtain ⟨v, rfl⟩ := hg b
  exact H u v
end
section
variable {k G : Type} [Field k] [Group G] [Fintype G] {h : ℕ}
theorem translatesSpanMap_shift {m : Type} [Fintype m] [DecidableEq m] (ρ : G →* Matrix m m k) (g : Fin h → m → k) (q : G) (u : G × Fin h → k) :
    translatesSpanMap ρ g (fun x => u (q⁻¹ * x.1, x.2)) = ρ q *ᵥ translatesSpanMap ρ g u := by
  rw [translatesSpanMap_apply, translatesSpanMap_apply, Matrix.mulVec_sum]
  refine (Fintype.sum_equiv ((Equiv.mulLeft q).prodCongr (Equiv.refl _)) _ _ fun x => ?_).symm
  simp [Matrix.mulVec_smul]
theorem translatesSpanMap_surj (ρ : G →* Matrix (Fin h) (Fin h) k) {g : Fin h → Fin h → k} (hg : (Matrix.of g).det ≠ 0) : Function.Surjective (translatesSpanMap ρ g) := by
  intro a
  obtain ⟨c, rfl⟩ := (Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hg.isUnit)) a
  refine ⟨fun x => if x.1 = 1 then c x.2 else 0, ?_⟩
  rw [translatesSpanMap_apply, Fintype.sum_prod_type, Finset.sum_eq_single 1]
  · ext j; simp [Matrix.vecMul, dotProduct]
  · intro b _ hb; simp [hb]
  · simp
end
end ProPGrothendieck.SurfaceActionLimitTower.C
