import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.NormalizedRows

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open scoped Matrix Kronecker
section
variable {B H : Type} [CommRing B] [Group H] (T : Subring B) (D : Subgroup H) (g : H → B ≃+* B) {n : ℕ} (M : H → Matrix (Fin n) (Fin n) B) (R : Matrix (Fin n) (Fin n) B) (d : B)
structure m4S : Prop where
  m : (∀ e j k, M e j k ∈ T) ∧ (∀ j k, R j k ∈ T) ∧ d ∈ T
  n : d ≠ 0 ∧ R.det ≠ 0
  one : M 1 = d • 1
  mul : ∀ e e', M e * (M e').map (g e) = g e d • M (e * e')
  ker : ∀ e ∈ D, ∀ e', M e * M e' = d • M (e * e')
variable {T D g M R d} {K L : Type} [Field K] [Field L] [D.Normal]
theorem coords_eq_of_triangular_row_system (S : m4S T D g M R d) (a : T →+* K) (ι : K →+* L) (j : B →+* L) (ij : Function.Injective j) (c : ∀ x, ι (a x) = j x) (σ : H → K ≃+* K) (hσ : ∀ e x, ι (σ e (a x)) = j (g e x)) :
    ∃ (τ : D →* Matrix (Fin n) (Fin n) K) (W : H → Matrix (Fin n) (Fin n) K) (U : (Matrix (Fin n) (Fin n) K)ˣ) (δ : K), δ ≠ 0 ∧ (∀ e γ, τ (MulAut.conjNormal e γ) * W e = W e * (τ γ).map (σ e)) ∧
      (∀ γ : D, (M γ).map j = (δ • U⁻¹.1 * τ γ * U.1).map ι) ∧ ∀ e i (b ε φ : B) (y : Fin n → B), (∀ k, b * (ε * (R * M e) i k - φ * d * g e (R i k)) = ∑ m, y m * g e (R m k)) →
        ∀ k, j b * j d * (j ε * ι (W e i k) - if i = k then j φ else 0) = j (y k) := by
  have im := Matrix.map_injective (m := Fin n) (n := Fin n) ι.injective
  obtain ⟨δ, d1, d2⟩ : ∃ δ, ι δ = j d ∧ ∀ e, ι (σ e δ) = j (g e d) := ⟨a ⟨d, S.m.2.2⟩, c _, fun e => hσ e _⟩
  have lf : ∀ P : Matrix (Fin n) (Fin n) B, (∀ j k, P j k ∈ T) → ∃ P' : Matrix (Fin n) (Fin n) K, P'.map ι = P.map j ∧ ∀ e, (P'.map (σ e)).map ι = (P.map (g e)).map j := fun P o =>
    ⟨.of fun i k => a ⟨_, o i k⟩, Matrix.ext fun _ _ => c _, fun e => Matrix.ext fun _ _ => hσ e _⟩
  choose N n1 n2 using fun e => lf (M e) (S.m.1 e)
  obtain ⟨P, p1, p2⟩ := lf R S.m.2.1
  have d0 : δ ≠ 0 := fun o => S.n.1 (ij (by rw [← d1, o, map_zero, map_zero]))
  have sm : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) (P : Matrix (Fin n) (Fin n) A), (x • P).map f = f x • P.map f := fun f x P => Matrix.ext fun _ _ => map_mul f _ _
  obtain ⟨U, rfl⟩ : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit fun o => S.n.2 (ij (by rw [j.map_det, RingHom.mapMatrix_apply, ← p1, ← RingHom.mapMatrix_apply, ← ι.map_det, o, map_zero, map_zero])))
  have e1 : N 1 = δ • 1 := im (by simp only [n1, S.one, sm, d1]; simp)
  have e2 : ∀ e e', N e * (N e').map (σ e) = σ e δ • N (e * e') := fun e e' => im (by simp only [Matrix.map_mul, n1, n2, sm, d2]; rw [← Matrix.map_mul, S.mul, sm])
  have e3 : ∀ e ∈ D, ∀ e', N e * N e' = δ • N (e * e') := fun e o e' => im (by simp only [Matrix.map_mul, n1, sm, d1]; rw [← Matrix.map_mul, S.ker e o, sm])
  have ui : ∀ e, U⁻¹.1.map (σ e) * U.1.map (σ e) = 1 := fun e => by rw [← Matrix.map_mul, U.inv_mul]; simp
  refine ⟨⟨⟨fun γ => δ⁻¹ • (U.1 * N γ * U⁻¹.1), by simp [e1, smul_smul, d0]⟩, fun x y => ?_⟩, fun e => δ⁻¹ • (U.1 * N e * U⁻¹.1.map (σ e)), U, δ, d0, fun e γ => ?_, fun γ => ?_, fun e i b ε φ y o => ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (N x), e3 _ x.2]
    simp [smul_smul, d0]
  · have : (δ⁻¹ • (U.1 * N γ * U⁻¹.1)).map (σ e) = (σ e δ)⁻¹ • (U.1.map (σ e) * (N γ).map (σ e) * U⁻¹.1.map (σ e)) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_inv₀]; exact sm (σ e).toRingHom _ _
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [this]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (N _), e3 _ (Subtype.property _), ← Matrix.mul_assoc (U⁻¹.1.map _), ui, Matrix.one_mul, ← Matrix.mul_assoc (N e), e2]
    simp [smul_smul, d0, mul_left_comm (σ e δ)⁻¹]
  · simp [← n1, Matrix.mul_assoc, smul_smul, d0]
  · have w : (R * M e).map j = j d • ((δ⁻¹ • (U.1 * N e * U⁻¹.1.map (σ e))).map ι * (R.map (g e)).map j) := by
      rw [← p2, ← Matrix.map_mul, ← d1, ← sm, Matrix.map_mul, ← p1, ← n1, ← Matrix.map_mul]
      simp only [Matrix.smul_mul, Matrix.mul_assoc, ui, smul_smul, mul_inv_cancel₀ d0, one_smul, Matrix.mul_one]
    beta_reduce
    generalize δ⁻¹ • (U.1 * N e * U⁻¹.1.map (σ e)) = W at w ⊢
    have := Matrix.eq_zero_of_vecMul_eq_zero (M := (R.map (g e)).map j) (v := fun k => j b * j d * (j ε * ι (W i k) - if i = k then j φ else 0) - j (y k))
      (fun o => S.n.2 ((g e).injective (ij (by rw [(g e).map_det, j.map_det, map_zero, map_zero]; exact o)))) (funext fun k => by
        have t := congrArg j (o k)
        have u := congrFun (congrFun w i) k
        simp only [map_mul, map_sub, map_sum, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply (M := W.map ι), smul_eq_mul] at t u
        simp only [Matrix.vecMul, dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib, Matrix.map_apply, ← t, u, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply]
        ring)
    exact fun k => sub_eq_zero.1 (congrFun this k)
theorem hasMaximalConjugationSpan_of_det_ne_zero {G : Type} (τ : G → Matrix (Fin n) (Fin n) K) (P P' : Matrix (Fin n) (Fin n) K) {N : ℕ} (γ : Fin N → G) (c : Fin N → (Fin n × Fin n) × Fin n × Fin n) (b : (n ^ 2 - 1) ^ 2 + 1 ≤ N)
    (o : (Matrix.of fun k i => ((P * τ (γ k) * P') ⊗ₖ (P * τ (γ k) * P').adjugateᵀ) (c i).1 (c i).2).det ≠ 0) : HasMaximalConjugationSpan (Set.range τ) := by
  have li : LinearIndependent K fun k => (⟨_, Submodule.subset_span ⟨_, ⟨γ k, rfl⟩, rfl⟩⟩ : Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' Set.range τ)) := by
    refine .of_comp ((LinearMap.pi fun i => Matrix.entryLinearMap K K (c i).1 (c i).2) ∘ₗ (LinearMap.mulRight K (P' ⊗ₖ P'.adjugateᵀ)) ∘ₗ (LinearMap.mulLeft K (P ⊗ₖ P.adjugateᵀ)) ∘ₗ Submodule.subtype _) ?_
    simp only [Matrix.adjugate_mul_distrib, Matrix.transpose_mul, Matrix.mul_kronecker_mul] at o
    exact Matrix.linearIndependent_rows_of_det_ne_zero o
  exact b.trans (by simpa using li.fintype_card_le_finrank)
theorem exists_ratio_relation_of_matrix_cocycle (y6 : Y6) [IsDomain B] [CharZero B] {a : ℕ} {M₀ : H → Matrix (Fin a) (Fin a) B} {R₀ d₀} (S₀ : m4S T D g M₀ R₀ d₀) (S : m4S T D g M R d) (hg : ∀ e f, g e f ∈ T ↔ f ∈ T) (n2 : 2 ≤ n)
    (ε₀ φ : H → Fin a → B) (ε : H → Fin n → B) (ne : ∀ e, (∀ i, ε₀ e i ≠ 0 ∧ φ e i ≠ 0) ∧ ∀ i, ε e i ≠ 0)
    (tr : ∀ e i, ∃ (b : B) (y : Fin a → B), b ≠ 0 ∧ ∀ k, b * (ε₀ e i * (R₀ * M₀ e) i k - φ e i * d₀ * g e (R₀ i k)) = ∑ m with m < i, y m * g e (R₀ m k))
    (dg : ∀ e i k, ε e i * (R * M e) i k = d * g e (R i k)) (C : Matrix (Fin a) (Fin n) B) (C0 : C ≠ 0) (iw : ∀ γ ∈ D, ∃ c c' : B, c ≠ 0 ∧ c • (M₀ γ * C) = c' • (C * M γ))
    {N : ℕ} (γ : Fin N → D) (c : Fin N → (Fin n × Fin n) × Fin n × Fin n) (b : (n ^ 2 - 1) ^ 2 + 1 ≤ N) (o : (Matrix.of fun k i => (M (γ k) ⊗ₖ (M (γ k)).adjugateᵀ) (c i).1 (c i).2).det ≠ 0) :
    ∃ z : Fin n → Fin a, ∀ i l, ∃ F ∈ T, ∃ G ∈ T, F ≠ 0 ∧ G ≠ 0 ∧ ∀ e, φ e (z i) * ε₀ e (z l) * ε e i * g e F * G = φ e (z l) * ε₀ e (z i) * ε e l * F * g e G := by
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
  have : CharZero K := charZero_of_injective_ringHom (f := α) (IsFractionRing.injective T K)
  let := ι.toAlgebra
  have hv : ∀ e i k, i ≤ k → j (ε₀ e i) * ι (v e i k) = if i = k then j (φ e i) else 0 := fun e i k l => by
    obtain ⟨b, y, b0, h⟩ := tr e i
    have := ρ3 e i b (ε₀ e i) (φ e i) (fun m => if m < i then y m else 0) (fun k => by simp only [h k, Finset.sum_filter, ite_mul, zero_mul]) k
    rwa [if_neg l.not_gt, map_zero, mul_eq_zero, or_iff_right (mul_ne_zero (jn _ b0) (jn _ S₀.n.1)), sub_eq_zero] at this
  have hw : ∀ e i k, j (ε e i) * ι (W e i k) = if i = k then 1 else 0 := fun e i k => by
    have := τ3 e i 1 (ε e i) 1 0 (fun k => by simp [dg]) k
    rwa [Pi.zero_apply, map_zero, map_one, one_mul, mul_eq_zero, or_iff_right (jn _ S.n.1), sub_eq_zero] at this
  have w0 : ∀ e i, W e i i ≠ 0 := fun e i o => by simpa [o] using hw e i i
  have wd : ∀ e, W e = Matrix.diagonal fun i => W e i i := fun e => Matrix.ext fun i k => by
    by_cases q : i = k
    · simp [q]
    · simpa [q, jn _ ((ne e).2 i)] using hw e i k
  have mi : ∀ {m} (U : (Matrix (Fin m) (Fin m) K)ˣ), U⁻¹.1.map ι * U.1.map ι = 1 ∧ U.1.map ι * U⁻¹.1.map ι = 1 := fun U => by
    constructor <;> rw [← Matrix.map_mul] <;> simp
  have key := y6 K L D H a n ρ τ (U₀.1.map ι * C.map j * U⁻¹.1.map ι) ⊤ σ v (fun e i => .mk0 _ (w0 e i)) n2 (fun q => C0 (Matrix.map_injective ij ?_))
    (hasMaximalConjugationSpan_of_det_ne_zero τ (δ • U⁻¹.1) U.1 γ c b fun q => jn _ o ?_) (fun x => ?_)
    (.of_forall fun e => ⟨fun i k => ⟨fun q => jn _ ((ne e).1 i).2 (by simpa [q] using (hv e i i le_rfl).symm), fun q => by simpa [q.ne, jn _ ((ne e).1 i).1] using hv e i k q.le⟩,
      MulAut.conjNormal e, fun x => ⟨ρ1 e x, fun i k => ?_⟩⟩)
  · obtain ⟨z, f, h⟩ := key
    refine ⟨z, fun i l => ?_⟩
    obtain ⟨F, G, m, q⟩ := IsFractionRing.div_surjective (A := T) (f i / f l : K)
    have G0 := nonZeroDivisors.ne_zero m
    rw [div_eq_div_iff ((map_ne_zero_iff α (IsFractionRing.injective T K)).2 G0) (f l).ne_zero] at q
    refine ⟨F, F.2, G, G.2, fun u => ?_, fun u => G0 (Subtype.ext u), fun e => ij ?_⟩
    · rw [show F = 0 from Subtype.ext u, map_zero, zero_mul] at q
      exact mul_ne_zero (f i).ne_zero ((map_ne_zero_iff α (IsFractionRing.injective T K)).2 G0) q.symm
    have q1 := congrArg ι q
    have q2 := congrArg (ι ∘ σ e) q
    have q3 := congrArg ι (eventually_top.1 h e i l)
    have v1 := fun i => (hv e i i le_rfl).trans (if_pos rfl)
    have w1 := fun i => (hw e i i).trans (if_pos rfl)
    simp only [Function.comp_apply, map_mul, Units.val_mk0] at q1 q2 q3 ⊢
    rw [hι, hι] at q1
    rw [hσ, hσ] at q2
    refine mul_left_cancel₀ (mul_ne_zero ((map_ne_zero ι).2 (f l).ne_zero) ((map_ne_zero ι).2 ((map_ne_zero (σ e)).2 (f l).ne_zero))) ?_
    rw [← v1, ← v1]
    linear_combination j (ε₀ e (z i)) * j (ε₀ e (z l)) * (ι (v e (z i) (z i)) * j (ε e i) * j G * ι (f l) * (q2 - ι (σ e (f i)) * j (g e G) * w1 l) -
      ι (v e (z l) (z l)) * j (ε e l) * j (g e G) * ι (σ e (f l)) * (q1 - ι (f i) * j G * w1 i) + j (ε e i) * j (ε e l) * j G * j (g e G) * q3)
  · have := congrArg (U₀⁻¹.1.map ι * · * U.1.map ι) q
    simpa only [← Matrix.mul_assoc, (mi U₀).1, Matrix.one_mul, Matrix.mul_assoc (C.map j), (mi U).1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.map_zero _ j.map_zero] using this
  · rw [← map_zero ι, ← q, j.map_det, ι.map_det]
    congr 1
    ext k i
    have u := τ2 (γ k)
    have u' := ((j.map_adjugate _).trans (congrArg Matrix.adjugate u)).trans (ι.map_adjugate _).symm
    exact (map_mul j _ _).trans ((congrArg₂ (· * ·) (congrFun (congrFun u _) _) (congrFun (congrFun u' _) _)).trans (map_mul ι _ _).symm)
  · obtain ⟨s, s', s0, q⟩ := iw x x.2
    have sm : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) {a n} (P : Matrix (Fin a) (Fin n) A), (x • P).map f = f x • P.map f := fun f x _ _ P => Matrix.ext fun _ _ => map_mul f _ _
    have := congrArg (fun Y => (j s * ι δ₀)⁻¹ • (U₀.1.map ι * Y.map j * U⁻¹.1.map ι)) q
    refine ⟨(j s * ι δ₀)⁻¹ * (j s' * ι δ), ?_⟩
    simp only [sm, Matrix.map_mul, ρ2, τ2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero (jn _ s0) ((map_ne_zero ι).2 n₀)), one_smul, Matrix.mul_assoc, (mi U).2, Matrix.mul_one] at this
    rw [← Matrix.mul_assoc, (mi U₀).2, Matrix.one_mul] at this
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
    exact this
  · have := congrFun (congrFun (τ1 e x) i) k
    rwa [wd e, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
end
end ProPGrothendieck.HyperbolicCurves
