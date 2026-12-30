import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOneElements
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator
open IsLocalRing
open MonoidAlgebra (single)
variable {P B : Type*} [Monoid P] {R R' : Type} [CommRing R] [CommRing R'] [Ring B] [Algebra R B] {v : B →ₗ[R] R} {d : ℕ} {w : R} {e : B}

def ann (v : B →ₗ[R] R) : Ideal B where
  carrier := {a | ∀ x y, v (x * a * y) = 0}
  zero_mem' := by simp
  add_mem' a b x y := by rw [mul_add, add_mul, map_add, a, b, add_zero]
  smul_mem' c a h x y := by rw [smul_eq_mul, ← mul_assoc, h]

instance : (ann v).IsTwoSided := ⟨fun b h x y => by simpa only [mul_assoc] using h x (b * y)⟩

theorem sub_mem_ann {a b : B} : a - b ∈ ann v ↔ ∀ x y, v (x * a * y) = v (x * b * y) :=
  forall₂_congr fun x y => by rw [mul_sub, sub_mul, map_sub, sub_eq_zero]

theorem isRankOneElement_sub_mem_ann (h : IsRankOneElement v e) (a) : v e • (e * a * e) - v (e * a * e) • e ∈ ann v := sub_mem_ann.2 fun x y => by
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]; rw [mul_comm, h.rankOne_sandwich_mul]

theorem isRankOneElement_mul (h : IsRankOneElement v e) (a b) (u : IsUnit (v (a * e * b))) : IsRankOneElement v (a * e * b) :=
  ⟨u, fun x y => by simpa only [mul_assoc] using h.cross (x * a) (b * y) a b⟩

theorem mem_ann {v : P → R} {a} : a ∈ ann (ev v) ↔ ∀ x y, ev (fun T => v (x * T * y)) a = 0 := by
  have k (x y r s) : ev v (single x r * a * single y s) = r * s * ev (fun T => v (x * T * y)) a := by
    induction a using MonoidAlgebra.induction_linear with
    | single => simp; ring
    | _ => simp [*, mul_add, add_mul]
  refine ⟨fun h x y => by simpa [k] using h (single x 1) (single y 1), fun h x y => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | single => induction y using MonoidAlgebra.induction_linear <;> simp [*, mul_add]
  | _ => simp [*, add_mul]

variable [IsLocalRing R]

theorem exists_mat [Module.Finite R B] (h : ∀ r ∈ maximalIdeal R, algebraMap R B r = 0) :
    ∃ (d : ℕ) (ρ : B →ₐ[R] Matrix (Fin d) (Fin d) (ResidueField R)), Function.Injective ρ := by
  let : Algebra (ResidueField R) B := RingHom.toAlgebra' (R := ResidueField R) (Ideal.Quotient.lift _ (algebraMap R B) h) (by rintro ⟨r⟩; exact Algebra.commutes r)
  have : IsScalarTower R (ResidueField R) B := .of_algebraMap_eq fun _ => rfl
  have := Module.Finite.of_restrictScalars_finite R (ResidueField R) B
  exact ⟨_, (Algebra.leftMulMatrix (Module.finBasis (ResidueField R) B)).restrictScalars R, Algebra.leftMulMatrix_injective (R := ResidueField R) _⟩

omit [IsLocalRing R] in
theorem nil_span {k : Type} [CommRing k] (nil : IsNilpotent w) (θ : B →+* k) (h : ∀ a, θ a = 0 → ∃ c : B, e * a * e = w • c) {g}
    (m : g ∈ TwoSidedIdeal.span {e, w • 1}) {a} (z : θ a = 0) : IsNilpotent (g * a) := by
  obtain ⟨J, hJ⟩ : ∃ J : TwoSidedIdeal B, ∀ z, z ∈ J ↔ ∃ c : B, z = w • c := ⟨.mk' {z | ∃ c : B, z = w • c} ⟨0, by simp⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩) (by rintro _ ⟨a, rfl⟩; exact ⟨-a, by simp⟩)
    (by rintro x _ ⟨a, rfl⟩; exact ⟨x * a, by simp⟩) (by rintro _ x ⟨a, rfl⟩; exact ⟨a * x, by simp⟩), fun _ => TwoSidedIdeal.mem_mk' ..⟩
  have l : ∀ a, θ a = 0 → e * a * g ∈ J := by
    induction m using TwoSidedIdeal.span_induction with
    | mem x m => obtain rfl | rfl := m; exacts [fun a z => (hJ _).2 (h a z), fun a _ => (hJ _).2 ⟨e * a, by simp⟩]
    | zero => simp
    | add _ _ _ _ i j => intro a z; rw [mul_add]; exact J.add_mem (i a z) (j a z)
    | neg _ _ i => intro a z; rw [mul_neg]; exact J.neg_mem (i a z)
    | left_absorb b _ _ i => intro a z; simpa only [mul_assoc] using i (a * b) (by simp [z])
    | right_absorb b _ _ i => intro a z; rw [← mul_assoc]; exact J.mul_mem_right _ _ (i a z)
  have r {x} (m : x ∈ TwoSidedIdeal.span {e, w • 1}) : ∀ a, θ a = 0 → x * a * g ∈ J := by
    induction m using TwoSidedIdeal.span_induction with
    | mem x m => obtain rfl | rfl := m; exacts [l, fun a _ => (hJ _).2 ⟨a * g, by simp⟩]
    | zero => simp
    | add _ _ _ _ i j => intro a z; rw [add_mul, add_mul]; exact J.add_mem (i a z) (j a z)
    | neg _ _ i => intro a z; rw [neg_mul, neg_mul]; exact J.neg_mem (i a z)
    | left_absorb b _ _ i => intro a z; simpa only [mul_assoc] using J.mul_mem_left b _ (i a z)
    | right_absorb b _ _ i => intro a z; simpa only [mul_assoc] using i (b * a) (by simp [z])
  obtain ⟨c, hc⟩ := (hJ _).1 (r m a z)
  obtain ⟨n, hn⟩ := nil
  exact ⟨2 * n, by rw [pow_mul, sq, ← mul_assoc, hc, smul_mul_assoc, smul_pow, hn, zero_smul]⟩

theorem exists_rep [Module.Finite R B] (hw : ∀ r ∈ maximalIdeal R, w ∣ r) (nil : IsNilpotent w) (θ : B →ₐ[R] ResidueField R) (one : θ e = 1)
    (h : ∀ a, θ a = 0 → ∃ c : B, e * a * e = w • c) : ∃ (d : ℕ) (ρ : B →ₐ[R] Matrix (Fin d) (Fin d) (ResidueField R)),
      ρ e = 0 ∧ ∀ G, ρ G = 0 → θ G ≠ 0 → ∃ (k : ℕ) (α : B), α * e * G ^ k = G ^ k := by
  let I := TwoSidedIdeal.span {e, w • 1}
  have ke (a) : Ideal.Quotient.mkₐ R I.asIdeal a = 0 ↔ a ∈ I := Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal
  obtain ⟨d, ρ, inj⟩ := exists_mat (R := R) (B := B ⧸ I.asIdeal) fun r m => (ke _).2 <| by
    obtain ⟨c, rfl⟩ := hw r m
    rw [map_mul, Algebra.algebraMap_eq_smul_one]
    exact I.mul_mem_right _ _ (TwoSidedIdeal.subset_span (.inr rfl))
  replace ke (a) := (map_eq_zero_iff ρ inj).trans (ke a)
  refine ⟨d, ρ.comp (Ideal.Quotient.mkₐ R _), (ke e).2 (TwoSidedIdeal.subset_span (.inl rfl)), fun G m ne => ?_⟩
  replace m := (ke G).1 m
  obtain ⟨c, hc⟩ := residue_surjective (θ G)⁻¹
  obtain ⟨k, z⟩ := nil_span nil θ.toRingHom h m (a := 1 - algebraMap R B c * G) (by simp [hc, ne])
  have cm : Commute G (1 - algebraMap R B c * G) := .sub_right (.one_right _) ((Algebra.commute_algebraMap_right _ _).mul_right rfl)
  rw [cm.eq, cm.symm.mul_pow] at z
  obtain ⟨g, mg, fix⟩ : ∃ g ∈ I, g * G ^ k = G ^ k := ⟨1 - (1 - algebraMap R B c * G) ^ k,
    by rw [← geom_sum_mul_neg, sub_sub_cancel]; exact I.mul_mem_left _ _ (I.mul_mem_left _ _ m), by rw [sub_mul, z, one_mul, sub_zero]⟩
  obtain ⟨u, hu⟩ := (nil_span nil θ.toRingHom h mg (a := 1 - e) (by simp [one])).isUnit_one_sub.exists_left_inv
  refine ⟨k, u * g, ?_⟩
  simpa only [mul_sub g, sub_mul, mul_assoc, one_mul, mul_one, fix, sub_sub_cancel] using congrArg (· * G ^ k) hu

structure Rest (v : B →ₗ[R] R) (ρ : B →ₐ[R] Matrix (Fin d) (Fin d) (ResidueField R)) : Prop where
  ann : ∀ a ∈ ann v, ρ a = 0
  ex : ∃ e, IsUnit (v e) ∧ ρ e = 0
  slim : ∀ G, ρ G = 0 → IsUnit (v G) → ∃ k : ℕ, IsRankOneElement v (G ^ k)

theorem exists_rest [Module.Finite R (B ⧸ ann v)] (hw : ∀ r ∈ maximalIdeal R, w ∣ r) (nil : IsNilpotent w) (c : IsCoef v) (h : IsRankOneElement v e) :
    ∃ (d : ℕ) (ρ : _), Rest (d := d) v ρ := by
  obtain ⟨u, hu⟩ := h.1.exists_left_inv
  obtain ⟨e, o, h⟩ : ∃ e, v e = 1 ∧ IsRankOneElement v e := have o : v (u • 1 * e * 1) = 1 := by simpa
    ⟨_, o, isRankOneElement_mul h _ _ (o ▸ isUnit_one)⟩
  let π := Ideal.Quotient.mkₐ R (ann v)
  obtain ⟨θ, hθ⟩ : ∃ θ : _ →ₐ[R] ResidueField R, ∀ a, θ (π a) = residue R (v a) :=
    ⟨Ideal.Quotient.liftₐ _ ⟨c.hom, fun r => congrArg (residue R) (by simp [Algebra.algebraMap_eq_smul_one, c.one])⟩ fun a m =>
      congrArg (residue R) (by simpa using m 1 1 : v a = 0), fun _ => rfl⟩
  have su : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨d, ρ, z, H⟩ := exists_rep (e := π e) hw nil θ (by rw [hθ, o, map_one]) <| su.forall.2 fun a z => by
    obtain ⟨t, ht⟩ := hw (v (e * a * e)) (by rw [← residue_eq_zero_iff, c.mul, c.mul, ← hθ a, z]; simp)
    have : π _ = π _ := Ideal.Quotient.eq.2 (isRankOneElement_sub_mem_ann h a)
    exact ⟨t • π e, by simpa only [o, ht, one_smul, mul_smul, map_mul, map_smul] using this⟩
  refine ⟨d, ρ.comp π, fun a m => (congrArg ρ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (map_zero ρ), ⟨e, h.1, z⟩, fun G z u => ?_⟩
  obtain ⟨k, α, E⟩ := H (π G) z (hθ G ▸ (u.map _).ne_zero)
  obtain ⟨α, rfl⟩ := su α
  replace E := sub_mem_ann.1 (Ideal.Quotient.eq.1 (by simpa only [map_mul, map_pow] using E : π (α * e * G ^ k) = π (G ^ k)))
  have un : IsUnit (v (G ^ k)) := .of_map (residue R) _ ((congrArg IsUnit (map_pow c.hom G k)).mpr ((u.map (residue R)).pow k))
  refine ⟨k, un, fun x y => ?_⟩
  have a := E x y; have b := E 1 1; have i := E x 1; have j := E 1 y; have := h.cross (x * α) (G ^ k * y) α (G ^ k)
  simp only [one_mul, mul_one, mul_assoc] at a b i j this ⊢
  rw [← a, ← b, ← i, ← j, this]

theorem baer [IsNoetherianRing R] (hw : ∀ r ∈ maximalIdeal R, w ∣ r) (nil : IsNilpotent w) : Module.Baer R R := fun I => by
  have e : maximalIdeal R = .span {w} := le_antisymm (fun r m => Ideal.mem_span_singleton.2 (hw r m)) ((Ideal.span_singleton_le_iff_mem _).2 nil.not_isUnit)
  obtain ⟨n, hn⟩ := nil
  have : IsArtinianRing R := (isArtinianRing_iff_isNilpotent_maximalIdeal R).2 ⟨n, by simp [e, Ideal.span_singleton_pow, hn]⟩
  have : IsPrincipalIdealRing R := .of_prime fun q _ => ⟨w, (eq_maximalIdeal inferInstance).trans e⟩
  obtain ⟨a, rfl : I = .span {a}⟩ := this.1 I
  intro g
  have sm r m : g ⟨r * a, m⟩ = r * g ⟨a, Ideal.mem_span_singleton_self _⟩ := g.map_smul r ⟨a, _⟩
  generalize g ⟨a, _⟩ = z at sm
  have an (r) (h : r * a = 0) : r * z = 0 := by rw [← sm r (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩), ← g.map_zero]; exact congrArg g (Subtype.ext h)
  obtain ⟨t, rfl⟩ : a ∣ z := by
    obtain ⟨b, hb : Ideal.span {a, z} = .span {b}⟩ := this.1 (.span {a, z})
    obtain ⟨⟨c, rfl⟩, t, rfl⟩ : b ∣ a ∧ b ∣ z := by simpa [Ideal.span_le, Set.insert_subset_iff, Ideal.mem_span_singleton] using hb.le
    by_cases u : IsUnit c
    · exact mul_dvd_mul_left _ u.dvd
    obtain ⟨x, y, E⟩ := Ideal.mem_span_pair.1 (hb.ge (Ideal.mem_span_singleton_self b))
    have k (i : ℕ) : c ^ i * b = 0 → b = 0 := by
      induction i with
      | zero => simp
      | succ i j => exact fun h => j (by linear_combination x * h + y * an (c ^ i) (by linear_combination h) - c ^ i * E)
    obtain ⟨s, rfl⟩ := hw c u
    simp [k n (by simp [mul_pow, hn])]
  refine ⟨.mulRight _ t, fun x m => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 m
  simp [sm, mul_assoc]

theorem Rest.kill [IsLocalRing R'] {v : P → R} {ρ} (h : Rest (d := d) (ev v) ρ) (ba : Module.Baer R R) (φ : R →+* R') [IsLocalHom φ] (inj : Function.Injective φ)
    (c : IsCoef (ev (φ ∘ v))) {F} (s : IsRankOneElement (ev (φ ∘ v)) F) : (F.coeff.sum fun T a => a • (ResidueField.map φ).mapMatrix (ρ (single T 1))) = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : MonoidAlgebra R' P →ₐ[R'] Matrix (Fin d) (Fin d) (ResidueField R'),
      ∀ F, σ F = F.coeff.sum fun T a => a • (ResidueField.map φ).mapMatrix (ρ (single T 1)) :=
    ⟨MonoidAlgebra.lift R' _ _ (((ResidueField.map φ).mapMatrix.comp ρ.toRingHom).toMonoidHom.comp (MonoidAlgebra.of R P)), fun F => MonoidAlgebra.lift_apply _ F⟩
  choose t ht using fun i j T => residue_surjective (ρ (single T 1) i j)
  have eρ (a i j) : ρ a i j = residue R (ev (t i j) a) := by
    induction a using MonoidAlgebra.induction_on with
    | smul r a e => rw [map_smul, map_smul, Matrix.smul_apply, e]; rfl
    | _ => simp [*]
  have eσ (a i j) : σ a i j = residue R' (ev (φ ∘ t i j) a) := by
    simp only [hσ, ev_apply, Finsupp.sum, Matrix.sum_apply, map_sum, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← ht]; rfl
  have an (a) (m : a ∈ SimpleEigenvalueOperator.ann (ev (φ ∘ v))) : σ a = 0 := Matrix.ext fun i j => (eσ ..).trans <| (residue_eq_zero_iff _).2 fun u => by
    let := φ.toAlgebra
    obtain ⟨μ, o⟩ := ba.extension_property (LinearMap.toSpanSingleton R R' (ev (φ ∘ t i j) a)) (fun x y e => inj (u.mul_right_cancel e)) .id
    obtain ⟨b, hb⟩ : ∃ b, ∀ f : P → R, ev f b = μ (ev (φ ∘ f) a) := ⟨a.coeff.sum fun T r => single T (μ r), fun f => by
      rw [map_finsuppSum, ev_apply, map_finsuppSum]
      exact Finsupp.sum_congr fun T _ => by rw [ev_single, mul_comm, mul_comm (a.coeff T)]; exact (μ.map_smul _ _).symm⟩
    have := eρ b i j
    rw [h.ann b (mem_ann.2 fun x y => (hb _).trans ((congrArg μ (mem_ann.1 m x y)).trans μ.map_zero)), hb,
      show μ (ev (φ ∘ t i j) a) = 1 by simpa using LinearMap.congr_fun o 1] at this
    simp at this
  obtain ⟨e, u, z⟩ := h.ex
  have z' : σ (mp φ e) = 0 := Matrix.ext fun i j => by rw [eσ, ev_mp, ← ResidueField.map_residue, ← eρ, z]; exact map_zero _
  have := an _ (isRankOneElement_sub_mem_ann s (mp φ e))
  simp only [map_sub, map_smul, map_mul σ, z', mul_zero, zero_mul, smul_zero, zero_sub, neg_eq_zero] at this
  exact hσ F ▸ (c.unit_mul (c.unit_mul s.1 (ev_mp φ e ▸ u.map φ)) s.1).smul_eq_zero.1 this

end ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator
