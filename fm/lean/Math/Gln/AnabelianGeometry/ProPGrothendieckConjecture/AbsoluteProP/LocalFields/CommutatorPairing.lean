import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.TameKernelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.InertiaFixedRoots

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {G A : Type} [Group G] [TopologicalSpace G] [CommGroup A] [MulDistribMulAction G A] {T U : Subgroup G} {f : G → A}
def s3_P (w : G) : ℕ → G → G
  | 0, _ => 1
  | k + 1, u => s3_P w k u * (w ^ k * u * (w ^ k)⁻¹)
theorem s3_l (hf : IsEquivariantCharacterOn T f) [nT : T.Normal] {a a' b : G} (h : a * b * a⁻¹ * b⁻¹ ∈ T) (h' : a' * b * a'⁻¹ * b⁻¹ ∈ T) :
    f (a * a' * b * (a * a')⁻¹ * b⁻¹) = a • f (a' * b * a'⁻¹ * b⁻¹) * f (a * b * a⁻¹ * b⁻¹) := by
  rw [← (hf.2 _ h').2, ← (hf.2 _ (nT.conj_mem _ h' _)).1 _ h]; congr 1; group
theorem s3_avg [IsTopologicalGroup G] (hf : IsEquivariantCharacterOn T f) [nT : T.Normal] [nU : U.Normal] (X : Subgroup G) (UX : U ≤ X) (w : G) (hw : ∀ t ∈ T, w • f t = f t) (gw : ∀ g (k : ℕ), (w ^ k)⁻¹ * (g * w ^ k * g⁻¹) ∈ X)
    (cm : ∀ x ∈ X, ∀ u ∈ U, x * u * x⁻¹ * u⁻¹ ∈ T ∧ f (x * u * x⁻¹ * u⁻¹) = 1) (l m : ℕ) (hl : ∀ u ∈ U, s3_P w l u ∈ T) (hm : ∀ t ∈ T, (f t ^ l) ^ m = f t) : ∃ F, IsEquivariantCharacterOn U F ∧ Set.EqOn F f T := by
  let K := (o3_hom hf).ker.map T.subtype
  have : K.Normal := ⟨by
    rintro _ ⟨t, h, rfl⟩ n
    exact ⟨⟨_, nT.conj_mem _ t.2 n⟩, ((hf.2 _ t.2).2 n).trans ((congrArg _ h).trans (smul_one _)), rfl⟩⟩
  let q := QuotientGroup.mk' K
  have eq : ∀ t ∈ T, ∀ u ∈ T, q t = q u → f t = f u := fun t a u b e => by
    obtain ⟨x, h, e⟩ := QuotientGroup.eq.1 e
    obtain rfl : x = (⟨t, a⟩ : T)⁻¹ * ⟨u, b⟩ := Subtype.ext e
    rwa [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  have c : ∀ x ∈ X, ∀ u ∈ U, q x * q u = q u * q x := fun x a u b => by
    have : q (x * u * x⁻¹ * u⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨⟨_, (cm x a u b).1⟩, (cm x a u b).2, rfl⟩
    simpa [mul_inv_eq_iff_eq_mul] using this
  have H : ∀ k, Continuous (s3_P w k) ∧ (∀ t ∈ T, (w ^ k • f t = f t ∧ s3_P w k t ∈ T) ∧ f (s3_P w k t) = f t ^ k) ∧ ∀ u ∈ U, s3_P w k u ∈ U ∧ (∀ v ∈ U, q (s3_P w k (u * v)) = q (s3_P w k u * s3_P w k v)) ∧
      ∀ g, q (s3_P w k (g * u * g⁻¹)) = q (g * s3_P w k u * g⁻¹) := fun k => by
    induction k with
    | zero => exact ⟨continuous_const, fun t _ => by simp [s3_P, o3_one hf], fun u _ => by simp [s3_P]⟩
    | succ k ih =>
      obtain ⟨a, b, d⟩ := ih
      refine ⟨a.mul (by fun_prop), fun t h => ⟨⟨by rw [pow_succ, mul_smul, hw t h, (b t h).1.1], T.mul_mem (b t h).1.2 (nT.conj_mem _ h _)⟩, ?_⟩,
        fun u h => ⟨U.mul_mem (d u h).1 (nU.conj_mem _ h _), fun v h' => ?_, fun g => ?_⟩⟩
      · rw [s3_P, (hf.2 _ (b t h).1.2).1 _ (nT.conj_mem _ h _), (hf.2 _ h).2, (b t h).1.1, (b t h).2, pow_succ]
      · rw [s3_P, s3_P, s3_P, map_mul, (d u h).2.1 v h', ← conj_mul, map_mul, map_mul q _ (w ^ k * v * _), map_mul q (_ * _) (_ * _), map_mul q (s3_P w k u), map_mul q (s3_P w k v),
          mul_assoc, mul_assoc (q (s3_P w k u)), ← mul_assoc (q (s3_P w k v)), c _ (UX (d v h').1) _ (nU.conj_mem _ h _), mul_assoc (q _) (q _) (q _)]
      · have := c _ (gw g k) _ (nU.conj_mem _ h g)
        rw [s3_P, s3_P, map_mul, (d u h).2.2 g, ← conj_mul (b := g), map_mul q (g * _ * _)]
        congr 1
        rw [← mul_inv_eq_iff_eq_mul] at this
        rw [map_mul, map_mul, ← this]
        simp only [← map_mul, ← map_inv]; congr 1; group
  obtain ⟨a, b, d⟩ := H l
  refine ⟨fun u => f (s3_P w l u) ^ m, ⟨(o3_lc hf (a.comp continuous_subtype_val) fun x : U => hl _ x.2).comp (· ^ m), fun u h => ⟨fun v h' => ?_, fun g => ?_⟩⟩, fun t h => by simp only [(b t h).2, hm t h]⟩
  · simp only [eq _ (hl _ (U.mul_mem h h')) _ (T.mul_mem (hl _ h) (hl _ h')) ((d u h).2.1 v h'), (hf.2 _ (hl _ h)).1 _ (hl _ h'), mul_pow]
  · simp only [eq _ (hl _ (nU.conj_mem _ h g)) _ (nT.conj_mem _ (hl _ h) g) ((d u h).2.2 g), (hf.2 _ (hl _ h)).2, smul_pow']
theorem s3_pair (hf : IsEquivariantCharacterOn T f) [nT : T.Normal] (N : Subgroup G) (fx : ∀ n ∈ N, ∀ t ∈ T, n • f t = f t) (cm : ∀ a ∈ N, ∀ b ∈ N, a * b * a⁻¹ * b⁻¹ ∈ T) :
    ∃ B : N →* N →* A, (∀ a b : N, B a b = f (a * b * a.1⁻¹ * b.1⁻¹) ∧ B a b = (B b a)⁻¹) ∧ ∀ a b b' : N, b.1⁻¹ * b' ∈ T → B a b = B a b' := by
  have sy : ∀ a b : N, f (a * b * a.1⁻¹ * b.1⁻¹) = (f (b * a * b.1⁻¹ * a.1⁻¹))⁻¹ := fun a b => by
    rw [eq_inv_iff_mul_eq_one, ← (hf.2 _ (cm _ a.2 _ b.2)).1 _ (cm _ b.2 _ a.2), ← o3_one hf]; congr 1; group
  have l : ∀ a a' b : N, f ((a * a').1 * b * (a * a').1⁻¹ * b.1⁻¹) = f (a * b * a.1⁻¹ * b.1⁻¹) * f (a' * b * a'.1⁻¹ * b.1⁻¹) := fun a a' b => by
    rw [Subgroup.coe_mul, s3_l hf (cm _ a.2 _ b.2) (cm _ a'.2 _ b.2), fx _ a.2 _ (cm _ a'.2 _ b.2), mul_comm]
  refine ⟨MonoidHom.mk' (fun a => MonoidHom.mk' (fun b => f (a * b * a.1⁻¹ * b.1⁻¹)) fun b b' => by rw [sy, l, mul_inv, ← sy, ← sy]) fun a a' => MonoidHom.ext (l a a'), fun a b => ⟨rfl, sy a b⟩, fun a b b' h => ?_⟩
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  change f (a * (b.1⁻¹ * b') * a.1⁻¹ * (b.1⁻¹ * b')⁻¹) = 1
  rw [(hf.2 _ (nT.conj_mem _ h _)).1 _ (T.inv_mem h), (hf.2 _ h).2, fx _ a.2 _ h, ← (hf.2 _ h).1 _ (T.inv_mem h), mul_inv_cancel, o3_one hf]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
