import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix TensorProduct

section BaseChange

variable {R L M : Type*} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M]
  [Module.Finite R M] {n : ℕ} {u : M →ₗ[R] Fin n → R} {w : (Fin n → R) →ₗ[R] M} {s : R}

private theorem mul_trace_baseChange (h : ∀ v, w (u v) = s • v) (f : Module.End R M) :
    algebraMap R L s * LinearMap.trace L _ (f.baseChange L) =
      algebraMap R L (LinearMap.toMatrix' (u ∘ₗ f ∘ₗ w)).trace := by
  have : (f ∘ₗ w) ∘ₗ u = s • f := by ext; simp [h]
  rw [← Matrix.trace_toLin'_eq, toLin'_toMatrix', ← LinearMap.trace_baseChange, LinearMap.baseChange_comp,
    LinearMap.trace_comp_comm', ← LinearMap.baseChange_comp, this, LinearMap.baseChange_smul,
    ← algebraMap_smul L s, map_smul, smul_eq_mul]

private theorem pow_mul_det_baseChange [IsDomain R] [IsFractionRing R L] (hn : Module.finrank R M = n)
    (h : ∀ v, w (u v) = s • v) (f : Module.End R M) :
    algebraMap R L s ^ n * LinearMap.det (f.baseChange L) =
      algebraMap R L (LinearMap.toMatrix' (u ∘ₗ f ∘ₗ w)).det := by
  have : (f ∘ₗ w) ∘ₗ u = s • f := by ext; simp [h]
  have hM : Module.finrank L (L ⊗[R] M) = n := (isBaseChange R M L).finrank_eq.trans hn
  let b := Module.finBasisOfFinrankEq L _ hM
  let c := (Pi.basisFun R (Fin n)).baseChange L
  rw [LinearMap.det_toMatrix', ← LinearMap.det_baseChange, LinearMap.baseChange_comp,
    ← LinearMap.det_toMatrix c, LinearMap.toMatrix_comp c b c, det_mul_comm, ← LinearMap.toMatrix_comp,
    LinearMap.det_toMatrix, ← LinearMap.baseChange_comp, this, LinearMap.baseChange_smul,
    ← algebraMap_smul L s, LinearMap.det_smul, hM]

end BaseChange

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] (K : Crowell p T)

private theorem exists_algebraMap_eq {t : FractionRing (Iwasawa p T)} (n : ℕ)
    (h : ∀ s, K.Frame s → ∃ a : Iwasawa p T, algebraMap _ _ s ^ n * t = algebraMap _ _ a) :
    ∃ a : Iwasawa p T, algebraMap _ _ a = t := by
  have := K.isFree
  refine IsFractionRing.isInteger_of_isUnit_den (by_contra fun hu => ?_)
  obtain ⟨π, hπ, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu (nonZeroDivisors.coe_ne_zero _)
  have := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ.prime
  obtain ⟨s, hs, ⟨D⟩⟩ := K.exists_frame (.span {π}) fun hle => by
    have h₁ := (Ideal.height_mono hle).trans (Ideal.height_span_singleton_le_one hπ.not_isUnit)
    rw [K.isBasis.height_augmentationIdeal, Nat.card_fin, Nat.cast_le_one] at h₁
    exact absurd (K.four_le.trans h₁) (by decide)
  obtain ⟨a, ha⟩ := h s D
  refine hs (Ideal.mem_span_singleton.2 (hπ.prime.dvd_of_dvd_pow (n := n) (hd.trans ?_)))
  refine (IsFractionRing.num_den_reduced _ t).symm.dvd_of_dvd_mul_right
    ⟨a, IsFractionRing.injective _ (FractionRing (Iwasawa p T)) ?_⟩
  rw [map_mul, map_mul, map_pow, ← ha, ← IsFractionRing.num_mul_den_eq_num_iff_eq.2 rfl]
  ring

private theorem exists_trace : ∃ t : Module.End (Iwasawa p T) K.module →ₗ[Iwasawa p T] Iwasawa p T,
    ∀ f, HasTrace f (t f) := by
  have := K.isFree
  have hi := IsFractionRing.injective (Iwasawa p T) (FractionRing (Iwasawa p T))
  choose t ht using fun f => K.exists_algebraMap_eq 1 fun s D =>
    ⟨_, (pow_one (algebraMap _ (FractionRing (Iwasawa p T)) s)).symm ▸ mul_trace_baseChange D.ofFree_toFree f⟩
  refine ⟨⟨⟨t, fun f g => hi ?_⟩, fun a f => hi ?_⟩, fun f => (ht f).symm⟩
  · simp only [ht, map_add, LinearMap.baseChange_add]
  · simp only [ht, smul_eq_mul, map_mul, LinearMap.baseChange_smul, RingHom.id_apply]
    rw [← algebraMap_smul (FractionRing (Iwasawa p T)) a, map_smul, smul_eq_mul]

private theorem exists_det : ∃ d : Module.End (Iwasawa p T) K.module →* Iwasawa p T,
    ∀ f, algebraMap _ _ (d f) = LinearMap.det (f.baseChange (FractionRing (Iwasawa p T))) := by
  have := K.isFree
  have hi := IsFractionRing.injective (Iwasawa p T) (FractionRing (Iwasawa p T))
  choose d hd using fun f => K.exists_algebraMap_eq _ fun s D =>
    ⟨_, pow_mul_det_baseChange K.finrank_module D.ofFree_toFree f⟩
  refine ⟨⟨⟨d, hi ?_⟩, fun f g => hi ?_⟩, hd⟩
  · simp only [hd, map_one, LinearMap.baseChange_one]
  · simp only [hd, map_mul, LinearMap.baseChange_mul]

def trace : Module.End (Iwasawa p T) K.module →ₗ[Iwasawa p T] Iwasawa p T := K.exists_trace.choose

def det : Module.End (Iwasawa p T) K.module →* Iwasawa p T := K.exists_det.choose

theorem hasTrace_trace (f : Module.End (Iwasawa p T) K.module) : HasTrace f (K.trace f) :=
  K.exists_trace.choose_spec f

theorem hasTrace_iff {f : Module.End (Iwasawa p T) K.module} {t : Iwasawa p T} :
    HasTrace f t ↔ K.trace f = t := by
  rw [HasTrace, K.hasTrace_trace f, (IsFractionRing.injective _ _).eq_iff]

theorem algebraMap_det (f : Module.End (Iwasawa p T) K.module) :
    algebraMap _ (FractionRing (Iwasawa p T)) (K.det f) =
      LinearMap.det (f.baseChange (FractionRing (Iwasawa p T))) :=
  K.exists_det.choose_spec f

variable {K} in
theorem Frame.mul_trace {s : Iwasawa p T} (F : K.Frame s) (f : Module.End (Iwasawa p T) K.module) :
    s * K.trace f = (LinearMap.toMatrix' (F.toFree ∘ₗ f ∘ₗ F.ofFree)).trace := by
  have := K.isFree
  apply IsFractionRing.injective _ (FractionRing (Iwasawa p T))
  rw [map_mul, ← K.hasTrace_trace f, mul_trace_baseChange F.ofFree_toFree]

variable {K} in
theorem Frame.pow_mul_det {s : Iwasawa p T} (F : K.Frame s) (f : Module.End (Iwasawa p T) K.module) :
    s ^ (K.rank - 2) * K.det f = (LinearMap.toMatrix' (F.toFree ∘ₗ f ∘ₗ F.ofFree)).det := by
  have := K.isFree
  apply IsFractionRing.injective _ (FractionRing (Iwasawa p T))
  rw [map_mul, map_pow, algebraMap_det, pow_mul_det_baseChange K.finrank_module F.ofFree_toFree]

theorem trace_smulRight (l : Module.Dual (Iwasawa p T) K.module) (v : K.module) :
    K.trace (l.smulRight v) = l v := by
  have := K.isFree
  obtain ⟨s, hs, ⟨D⟩⟩ := K.exists_frame_ne_zero
  have h : D.toFree ∘ₗ l.smulRight v ∘ₗ D.ofFree = (l ∘ₗ D.ofFree).smulRight (D.toFree v) :=
    LinearMap.ext fun _ => D.toFree.map_smul ..
  apply mul_left_cancel₀ hs
  rw [D.mul_trace, ← Matrix.trace_toLin'_eq, toLin'_toMatrix', h]
  simp [D.ofFree_toFree]

theorem eq_zero_of_trace_mul {f : Module.End (Iwasawa p T) K.module} (h : ∀ g, K.trace (f * g) = 0) :
    f = 0 := by
  refine LinearMap.ext fun v => (Module.bijective_dual_eval (Iwasawa p T) _).1 (LinearMap.ext fun l => ?_)
  have : f * l.smulRight v = l.smulRight (f v) := LinearMap.ext fun _ => f.map_smul ..
  simpa [this, trace_smulRight] using h (l.smulRight v)

theorem det_smul (a : Iwasawa p T) (f : Module.End (Iwasawa p T) K.module) :
    K.det (a • f) = a ^ (K.rank - 2) * K.det f := by
  have := K.isFree
  obtain ⟨s, hs, ⟨D⟩⟩ := K.exists_frame_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (K.rank - 2) hs)
  rw [mul_left_comm, D.pow_mul_det, D.pow_mul_det, LinearMap.smul_comp, LinearMap.comp_smul, map_smul,
    Matrix.det_smul, Fintype.card_fin]

end MainClauses.AnabelianReciprocity.Tower.Crowell
