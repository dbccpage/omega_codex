import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.KummerCharacters.Conjugation

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Multiplicative ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V W : ValuationSubring F} {x : F} {γ : RingAut F} {g : RingAut k}
section
variable {a b c d e a' b' c' d' e' : k}
variable (γ x b b' d d') in
def xeR : Prop := ∃ C : k, C ≠ 0 ∧ γ ((x - algebraMap k F d) / (x - algebraMap k F b)) = algebraMap k F C * ((x - algebraMap k F d') / (x - algebraMap k F b'))
theorem og_inv₂ (o : Og γ g) : Og γ⁻¹ (g⁻¹ : RingAut k) := fun c => γ.symm_apply_eq.2 (by rw [o]; exact congrArg _ (g.apply_symm_apply c).symm)
theorem xeR.symm (o : Og γ g) : xeR x γ b d b' d' → xeR x γ⁻¹ b' d' b d := fun ⟨C, n, h⟩ => ⟨g.symm C⁻¹, by simpa using n, γ.symm_apply_eq.2 (by
  rw [map_mul, o, h, g.apply_symm_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul])⟩
theorem xeR.pl (m : ∀ z, γ z ∈ W ↔ z ∈ V) (v : ∀ c, algebraMap k F c ∈ V) (w : ∀ c, algebraMap k F c ∈ W) (n : d ≠ e) (l : V.valuation (x - algebraMap k F d) < 1)
    (hx : x ≠ algebraMap k F e') : xeR x γ e d e' d' → W.valuation (x - algebraMap k F d') < 1 ∧ d' ≠ e' := fun ⟨C, z, h⟩ => by
  have u : V.valuation (x - algebraMap k F e) = 1 := by
    have := valuation_algebraMap_eq_one_of_mem v (sub_ne_zero.2 n)
    rw [show x - algebraMap k F e = algebraMap k F (d - e) + (x - algebraMap k F d) by rw [map_sub]; ring, Valuation.map_add_eq_of_lt_left, this]
    rwa [this]
  have := (valuation_ringAut_lt_one_iff γ m ((x - algebraMap k F d) / (x - algebraMap k F e))).2 (by rwa [map_div₀, u, div_one])
  rw [h, map_mul, valuation_algebraMap_eq_one_of_mem w z, one_mul, map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa [sub_eq_zero] using hx))] at this
  refine ⟨this.trans_le ?_, fun e => (e ▸ this).false⟩
  rw [← Valuation.map_sub_eq_of_lt_left _ this, W.valuation_le_one_iff]
  simpa using w (d' - e')
variable (hx : ∀ c, x ≠ algebraMap k F c)
include hx
theorem xeR.rfl : xeR x γ b b b' b' := ⟨1, one_ne_zero, by simp [sub_ne_zero.2 (hx _)]⟩
theorem xeR.div : xeR x γ b d b' d' → xeR x γ b e b' e' → xeR x γ e d e' d' := fun ⟨C, n, h⟩ ⟨D, m, l⟩ => ⟨C / D, div_ne_zero n m, by
  have z := fun c => sub_ne_zero.2 (hx c)
  have : algebraMap k F D ≠ 0 := by simpa using m
  rw [← div_div_div_cancel_right₀ (z b), map_div₀, h, l, map_div₀]
  field_simp [z b', z e']⟩
theorem exists_crossRatio_sub_eq_const_mul_div (h : a ≠ b) (i : c ≠ a) (j : c ≠ b) (l : d ≠ b) : ∃ C : k, C ≠ 0 ∧ xr (algebraMap k F a) (algebraMap k F b) (algebraMap k F c) x - algebraMap k F (xr a b c d) =
    algebraMap k F C * ((x - algebraMap k F d) / (x - algebraMap k F b)) := by
  rw [← sub_ne_zero] at h i j l
  refine ⟨(c - b) * (a - b) / ((c - a) * (d - b)), by simp [*], ?_⟩
  have z := sub_ne_zero.2 (hx b)
  rw [← map_ne_zero (algebraMap k F), map_sub] at i l
  simp only [xr, map_div₀, map_mul, map_sub]
  field_simp
  ring
theorem xeR.of (o : Og γ g) (h : a ≠ b) (i : c ≠ a) (j : c ≠ b) (l : d ≠ b) (h' : a' ≠ b') (i' : c' ≠ a') (j' : c' ≠ b') (l' : d' ≠ b')
    (t : γ (xr (algebraMap k F a) (algebraMap k F b) (algebraMap k F c) x) = xr (algebraMap k F a') (algebraMap k F b') (algebraMap k F c') x)
    (s : g (xr a b c d) = xr a' b' c' d') : xeR x γ b d b' d' := by
  obtain ⟨C, n, e⟩ := exists_crossRatio_sub_eq_const_mul_div hx h i j l
  obtain ⟨D, m, f⟩ := exists_crossRatio_sub_eq_const_mul_div hx h' i' j' l'
  have q : g C ≠ 0 := by simpa using n
  refine ⟨D / g C, div_ne_zero m q, mul_left_cancel₀ ((map_ne_zero (algebraMap k F)).2 q) ?_⟩
  rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ q, ← f, ← o, ← map_mul, ← e, map_sub, t, o, s]
theorem xeR.mem (o : Og γ g) (n : d ≠ b) : xeR x γ b d b' d' → ∀ z ∈ k⟮x⟯, γ z ∈ k⟮x⟯ := fun ⟨C, _, h⟩ z m => by
  have q : ∀ c, γ (algebraMap k F c) ∈ k⟮x⟯ := fun c => o c ▸ k⟮x⟯.algebraMap_mem _
  have y := mem_adjoin_simple_self k x
  have t : γ ((x - algebraMap k F d) / (x - algebraMap k F b)) ∈ k⟮x⟯ :=
    h ▸ mul_mem (k⟮x⟯.algebraMap_mem _) (div_mem (sub_mem y (k⟮x⟯.algebraMap_mem _)) (sub_mem y (k⟮x⟯.algebraMap_mem _)))
  have : x = algebraMap k F b + algebraMap k F (d - b) / (1 - (x - algebraMap k F d) / (x - algebraMap k F b)) := by
    have := sub_ne_zero.2 (hx b)
    have : algebraMap k F d - algebraMap k F b ≠ 0 := by simpa [sub_eq_zero] using n
    rw [one_sub_div ‹_›, map_sub, sub_sub_sub_cancel_left]; field_simp; ring
  have y : γ x ∈ k⟮x⟯ := by
    rw [congrArg γ this, map_add, map_div₀, map_sub γ 1, map_one]
    exact add_mem (q _) (div_mem (q _) (sub_mem (one_mem _) t))
  induction m using adjoin_induction with
  | mem z m => exact m ▸ y
  | algebraMap c => exact q c
  | add _ _ _ _ u v => exact map_add γ _ _ ▸ add_mem u v
  | mul _ _ _ _ u v => exact map_mul γ _ _ ▸ mul_mem u v
  | inv _ _ u => exact map_inv₀ γ _ ▸ inv_mem u
end
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {M : IntermediateField k F} {h : Ge M →* P}
theorem mem_inertia_groups_iff {H : Set P} : H ∈ CuspidalInertiaGroups S ↔ H = {1} ∨ ∃ a : Cusp₂ S, H = Set.range a.1 := or_congr_right
  ⟨fun ⟨i, q, e⟩ => ⟨⟨_, i, q, fun _ => rfl⟩, e⟩, fun ⟨⟨_, i, q, f⟩, e⟩ => ⟨i, q, e.trans (congrArg Set.range (funext f))⟩⟩
theorem kummerCharacter_isCuspCharacter (H : LayerProperties S ⊤) {a b c : Cusp₂ S} (i : SameCuspClass ⊤ c a) (j : ¬ SameCuspClass ⊤ a b) (t) : ps ⊤ a b (c.1 t) = t := by
  obtain ⟨n, -, u, v⟩ := H.cusp c
  obtain rfl : n = 0 := by
    by_contra z
    exact (PadicInt.prime_p (p := p)).not_isUnit (isUnit_of_dvd_one ((dvd_pow_self _ z).trans ((u 1).1 trivial)))
  simpa [dv, i, mt i.symm.trans j] using v _ _ t (H.ps a b)
variable [IsAlgClosed k] [Algebra.IsAlgebraic M F]
omit [TopologicalSpace P] in
theorem iv_eq_image_of_conj (m : ∀ z, γ z ∈ M ↔ z ∈ M) (e : ∀ z, γ z ∈ W ↔ z ∈ V) {φ : P → P} (f : ∀ s s' : Ge M, (∀ z, s'.1 (γ z) = γ (s.1 z)) → h s' = φ (h s)) :
    InertiaImage h W = φ '' InertiaImage h V := by
  obtain ⟨c, -, a⟩ := exists_continuous_conj_geometric γ m
  obtain ⟨c', -, b⟩ := exists_continuous_conj_geometric γ.symm fun z => by rw [← m, γ.apply_symm_apply]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, l, rfl⟩
    have : ∀ z, s.1 (γ z) = γ ((c' s).1 z) := fun z => γ.symm_apply_eq.1 (by rw [← b, γ.symm_apply_apply])
    exact ⟨_, ⟨_, (inertial_conj_iff γ e this).1 l, rfl⟩, (f _ _ this).symm⟩
  · rintro _ ⟨_, ⟨s, l, rfl⟩, rfl⟩
    exact ⟨_, (inertial_conj_iff γ e (a s)).2 l, f _ _ (a s)⟩
theorem exists_cusp_inertiaImage_eq_range [IsGalois M F] {C} {v : Cusp₂ S → k} (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) (ch : IsLayerCoordinate h ⊤ x v) (hx : ∀ c, x ≠ algebraMap k F c) (w : IsPlaceTrivialOnConstants k W) {d}
    (l : W.valuation (x - algebraMap k F (v d)) < 1) : ∃ a : Cusp₂ S, SameCuspClass ⊤ a d ∧ InertiaImage h W = Set.range a.1 := by
  obtain ⟨V, u, e⟩ := mc.2.2.2.2.2.le (mem_inertia_groups_iff.2 (.inr ⟨d, rfl⟩))
  obtain ⟨σ, t⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M) V W (SetLike.ext fun z => mem_valuationSubring_iff_of_same_value (pl_iff_ne_top_and_algebraMap_mem.1 u).2 (pl_iff_ne_top_and_algebraMap_mem.1 w).2 (ch.2.2 V d u e.symm) l (hx _) (ch.1 z.2))
  refine ⟨h ⟨σ, algEquiv_mem_geometric σ⟩ • d, ⟨_, trivial, rfl⟩, ?_⟩
  rw [iv_eq_image_of_conj (γ := σ.toRingEquiv) (φ := fun y => h ⟨σ, algEquiv_mem_geometric σ⟩ * y * (h ⟨σ, algEquiv_mem_geometric σ⟩)⁻¹) (fun z => ⟨fun m => ?_, fun m => ?_⟩) t fun s s' q => ?_,
    show InertiaImage h V = _ from e.symm, ← Set.range_comp]
  · rfl
  · exact (σ.injective (σ.commutes ⟨_, m⟩) : σ z = z) ▸ m
  · exact (σ.commutes ⟨_, m⟩ : σ z = z).symm ▸ m
  · rw [eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul]
    exact congrArg h (Subtype.ext (AlgEquiv.ext q))
end ProPGrothendieck.AbsoluteGenusZero
