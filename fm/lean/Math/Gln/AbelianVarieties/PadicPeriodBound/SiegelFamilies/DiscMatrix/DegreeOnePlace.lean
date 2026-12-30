import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.TaylorSeries

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
variable {K₀ : IntermediateField ℚ ℂ} {n g l q : ℕ} [Fact q.Prime] {Φ : Raw K₀ n g}
  {O : Set ℂ} {A : Subring (Tot Φ Φ.T → ℂ)} {X : Dat A n g Φ.ι} {j : ℂ →+* ℂ_[q]}

def zc' (q : ℕ) [Fact q.Prime] : ℤ_[q] →+* ℂ_[q] := (algebraMap ℚ_[q] ℂ_[q]).comp PadicInt.Coe.ringHom
theorem norm_padicIntEmbedding₄ (a : ℤ_[q]) : ‖zc' q a‖ = ‖a‖ := norm_algebraMap' ℂ_[q] (a : ℚ_[q])
theorem padicIntToComplex_injective : Function.Injective (zc' q) := (algebraMap ℚ_[q] ℂ_[q]).injective.comp Subtype.val_injective
theorem exists_padicIntToComplex_eq {x : ℂ_[q]} (h : x ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) (k : ‖x‖ ≤ 1) : ∃ a, zc' q a = x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨⟨a, by rwa [norm_algebraMap'] at k⟩, rfl⟩
theorem exists_nat_approx_padicIntEmbedding (a : ℤ_[q]) (N : ℕ) : ∃ k : ℕ, ‖zc' q a - k‖ ≤ ((q : ℝ) ^ N)⁻¹ := ⟨a.appr N, by
  rw [← map_natCast (zc' q), ← map_sub, norm_padicIntEmbedding₄, ← _root_.zpow_natCast, ← _root_.zpow_neg, PadicInt.norm_le_pow_iff_mem_span_pow]
  exact PadicInt.appr_spec N a⟩

def ConstantsSubring (X : Dat A n g Φ.ι) : Subring ℂ := (fn X).range.comap (Pi.constRingHom _ ℂ)
def PlaceLevelIdeal (X : Dat A n g Φ.ι) (j : ℂ →+* ℂ_[q]) (N : ℕ) : Ideal X.L := Ideal.span {x' : X.L | ∃ c, ‖j c‖ ≤ ((q : ℝ) ^ N)⁻¹ ∧ x'.1.1 = fun _ => c}
theorem mem_levelIdeal_of_const_norm_le {N x c} (e : fn X x = Pi.constRingHom _ ℂ c) (h : ‖j c‖ ≤ ((q : ℝ) ^ N)⁻¹) : x ∈ PlaceLevelIdeal X j N := Ideal.subset_span ⟨c, h, e⟩
theorem norm_le_of_mem_levelIdeal {B : Type} [NormedCommRing B] [IsUltrametricDist B] (f : X.L →+* B) (h1 : ∀ x, ‖f x‖ ≤ 1) (h2 : ∀ x c, (fn X x = fun _ => c) → ‖f x‖ ≤ ‖j c‖)
    {N x} (hx : x ∈ PlaceLevelIdeal X j N) : ‖f x‖ ≤ (q : ℝ)⁻¹ ^ N := by
  rw [inv_pow]
  refine Submodule.span_induction (p := fun x _ => ‖f x‖ ≤ ((q : ℝ) ^ N)⁻¹) ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun a b _ hb => ?_) hx
  · exact fun x ⟨c, a, b⟩ => (h2 x c b).trans a
  · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  · rw [smul_eq_mul, map_mul]; exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h1 a)).trans hb)

theorem place [IsNoetherianRing X.L] (R : X.Rules) (h1 : ∀ c ∈ ConstantsSubring X, ∃ a, zc' q a = j c)
    (h2 : ∀ N : ℕ, ∀ c ∈ ConstantsSubring X, ‖j c‖ ≤ ((q : ℝ) ^ N)⁻¹ → ∃ s ∈ ConstantsSubring X, ∃ c' ∈ ConstantsSubring X, ‖j s‖ = 1 ∧ s * c = q ^ N * c') :
    ∃ (Λ : Type) (_ : CommRing Λ) (ρ : X.L →+* Λ), ρ.Flat ∧ IsAdicComplete (Ideal.span {(q : Λ)}) Λ ∧
      (∀ N : ℕ, (∀ x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') ∧ ∀ x, (q : Λ) ^ N ∣ ρ x ↔ x ∈ PlaceLevelIdeal X j N) ∧
      ∃ D : Fin n → Derivation ℤ Λ Λ, (∀ ν x, D ν (ρ x) = ρ (dL R ν x)) ∧ ∀ ν μ x, D ν (D μ x) = D μ (D ν x) := by
  have k : ∀ N, ∀ x ∈ PlaceLevelIdeal X j N, ∃ s, s - 1 ∈ PlaceLevelIdeal X j 1 ∧ (q : X.L) ^ N ∣ s * x := fun N x hx => by
    refine Submodule.span_induction (p := fun x _ => ∃ s, s - 1 ∈ PlaceLevelIdeal X j 1 ∧ (q : X.L) ^ N ∣ s * x) ?_ ⟨1, by simp, by simp⟩
      (fun a b _ _ ⟨s, s1, s2⟩ ⟨t, t1, t2⟩ => ⟨s * t, by convert add_mem (Ideal.mul_mem_left _ s t1) s1 using 1; ring,
        by convert (s2.mul_left t).add (t2.mul_left s) using 1; ring⟩)
      (fun a b _ ⟨s, s1, s2⟩ => ⟨s, s1, by convert s2.mul_left a using 1; rw [smul_eq_mul]; ring⟩) hx
    rintro x ⟨c, a, b⟩
    obtain ⟨s, s0, c', ⟨x', e'⟩, s1, s2⟩ := h2 N c ⟨x, b⟩ a
    obtain ⟨u, hu⟩ := h1 s s0
    obtain ⟨s', es⟩ := s0
    obtain ⟨v, hv⟩ := (PadicInt.isUnit_iff.2 (by rw [← norm_padicIntEmbedding₄, hu, s1] : ‖u‖ = 1)).exists_left_inv
    obtain ⟨r, hr⟩ := exists_nat_approx_padicIntEmbedding v 1
    have b' : fn X x = Pi.constRingHom _ ℂ c := b
    refine ⟨r * s', mem_levelIdeal_of_const_norm_le (c := r * s - 1) (by simp only [map_sub, map_mul, map_natCast, map_one, es]) ?_, ?_⟩
    · have : j (r * s - 1) = -(zc' q v - r) * j s := by
        rw [map_sub, map_mul, map_natCast, map_one, ← hu, ← map_one (zc' q), ← hv, map_mul]; ring
      rw [this, norm_mul, s1, norm_neg, mul_one]; exact hr
    · rw [mul_assoc, show s' * x = q ^ N * x' from fn_inj (by rw [map_mul, es, b', ← map_mul, s2]; simp only [map_mul, map_pow, map_natCast, e'])]
      exact (dvd_mul_right _ _).mul_left _
  obtain ⟨Λ, _, ρ, a1, a2, a3, a4, a5⟩ := compl X.L (PlaceLevelIdeal X j 1) q (mem_levelIdeal_of_const_norm_le (c := q) (by simp only [map_natCast]) (by rw [map_natCast, nq, pow_one]))
    fun c hc => by have := k 1 c hc; rwa [pow_one] at this
  have pw : ∀ N, PlaceLevelIdeal X j 1 ^ N ≤ PlaceLevelIdeal X j N := fun N => by
    induction N with
    | zero => rw [(Ideal.eq_top_iff_one _).2 (mem_levelIdeal_of_const_norm_le (N := 0) (c := 1) (by simp only [map_one]) (by simp))]; exact le_top
    | succ N ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [PlaceLevelIdeal, PlaceLevelIdeal, Ideal.span_mul_span', Ideal.span_le]
      rintro _ ⟨x, ⟨c, c1, c2⟩, y, ⟨d, d1, d2⟩, rfl⟩
      refine mem_levelIdeal_of_const_norm_le (c := c * d) (by rw [map_mul, map_mul]; exact congrArg₂ _ c2 d2) ?_
      rw [map_mul, norm_mul, pow_add, mul_inv]
      exact mul_le_mul c1 d1 (norm_nonneg _) (by positivity)
  choose D hD using fun ν => ext_der ρ q a3 _ a4 (dL R ν)
  refine ⟨Λ, inferInstance, ρ, a1, a2, fun N => ⟨a3 N, fun x => ⟨fun h => pw N ((a4 N x).1 h), fun h => ?_⟩⟩, D, hD, fun ν μ x => sub_eq_zero.1
    (add_ext ρ q a3 (AddMonoidHom.mk' (fun x => D ν (D μ x) - D μ (D ν x)) fun a b => by simp only [map_add]; ring) (fun x => ?_) x)⟩
  · obtain ⟨s, s1, s2⟩ := k N x h
    have := map_dvd ρ s2
    rwa [map_pow, map_natCast, map_mul, (a5 s s1).dvd_mul_left] at this
  · simp only [AddMonoidHom.mk'_apply, hD, sub_eq_zero]
    exact congrArg ρ (Subtype.ext (R.com.2.1 ν μ x))

variable {Y : Amb q n g Φ.ι} {Λ : Type} [CommRing Λ] {ρ : X.L →+* Λ} {π : A →+* Y.A} {e : Λ ≃+* Y.X.L}
theorem hat_y (H : Y.Hat X 1 ρ π e) (R : X.Rules) (ν) : e (ρ (yL R ν)) = yL H.ok.rules.1 ν :=
  Subtype.ext ((H.map.1 _).symm.trans (H.map.2.2.2.2.2 ν).2.2)
theorem hat_c (H : Y.Hat X 1 ρ π e) (R : X.Rules) (ν s t) : e (ρ (cL R ν s t)) = cL H.ok.rules.1 ν s t :=
  Subtype.ext ((H.map.1 _).symm.trans (congrFun (congrFun (H.map.2.2.2.2.2 ν).2.1 s) t))
theorem hat_ind (H : Y.Hat X 1 ρ π e) {U : Set Y.X.L} (c : IsClosed U) {x} (h : ∀ N : ℕ, ∃ u, e u ∈ U ∧ (q : Λ) ^ N ∣ x - u) : e x ∈ U := by
  choose u hu v hv using h
  refine c.mem_of_tendsto (b := atTop) (f := fun N => e (u N)) (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_inv_prime_pow_zero₅ (q := q)))) (.of_forall hu)
  rw [norm_sub_rev, ← map_sub, hv, map_mul, map_pow, map_natCast]
  exact (norm_prime_pow_mul₂ N (e (v N)).1).trans_le (mul_le_of_le_one_right (pow_pos qi0 _).le (norm_base_le_one H.ok _))
theorem hat_et (H : Y.Hat X 1 ρ π e) (h : Φ.Fam l) (m : Model Φ Φ.T O id A X) (R : X.Rules) (h1 : ∀ c ∈ ConstantsSubring X, ∃ a, zc' q a = j c)
    (h2 : ∀ N : ℕ, (∀ x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') ∧ ∀ x, (q : Λ) ^ N ∣ ρ x ↔ x ∈ PlaceLevelIdeal X j N) : IsBuiltBySimpleRoots (yL H.ok.rules.1) := fun U c hy hr x => by
  let f := e.toRingHom.comp ρ
  have := L_root m h le_rfl (U.comap f) (fun x a k => hat_ind H c fun N => by
      obtain ⟨u, hu⟩ := h1 a ⟨x, k⟩
      obtain ⟨r, hr⟩ := exists_nat_approx_padicIntEmbedding u N
      refine ⟨r, by rw [map_natCast]; exact natCast_mem U r, ?_⟩
      rw [← map_natCast ρ r, ← map_sub, (h2 N).2]
      exact mem_levelIdeal_of_const_norm_le (c := a - r) (by rw [map_sub, map_sub, map_natCast, map_natCast, k]; rfl) (by rwa [map_sub, map_natCast, ← hu]))
    (fun x i k => by
      rw [show x = yL R i from fn_inj (k.trans (funext fun w => ((m.val w).2.2.1 i).symm))]
      exact show e (ρ (yL R i)) ∈ U from (hat_y H R i).symm ▸ hy i)
    fun θ Q hQ z u => hr (f θ) (Q.map f) (fun i => by rw [Polynomial.coeff_map]; exact hQ i) (by simp [z])
      (by rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact u.map f)
  obtain ⟨x, rfl⟩ := e.surjective x
  exact hat_ind H c fun N => ((h2 N).1 x).elim fun x' k => ⟨ρ x', this x', k⟩

end MumfordTateTateForms.LG.LevelRing.S
