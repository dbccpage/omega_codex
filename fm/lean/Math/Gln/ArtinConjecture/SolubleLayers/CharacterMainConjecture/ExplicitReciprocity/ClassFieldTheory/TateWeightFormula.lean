import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ReciprocityMap
noncomputable section
open Filter Topology ClassFieldsTheory.LA
open PadicHodge (Γ Qp)
namespace ArtinSoluble.C.Rec
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]

namespace ClassFieldTheory₂
variable (K) in
def embeddingOfGalois (s : Γ p) : K →ₐ[ℚ_[p]] Qp p := s.toAlgHom.comp K.val

omit [FiniteDimensional ℚ_[p] K] in
theorem embeddingOfGalois_surjective : Function.Surjective (embeddingOfGalois K) := fun τ => (ext_hom τ).imp fun _ => AlgHom.ext

omit [FiniteDimensional ℚ_[p] K] in
theorem norm_algHom_padicAlgCl (τ : K →ₐ[ℚ_[p]] Qp p) (a : K) : ‖τ a‖ = ‖a‖ := by
  obtain ⟨s, rfl⟩ := embeddingOfGalois_surjective τ
  exact norm_gal s a

def toEmb : (K →ₐ[ℚ_[p]] Qp p) ≃ Emb p K := .ofBijective (IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]).comp
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => AlgHom.ext fun a =>
    (algebraMap (Qp p) ℂ_[p]).injective (DFunLike.congr_fun h a), by simp⟩)

def algebraicCharacterUnits (k : Emb p K → ℤ) : Kˣ →ₜ* (Qp p)ˣ :=
  ⟨.mk' (fun a => ∏ τ : K →ₐ[ℚ_[p]] Qp p, Units.map (τ : K →* Qp p) a ^ k (toEmb τ)) (by simp [mul_zpow, Finset.prod_mul_distrib]),
    continuous_finset_prod _ fun τ _ => (Continuous.units_map _ τ.toLinearMap.continuous_of_finiteDimensional).zpow _⟩

theorem algebraicCharacterUnits_val (k : Emb p K → ℤ) (a : Kˣ) : (algebraicCharacterUnits k a : Qp p) = ∏ τ : K →ₐ[ℚ_[p]] Qp p, τ a ^ k (toEmb τ) :=
  (Units.coe_prod _ _).trans (by simp)

theorem coe_algebraicCharacterUnits (k : Emb p K → ℤ) (a : Kˣ) : algebraMap (Qp p) ℂ_[p] (algebraicCharacterUnits k a) = algChar k (a : K) := by
  rw [algebraicCharacterUnits_val, map_prod]; exact Fintype.prod_equiv toEmb _ _ fun τ => map_zpow₀ _ _ _

theorem plog_algQ_eq_sum_weights (k : Emb p K → ℤ) {a : Kˣ} (h : ‖(a : K)‖ = 1) :
    ‖(algebraicCharacterUnits k a : Qp p)‖ = 1 ∧ padicLogarithm (algebraicCharacterUnits k a : Qp p) = ∑ τ, k (toEmb τ) * padicLogarithm (τ a) := by
  classical
  rw [algebraicCharacterUnits_val]
  induction (Finset.univ : Finset (K →ₐ[ℚ_[p]] Qp p)) using Finset.induction with
  | empty => simp
  | insert τ s hτ ih =>
    have n := (norm_algHom_padicAlgCl τ _).trans h
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ, P.padicLogarithm_mul₂ (by simp [n]) ih.1, P.padicLogarithm_zpow n, norm_mul, ih.1, ih.2]; simp [n]

omit [FiniteDimensional ℚ_[p] K] in
theorem ev_norm : ∀ᶠ a : Kˣ in 𝓝 1, ‖(a : K)‖ = 1 :=
  (((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).preimage Units.continuous_val).eventually_mem (by simp)).mono
    fun _ => mem_sphere_zero_iff_norm.1

omit [FiniteDimensional ℚ_[p] K] in
theorem ev_units {Q : Kˣ → Prop} : (∀ᶠ a in 𝓝 1, Q a) ↔ ∃ r > 0, ∀ a : Kˣ, ‖(a.1 : Qp p) - 1‖ < r → Q a := by
  rw [Units.isEmbedding_val₀.nhds_eq_comap, (Metric.nhds_basis_ball.comap _).eventually_iff]
  simp only [Set.mem_preimage, mem_ball_iff_norm]; rfl
end ClassFieldTheory₂

namespace Model
open ClassFieldTheory₂ Classical
variable (X : Model K)

theorem exists_logs : ∃ (L : (K →ₐ[ℚ_[p]] Qp p) → Γ p → Qp p) (ψ : K.fixingSubgroup →ₜ* Kˣ),
    (∀ τ (g : K.fixingSubgroup), L τ g = padicLogarithm (τ (ψ g))) ∧ (∀ g, ‖(ψ g : K)‖ = 1) ∧ (∀ g (a : Kˣ), (g, a) ∈ X.R → ‖(a : K)‖ = 1 → ψ g = a) ∧
    (∀ τ, P.IsHom K.fixingSubgroup (L τ)) ∧ ∀ τ s, P.HasWt (L τ) s (if embeddingOfGalois K s = τ then 1 else 0) := by
  obtain ⟨f, ψ, e, n, h, wt⟩ := X.exists_lt
  have n' (τ : K →ₐ[ℚ_[p]] Qp p) (g) := (norm_algHom_padicAlgCl τ _).trans (n g)
  refine ⟨fun τ g => padicLogarithm (τ (f g)), ψ, by simp [e], n, h, fun τ => ⟨fun a ha b hb => ?_, ?_⟩, embeddingOfGalois_surjective.forall.2 fun t s => ?_⟩
  · lift a to K.fixingSubgroup using ha; lift b to K.fixingSubgroup using hb
    simp only [← Subgroup.coe_mul, e, map_mul, Units.val_mul, P.padicLogarithm_mul₂ (n' _ _) (n' _ _)]
  · exact continuousOn_iff_continuous_restrict.2 ((continuous_iff_continuousAt.2 fun g => (P.continuousAt_padicLogarithm (n' τ g)).comp (f := fun g => τ (ψ g))
      (τ.toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val.comp (map_continuous ψ))).continuousAt).congr
      fun g => congrArg (fun a => padicLogarithm (τ a)) (e g).symm)
  · have := ((wt (t⁻¹ * s)).gal t).congr (l' := fun g => padicLogarithm (embeddingOfGalois K t (f g)))
      ((ev_open K.fixingSubgroup_isOpen).mono fun g hg => (P.padicLogarithm_galois ((congrArg norm (e ⟨g, hg⟩)).trans (n _)) t).symm)
    have k : t⁻¹ * s ∈ K.fixingSubgroup ↔ embeddingOfGalois K s = embeddingOfGalois K t :=
      ⟨fun h => AlgHom.ext fun a => t.symm_apply_eq.1 (h a), fun h a => t.symm_apply_eq.2 (DFunLike.congr_fun h a)⟩
    simpa only [mul_inv_cancel_left, k, apply_ite t, map_one, map_zero] using this

theorem hasWt_of_eventually {l : Γ p → Qp p} (hl : P.IsHom K.fixingSubgroup l) {c : (K →ₐ[ℚ_[p]] Qp p) → Qp p}
    (h : ∀ᶠ a : Kˣ in 𝓝 1, ∀ g, (g, a) ∈ X.R → l g = ∑ τ, c τ * padicLogarithm (τ a)) : (∀ s, P.HasWt l s (c (embeddingOfGalois K s))) ∧
    ∀ g (a : Kˣ), (g, a) ∈ X.R → ‖(a : K)‖ = 1 → l g = ∑ τ, c τ * padicLogarithm (τ a) := by
  have all (g) (a : Kˣ) (m : (g, a) ∈ X.R) (n : ‖(a : K)‖ = 1) : l g = ∑ τ, c τ * padicLogarithm (τ a) := by
    have i := (AddMonoidHomClass.isometry_of_norm _ (norm_emb (Rec.emb K 1))).isEmbedding.comp Units.isEmbedding_val₀
    have t : Tendsto (fun k : ℕ => a ^ k.factorial) atTop (𝓝 1) := i.tendsto_nhds_iff.2 (by
      simpa [Function.comp_def] using tendsto_pow_factorial ((norm_emb (Rec.emb K 1) _).trans n))
    obtain ⟨k, hk⟩ := (t.eventually h).exists
    have e : l ↑(g ^ k.factorial) = k.factorial • l g :=
      (MonoidHom.mk' (fun g : K.fixingSubgroup => Multiplicative.ofAdd (l g)) fun a b => hl.1 a a.2 b b.2).map_pow g _
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero) ?_
    rw [← nsmul_eq_mul, ← e, hk (g ^ k.factorial) (pow_mem m _), Finset.mul_sum]
    simp [P.plog_pow ((norm_algHom_padicAlgCl _ _).trans n), mul_left_comm]
  refine ⟨fun s => ?_, all⟩
  obtain ⟨L, ψ, e, -, hψ, hL, wt⟩ := X.exists_logs
  have : P.IsHom K.fixingSubgroup fun g => l g - ∑ τ, c τ * L τ g := ⟨fun a ha b hb => by
    simp only [hl.1 a ha b hb, (hL _).1 a ha b hb, mul_add, Finset.sum_add_distrib]; ring,
    hl.2.sub (continuousOn_finset_sum _ fun τ _ => continuousOn_const.mul (hL τ).2)⟩
  simpa using (this.hasWt_unram (s := s) K.fixingSubgroup_isOpen fun g hg d => by
    lift g to K.fixingSubgroup using hg
    obtain ⟨a, n, m⟩ := X.deg_iff.1 d
    simp only [e, all g a m n, hψ g a m n, sub_self]).add (P.HasWt.sum .univ fun τ => (wt τ s).const_mul (c τ))

theorem tate_weight_formula {μ : Γ p → (Qp p)ˣ} (h : P.IsChar K.fixingSubgroup μ) : ∃ c : (K →ₐ[ℚ_[p]] Qp p) → Qp p,
    (∀ s, P.wt μ s = c (embeddingOfGalois K s)) ∧ ∀ g (a : Kˣ), (g, a) ∈ X.R → ‖(a : K)‖ = 1 → padicLogarithm (μ g : Qp p) = ∑ τ, c τ * padicLogarithm (τ a) := by
  obtain ⟨r, hr⟩ := X.exists_hom (P.PadicPeriodWeights.hom h)
  replace hr : ∀ g a, (g, a) ∈ X.R → r a = μ g := hr
  have o := K.fixingSubgroup_isOpen
  have ch : Ch K.fixingSubgroup fun g => μ g := ⟨congrArg Units.val (map_one (P.PadicPeriodWeights.hom h)), fun a ha b hb => by simp [h.1 a ha b hb], h.2⟩
  obtain ⟨c, ρ, ρ0, ρ1, H⟩ := log_lin ((Units.coeHom _).comp r.toMonoidHom)
    (fun ε h0 => ev_units.1 (by simpa [dist_eq_norm] using Metric.tendsto_nhds.1 ((Units.continuous_val.comp (map_continuous r)).tendsto 1) ε h0))
    fun a _ => let ⟨g, m⟩ := X.surj a; (ch.fix o).mono fun s hs => by simpa [hr g a m] using hs g g.2
  refine ⟨c, (X.hasWt_of_eventually (P.PadicPeriodWeights.isHom_log h o) (c := c) (ev_units.2 ⟨ρ, ρ0, fun a n g m => (algebraMap (Qp p) ℂ_[p]).injective ?_⟩)).imp_left fun h s => (h s).wt_eq⟩
  rw [P.logOf, ← hr g a m, map_sum]
  refine (P.toCp_padicLog_eq_lg (H a n).1).trans ((H a n).2.trans (Finset.sum_congr rfl fun τ _ => ?_))
  rw [map_mul]
  exact congrArg _ (P.toCp_padicLog_eq_lg ((norm_padicComplexEmbedding_sub_one _).trans_lt (by rw [← map_one τ, ← map_sub, norm_algHom_padicAlgCl]; exact n.trans_le ρ1))).symm

theorem eventually_eq_algebraicCharacterUnits_iff {μ : Γ p → (Qp p)ˣ} (h : P.IsChar K.fixingSubgroup μ) {r : Kˣ →ₜ* (Qp p)ˣ} (hr : ∀ g a, (g, a) ∈ X.R → r a = μ g)
    {k : Emb p K → ℤ} : (∀ᶠ a in 𝓝 1, r a = algebraicCharacterUnits k a) ↔ ∀ s, P.wt μ s = k (Rec.emb K s) := by
  have o := K.fixingSubgroup_isOpen
  refine ⟨fun H s => ((X.hasWt_of_eventually (P.PadicPeriodWeights.isHom_log h o) (c := fun τ => k (toEmb τ)) ?_).1 s).wt_eq, fun H => ?_⟩
  · filter_upwards [H, ev_norm] with a e n g m
    rw [P.logOf, ← hr g a m, e, (plog_algQ_eq_sum_weights k n).2]
  obtain ⟨c, h1, h2⟩ := X.tate_weight_formula h
  obtain rfl : c = fun τ => (k (toEmb τ) : Qp p) := funext (embeddingOfGalois_surjective.forall.2 fun s => (h1 s).symm.trans (H s))
  filter_upwards [ev_norm, Metric.tendsto_nhds.1 ((Units.continuous_val.comp ((map_continuous r).div' (map_continuous (algebraicCharacterUnits k)))).tendsto 1) _
    (P.Log.norm_p_pos (p := p))] with a n near
  obtain ⟨g, m⟩ := X.surj a
  refine Units.ext (eq_of_div_eq_one (P.eq_one_of_padicLog_eq_zero (by simpa [dist_eq_norm] using near) ?_))
  rw [hr g a m, P.padicLogarithm_div (P.PadicPeriodWeights.norm_eq h o g.2) (plog_algQ_eq_sum_weights k n).1, h2 g a m n, (plog_algQ_eq_sum_weights k n).2, sub_self]

end Model
end ArtinSoluble.C.Rec
