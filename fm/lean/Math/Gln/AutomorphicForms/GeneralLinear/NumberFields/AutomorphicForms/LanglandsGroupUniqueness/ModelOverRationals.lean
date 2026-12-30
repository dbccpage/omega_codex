import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverNumberField
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

open Filter Topology Matrix Function NumberField IsDedekindDomain
open GaussianFoundations.Motives (GalQ Qbar)
open ModelCorollaries.Statement (Rep)
open GaussianFoundations LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Unique.UniquenessHypothesesOverRat
open UniquenessHypothesesOverField

theorem one_place {p : Nat.Primes} {v w : HeightOneSpectrum (𝓞 ℚ)} (a : v ∈ Maass.Legs.primesAbove ℚ p) (b : w ∈ Maass.Legs.primesAbove ℚ p) : v = w := by
  rw [Maass.Legs.mem_primesAbove, ← Ideal.span_singleton_le_iff_mem] at a b
  have q : Prime ((p : ℕ) : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast]
    exact Nat.prime_iff_prime_int.1 p.2
  have m := ((Ideal.span_singleton_prime q.ne_zero).2 q).isMaximal (by simpa using q.ne_zero)
  exact HeightOneSpectrum.ext ((m.eq_of_le v.isPrime.ne_top a).symm.trans (m.eq_of_le w.isPrime.ne_top b))

theorem real_comp (Z : Flow) (t : ℝ) : Z.real t ∈ connectedComponent (1 : Z) :=
  (isConnected_range Z.continuous_real).subset_connectedComponent ⟨0, Z.real_zero⟩ ⟨t, rfl⟩

theorem gal (M : Model) : ∃ γ, M.IsGal γ := by
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite M.N M.equipped
  obtain ⟨γ, s, k, f⟩ := FiniteCoverTheory.Main.components M.equipped M.absolute hι
  have e (z) : γ (M.Z.phase z) = γ z := by rw [Flow.phase_apply, map_mul, (k _).2 (real_comp _ _), one_mul]
  refine ⟨γ.comp (incl _), ⟨fun σ => ?_, ?_⟩, fun U u => ?_⟩
  · obtain ⟨z, rfl⟩ := s σ
    exact ⟨⟨_, M.Z.pos_phase z⟩, e z⟩
  · have c : Continuous fun z => (⟨_, M.Z.pos_phase z⟩ : M.Z.ker) := M.Z.continuous_phase.subtype_mk _
    convert (isConnected_connectedComponent (x := (1 : M.Z))).image _ c.continuousOn
    ext x
    refine ⟨fun h => ⟨x, (k _).1 h, Subtype.ext (phase_ker x.2)⟩, ?_⟩
    rintro ⟨z, h, rfl⟩
    exact (e z).trans ((k z).2 h)
  · filter_upwards [f U u] with p h x ⟨z, a, b⟩
    obtain ⟨σ, c, d⟩ := h z a
    refine ⟨σ, c, ?_⟩
    show σ⁻¹ * γ x.1 ∈ U
    rwa [← b, e]

theorem cheb (M : Model) : Cheb M.Fr := by
  refine ⟨.of_forall fun p => ?_, fun O o ⟨x, hx⟩ n => ?_⟩
  · obtain ⟨θ, h⟩ := FiniteCoverTheory.Main.setting.frobenius M.N p
    exact ⟨⟨_, M.Z.pos_phase θ⟩, θ, h, rfl⟩
  obtain ⟨O', o', rfl⟩ := isOpen_induced_iff.1 o
  have u : M.Z.phase ⁻¹' O' ∈ 𝓝 x.1 := (o'.preimage M.Z.continuous_phase).mem_nhds (by rw [Set.mem_preimage, phase_ker x.2]; exact hx)
  obtain ⟨t, p, h, θ, hθ, m⟩ := (dense_frobenius M.N n u).exists
  rw [Set.mem_preimage, map_mul, phase_real, mul_one] at m
  exact h ⟨⟨_, M.Z.pos_phase θ⟩, m, θ, hθ, rfl⟩

theorem top {M : Model} (Λ : Labels M.N ℚ) (z : M.Z) : z ∈ Λ.group := by
  rw [Subgroup.index_eq_one.1 (Λ.index.trans (Module.finrank_self ℚ))]; trivial

def up {M : Model} (Λ : Labels M.N ℚ) : M.Z.ker →ₜ* ↥(Λ.group ⊓ M.Z.ker) :=
  ⟨Subgroup.inclusion fun z h => ⟨top Λ z, h⟩, continuous_subtype_val.subtype_mk _⟩

theorem frob {M : Model} (Λ : Labels M.N ℚ) : ∀ᶠ p in cofinite, ∀ x, M.Fr p x → ∃ v ∈ Maass.Legs.primesAbove ℚ p, M.IsFrobeniusPhase Λ v (up Λ x) := by
  filter_upwards [Λ.eventually_prime] with p h x ⟨θ, a, b⟩
  obtain ⟨v, c, d, u, e, f⟩ := h θ a
  rw [Nat.dvd_one.1 ((d 1).1 (top Λ _)), pow_one] at e
  exact ⟨v, c, u, f, by rw [e, b]; rfl⟩

theorem gives (h42 : ModelComparisonOverNumberField) (M M' : Model) (c : ModelCorollaries.Statement.Claims ℚ) : Gives M.Fr M'.Fr := by
  refine ⟨cheb M, fun f hf => ?_⟩
  obtain ⟨Λ⟩ := (c.group M.L M.Θ M.Z M.N M.equipped M.absolute).1
  obtain ⟨Λ'⟩ := (c.group M'.L M'.Θ M'.Z M'.N M'.equipped M'.absolute).1
  obtain ⟨f', a, b⟩ := (h42 M M' ℚ c Λ Λ').2 _ (hf.comp ⟨Subgroup.inclusion inf_le_right, continuous_inclusion inf_le_right⟩)
  refine ⟨_, a.comp (up Λ'), ?_⟩
  filter_upwards [Maass.Legs.eventually_primesAbove.2 b, frob Λ, frob Λ'] with p b h h' x x' i i' k
  obtain ⟨v, m, j⟩ := h x i
  obtain ⟨v', m', j'⟩ := h' x' i'
  obtain rfl := one_place m m'
  exact b v m _ _ j j' k

theorem kr_mem_nhds_one {d : ℕ} (ρ : Rep GalQ d) : (componentMapKernel ρ : Set GalQ) ∈ 𝓝 1 := by
  obtain ⟨V, v, h⟩ := GaussianFoundations.Motives.Local.noSmall_unitary (ι := Fin d)
  obtain ⟨U, s, o, m⟩ := mem_nhds_iff.1 ((map_continuous ρ).continuousAt.preimage_mem_nhds (by rwa [map_one]) : ρ ⁻¹' V ∈ 𝓝 1)
  obtain ⟨H, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have := h (H.toSubgroup.map ρ.toMonoidHom) (by rintro _ ⟨x, a, rfl⟩; exact s (l a))
  exact mem_of_superset H.toOpenSubgroup.mem_nhds_one ((Subgroup.map_eq_bot_iff _).1 this)

end GeneralLinearForms.Unique.UniquenessHypothesesOverRat

open GeneralLinearForms.Unique UniquenessHypothesesOverRat in
theorem GeneralLinearForms.Unique.modelComparisonOverRationals_of_numberField (h42 : ModelComparisonOverNumberField) : ModelComparisonOverRationals := by
  refine fun M M' => ⟨gal M, gives h42 M M', ?_⟩
  rintro γ γ' g g' _ ⟨d, ρ, rfl⟩
  filter_upwards [g.2 _ (kr_mem_nhds_one ρ), g'.2 _ (kr_mem_nhds_one ρ), FiniteCoverTheory.Join.eventually_inertia (kr_mem_nhds_one ρ)] with p a a' i x x' h h' k
  obtain ⟨σ, s, t⟩ := a x h
  obtain ⟨σ', s', t'⟩ := a' x' h'
  obtain ⟨y, e⟩ := s.exists_conj p.2 s'
  have q {u w : GalQ} (m : u⁻¹ * w ∈ (componentMapKernel ρ : Set GalQ)) : tr ρ (w ^ k) = tr ρ (u ^ k) := by
    have : ρ (u⁻¹ * w) = 1 := m
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [tr, tr, map_pow, map_pow, this]
  simp only [Function.comp, map_pow]
  rw [q t, q t', q (i e.mem), conj_pow, (isCh_tr_rep ρ).conj]
