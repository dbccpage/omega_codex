import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.GammaShifts
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField Filter Complex RamanujanSelberg Matrix

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem exists_param_charpoly_roots_eq (F : Frame) {f : Form ℚ} {S a} (hf : Par f S a) : ∃ ρ : Param F.Z f.n, ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ →
    ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (ρ θ).val.charpoly.roots = a v := by
  obtain ⟨E, hE⟩ := eigenformOfFormStatement_holds f S a hf
  obtain ⟨ρ, hρ, -⟩ := F.cover f.n f.pos E
  have hρ : ∀ᶠ v : Pl ℚ in cofinite, ∀ u, F.IsFrob v u → (ρ u).val.charpoly.roots = a v :=
    ((ev_notMem S).and hρ).mono fun v ⟨hv, _, h⟩ u hu => (h u hu).trans (hE v hv)
  obtain ⟨e, he⟩ := rational_places_aux_one
  have one : ∀ (p : Nat.Primes) (v : Pl ℚ), ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v = e p := fun p v h => by
    obtain ⟨p', rfl⟩ := e.surjective v
    have := (Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 h)
    rw [Subtype.ext this]
  have top : ∀ z, z ∈ F.group := fun z => by
    rw [Subgroup.index_eq_one.1 (F.index.trans (Module.finrank_self ℚ))]; trivial
  let j : F.Z →ₜ* F.group := ⟨(MonoidHom.id F.Z).codRestrict F.group top, continuous_id.subtype_mk top⟩
  refine ⟨ρ.comp j, (F.prime.and (e.injective.tendsto_cofinite.eventually hρ)).mono fun p ⟨h1, h2⟩ θ hθ v hv => ?_⟩
  obtain ⟨w, hw, u, hu, hF⟩ := h1 θ hθ
  rw [one p w hw] at hu hF
  rw [primeDegree, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2, pow_one] at hu
  rw [one p v hv, ← h2 u hF, show u = j θ from Subtype.ext hu]
  rfl

theorem exists_rat_place_over_prime (p : Nat.Primes) : ∃ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  exact ⟨e p, ((he p).2 p).1.2 dvd_rfl⟩

theorem exists_param_trace_on_complex_units (sh : CharacterOfMatchingShifts) (den : Den) (F : Frame4) {f : Form ℚ} {S a τ l} (hf : Par f S a) (hu : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1) (hl : HasInfinitesimalCharacter τ f.φ l) :
    ∃ ρ : Param F.Z f.n, (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (ρ θ).val.charpoly.roots = a v) ∧
      ∀ ζ, (ρ (F.w ζ)).val.trace = tx l ζ := by
  obtain ⟨ρ, hρ⟩ := exists_param_charpoly_roots_eq F.toFrame hf
  obtain ⟨t, T, e, m, hm, he, ht, key⟩ := ArtinRepresentations₂.exists_twist hf hu hl
  obtain ⟨σ, hσ⟩ := exists_param_charpoly_roots_eq F.toFrame ht
  obtain ⟨μ, hμ, hC⟩ := F.completes σ
  have mt := key μ hμ.half ⟨_, fun p => s_uni _ _, hC, hσ.mono fun p h => h _ (F.frob p)⟩
  refine ⟨ρ, hρ, fun ζ => ?_⟩
  rw [← sh _ μ l hμ mt ζ, den F 1 (fun _ => t.n) (fun _ => σ) _ ρ m hm ?_ ζ, Fin.sum_univ_one]
  · rfl
  filter_upwards [hρ, hσ, (s_deg (dirichletMeanRulesImplication_holds s_chr) ℚ).evP _ (ev_notMem T)] with p h1 h2 h3 θ hθ
  obtain ⟨v, hv⟩ := exists_rat_place_over_prime p
  rw [Fin.sum_univ_one, ← uni_pow, ← uni_pow, h1 θ hθ v hv, h2 θ hθ v hv, Multiset.map_map]
  simp only [Function.comp_def, mul_pow, he v (h3 v hv), mul_one]

theorem rationalCharacterImplication_holds : RationalCharacterImplication := by
  intro sh den F e σ γ L τ w hL h ζ
  obtain ⟨u, -, -, ex, sum, -⟩ := exact_transfers_aux_one ℚ
  obtain ⟨S, r, c, hc, eq⟩ := w.fam
  have mem : ∀ i, ∃ (d : ℕ) (ρ : Param F.Z d) (L' : (ℚ →+* ℂ) → Multiset ℂ), ExactTransfers.HasIsobaricInfinitesimalCharacter₂ (c i) L' ∧
      (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (ρ θ).val.charpoly.roots = c i v) ∧
      ∀ ζ, (ρ (F.w ζ)).val.trace = tx (L' τ) ζ := fun i => by
    obtain ⟨⟨f, hf⟩, hu⟩ := hc i
    obtain ⟨g, -, -, h2, h3⟩ := s_ExactTransfers_St_rep ℚ f
    obtain ⟨l, hl⟩ := (h3 τ).1
    have hg : Par g S (c i) := fun v hv => h2 v _ (hf v hv)
    obtain ⟨L', h4, h5⟩ := ex g (c i) ((ev_notMem S).mono hg)
    obtain ⟨ρ, h6⟩ := exists_param_trace_on_complex_units sh den F hg hu hl
    exact ⟨_, ρ, L', h4, h5 τ l hl ▸ h6⟩
  choose d ρ L' h1 h2 h3 using mem
  have hs := sum (Fin r) c L' (fun _ => 0) h1
  simp only [neg_zero, Real.rpow_zero, ofReal_one, mul_one, ofReal_zero, add_zero, Multiset.map_id'] at hs
  rw [u _ _ _ _ hL hs ((ev_notMem S).mono eq), den F r d ρ e σ 1 one_pos ?_ ζ]
  · simp only [h3, tx]
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => LanglandsGroupStatements.ex z ζ)) _ _).symm
  filter_upwards [h, eventually_all.2 h2, (s_deg (dirichletMeanRulesImplication_holds s_chr) ℚ).evP _ (ev_notMem S)] with p k1 k2 k3 θ hθ
  obtain ⟨v, hv⟩ := exists_rat_place_over_prime p
  simp only [pow_one]
  rw [k1 θ hθ v hv, tr, eq v (k3 v hv), Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [trace_eq_sum_roots_charpoly, k2 i θ hθ v hv]

end GeneralLinearForms.LanglandsGroupStatements
