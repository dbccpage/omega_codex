import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
open scoped Classical Topology
noncomputable section
namespace ModularityOverCMFields.M
namespace GrowingPrimeSet
variable {k : Type} [Field k] [NumberField k]
lemma unit_of_val (b : kˣ) (h : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (b : k) = 1) :
    ∃ u : (𝓞 k)ˣ, (u : k) = b := by
  obtain ⟨y, e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k (b : k) fun w => (h w).le
  obtain ⟨z, e'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k ((b⁻¹ : kˣ) : k) fun w => by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h w, inv_one]
  have e1 : (algebraMap (𝓞 k) k y) = b := e
  have e2 : (algebraMap (𝓞 k) k z) = ((b⁻¹ : kˣ) : k) := e'
  refine ⟨⟨y, z, RingOfIntegers.ext ?_, RingOfIntegers.ext ?_⟩, e1⟩
  · change algebraMap (𝓞 k) k (y * z) = algebraMap (𝓞 k) k 1
    simp [map_mul, e1, e2]
  · change algebraMap (𝓞 k) k (z * y) = algebraMap (𝓞 k) k 1
    simp [map_mul, e1, e2]
lemma exists_prime_mem (t : HeightOneSpectrum (𝓞 k)) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ t.asIdeal := by
  have hn : ∀ n : ℕ, n ≠ 0 → (n : 𝓞 k) ∈ t.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ t.asIdeal := by
    intro n
    induction n using Nat.recOnMul with
    | zero => exact fun h => (h rfl).elim
    | one => exact fun _ h => (t.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))).elim
    | prime p hp => exact fun _ h => ⟨p, hp, h⟩
    | mul a b iha ihb =>
      intro h0 h
      rw [Nat.cast_mul] at h
      rcases t.isPrime.mem_or_mem h with h | h
      · exact iha (left_ne_zero_of_mul h0) h
      · exact ihb (right_ne_zero_of_mul h0) h
  refine hn (Ideal.absNorm t.asIdeal) (by simpa [Ideal.absNorm_eq_zero_iff] using t.ne_bot) ?_
  exact Ideal.absNorm_mem _
end GrowingPrimeSet
theorem muChar' : MuChar' := by
  intro k _ Φ M B₀ hM hu
  obtain ⟨T, -, hT⟩ := WeilDeligneTheory.chevalley (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) k ∅ ∅ M hM
  let U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k) := IdelesUnitOutside₂ (∅ : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ T, (WeilDeligneTheory.B.U1 t).comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (∅ : Set _) ∧ ∀ t ∈ T, evI t a ∈ WeilDeligneTheory.B.U1 t := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  let ψ : kˣ →* Qbˣ := (∏ τ ∈ Φ, Units.map τ.toMonoidHom)⁻¹
  have vψ : ∀ x : kˣ, ((ψ x : Qbˣ) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹ := fun x => by
    simp [ψ, MonoidHom.finsetProd_apply, Finset.prod_inv_distrib]
  have hψ : ∀ w : kˣ, (∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (w : k) = 1) → ψ w ^ M = 1 := fun w h => by
    obtain ⟨u, e⟩ := GrowingPrimeSet.unit_of_val w h
    ext
    rw [Units.val_pow_eq_pow_val, vψ, Finset.prod_inv_distrib, inv_pow, ← e, hu u]
    simp
  obtain ⟨μ, hμ⟩ := ImaginaryQuadraticHeckeChar.ext_hom ((WeilDeligneTheory.principalIdele₄ k).coprod U.subtype) (ψ.coprod 1) (by
    rintro ⟨x, u⟩ (h : WeilDeligneTheory.principalIdele₄ k x * u = 1)
    have e : (u : WeilDeligneTheory.IdeleGroup₄ k) = WeilDeligneTheory.principalIdele₄ k x⁻¹ := by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_right h
    obtain ⟨h1, h2⟩ := (mU _).1 (e ▸ u.2)
    obtain ⟨w, hw, e'⟩ := hT x⁻¹ (fun v _ => (val_alg v _).symm.trans (mem_idelesUnitOutside₂.1 h1 v (by simp))) fun t ht => by
      rw [← val_alg, map_sub, map_one]; have := h2 t ht; rw [ideleComponent_principalIdele₂] at this; exact this
    change ψ x * 1 = 1
    rw [mul_one, ← inv_eq_one, ← map_inv, e', map_pow]
    exact hψ w fun v => hw v (by simp))
  have hU : ∀ a ∈ U, μ a = 1 := fun a ha => by simpa using hμ (1, ⟨a, ha⟩)
  have hp : ∀ x, μ (WeilDeligneTheory.principalIdele₄ k x) = ψ x := fun x => by simpa using hμ (x, 1)
  refine ⟨B₀ ∪ T.image fun t => (GrowingPrimeSet.exists_prime_mem t).choose, Finset.subset_union_left, μ,
    ⟨U, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, hU⟩, fun x => by rw [hp, vψ], fun v hv b hb => hU _ ?_⟩
  · have : ∀ᶠ a : WeilDeligneTheory.IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, evI v a ∈ WeilDeligneTheory.B.U1 v := (Filter.eventually_all_finset T).2 fun v _ =>
      ((WeilDeligneTheory.B.open_U1 v).preimage (continuous_ideleComponent₄ v)).mem_nhds (by simp)
    filter_upwards [this, (isOpen_idelesUnitOutside (∅ : Set _)).mem_nhds (one_mem _)] with a h1 h2
    exact (mU a).2 ⟨h2, h1⟩
  · refine (mU _).2 ⟨ImaginaryQuadraticHeckeChar.atF_mem_US_empty hb, fun t ht => ?_⟩
    have ne : t ≠ v := by
      rintro rfl
      have := (GrowingPrimeSet.exists_prime_mem t).choose_spec
      exact hv _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)) this.1 this.2
    rw [(localIdele_spec v b).ne ne]
    exact one_mem _
end ModularityOverCMFields.M
