import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.FiniteOrderExponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.UnramifiedCharacterStatement
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem N_zero {x : LocalCorrespondence.LF} (V : WD x 1) : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  have : ∀ k, (V.N ^ k) 0 0 = (V.N 0 0) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  have h0 : V.N 0 0 = 0 := eq_zero_of_pow_eq_zero ((this k).symm.trans (congrFun (congrFun hk 0) 0))
  ext i j; fin_cases i; fin_cases j; exact h0

theorem norm_one_of_val {v : RamanujanSelberg.Pl ℚ} {x : v.adicCompletion ℚ} (h : Valued.v x = 1) : ‖x‖ = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h.le) (Valued.toNormedField.one_le_norm_iff.2 h.ge)

theorem nl {v : RamanujanSelberg.Pl ℚ} (k : (v.adicCompletionIntegers ℚ)ˣ) :
    ‖(((Units.map ((v.adicCompletionIntegers ℚ).subtype : _ →* _) k : (LocalCorrespondence.lf v).Kˣ)) : (LocalCorrespondence.lf v).K)‖ = 1 := by
  have h := ArtinGaloisProofs.e_markers.val_one v k
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h.le) (Valued.toNormedField.one_le_norm_iff.2 h.ge)

theorem place_of_prime {p : ℕ} (hp : p.Prime) : ∃ v : RamanujanSelberg.Pl ℚ, (p : 𝓞 ℚ) ∈ v.asIdeal := by
  have hpr : Prime ((p : ℤ)) := Nat.prime_iff_prime_int.1 hp
  have hpq : Prime ((p : 𝓞 ℚ)) := by
    have := (MulEquiv.prime_iff (Rat.ringOfIntegersEquiv.symm.toMulEquiv) (p := ((p : ℕ) : ℤ))).2 hpr
    simpa using this
  refine ⟨⟨Ideal.span {(p : 𝓞 ℚ)}, (Ideal.span_singleton_prime hpq.ne_zero).2 hpq, ?_⟩,
    Ideal.mem_span_singleton_self _⟩
  rw [Ne, Ideal.span_singleton_eq_bot]; exact hpq.ne_zero

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
include H

theorem minkowskiUnramifiedCharacter_holds (hR1 : ArtinGalois.EL.R1) : MinkowskiUnramifiedCharacter r := by
  intro α c hα hc hinv
  obtain ⟨h1, hs, M, hM, hMd⟩ := hα
  have hcn : c.n = 1 := (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.form_n H hc).trans h1
  have hunr : ∀ v, ArtinGalois.Aut.Unr v α.φ := fun v => by
    refine (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam_unr H hc v).1 ⟨?_, hinv v⟩
    obtain ⟨cn, fin, re, co, dR, dC, unr⟩ := c
    dsimp only at hcn ⊢
    subst hcn
    exact N_zero _
  have hloc' : ∀ (v : RamanujanSelberg.Pl ℚ) (k : (v.adicCompletionIntegers ℚ)ˣ),
      ArtinGalois.EL.loc α v (Units.map ((v.adicCompletionIntegers ℚ).subtype : _ →* _) k : (LocalCorrespondence.lf v).Kˣ) = 1 :=
    fun v k => ((hR1 ℚ ℚ).1 α v h1).1.1 (hunr v) _ (nl k)
  obtain ⟨e, t, -, hinf⟩ := (H.main.compOne a ε r H.isl ℚ α c h1 hc).2.1 Rat.infinitePlace
    Rat.isReal_infinitePlace
  obtain ⟨n, pos, φ, cusp⟩ := α
  dsimp only at h1
  subst h1
  obtain ⟨χ, hχ, hφχ⟩ := (H.base.hk ℚ).2 φ cusp
  have hφ1 : φ 1 ≠ 0 := ArtinGaloisProofs.e_tw.chi_one cusp
  have hlocχ : ∀ (v : RamanujanSelberg.Pl ℚ) (u : (LocalCorrespondence.lf v).Kˣ),
      ArtinGalois.EL.loc ⟨1, pos, φ, cusp⟩ v u = (χ (ArtinGaloisProofs.HeckeCharacterOfForm.uF v u) : ℂ) := by
    intro v u
    show φ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 u)) / φ 1 = _
    rw [hφχ, mul_div_cancel_left₀ _ hφ1, ArtinGaloisProofs.HeckeCharacterOfForm.uF]
  have hχloc : ∀ (v : RamanujanSelberg.Pl ℚ) (k : (v.adicCompletionIntegers ℚ)ˣ),
      χ (ArtinGaloisProofs.HeckeCharacterOfForm.uF v (Units.map ((v.adicCompletionIntegers ℚ).subtype : _ →* _) k)) = 1 := by
    intro v k
    have hk := hloc' v k
    rw [hlocχ] at hk
    exact Circle.coe_injective (by rw [hk, Circle.coe_one])
  have hall := all_units hχ.1 hχloc
  have hχinf : ∀ x : ℝˣ, (χ (realPlaceIdele Rat.infinitePlace Rat.isReal_infinitePlace x) : ℂ) =
      ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * Complex.I) x := by
    intro x
    have h : φ (RamanujanSelberg.infinitePlaceEmbedding Rat.infinitePlace (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
        (RamanujanSelberg.blockScalarDiagonal 1 x)) = ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * Complex.I) x * φ 1 := by
      have := hinf x 1
      simpa using this
    rw [hφχ] at h
    exact mul_left_cancel₀ hφ1 (h.trans (mul_comm _ _))
  have hz : ∀ (v : RamanujanSelberg.Pl ℚ) (a : Multiset ℂ), RamanujanSelberg.Sat v φ a → ∀ p : ℕ, p.Prime → (p : 𝓞 ℚ) ∈ v.asIdeal →
      a = {((p : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹} := by
    intro v a ha p hp hv
    have hne : algebraMap ℚ (v.adicCompletion ℚ) p ≠ 0 := by simp [hp.ne_zero]
    let u : (v.adicCompletion ℚ)ˣ := Units.mk0 _ hne
    have hUnif : RamanujanSelberg.Unif v u := val_p_eq hp hv
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e1 := ArtinGaloisProofs.e_markers.sat_char hφχ hφ1 ha u hUnif
    have e2 := chi_p χ hχ hall p hp v hv u rfl hpR
    have e3 := hχinf (Units.mk0 (p : ℝ) hpR)
    have e4 : ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * Complex.I) (Units.mk0 (p : ℝ) hpR) = (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      simp [ArchimedeanLanglandsParameter.realQuasiCharacter, abs_of_pos hp0, hp0]
    have e5 : (χ (ArtinGaloisProofs.HeckeCharacterOfForm.uF v u) : ℂ) = ((p : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹ := by
      have := congrArg (fun z : Circle => (z : ℂ)) e2
      simp only [Circle.coe_mul, Circle.coe_one] at this
      rw [e3, e4] at this
      exact eq_inv_of_mul_eq_one_right this
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
    simp [Multiset.esymm, Multiset.powersetCard_one] at e1
    rw [e1, e5]
  have hgood := hs.and hMd
  have hBf := Filter.eventually_cofinite.1 hgood
  choose pr hpr using fun v : RamanujanSelberg.Pl ℚ => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.prime_mem v
  let S : Finset ℕ := hBf.toFinset.image pr
  have hdat1 : ∀ (v : RamanujanSelberg.Pl ℚ) (a : Multiset ℂ), RamanujanSelberg.Sat v φ a → ∀ p : ℕ, p.Prime → (p : 𝓞 ℚ) ∈ v.asIdeal →
      ∀ m, cuspFormDatum (⟨1, pos, φ, cusp⟩ : RamanujanSelberg.Form ℚ) v m = (((p : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹) ^ m := by
    intro v a ha p hp hv m
    have e := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (⟨1, pos, φ, cusp⟩ : RamanujanSelberg.Form ℚ) ha
    show ps (sat φ v) m = _
    rw [show sat φ v = a from e, hz v a ha p hp hv]
    simp [ps]
  have hpow : ∀ p : ℕ, p.Prime → p ∉ S → ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ M = 1 := by
    intro p hp hpS
    obtain ⟨v, hv⟩ := place_of_prime hp
    have hvg : ¬ ¬ ((∃ a, RamanujanSelberg.Sat v (⟨1, pos, φ, cusp⟩ : RamanujanSelberg.Form ℚ).φ a) ∧
        ∀ m, 0 < m → (cuspFormDatum (⟨1, pos, φ, cusp⟩ : RamanujanSelberg.Form ℚ) ^ M) v m = (1 : Dat ℚ) v m) := fun hvB =>
      hpS (Finset.mem_image.2 ⟨v, hBf.mem_toFinset.2 hvB, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.prime_unique v (hpr v).1 hp (hpr v).2 hv⟩)
    obtain ⟨⟨a, ha⟩, hm⟩ := not_not.1 hvg
    have h1 := hm 1 one_pos
    simp only [Pi.pow_apply, Pi.one_apply] at h1
    rw [hdat1 v a ha p hp hv 1, pow_one, inv_pow] at h1
    exact inv_eq_one.1 h1
  have ht := t_zero t M hM S hpow
  subst ht
  filter_upwards [hs] with v hv m _
  obtain ⟨a, ha⟩ := hv
  obtain ⟨p, hp, hpv⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.prime_mem v
  rw [hdat1 v a ha p hp hpv m]
  simp

end ArtinGaloisProofs.WeakInductionTransitivity
