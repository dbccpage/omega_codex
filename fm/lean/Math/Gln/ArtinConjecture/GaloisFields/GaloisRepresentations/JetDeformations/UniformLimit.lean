import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.IntegralModel
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton Filter
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

theorem los {F : Fld} (Pr : ℕ → G → Prop)
    (h : ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), Pr n (g n)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ Gal F, Pr n g := by
  by_contra hc
  have h2 := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hc
  let w : ℕ → G := fun n => if hn : ∃ g ∈ Gal F, ¬ Pr n g then hn.choose else 1
  have hw : w ∈ EventuallyGaloisSequences F := by
    show ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), w n ∈ Gal F
    refine Filter.Eventually.of_forall fun n => ?_
    simp only [w]
    split_ifs with hn
    · exact hn.choose_spec.1
    · exact one_mem _
  obtain ⟨n, h3, h4⟩ := ((h w hw).and h2).exists
  have hn : ∃ g ∈ Gal F, ¬ Pr n g := by
    by_contra h5
    exact h4 fun g hg => by_contra fun hp => h5 ⟨g, hg, hp⟩
  simp only [w, dif_pos hn] at h3
  exact hn.choose_spec.2 h3

theorem loc_agree {l : ℕ} {H : Subgroup G} (hG : Good l H) {Δ : Type} [Group Δ] (W : ℕ → G → Δ) (Wc : G → Δ)
    {N : Fld} (hN : FiniteDimensional ℚ N) (good : ℕ → Prop)
    (hgood : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), good n)
    (hhom : ∀ n, good n → IsHom H (W n)) (hsm : ∀ n, good n → LocalLiftingRing.Sm H (W n))
    (hpow : ∀ n, good n → ∀ g ∈ H, g ∈ Gal N → ∃ a : ℕ, W n g ^ l ^ a = 1)
    (hpt : ∀ g ∈ H, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), W n g = Wc g) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ H, W n g = Wc g := by
  obtain ⟨Γ, hΓH, hΓ⟩ := hG.2 N hN
  have hS : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), good n ∧ ∀ γ ∈ Γ, W n γ = Wc γ :=
    hgood.and ((Filter.eventually_all_finset Γ).2 fun γ hγ => hpt γ (hΓH γ hγ))
  refine hS.mono fun n ⟨hn, hnΓ⟩ g hg => ?_
  obtain ⟨n', ⟨hn', hn'Γ⟩, hn'g⟩ := (hS.and (hpt g hg)).exists
  let f : G → Δ × Δ := fun x => (W n x, W n' x)
  let D : Subgroup (Δ × Δ) :=
    { carrier := {x | x.1 = x.2}
      one_mem' := rfl
      mul_mem' := fun {a b} (ha : a.1 = a.2) (hb : b.1 = b.2) => show a.1 * b.1 = a.2 * b.2 by rw [ha, hb]
      inv_mem' := fun {a} (ha : a.1 = a.2) => show a.1⁻¹ = a.2⁻¹ by rw [ha] }
  have hf : IsHom H f := fun a ha b hb => Prod.ext (hhom n hn a ha b hb) (hhom n' hn' a ha b hb)
  have hfs : LocalLiftingRing.Sm H f := by
    obtain ⟨N1, h1, e1⟩ := hsm n hn
    obtain ⟨N2, h2, e2⟩ := hsm n' hn'
    refine ⟨N1 ⊔ N2, IntermediateField.finiteDimensional_sup N1 N2, fun x hx hx' => Prod.ext ?_ ?_⟩
    · exact e1 x hx (IntermediateField.fixingSubgroup_antitone le_sup_left hx')
    · exact e2 x hx (IntermediateField.fixingSubgroup_antitone le_sup_right hx')
  have hfp : ∀ x ∈ H, x ∈ Gal N → ∃ a : ℕ, f x ^ l ^ a = 1 := fun x hx hx' => by
    obtain ⟨a, ha⟩ := hpow n hn x hx hx'
    obtain ⟨b, hb⟩ := hpow n' hn' x hx hx'
    refine ⟨a + b, Prod.ext ?_ ?_⟩
    · show W n x ^ l ^ (a + b) = 1
      rw [pow_add, pow_mul, ha, one_pow]
    · show W n' x ^ l ^ (a + b) = 1
      rw [pow_add, mul_comm, pow_mul, hb, one_pow]
  have hcl := hΓ (Δ × Δ) f hf hfs hfp g hg
  have hle : Subgroup.closure (f '' (Γ : Set G)) ≤ D := by
    rw [Subgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    show W n γ = W n' γ
    rw [hnΓ γ hγ, hn'Γ γ hγ]
  have := hle hcl
  change W n g = W n' g at this
  rw [this, hn'g]

section dual
variable {R : Type} [CommRing R] {n : ℕ}

theorem mat_ext {X Y : Matrix (Fin n) (Fin n) (DualNumber R)} (h1 : mf X = mf Y) (h2 : ms X = ms Y) : X = Y := by
  exact Matrix.ext fun i j => TrivSqZeroExt.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem pow_eps (X : GL (Fin n) (DualNumber R)) (h : mf X.val = 1) (k : ℕ) :
    mf (X ^ k).val = 1 ∧ ms (X ^ k).val = (k : R) • ms X.val := by
  induction k with
  | zero => simp [matrix_dualNumber_fst_one, matrix_dualNumber_snd_one]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, mf_map_mul, matrix_dualNumber_snd_mul, ih.1, ih.2, h]
    refine ⟨by simp, ?_⟩
    simp [add_smul, add_comm]

theorem pow_eps_one (X : GL (Fin n) (DualNumber R)) (h : mf X.val = 1) (k : ℕ) (hk : (k : R) = 0) : X ^ k = 1 := by
  obtain ⟨h1, h2⟩ := pow_eps X h k
  exact Units.ext (mat_ext (by rw [h1, Units.val_one, matrix_dualNumber_fst_one]) (by rw [h2, hk, zero_smul, Units.val_one, matrix_dualNumber_snd_one]))

end dual

end ArtinGaloisProofs.JetCocycleConstruction
