import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.DegreePTower

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

def TowerLevelDescentStatement (E K₀ K' : Fld) [NumberField K'] (G : Subgroup AbsGaloisRat) (n : ℕ) (L : Fld) [NumberField L] (γ : AbsGaloisRat) : Prop :=
  HasIso L K' ∧
  (∀ φ' : RamanujanSelberg.G K' n → ℂ, IsAlmostSphericalCuspForm φ' → Inv E G φ' → HasConjugateParameters E γ φ' φ' →
    ∃ φ : RamanujanSelberg.G L n → ℂ, IsAlmostSphericalCuspForm φ ∧ HasBaseChangeParameters φ φ' ∧ Inv E G φ ∧ ∀ δ ∈ Gal K₀, HasConjugateParameters E δ φ' φ' → HasConjugateParameters E δ φ φ) ∧
  ∀ (φ₁ φ₂ : RamanujanSelberg.G L n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ), IsAlmostSphericalCuspForm φ₁ → IsAlmostSphericalCuspForm φ₂ → IsAlmostSphericalCuspForm φ' → Inv E G φ₁ → Inv E G φ₂ →
    HasBaseChangeParameters φ₁ φ' → HasBaseChangeParameters φ₂ φ' → Eqv φ₁ φ₂

theorem tower [CanP] (hI : AutomorphicInputs) {E K₀ K' : Fld} [NumberField K'] {G : Subgroup AbsGaloisRat} {p : ℕ} (V : Env E K₀ K' G p)
    {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (L : Fld) [NumberField L] (Θ : Gal L →* ℂˣ) (γ : Gal L), K₀ ≤ L → L ≤ K' → Lev K' L p k Θ γ →
      TowerLevelDescentStatement E K₀ K' G n L γ.1 := by
  intro k
  induction k with
  | zero =>
    intro L _ Θ γ h0 h1 T
    have e : L = K' := by
      refine le_antisymm h1 (fld_le fun g hg => (T.ker ⟨g, hg⟩).1 ?_)
      obtain ⟨m, hm⟩ := T.gen ⟨g, hg⟩
      have e1 : Θ γ = 1 := orderOf_eq_one_iff.1 (by rw [T.ord, pow_zero])
      rw [hm, e1, one_pow]
    subst e
    have := V.tc L (V.SubfieldLe.trans h0)
    refine ⟨fun m φ hm c => ArtinGaloisProofs.CyclicTowerPrimeRefinement.exists_isIsobaricBaseChange hI.iso Relation.ReflTransGen.refl m φ hm c,
      fun φ' c' i' _ => ⟨φ', c', hasBaseChangeParameters_refl φ', i', fun δ _ h => h⟩, fun φ₁ φ₂ φ' _ _ _ _ _ b₁ b₂ => ?_⟩
    exact (eqv_of_hasBaseChangeParameters le_rfl (hasBaseChangeParameters_refl φ₁) b₁).trans (eqv_of_hasBaseChangeParameters le_rfl (hasBaseChangeParameters_refl φ₂) b₂).symm
  | succ k ih =>
    intro L _ Θ γ h0 h1 T
    obtain ⟨L₁, _, η, Θ₁, γ₁, le, le₁, hcyc, hnm, hker, hpow, hγ₁, T₁⟩ := step_ex V.pp h1 T
    obtain ⟨iso₁, desc₁, uniq₁⟩ := ih L₁ Θ₁ γ₁ (h0.trans le) le₁ T₁
    have := V.tc L (V.SubfieldLe.trans h0)
    have hL0 : Gal L ≤ Gal K₀ := gal_anti h0
    have h01 := h0.trans le
    have S : St E G p L L₁ η γ.1 :=
      { le := le, pl := V.pp, odd := V.odd, cyc := hcyc, tc := inferInstance, mem := γ.2, nmem := hnm, ker := hker,
        pow := hpow, hE := V.hE, LE := gal_anti (V.SubfieldLe.trans h0),
        pG := fun g hg => V.pG h0 h1 hg, pG' := fun g hg => V.pG h01 le₁ hg,
        comm := fun g hg x hx => gal_anti le₁ (V.comm g hg x (hL0 hx)),
        cop := V.cop.imp fun m hm => ⟨hm.1, fun h hh => gal_anti h1 (hm.2 h hh)⟩, hc := V.hc }
    have step : ∀ (m : ℕ) (φ : RamanujanSelberg.G L m → ℂ), 0 < m → IsAlmostSphericalCuspForm φ → ∃ S : RamanujanSelberg.RealIsobaricSum L₁, ArtinGaloisProofs.CyclicTowerPrimeRefinement.IsIsobaricBaseChange φ S :=
      fun m φ hm c => hI.iso L L₁ le p γ.1 η V.pp hcyc γ.2 hnm hker m hm φ c
    refine ⟨hasIso_step le le₁ step iso₁, fun φ' c' i' a' => ?_, fun φ₁ φ₂ φ' c₁ c₂ c' i₁ i₂ b₁ b₂ => ?_⟩
    · have hγ0 : γ.1 ∈ Gal K₀ := hL0 γ.2
      obtain ⟨θ, cθ, bθ, iθ, hθ⟩ := desc₁ φ' c' i' (by
        rw [hγ₁]; exact ac_pow V.hE (fun i => V.pK (h0.trans h1) le_rfl (pow_mem hγ0 i)) a' p)
      have hσ : IsGaloisConjugateForm γ.1 θ θ := conjugate_of_hasConjugateParameters (gal_anti (V.SubfieldLe.trans h0) γ.2) (V.pK h01 le₁ hγ0) cθ cθ (hθ _ hγ0 a')
      obtain ⟨φ, c, b, i, hφ⟩ := S.desc hI.bc hI.tw hn cθ iθ hσ
      refine ⟨φ, c, hasBaseChangeParameters_trans le le₁ b bθ, i, fun δ hδ aδ => ?_⟩
      refine hφ δ (gal_anti V.SubfieldLe hδ) (V.pK h0 h1 hδ) (V.pK h01 le₁ hδ) (fun g hg => ?_) (hθ δ hδ aδ)
      refine gal_anti h1 ?_
      convert inv_mem (V.comm g⁻¹ (inv_mem hg) δ⁻¹ (inv_mem hδ)) using 1
      group
    · have inv_of : ∀ (φ : RamanujanSelberg.G L n → ℂ) (θ : RamanujanSelberg.G L₁ n → ℂ), IsAlmostSphericalCuspForm θ → Inv E G φ → HasBaseChangeParameters φ θ → Inv E G θ := by
        intro φ θ cθ i b g hg
        obtain ⟨χ, -, aχ⟩ := ac_ex hI.tw (E := E) (V.pG h01 le₁ hg) cθ
        have b' := hasBaseChangeParameters_conjugate le (V.pG h0 h1 hg) (V.pG h01 le₁ hg) (i g hg) aχ b
        exact ac_eqv_right (V.pG h01 le₁ hg) aχ (eqv_of_hasBaseChangeParameters le b' b)
      obtain ⟨θ₁, d₁, f₁, g₁⟩ := mid hI le le₁ step iso₁ hn c₁ c' b₁
      obtain ⟨θ₂, d₂, f₂, g₂⟩ := mid hI le le₁ step iso₁ hn c₂ c' b₂
      have e := uniq₁ θ₁ θ₂ φ' d₁ d₂ c' (inv_of _ _ d₁ i₁ f₁) (inv_of _ _ d₂ i₂ f₂) g₁ g₂
      exact S.uniq hI.bc hn c₁ c₂ d₁ f₁ (hasBaseChangeParameters_of_eqv f₂ e.symm) i₁ i₂

end ArtinGaloisProofs.InvariantCyclicDescent
