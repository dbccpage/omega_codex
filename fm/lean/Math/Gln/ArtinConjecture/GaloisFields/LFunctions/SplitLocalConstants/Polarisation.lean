import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.RootNumberVanishing
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.DualParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse

open scoped Classical Topology
open NumberField IsDedekindDomain ArtinGalois.AutZ ArtinGalois.OddCardinalityValueVanishing
open Filter (cofinite)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

theorem one_lt_residueCard₁₇ (v : RamanujanSelberg.Pl K) : 1 < RamanujanSelberg.q v := by
  show (1 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem unif_ex (v : RamanujanSelberg.Pl K) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := ⟨SymplecticTransfer.unif v, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif⟩

theorem norm_prod_one {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hf : RamanujanSelberg.IsCuspForm φ) {v : RamanujanSelberg.Pl K} {a : Multiset ℂ}
    (h : RamanujanSelberg.Sat v φ a) : ‖a.prod‖ = 1 := by
  obtain ⟨hc, hK, hT⟩ := h
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have hz : ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)) = a.prod * φ g := fun g => by
    rw [← ArtinGaloisProofs.F8B_tw.hecke_top hK, hT ϖ hϖ n le_rfl g, Nat.sub_self, mul_zero, pow_zero, one_mul]
    congr 1
    exact (congrArg a.esymm hc.symm).trans (ArtinGaloisProofs.F8B_tw.esymm_top a)
  have hk : ∀ (m : ℕ) g, φ (g * (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)) ^ m) = a.prod ^ m * φ g := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro g
      rw [pow_succ, ← mul_assoc, hz, ih, pow_succ]
      ring
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨g0, h0⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 hf.ne
  have p0 : 0 < ‖φ g0‖ := norm_pos_iff.2 h0
  refine le_antisymm ?_ ?_
  · by_contra H
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖φ g0‖) (not_le.1 H)
    have h2 := hC (g0 * (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)) ^ m)
    rw [hk, norm_mul, norm_pow] at h2
    exact absurd h2 (not_le.2 ((div_lt_iff₀ p0).1 hm))
  · by_contra H
    have hC0 : 0 < C := lt_of_lt_of_le p0 (hC g0)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos p0 hC0) (not_le.1 H)
    have h2 := hk m (g0 * ((RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)) ^ m)⁻¹)
    rw [inv_mul_cancel_right] at h2
    have h3 : ‖φ g0‖ ≤ ‖a.prod‖ ^ m * C := by
      rw [h2, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)
    exact absurd h3 (not_le.2 ((lt_div_iff₀ hC0).1 hm))

theorem pol_facts {c : K ≃+* K} {π : Form K} (hp : π.Pol c) (hn : 0 < π.f.n) :
    π.x = 0 ∧ ∀ᶠ v in cofinite, ∀ v₁ a, Carries c.toRingHom v v₁ → RamanujanSelberg.Sat v π.f.φ a →
      RamanujanSelberg.Sat v₁ π.f.φ (a.map (·⁻¹)) := by
  obtain ⟨⟨π', hcj, hdu⟩, -, -⟩ := hp
  have hd : ∀ᶠ v in cofinite, ∀ a, π.Sat v a → π'.Sat v (a.map (·⁻¹)) := hdu.2
  have hu : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v π.f.φ a := π.unr
  obtain ⟨T, hT⟩ : ∃ T : Set (RamanujanSelberg.Pl K), T.Finite ∧ ∀ v ∉ T,
      (∀ v₁ b, Carries c.toRingHom v v₁ → π.Sat v b → π'.Sat v₁ b) ∧
      (∀ a, π.Sat v a → π'.Sat v (a.map (·⁻¹))) ∧ ∃ a, RamanujanSelberg.Sat v π.f.φ a :=
    ⟨_, Filter.eventually_cofinite.1 (hcj.2.and (hd.and hu)), fun v hv => not_not.1 hv⟩
  have hq : ∀ {v v₁ : RamanujanSelberg.Pl K}, Carries c.toRingHom v v₁ → RamanujanSelberg.q v₁ = RamanujanSelberg.q v := fun {v v₁} h => by
    obtain rfl := (show AutomorphicRepresentationsGL.Over c v v₁ from h).eq
    exact (AutomorphicRepresentationsGL.over_placeTransport c v₁).residue_card_eq_of_over
  have key : ∀ v v₁, Carries c.toRingHom v v₁ → v ∉ T → v₁ ∉ T → ∀ a, RamanujanSelberg.Sat v π.f.φ a →
      π.x = 0 ∧ RamanujanSelberg.Sat v₁ π.f.φ (a.map (·⁻¹)) := by
    intro v v₁ hv hvT hvT1 a ha
    obtain ⟨a1, ha1⟩ := (hT.2 v₁ hvT1).2.2
    obtain ⟨b, hb, eb⟩ := (hT.2 v hvT).1 v₁ _ hv ⟨a, ha, rfl⟩
    obtain ⟨b', hb', eb'⟩ := (hT.2 v₁ hvT1).2.1 _ ⟨a1, ha1, rfl⟩
    rw [ArtinGaloisProofs.e_tw.sat_unique π'.f.cusp.ne hb' hb, ← eb, Multiset.map_map, hq hv] at eb'
    have e : a.map (fun z => z * ((RamanujanSelberg.q v ^ (-π.x) : ℝ) : ℂ)) =
        a1.map (fun z => (z * ((RamanujanSelberg.q v ^ (-π.x) : ℝ) : ℂ))⁻¹) := eb'.symm
    set r : ℝ := RamanujanSelberg.q v ^ (-π.x) with hr
    have q0 : 0 < RamanujanSelberg.q v := lt_trans zero_lt_one (one_lt_residueCard₁₇ v)
    have r0 : 0 < r := Real.rpow_pos_of_pos q0 _
    have hh := congrArg (fun s : Multiset ℂ => ‖s.prod‖) e
    simp only [Multiset.prod_map_mul, Multiset.prod_map_inv, Multiset.map_id', Multiset.map_const',
      Multiset.prod_replicate, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0,
      norm_prod_one π.f.cusp ha, norm_prod_one π.f.cusp ha1, ha.1, ha1.1, one_mul] at hh
    have r1 : r = 1 := by
      have h2 : r ^ (π.f.n * 2) = 1 := by
        rw [pow_mul, sq, ← mul_inv_cancel₀ (pow_pos r0 π.f.n).ne']
        exact congrArg _ hh
      exact (pow_eq_one_iff_of_nonneg r0.le (by omega)).1 h2
    have hx : π.x = 0 := by
      have := congrArg Real.log r1
      rw [hr, Real.log_rpow q0, Real.log_one, mul_eq_zero, neg_eq_zero] at this
      exact this.resolve_right (Real.log_pos (one_lt_residueCard₁₇ v)).ne'
    refine ⟨hx, ?_⟩
    simp only [r1, Complex.ofReal_one, mul_one, Multiset.map_id'] at e
    rw [e, Multiset.map_map]
    simpa using ha1
  have hT0 : ∀ᶠ v in cofinite, v ∉ T := hT.1.compl_mem_cofinite
  have hev : ∀ᶠ v in cofinite, v ∉ T ∧ (AutomorphicRepresentationsGL.plE c).symm v ∉ T :=
    hT0.and ((AutomorphicRepresentationsGL.plE c).symm.injective.tendsto_cofinite.eventually hT0)
  have hcar : ∀ v v₁, Carries c.toRingHom v v₁ → (AutomorphicRepresentationsGL.plE c).symm v = v₁ := fun v v₁ h => by
    obtain rfl := (show AutomorphicRepresentationsGL.Over c v v₁ from h).eq
    exact Equiv.symm_apply_apply _ _
  refine ⟨?_, ?_⟩
  · have : Infinite (RamanujanSelberg.Pl K) := SymplecticTransfer.infPl
    obtain ⟨v, hv, hv'⟩ := hev.exists
    obtain ⟨a, ha⟩ := (hT.2 v hv).2.2
    refine (key v _ ?_ hv hv' a ha).1
    have h := AutomorphicRepresentationsGL.over_placeTransport c ((AutomorphicRepresentationsGL.plE c).symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h
  · filter_upwards [hev] with v hv v₁ a hc1 ha
    exact (key v v₁ hc1 hv.1 (hcar v v₁ hc1 ▸ hv.2) a ha).2

end ArtinGaloisProofs.SplitTateLocalConstantDuality
