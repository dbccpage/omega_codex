import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.SenDataFromTilt.Stmt Polynomial IntermediateField
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem ringHom_aeval_int_comm {R S : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S]
    (f : R →+* S) (x : R) (P : ℤ[X]) : f (aeval x P) = aeval (f x) P := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]

theorem inertia_smul_algebraMap_padicAlgCl (σ : padicInertiaSubgroup p) (a : PadicAlgCl p) :
    σ • algebraMap (PadicAlgCl p) ℂ_[p] a =
      algebraMap (PadicAlgCl p) ℂ_[p] ((σ : padicAbsGaloisGroup p) a) := by
  rw [← PadicComplex.coe_eq, ← PadicComplex.coe_eq]
  exact padicAbsGalois_smul_coe (σ : padicAbsGaloisGroup p) a

theorem periodsPointwise_of_frobeniusEquationSolutions (hB : cyclotomicWittMapValues p k) (hA : artinSchreierTiltEquations p) (hS : frobeniusEquationSolutions p k) (hK : thetaKernelPrincipal p k)
    (hQ : thetaConormalCyclotomicCharacter p k) (hV : thetaValuesOfSolutions p k) (hL : conjugateLimitFamily p) : periodsPointwise p k := by
  classical
  intro ζ hζ
  have hinj : Function.Injective (algebraMap (PadicAlgCl p) ℂ_[p]) := RingHom.injective _
  have h0 : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] ζ) (p ^ (k + 1)) :=
    hζ.map_of_injective hinj
  have hg : ∀ g : padicAbsGaloisGroup p,
      IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] (g ζ)) (p ^ (k + 1)) := fun g =>
    (hζ.map_of_injective g.injective).map_of_injective hinj
  obtain ⟨hne, hlt, -⟩ := hB.pi_norm _ _ h0 h0
  obtain ⟨α, hα⟩ := hA.root _ hlt.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [untiltHom_zero, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)] at hα
    exact hne hα.symm
  obtain ⟨y, hy, hyr⟩ := hS.ex α hα0
  obtain ⟨Q, hQ0, hQ1⟩ := hQ _ h0 α hα
  have hyne : ∀ g : padicAbsGaloisGroup p, cyclotomicWittTheta k _ (hg g) y ≠ 0 := fun g =>
    hV.ne _ _ h0 (hg g) α y hα hy hyr
  refine ⟨fun g => if g ζ = ζ then cyclotomicWittTheta k _ (hg g) y / Q else cyclotomicWittTheta k _ (hg g) y, ?_, ?_⟩
  · intro g
    dsimp only
    split_ifs
    · exact div_ne_zero (hyne g) hQ0
    · exact hyne g
  intro σ hσ
  have hfix0 : σ • algebraMap (PadicAlgCl p) ℂ_[p] ζ = algebraMap (PadicAlgCl p) ℂ_[p] ζ := by
    rw [inertia_smul_algebraMap_padicAlgCl, hσ]
  have hfix : ∀ g : padicAbsGaloisGroup p, σ • algebraMap (PadicAlgCl p) ℂ_[p] (g ζ) =
      algebraMap (PadicAlgCl p) ℂ_[p] (g ζ) := by
    intro g
    have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one
      (hζ.map_of_injective g.injective).pow_eq_one
    have hi' : g ζ = ζ ^ i := hi.symm
    rw [inertia_smul_algebraMap_padicAlgCl, hi', map_pow, hσ]
  obtain ⟨a, ha⟩ := hK.act _ h0 α hα σ hfix0
  have hϖ : ‖untiltHom p (α ^ (p - 1))‖ < 1 := by rw [map_pow, hα]; exact hlt
  obtain ⟨b, hb⟩ := hS.prod (α ^ (p - 1)) a hϖ
  have hval := fun g : padicAbsGaloisGroup p => hV.w _ _ h0 (hg g) α σ _ b hα hfix0 ha hb
  have hQ2 := hQ1 σ _ hfix0 ha
  set v := 1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * a with hv
  set w := 1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b with hw
  have hy' : cyclotomicWittFrobenius p k (w * cyclotomicWittAction p k σ y) = cyclotomicWittXi k α * (w * cyclotomicWittAction p k σ y) := by
    rw [map_mul, ← hB.act_phi, hy, map_mul, ha]
    linear_combination (-(cyclotomicWittXi k α * cyclotomicWittAction p k σ y)) * hb
  obtain ⟨c, hc, hcg⟩ := hL ζ (fun g => cyclotomicWittTheta k _ (hg g) y)
    (fun g => cyclotomicWittTheta k _ (hg g) (w * cyclotomicWittAction p k σ y)) _ hlt (hyne 1) (by
      intro N
      obtain ⟨P, r, hP⟩ := hS.rank α y _ hy hyr hy' N
      refine ⟨P, fun g => ?_⟩
      rw [hP, map_add, map_mul, map_mul, map_pow, ringHom_aeval_int_comm, ringHom_aeval_int_comm, hB.th_z, cyclotomicWittRootSubOne, map_sub,
        map_one, hB.th_z, add_sub_cancel_left, norm_mul, norm_pow, (hB.pi_norm _ _ h0 (hg g)).2.2]
      exact mul_le_of_le_one_right (by positivity) (hB.th_le _ _ _))
  refine ⟨c, hc, fun g => ?_⟩
  have e := hcg g
  dsimp only at e ⊢
  rw [map_mul, hB.th_act _ _ _ _ (hfix g), (hval g).1] at e
  split_ifs with hgz
  · have hth : cyclotomicWittTheta k _ (hg g) v = cyclotomicWittTheta k _ h0 v := by congr 2; rw [hgz]
    rw [hth] at e
    have hu : AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
        AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hsQ : σ • Q ≠ 0 := (map_ne_zero (galoisRingEquivCp p σ)).2 hQ0
    have hd : σ • (cyclotomicWittTheta k _ (hg g) y / Q) = σ • cyclotomicWittTheta k _ (hg g) y / σ • Q :=
      map_div₀ (galoisRingEquivCp p σ) _ _
    rw [hd, div_eq_iff hsQ]
    field_simp
    linear_combination (-(σ • cyclotomicWittTheta k _ (hg g) y) * Q) * hu -
      (σ • cyclotomicWittTheta k _ (hg g) y) * AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * hQ2 +
      AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (σ • Q) * e
  · rw [(hval g).2 (fun h => hgz (hinj h)), one_mul] at e
    rw [mul_one, e]

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
