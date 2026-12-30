import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.PointSumsAsDivisors
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.PointClass
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.AlgebraicDivisorDensity
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U5Ui0
variable {K : Type} [NormedCommRing K]

theorem isUnit_prod_and_cl_prod (C : Ce K) (hN1 : N1) {ι : Type} (F : Finset ι) (x : ι → K) (h : ∀ q ∈ F, IsUnit (x q)) :
    IsUnit (∏ q ∈ F, x q) ∧ C.cl (∏ q ∈ F, x q) = ∑ q ∈ F, C.cl (x q) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact ⟨isUnit_one, class_eq_zero_of_mem_A_or_B hN1 C (one_mem_one_units) (Or.inl C.A.one_mem)⟩
  | insert q F hq ih =>
    obtain ⟨i1, i2⟩ := ih fun q' h' => h q' (Finset.mem_insert_of_mem h')
    have hq1 := h q (Finset.mem_insert_self q F)
    rw [Finset.prod_insert hq, Finset.sum_insert hq, ((hN1 K C).2.1 _ _ hq1 i1).1, i2]
    exact ⟨hq1.mul i1, rfl⟩

end U5Ui0
section U5Ui
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem map_divisor_eq_pushed_places (hN1 : N1) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (ζ : S.K ≃+* S.K)
    (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c)) (hσ : Iso σ) (ht : s.σ M.t = M.t) (hz' : IsIsometricSubstitutionExtension₂ S X s σ ζ)
    (s' : Module.End ℚ_[l] S.Z)
    (h1 : ∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s' z) n = S.C.toCe.cl (ζ u))
    (z : S.Z) (n : ℕ) {ι : Type} (Fs : Finset ι) (mm : ι → ℤ) (jq : ι → Fin (r + 1)) (zq : ι → Ω)
    (hzq : ∀ q ∈ Fs, ‖b.j (zq q)‖ < 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : S.at z n - ∑ q ∈ Fs, mm q • S.C.toCe.cl (S.C.pt (jq q) (b.j (zq q))) ∈ S.C.toCe.G δ) :
    ∃ (j1 : ι → Fin (r + 1)) (z1 z0 : ι → Ω), (∀ q ∈ Fs, ‖b.j (z1 q)‖ < 1 ∧ ‖b.j (z0 q)‖ < 1 ∧
      HPlace.push s (X.Q (jq q) (zq q)) = X.Q (j1 q) (z1 q) ∧ HPlace.push s (X.Q (jq q) 0) = X.Q (j1 q) (z0 q)) ∧
      S.at (s' z) n - ∑ q ∈ Fs, mm q • (S.C.toCe.cl (S.C.pt (j1 q) (b.j (z1 q))) -
        S.C.toCe.cl (S.C.pt (j1 q) (b.j (z0 q)))) ∈ S.C.toCe.G δ := by
  choose! j1 z1 z0 hz1 hz0 hp1 hp0 hcl using fun q (hq : q ∈ Fs) =>
    substitution_pointClass_eq_sub S X s g σ ζ hs hg hσ ht hz' (jq q) (zq q) (hzq q hq)
  refine ⟨j1, z1, z0, fun q hq => ⟨hz1 q hq, hz0 q hq, hp1 q hq, hp0 q hq⟩, ?_⟩
  haveI : IsUltrametricDist S.K := S.C.toCe.um.1
  set pw : ι → S.K := fun q => S.C.pt (jq q) (b.j (zq q)) with hpwd
  have hpw : ∀ q ∈ Fs, U1 (pw q) := fun q hq => principalUnit_pt S.C (jq q) (hzq q hq)
  have hun : ∀ {x : S.K}, U1 x → IsUnit x := fun hx => principalUnit_isUnit S.C.toCe hx
  set Pp := ∏ q ∈ Fs, pw q ^ (mm q).toNat with hPp
  set Nn := ∏ q ∈ Fs, pw q ^ (-mm q).toNat with hNn
  have hPpU : U1 Pp := oneUnit_prod S.C.toCe Fs _ fun q hq => oneUnit_pow₃ S.C.toCe (hpw q hq) _
  have hNnU : U1 Nn := oneUnit_prod S.C.toCe Fs _ fun q hq => oneUnit_pow₃ S.C.toCe (hpw q hq) _
  have hcl1 : S.C.toCe.cl (1 : S.K) = 0 := class_eq_zero_of_mem_A_or_B hN1 S.C.toCe one_mem_one_units (Or.inl S.C.toCe.A.one_mem)
  have hcls : S.C.toCe.cl Pp - S.C.toCe.cl Nn = ∑ q ∈ Fs, mm q • S.C.toCe.cl (pw q) := by
    rw [class_prod_eq_sum S.C.toCe hN1 Fs _ (fun q hq => oneUnit_pow₃ S.C.toCe (hpw q hq) _),
      class_prod_eq_sum S.C.toCe hN1 Fs _ (fun q hq => oneUnit_pow₃ S.C.toCe (hpw q hq) _), ← sum_toNat_smul_sub_sum_neg_toNat_smul Fs mm]
    congr 1 <;> refine Finset.sum_congr rfl fun q hq => class_pow_eq_smul S.C.toCe hN1 (hun (hpw q hq)) _
  rw [← hcls] at h
  obtain ⟨ze, -, hz1e, hzδ, hze⟩ := (((hN1 S.K S.C.toCe).2.2 δ hδ0).1 _).1 h
  have hzU : U1 (1 + ze) := by show ‖1 + ze - 1‖ < 1; rwa [add_sub_cancel_left]
  obtain ⟨v, hv1, hvN, -⟩ := (hN1 S.K S.C.toCe).1 Nn hNnU
  have hvU : U1 v := lt_of_le_of_lt hv1 hNnU
  set u := Pp * (1 + ze) * v with hud
  have huU : U1 u := oneUnit_mul₃ S.C.toCe (oneUnit_mul₃ S.C.toCe hPpU hzU) hvU
  have hmulU : ∀ {x y : S.K}, IsUnit x → IsUnit y → S.C.toCe.cl (x * y) = S.C.toCe.cl x + S.C.toCe.cl y :=
    fun hx hy => ((hN1 S.K S.C.toCe).2.1 _ _ hx hy).1
  have hclv : S.C.toCe.cl v = -S.C.toCe.cl Nn := by
    have := hmulU (hun hNnU) (hun hvU)
    rw [hvN, hcl1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have limitVector_eventually : S.C.toCe.cl u = S.at z n := by
    rw [hud, hmulU ((hun hPpU).mul (hun hzU)) (hun hvU), hmulU (hun hPpU) (hun hzU), hclv, ← hze]; abel
  have hs' := h1 z n u huU limitVector_eventually.symm
  have hζu : ∀ {x : S.K}, IsUnit x → IsUnit (ζ x) := fun hx => hx.map ζ
  have hζ1 : ‖ζ (1 + ze) - 1‖ ≤ δ := by
    rw [map_add, map_one, add_sub_cancel_left]; exact (hz'.2.1 ze).1.trans hzδ
  have hζU : U1 (ζ (1 + ze)) := lt_of_le_of_lt hζ1 hδ1
  have hζG : S.C.toCe.cl (ζ (1 + ze)) ∈ S.C.toCe.G δ := AddSubgroup.subset_closure ⟨_, ⟨hζU, hζ1⟩, rfl⟩
  have hζv : S.C.toCe.cl (ζ v) = -S.C.toCe.cl (ζ Nn) := by
    have := hmulU (hζu (hun hNnU)) (hζu (hun hvU))
    rw [← map_mul, hvN, map_one, hcl1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have hζprod : ∀ (e : ι → ℕ), S.C.toCe.cl (ζ (∏ q ∈ Fs, pw q ^ e q)) = ∑ q ∈ Fs, e q • S.C.toCe.cl (ζ (pw q)) := by
    intro e
    rw [map_prod, (isUnit_prod_and_cl_prod S.C.toCe hN1 Fs _ (fun q hq => by rw [map_pow]; exact (hζu (hun (hpw q hq))).pow _)).2]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [map_pow, class_pow_eq_smul S.C.toCe hN1 (hζu (hun (hpw q hq)))]
  have hclζu : S.C.toCe.cl (ζ u) = ∑ q ∈ Fs, mm q • S.C.toCe.cl (ζ (pw q)) + S.C.toCe.cl (ζ (1 + ze)) := by
    rw [hud, map_mul, map_mul, hmulU ((hζu (hun hPpU)).mul (hζu (hun hzU))) (hζu (hun hvU)),
      hmulU (hζu (hun hPpU)) (hζu (hun hzU)), hζv, hPp, hNn, hζprod, hζprod, ← sum_toNat_smul_sub_sum_neg_toNat_smul Fs mm]
    abel
  rw [hs', hclζu, Finset.sum_congr rfl (fun q hq => by rw [hcl q hq]), add_sub_cancel_left]
  exact hζG

end U5Ui
end PadicSections.G.LocalCurveModels
