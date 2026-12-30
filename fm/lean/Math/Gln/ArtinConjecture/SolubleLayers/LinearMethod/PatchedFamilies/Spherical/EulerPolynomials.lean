import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerPolynomialDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.HeckePolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
noncomputable section
namespace ArtinSoluble.SphericalTraceIntegrality
open Filter Topology Polynomial NumberField
open ArtinGalois.Fam (SatAt UnrAt hp)
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {w : RamanujanSelberg.Pl D.K}

theorem hp_eq (a) : hp J a = (Z.ofRoots a).map J.iC.symm.toRingHom := by simp [hp, Z.ofRoots, Polynomial.map_multiset_prod]
theorem coeff_hp (a i) : (hp J a).coeff i = (-1) ^ i * J.iC.symm (a.esymm i) := by simp [hp_eq, L.Fam.Tr.coeff_roots]
theorem coeff_big {a i} (h : SatAt w φ a) (lt : D.N < i) : (hp J a).coeff i = 0 := by
  obtain ⟨_, -, -, e, -⟩ := h
  simp [coeff_hp, Multiset.esymm, Multiset.powersetCard_eq_empty _ (e.trans_lt lt)]

theorem exists_poly {a : Ap 𝓕 → ℕ → Multiset ℂ} (sat : ∀ j, ∀ᶠ n in NatHyperfilter, SatAt w (j.φ n) (a j n)) (s : ℕ → Ql J.p)
    (h : ∀ i ≤ D.N, IsHeckeInterpolated fun j n => s i * J.iC.symm ((a j n).esymm i)) :
    ∃ P : 𝓕.TT[X], P.natDegree ≤ D.N ∧ ∀ j i, Tendsto (fun n => s i * (hp J (a j n)).coeff i) NatHyperfilter (𝓝 (j.x (P.coeff i))) := by
  choose! b h using h
  refine ⟨∑ i ≤ D.N, monomial i ((-1) ^ i * b i), natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_monomial_le _).trans (Finset.mem_Iic.1 m), fun j i => ?_⟩
  simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_Iic]
  split_ifs with le
  · simpa only [coeff_hp, map_mul, map_pow, map_neg, map_one, mul_left_comm] using (h i le j).const_mul ((-1) ^ i)
  · exact tendsto_nhds_of_eventually_eq ((sat j).mono fun n s => by simp [coeff_big s (not_le.1 le)])

theorem in_S0 (m : ↑J.p ∈ w.asIdeal) (n : ¬ D.LiesAbovePlaceSet₂ D.P w) : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
  obtain ⟨v, rfl⟩ := Main.LayerFamilies.place_surjective₃ w
  have o : ArtinGalois.Fam.PlaceLiesAbove (Main.LayerFamilies.pl D.K v) (Main.LayerFamilies.pl D.F v) := ⟨v.ideal, inferInstance, rfl, rfl⟩
  exact ⟨_, ⟨D.hS0 _ (Main.LayerFamilies.natCast_mem_place_iff.2 (Main.LayerFamilies.natCast_mem_place_iff.1 m)), fun k => n ⟨_, k, o⟩⟩, o⟩

theorem unr_of_max {n χ} (f : ArtinGalois.Fam.IsForm n χ φ) (sp : ArtinGalois.Aut.Sph φ) (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (max : ¬ D.nn ≤ (w.under (𝓞 D.F)).asIdeal) : UnrAt w φ := by
  have pos := (ArtinGalois.Fam.lastIndex₂ D).pos
  obtain ⟨cu, -, -, -, ⟨ψ, m, ne, fix⟩, -⟩ := f
  obtain ⟨σ, l⟩ : ∃ σ, ArtinGalois.Aut.Loc w φ σ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex ⟨D.N, pos, φ, cu⟩ sp w
  obtain ⟨y, my, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.nontrivial_iff_ne_bot.1
    (Module.nontrivial_of_finrank_pos (ArtinGaloisProofs.LocalFixedSpaceDimension.pos_dim pos cu sp m ne w σ l (fix w hw))))
  obtain ⟨x, mx, nx⟩ := SetLike.not_le_iff_exists.1 max
  have one : 1 ≤ Valued.v (ArtinGalois.Fam.baseToCompletion (D := D) w x) := by
    rw [ArtinGalois.Fam.baseToCompletion, WeilDeligneTheory.F.val_alg]; exact not_lt.1 fun h => nx ((w.valuation_lt_one_iff_mem (K := D.K) (algebraMap _ _ x)).1 h)
  refine ArtinGaloisProofs.GenEigenspaceTensorSums.satAt_of_fix pos ⟨cu, sp⟩ l y0 fun g m => mem_fix.1 my g ?_
  have m := (ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ w g).1 m
  exact ⟨m.1, m.2, fun i j => ⟨x, mx, (Valuation.map_sub_le _ (m.1 i j) (by split_ifs <;> simp)).trans one⟩⟩

end ArtinSoluble.SphericalTraceIntegrality
