import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnPicard.CoordinateLifts
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section O
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem reductionMap_mem_degreeZero (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (i : Fin M.n) (x : M.SameComponentClasses) : φ x i ∈ P0 κ (M.Fb i) := by
  let K : AddSubgroup M.SameComponentClasses := (P0 κ (M.Fb i)).comap ((Pi.evalAddMonoidHom (fun i => Pic κ (M.Fb i)) i).comp φ)
  have hle : M.SameComponentClasses ≤ K.map M.SameComponentClasses.subtype := (AddSubgroup.closure_le (K.map M.SameComponentClasses.subtype)).2 (by
    rintro _ ⟨Q, Q', ⟨i', W⟩, ⟨i'', W'⟩, hw, hw', hQ, hQ', hii, rfl⟩
    change i' = i'' at hii
    subst hii
    have hm : df Q Q' ∈ M.SameComponentClasses := AddSubgroup.subset_closure ⟨Q, Q', ⟨i', W⟩, ⟨i', W'⟩, hw, hw', hQ, hQ', rfl, rfl⟩
    refine ⟨⟨df Q Q', hm⟩, ?_, rfl⟩
    change φ ⟨df Q Q', hm⟩ i ∈ P0 κ (M.Fb i)
    rw [hφ Q Q' i' W W' hm hw hw' hQ hQ']
    by_cases h : i = i'
    · subst h; rw [Pi.single_eq_same]; exact AddSubgroup.subset_closure ⟨W, W', rfl⟩
    · rw [Pi.single_eq_of_ne h]; exact zero_mem _)
  obtain ⟨x', hx', hxx⟩ := hle x.2
  have : x' = x := Subtype.ext hxx
  rw [← this]; exact hx'

theorem reductionMap_unique (φ ρ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (hρ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → ρ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (x : M.SameComponentClasses) : ρ x = φ x := by
  have hle : M.SameComponentClasses ≤ (ρ - φ).ker.map M.SameComponentClasses.subtype := (AddSubgroup.closure_le ((ρ - φ).ker.map M.SameComponentClasses.subtype)).2 (by
    rintro _ ⟨Q, Q', ⟨i', W⟩, ⟨i'', W'⟩, hw, hw', hQ, hQ', hii, rfl⟩
    change i' = i'' at hii
    subst hii
    have hm : df Q Q' ∈ M.SameComponentClasses := AddSubgroup.subset_closure ⟨Q, Q', ⟨i', W⟩, ⟨i', W'⟩, hw, hw', hQ, hQ', rfl, rfl⟩
    refine ⟨⟨df Q Q', hm⟩, ?_, rfl⟩
    change (ρ - φ) ⟨df Q Q', hm⟩ = 0
    rw [AddMonoidHom.sub_apply, hρ Q Q' i' W W' hm hw hw' hQ hQ', hφ Q Q' i' W W' hm hw hw' hQ hQ', sub_self])
  obtain ⟨x', hx', hxx⟩ := hle x.2
  have : x' = x := Subtype.ext hxx
  have h2 : (ρ - φ) x' = 0 := hx'
  rw [AddMonoidHom.sub_apply, sub_eq_zero] at h2
  rw [← this]; exact h2
end O

theorem py_of_d3_of_b1_of_b3_of_rd_of_fb (hD3 : D3) (hB1 : B1) (hB3 : B3) (hRD : ReductionOfClasses) (hFB : ArtinSchreierPicard.FrobeniusLiftExists₂) : AuxiliaryPrimeStatement := by
  intro l _ Ω κ F _ _ _ _ b M k τ a ε p J φ hRa hS hp hpl hφ
  have hA := hRa.1
  have hF : IsFunField Ω F := hA.ff.2.1
  have : IsAlgClosed Ω := hA.ff.1
  have hl : l.Prime := Fact.out
  obtain ⟨σa, f0, hf0, hσa, hfra⟩ := (hFB l).1 k
  have hσ4 : IsIsometryFixingField k (σa ^ 4) := gk_pow₃ k σa hσa 4
  have hfr4 : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖(σa ^ 4) c - c ^ l ^ (f0 * 4)‖ < 1 := norm_pow_apply_sub_frobenius_pow_lt_one σa f0 hσa.1 hfra 4
  choose n Nb u u' hNb hB using fun i => exists_points_of_isSupersingularParameter hB1 hB3 b M a ε hS i
  choose T hT using fun i j => exists_finset_lift_coordinates M a i (u i j)
  choose T' hT' using fun i j => exists_finset_lift_coordinates M a i (u' i j)
  obtain ⟨N, hN, hfix⟩ := exists_pow_fixes_finset b.j k τ hA (σa ^ 4) hσ4
    (J ∪ Finset.univ.biUnion (fun i => Finset.univ.biUnion (fun j => T i j ∪ T' i j)))
  set σ := (σa ^ 4) ^ N with hσdef
  set f := f0 * N with hfdef
  have hf : 0 < f := Nat.mul_pos hf0 hN
  have hσ : IsIsometryFixingField k σ := gk_pow₃ k _ hσ4 N
  have hfr : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (4 * f)‖ < 1 := by
    intro c hc; rw [show 4 * f = f0 * 4 * N by rw [hfdef]; ring]
    exact norm_pow_apply_sub_frobenius_pow_lt_one (σa ^ 4) (f0 * 4) hσ4.1 hfr4 N c hc
  have hJ : ArtinSchreierPicard.Fx J (τ σ) := fun z hz => hfix z (Finset.mem_union_left _ hz)
  have hFo : ∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * (2 * f))) (InducedResidueAutomorphism M hRa σ hσ i) := fun i => by
    rw [show 2 * (2 * f) = 4 * f by ring]; exact inducedResidueAutomorphism_frobenius M hRa σ hσ (4 * f) hfr i
  have hRt : ∀ i j, HasCoordsIn₂ {z | (InducedResidueAutomorphism M hRa σ hσ i).σ z = z} (u i j) ∧
      HasCoordsIn₂ {z | (InducedResidueAutomorphism M hRa σ hσ i).σ z = z} (u' i j) := by
    intro i j
    have key : ∀ c ∈ T i j ∪ T' i j, (InducedResidueAutomorphism M hRa σ hσ i).σ (M.red i c) = M.red i c := by
      intro c hc
      rw [← red_galois_eq_inducedResidueAutomorphism, hfix c (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩⟩))]
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · obtain ⟨⟨cx, hcx, rfl⟩, ⟨cy, hcy, rfl⟩⟩ := hT i j x y hxy
      exact ⟨key cx (Finset.mem_union_left _ hcx), key cy (Finset.mem_union_left _ hcy)⟩
    · obtain ⟨⟨cx, hcx, rfl⟩, ⟨cy, hcy, rfl⟩⟩ := hT' i j x y hxy
      exact ⟨key cx (Finset.mem_union_right _ hcx), key cy (Finset.mem_union_right _ hcy)⟩
  choose cp hcp0 hcp using fun i => hB i (InducedResidueAutomorphism M hRa σ hσ i) (2 * f) (by omega) (hFo i) (hRt i)
  obtain ⟨ρ, C, hρ, hRDc⟩ := hRD l Ω κ F b M
  set Q : ℕ := l ^ (2 * f) with hQdef
  set P : Polynomial ℤ := ∏ i, cp i with hPdef
  set NN : ℕ := ∏ i, Nb i with hNNdef
  set m : ℤ := (l : ℤ) ^ C * ((Q : ℤ) - (l : ℤ) ^ (4 * f)) * P.eval (Q : ℤ) * NN with hmdef
  have hεl : ((ε : ℤ) * l) ^ (2 * f) = (Q : ℤ) := by
    have hε2 : (ε : ℤ) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    rw [hQdef, pow_mul, mul_pow, hε2, one_mul]; push_cast; rw [← pow_mul]
  have hm : m ≠ 0 := by
    have h1 : (l : ℤ) ^ C ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
    have h2 : (Q : ℤ) - (l : ℤ) ^ (4 * f) ≠ 0 := by
      have : (Q : ℤ) < (l : ℤ) ^ (4 * f) := by
        rw [hQdef]; push_cast
        exact pow_lt_pow_right₀ (by exact_mod_cast hl.one_lt) (by omega)
      omega
    have h3 : P.eval (Q : ℤ) ≠ 0 := by
      rw [hPdef, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro i _; rw [← hεl]; exact hcp0 i
    have h4 : (NN : ℤ) ≠ 0 := by
      rw [hNNdef]; push_cast; exact Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (hNb i).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  refine ⟨m.natAbs.factorization p, fun x n0 hxn hxu => ?_⟩
  let S : Pic Ω F →+ Pic Ω F := Pic.push (τ σ)
  let SPm : M.SameComponentClasses →+ M.SameComponentClasses := (S.comp M.SameComponentClasses.subtype).codRestrict M.SameComponentClasses (fun y => push_galois_mem_reducibleClasses M hRa σ hσ y.1 y.2)
  let TT : (∀ i, Pic κ (M.Fb i)) →+ (∀ i, Pic κ (M.Fb i)) :=
    AddMonoidHom.pi (fun i => (Pic.push (InducedResidueAutomorphism M hRa σ hσ i)).comp (Pi.evalAddMonoidHom (fun i => Pic κ (M.Fb i)) i))
  set yP : M.SameComponentClasses := Polynomial.aeval (SPm.toIntLinearMap : Module.End ℤ _) P (NN • x) with hyPdef
  have hy1 : yP.1 = Polynomial.aeval (S.toIntLinearMap : Module.End ℤ _) P (NN • x.1) :=
    map_aeval_toIntLinearMap_of_semiconj SPm S M.SameComponentClasses.subtype (fun _ => rfl) P (NN • x)
  have hφy : φ yP = Polynomial.aeval (TT.toIntLinearMap : Module.End ℤ _) P (φ (NN • x)) :=
    map_aeval_toIntLinearMap_of_semiconj SPm TT φ (fun y => reductionMap_push_galois M hRa σ hσ φ hφ y.1 y.2) P (NN • x)
  have hφ0 : φ yP = 0 := by
    rw [hφy]
    funext i
    rw [show (Polynomial.aeval (TT.toIntLinearMap : Module.End ℤ _) P (φ (NN • x))) i =
        Polynomial.aeval ((Pic.push (InducedResidueAutomorphism M hRa σ hσ i)).toIntLinearMap : Module.End ℤ _) P (φ (NN • x) i) from
      map_aeval_toIntLinearMap_of_semiconj TT (Pic.push (InducedResidueAutomorphism M hRa σ hσ i)) (Pi.evalAddMonoidHom (fun i => Pic κ (M.Fb i)) i) (fun _ => rfl) P _]
    rw [map_nsmul, Pi.smul_apply]
    rw [hPdef, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, Module.End.mul_apply]
    rw [hNNdef, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm, mul_smul]
    have hv : (∏ j ∈ Finset.univ.erase i, Nb j) • φ x i ∈ P0 κ (M.Fb i) := nsmul_mem (reductionMap_mem_degreeZero M φ hφ i x) _
    have hpu : ∀ j, pu a (u' i j) ((∏ j ∈ Finset.univ.erase i, Nb j) • φ x i) = 0 := fun j => by
      rw [map_nsmul, hxu i (u' i j), smul_zero]
    rw [hcp i _ hv hpu, map_zero]; rfl
  have hρ0 : ρ yP = 0 := by rw [reductionMap_unique M φ ρ hφ hρ yP, hφ0]
  have hE1 := LtL_auxiliaryPrimeStatement_P_pfnz hD3 b M k τ hRa J σ hσ f hf hfr hJ (hRDc k τ σ (4 * f) yP hRa hσ hfr hρ0)
  have hZ0 : ∀ y ∈ M.SameComponentClasses, HasDegreeZeroRepresentative y := hasDegreeZeroRepresentative_of_mem_closure _ (by
    rintro _ ⟨Q, Q', w, w', -, -, -, -, -, rfl⟩; exact hasDegreeZeroRepresentative_placeDifference hF Q Q')
  have hE2 := push_sub_pow_smul_mem_nz b.j k τ hA J σ hσ f hf hfr hJ yP.1 (hZ0 _ yP.2)
  have hE3 := aeval_sub_eval_smul_mem (ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J) S Q (· ∈ M.SameComponentClasses) (fun y hy => push_galois_mem_reducibleClasses M hRa σ hσ y hy)
    (fun y hy => push_sub_pow_smul_mem_nz b.j k τ hA J σ hσ f hf hfr hJ y (hZ0 y hy)) P (NN • x.1) (nsmul_mem x.2 _)
  rw [← hy1] at hE3
  have hmx : m • x.1 ∈ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J := by
    have e : m • x.1 = (l ^ C • (S yP.1 - l ^ (4 * f) • yP.1) - l ^ C • (S yP.1 - Q • yP.1)) -
        ((l : ℤ) ^ C * ((Q : ℤ) - (l : ℤ) ^ (4 * f))) • (yP.1 - (P.eval (Q : ℤ)) • (NN • x.1)) := by
      rw [hmdef]
      simp only [← natCast_zsmul, smul_sub, smul_smul]
      push_cast
      module
    rw [e]
    exact sub_mem (sub_mem hE1 (nsmul_mem hE2 _)) (zsmul_mem hE3 _)
  have hxn' : p ^ n0 • x.1 = 0 := by
    have := congrArg Subtype.val hxn; simpa using this
  exact pow_factorization_smul_mem_of_smul_mem (ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J) hp m hm x.1 hmx hxn'
end PadicSections.G.LocalCurveModels
