import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.NonEisensteinEigenclasses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CuspidalOrIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.NonEisensteinSystem
open ArtinGalois.HarmonicCochainModel

theorem eq_ev {E : CharactersWithLocalConditions.Fld} [NumberField E] (v : AdelicSymplecticBasics.Pl E) {N : ℕ} {s t : Multiset ℂ}
    (hs : s.card = N) (ht : t.card = N) (h : ∀ k ∈ Finset.Icc 1 N, UnitaryTraceFormula.ev v N k s = UnitaryTraceFormula.ev v N k t) : s = t := by
  refine ArtinGaloisProofs.l1a.eq_esymm hs ht fun k hk => ?_
  have h1 := h k hk
  rw [ArtinGaloisProofs.l1c.ev_eq, ArtinGaloisProofs.l1c.ev_eq] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (SymplecticTransfer.residueCard_pos₃ v)))) h1

theorem core {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (hN : 0 < N) (P : AutomorphicRepresentationsGL.Cusp E (Fin N))
    (S : Finset (AdelicSymplecticBasics.Pl E)) (c : AdelicSymplecticBasics.Pl E → ℕ → ℂ)
    (h : ∀ v ∉ S, AutomorphicTensorProduct.SphI ({AutomorphicTensorProduct.cf P hN} : AutomorphicTensorProduct.Isob E) v ∧
      ∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf P hN} : AutomorphicTensorProduct.Isob E) v)) :
    ¬ ArtinGalois.RCt.IsIsobaricSystem N 2 S c := by
  rintro ⟨Bi, hr, hrk, -, hB⟩
  obtain ⟨u, x, hu, hux⟩ := ArtinGaloisProofs.l1c.unit_sat (AutomorphicTensorProduct.cf P hN)
  obtain ⟨f, hf1, hf2, -⟩ := RamanujanSelberg.up E ⟨⟨u.rk, u.f⟩, u.2, hu⟩
  obtain ⟨Sb, hSb, hsat⟩ := ArtinGaloisProofs.WeightConventionPairing.exists_card_eq_and_satake_of_isobaric Bi
  have hev : ∀ᶠ w in cofinite, w ∉ S := S.finite_toSet.eventually_cofinite_notMem
  refine ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum E f ⟨Sb.r, Sb.f, fun j => Sb.x j - x⟩ ?_ (fun j => ?_) (hSb.symm ▸ hr) ?_
  · exact hux.mono fun w hw => ⟨_, hf2 w hw.1⟩
  · refine hev.mono fun w hw => ?_
    obtain ⟨b, hb, -⟩ := hsat w (hB w hw).1
    exact ⟨b j, hb j⟩
  · obtain ⟨π, hπu, hl⟩ := RamanujanSelberg.down E f
    filter_upwards [hev, hux] with w hw hwx a ha
    obtain ⟨hsp, hev1⟩ := h w hw
    have e1 := ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds E f.n f.φ π w hl).1 a ha).2
    have e2 := ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds E f.n f.φ π w hl).1 _ (hf2 w hwx.1)).2
    have ea : a = AutomorphicTensorProduct.sat (u.f.loc w) := e1.symm.trans e2
    have eI : AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf P hN} : AutomorphicTensorProduct.Isob E) w = AutomorphicTensorProduct.sat (P.loc w) := by simp [AutomorphicTensorProduct.satI]
    have eB : AutomorphicTensorProduct.satI Bi w = AutomorphicTensorProduct.sat (P.loc w) := by
      refine eq_ev w ((ArtinGaloisProofs.l1a.card_satake_eq_rank Bi (hB w hw).1).trans hrk)
        (BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob P hN (hsp _ (Multiset.mem_singleton_self _))) fun k hk => ?_
      rw [← eI, ← hev1 k hk, (hB w hw).2 k hk]
    obtain ⟨b, hb, e⟩ := hsat w (hB w hw).1
    refine ⟨b, hb, ?_⟩
    have q0 : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
    have e' := (eB.trans hwx.2).symm.trans e
    have e3 := congrArg (Multiset.map (fun z : ℂ => z * (((SymplecticTransfer.qv w) ^ x : ℝ) : ℂ))) e'
    have inv : ((AutomorphicTensorProduct.sat (u.f.loc w)).map fun z : ℂ => z * (((SymplecticTransfer.qv w) ^ (-x) : ℝ) : ℂ)).map
        (fun z : ℂ => z * (((SymplecticTransfer.qv w) ^ x : ℝ) : ℂ)) = a := by
      rw [Multiset.map_map, ea]
      conv_rhs => rw [← Multiset.map_id (AutomorphicTensorProduct.sat (u.f.loc w))]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [Function.comp, id, mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add q0, neg_add_cancel,
        Real.rpow_zero, Complex.ofReal_one, mul_one]
    rw [inv] at e3
    rw [e3, ← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    show z * ((RamanujanSelberg.q w ^ (-Sb.x j) : ℝ) : ℂ) * (((SymplecticTransfer.qv w) ^ x : ℝ) : ℂ) = z * ((RamanujanSelberg.q w ^ (-(Sb.x j - x)) : ℝ) : ℂ)
    have eq : (RamanujanSelberg.q w : ℝ) = SymplecticTransfer.qv w := rfl
    rw [eq, mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add q0]
    congr 3
    ring

end ArtinGaloisProofs.NonEisensteinSystem

open ArtinGaloisProofs.NonEisensteinSystem in
theorem ArtinGalois.HarmonicCochainModel.nonEisM_holds : ArtinGalois.HarmonicCochainModel.NonEisM := by
  unfold ArtinGalois.HarmonicCochainModel.NonEisM
  intro _ B D Uw S A M
  refine core M.n.succ_pos M.Pi M.S0 _ ?_
  intro v hv
  have hk := ArtinGaloisProofs.WeightConventionPairing.loc_sat M.n.succ_pos M.a (ArtinGalois.HarmonicCochainModel.thA D M.S0 (M.n + 1) A)
    (fun v j => if h : v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 then MvPolynomial.X (⟨v, h.1⟩, ⟨j - 1, by omega⟩) else 0)
    M.hLev (fun v hv j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
      have := M.sph (⟨v, hv⟩, ⟨j - 1, by omega⟩)
      simp only [Nat.sub_add_cancel j1] at this
      simp only [dif_pos (show v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 from ⟨hv, j1, j2⟩)]
      exact this) M.hPi M.eig v hv
  refine ⟨hk.1, fun k hk' => ?_⟩
  obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk'
  have e := hk.2 k hk'
  rw [dif_pos (show v ∉ M.S0 ∧ 1 ≤ k ∧ k ≤ M.n + 1 from ⟨hv, k1, k2⟩)] at e
  rw [AutomorphicCohomology.heckeEigensystemOfHom, dif_pos (show v ∉ M.S0 ∧ 1 ≤ k ∧ k ≤ M.n + 1 from ⟨hv, k1, k2⟩)]
  exact e
