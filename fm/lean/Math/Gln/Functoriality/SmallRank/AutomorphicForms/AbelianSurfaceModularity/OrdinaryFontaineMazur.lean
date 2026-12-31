import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.DualComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.SerreFlat
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (du md)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open LatticeRepresentationDictionary

theorem ordinaryFontaineMazurDescent_of_rankTwo (h1 : TotallyRealModularity.FontaineMazurRankTwo₂) (h2 : TotallyRealModularity.ShapeO) (h3 : TotallyRealModularity.OrdBox) : T.OrdinaryFontaineMazurDescent := by
  obtain ⟨C1, f1⟩ := h1
  obtain ⟨C2, f2⟩ := h3
  obtain ⟨C3, f3⟩ := TotallyRealModularity.adequate_conj_SL2_holds
  refine ⟨max (max C1 C2) (max C3 5), fun l _ k k' _ ι s hC tk tk' ss sp rp dt od fl => ?_⟩
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  have l2 : l ≠ 2 := by omega
  have := tk'.2
  haveI : NumberField k' := { to_finiteDimensional := tk'.1 }
  have fd' := tk'.1
  have kk : k ≤ k' := ss.1
  have an := Gal_anti kk
  have hs := hom_of rp.hom
  have rk := rep rp.hom rp.cont
  have rk' : IsRep (Gal k') (du s) := ⟨rk.1.mono an, rk.2.mono an⟩
  obtain ⟨B, hB⟩ := rp.fin
  have dd : ∀ g ∈ Gal k', eps l g * (gen (du s) g).val.det = 1 := fun g hg => det_res dt hg
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k' (md s) := ⟨fz (rp.hom.mono an) (rp.cont.mono an), fun g hg => det_modReduction_eq_cyclotomic dt hg, fun t ht => by
    obtain ⟨g, hg, e⟩ := fl t ht
    exact ⟨g, hg.1, e⟩⟩
  have du' : TotallyRealModularity.DualRed (Gal k') (du s) (md s) := dual_red
  have od' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsOrdinaryDistinguished k' P (md s) := fun P hP hl => ord_d kk sp od hP hl
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k' P (du s) := fun P hP hl =>
    f2 l k' P (du s) c2 fd' hP hl (sp P hP hl) (TotallyRealModularity.Se.rep_loc rk') (fun g hg => dd g hg.2) (tri kk sp od hP hl)
  have un' : ∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram k' P (du s) :=
    ⟨B, fun P hP o g hg => unr (hB P hP o) g ⟨hg.1, an hg.2⟩⟩
  have tg : TotallyRealModularity.CrystallineLiftDatum k' (du s) (md s) := ⟨rk', un', dd, box, res, du'⟩
  obtain ⟨π, w, B', hB'⟩ := f1 l k' ι (du s) (md s) tk' c1 (TotallyRealModularity.Pg.unramIn_of_SplC sp) tg
    (TotallyRealModularity.potOf h2 l k' (md s) l2 fd' sp res od')
  exact TotallyRealModularity.PrimeCyclicDescent.sol_aux TotallyRealModularity.galGL TotallyRealModularity.cycD ι tk' (f3 l k' (du s) (md s) c3 res du').2 ⟨π, w.1, B', hB'⟩ _ k rfl tk ss rk
    ⟨B, fun P hP o => unr (hB P hP o)⟩

theorem mw : T.WeightTwoModularity := by
  intro l _ k _ ι s _ hs _ m
  obtain ⟨π, w, B, h⟩ := m
  obtain ⟨f, n, hf, -⟩ := RamanujanSelberg.up k ⟨⟨2, π⟩, two_pos, w.1⟩
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, n], B, fun P hP o φ hφ => ?_⟩
  obtain ⟨⟨hP', sp⟩, -, fr⟩ := h P hP o
  have e := fr φ hφ
  have cp : (gen (du s) φ⁻¹).val.charpoly = (up s φ).val.charpoly := by
    rw [gen_inv hs (inv_mem hφ.1), inv_inv, Matrix.charpoly_transpose]
  rw [cp] at e
  refine ⟨RamanujanSelberg.satR π (TotallyRealModularity.pl k P hP), ⟨fun _ => RamanujanSelberg.satR π (TotallyRealModularity.pl k P hP), fun _ => hf _ sp, by simp⟩, ?_⟩
  show _ = ((up s φ).val.charpoly.map ι.toRingHom).roots
  rw [e, TotallyRealModularity.hp2]
  have : (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt k P hP).v)).map (fun α : ℂ => X - C (((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α)) =
      ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt k P hP).v)).map fun α : ℂ => ((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α).map fun x => X - C x := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [EllipticTateModule.normOfPlaceUnder, GaloisComparison.qq]
  rfl
end AbelianSurfaceModularity
