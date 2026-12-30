import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.MultisetTilings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.th3
set_option linter.unusedSectionVars false

namespace RankTwoModularityLifting.DefiniteUnitaryCore
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem all_LD' (hI : T.IharaAvoidanceRankTwo₂) (hFL : FLi l a) {K : Fld} (fK : FiniteDimensional ℚ K) {Y : TameTypeData l a}
    {ρb : Rep a (kl l)} (hY : Y.Ok K ∅ ρb) (hla : a < l) (ha : 0 < a)
    (hdec : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hYT : Y.T ⊆ T)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ (∅ : Set (Ideal Zb)) ∪ Y.U K ∨ (l : Zb) ∈ P))
    (h1 : ∀ P ∈ Y.T, ∀ j, Y.n P j = 1) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E)
    (ov : Over E (Gal K) ρb) (lar : ∀ P ∈ T, (l : Zb) ∈ P → Large E K P)
    (hc : ∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E) (P : T) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt Ix It : Ideal Rv.R) (e : ℕ),
      LocalLiftingData₂ K Y P.1 ρb Rv ρv Jf Jt Ix It e ∧ ∀ (x : Pt Rv) σ, IsPt (loc K P.1) ρv (x : Rv.R →+* Ql l) σ →
        Y.S K true P.1 σ → (P.1 ∈ Y.T → a = 2 ∨ _root_.TameTaylorWilesSystems.Exact (Y.n P.1) (gen σ (Y.τ P.1)).val) →
        _root_.PolarisedDeformation.IharaAvoidanceHypotheses Rv It Ix e x := by
  by_cases hYP : P.1 ∈ Y.T
  · have hle : loc K P.1 ≤ Gal K := inf_le_right
    obtain ⟨Rv, ρv, Jf, Jt, Ix, It, h, h'⟩ := loc_Y' hI _root_.TameTaylorWilesSystems.L.tameGal _root_.TameTaylorWilesSystems.L.tDim _root_.TameTaylorWilesSystems.L.chi
      _root_.TameTaylorWilesSystems.L.iA fE fK hY (hTm P.1 P.2).1 (fun h => hY.dv.ne P.1 (T_U hYP) h) hYP hla
      ⟨ov.1.mono hle, let ⟨N, f, s⟩ := ov.2.1; ⟨N, f, fun g hg => s g (hle hg)⟩,
        fun g hg => ov.2.2 g (hle hg)⟩
      (fun j => ⟨Y.c P.1 j, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hc P.1 hYP j, by
        have e1 := (hY.root P.1 hYP j).2
        calc ‖Y.c P.1 j‖ = ‖(Y.c P.1 j - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ max ‖Y.c P.1 j - 1‖ ‖(1 : Ql l)‖ := IsUltrametricDist.norm_add_le_max _ _
          _ ≤ 1 := max_le e1.le (by rw [norm_one])⟩⟩) (fun j => rfl) (h1 P.1 hYP)
    exact ⟨Rv, ρv, Jf, Jt, Ix, It, _, h, fun x σ hx hS hE => h' x σ hx hS (hE hYP)⟩
  · obtain ⟨Rv, ρv, Jf, Jt, Ix, It, e, h, -⟩ := local_deformation_data_all_places _root_.TameTaylorWilesSystems.L.rw C.copIrr _root_.TameTaylorWilesSystems.L.tameGal
      _root_.TameTaylorWilesSystems.L.tDim _root_.TameTaylorWilesSystems.L.chi _root_.TameTaylorWilesSystems.L.iA PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq hFL fK hY hla ha hdec hT hYT
      hTm (fun _ => K) (fun _ => 1) (fun _ _ _ => 1) (fun _ h => (Set.notMem_empty _ h).elim) fE ov lar
      (fun _ _ i j => by
        rw [Units.val_one, Matrix.one_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _) hc P
    exact ⟨Rv, ρv, Jf, Jt, Ix, It, e, h, fun x σ hx hS _ => h.ia x σ hx hS fun h' => (hYP h').elim⟩

end RankTwoModularityLifting.DefiniteUnitaryCore

namespace RankTwoModularityLifting
open DefiniteUnitaryCore

theorem core (hP : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hI : T.IharaAvoidanceRankTwo₂) : T.Core := by
  intro a
  obtain ⟨C₂, hC₂⟩ := _root_.TameTaylorWilesSystems.L.fLirr a (a - 1)
  refine ⟨C₂ + a, fun l _ K Y ρb T E d M₀ σ hLrg hY h1 hYT hTm hRes hAdq lar hc hSys hG hS hE => ?_⟩
  have hl2 : C₂ < l := by have := hLrg.1; omega
  have hla : a < l := by have := hLrg.1; omega
  have fK : FiniteDimensional ℚ K := hRes.cm.fd
  have hMx := hRes.reps.1
  have hFLi : FLi l a := fun E k P ρb R ρ Z => hC₂ l E k P ρb R ρ Z hl2
  choose Rv ρv Jf Jt Ix It e hLDP hIA using all_LD' hI hFLi fK hY hla hRes.pos hLrg.2 hRes.reps hYT
    (fun P hP => ⟨hMx P hP, (hTm P hP).imp_left fun h => .inr h⟩) h1 hRes.fd hRes.ovr lar hc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hgh, hMod, hcong, hpt, -⟩ :=
    hP l a E (_root_.PolarisedDeformation.kp K) K T ρb Bool (Y.S K) d M₀ Rv ρv (fun b P => if b then Jt P else Jf P) hRes hAdq
      hSys (fun P => (hLDP P).univ) fun b P => by
        cases b
        · simpa using (hLDP P).cutF
        · simpa using (hLDP P).cutT
  have hh : g + ∑ P, e P ≤ h := le_trans (Nat.add_le_add_left (sum_e fK hRes.reps
    (fun P hP hl => inf_le_left.trans (hLrg.2 P (hMx P hP) hl)) e fun P => (hLDP P).upper_bound₂) g) hgh
  have hJf : loI f Jf ≤ RingHom.ker (ψ false) := by simpa using (hMod false).2
  have hJt : loI f Jt ≤ RingHom.ker (ψ true) := by simpa using (hMod true).2
  obtain ⟨y, hy1, hy2⟩ := hpt σ hG
  exact (hy2 true).1 (coreT hRes.fd C.copIrr C.copFlat hLDP hcop hh (fun b => (hMod b).1) hJf hJt
    (fun r i j => hcong true false r i j) hy1 (fun P => hS P.1 P.2)
    fun P => hIA P _ σ (hy1 P) (hS P.1 P.2) fun hp => hE P.1 hp)

end RankTwoModularityLifting
