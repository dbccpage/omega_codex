import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.FlatFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.UnramifiedFamily
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies TotallyRealModularity.KhareWintenbergerLifts
noncomputable section
namespace TotallyRealModularity.FlatLocalFamily

theorem flat_globalLift_of_local (Sh : ShapeF) : ResidualPotentialModularityFlat → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → KhareWintenbergerLifts.T.KhareWintenbergerFixedDet₂ → KhareWintenbergerLifts.T.PrimeToLInertiaFamily → KhareWintenbergerLifts.T.SteinbergLocalFamily → KhareWintenbergerLifts.T.LocalResidualDichotomy → FlatLocalFamilyAtL → KhareWintenbergerLifts.T.FinitenessInCharacteristicL → LiftF2 := by
  rintro ⟨C₁, hPMR⟩ keep ⟨C₂, hBig⟩ kw lA lB dich ⟨C₃, hLL⟩ ⟨C₄, hFU⟩
  refine ⟨C₁ + C₂ + C₃ + C₄ + 5, ?_⟩
  intro l _ F r tF hC spl res ord
  have lp : l.Prime := Fact.out
  have l5 : 5 ≤ l := by omega
  have fF := tF.1
  have uF : UnramIn l F := Pg.unramIn_of_SplC spl
  have pp : IsPotentiallyFlat F r := Sh l F r l5 fF uF res.fz res.det ord
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  let i : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Unram F P r := fun P m o g hg => kr g ⟨hg.2, hB₁ P m o hg.1⟩
  let B₀ := B₁.erase l
  obtain ⟨K, E₀, nK, U, π, hM, hU1, hU2, -⟩ := hPMR l F F F ι r B₀ tF (by omega) uF res pp (by simp [B₀]) fF fF
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  let s : Rep 2 (ZMod l) := dual r
  let ρb : Rep 2 (kl l) := push i s
  have hs : IsHom (Gal F) s := LocalLiftingRing.IsHom.dual hr
  have hb : IsHom (Gal F) ρb := LocalLiftingRing.IsHom.push i hs
  have s1 : ∀ g, r g = 1 → s g = 1 := fun g => DecompositionGroupFamilies.dual_one
  have hb1 : ∀ g, s g = 1 → ρb g = 1 := fun g h => by simp [ρb, push, h]
  have hd : ∀ g ∈ Gal F, eb l g * (s g).val.det = 1 := fun g hg => by rw [← res.det g hg]; exact dual_det g
  choose R₀ hR₀ using fun g => exists_map_residue_eq (ρb g)
  have hR : red R₀ = ρb := funext hR₀
  have dualL : ∀ H, DualRed H R₀ r := fun H => ⟨i, 1, fun g _ => by
    rw [hR]; simp only [inv_one, Units.val_one, one_mul, mul_one]; rfl⟩
  have bs := hM.bs
  have imaginaryQuadratic₂ : ImaginaryQuadratic E₀ := by
    obtain ⟨-, ⟨d, δ, hd, h2, e⟩, -⟩ := bs
    exact ⟨d, δ, by omega, h2, e⟩
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F (K ⊔ E₀) := Pg.go_sup hM.gal fun g _ h hh => Pg.conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := Pg.unramIn_sup hM.unr (Pg.unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := keep l F (K ⊔ E₀) r l5 inferInstance gL uL res
  obtain ⟨bg, -⟩ := hBig l (K ⊔ E₀) R₀ r (by omega) rL (dualL _)
  rw [hR] at bg
  have cg := hM.cg R₀ (dualL _)
  rw [hR] at cg
  have tr0 : (ρb c).val.trace = 0 := by
    have := Pg.red_tr (dualL (Gal (K ⊔ E₀))) hc e2
    rwa [hR] at this
  obtain ⟨E₁, f₁, hE₁⟩ := hFU l K E₀ ι U π ρb bs (by omega) hM.unr hM.spl hM.lv hM.lev cg (hb.mono (Gal_anti hM.gal.1)) bg
    ⟨c, hc, Pg.eps_neg e1, tr0⟩ fun P h g hg => hb1 _ (s1 _ (hM.triv P h g hg))
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B₀
  obtain ⟨E, le1, fE', lg⟩ := E_ex fF E₁ f₁ T
  have hX : ∀ g, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g => exists_map_residue_eq_map fE' i (s g)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => hb1 _ (s1 _ (kr g ⟨h hg, hN⟩))⟩,
    fun g _ a b => by
      obtain ⟨X, e⟩ := hX g
      exact ⟨X.val a b, by rw [← e]; rfl⟩⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P ∧ Off B₁ P := fun P m o => by
    have nl : (l : Zb) ∉ P := fun h => cov P m (.inl h) o
    refine ⟨nl, fun p hp pp h => ?_⟩
    by_cases e : p = l
    · exact nl (e ▸ h)
    · exact cov P m (.inr fun o' => o' p (Finset.mem_erase.2 ⟨e, hp⟩) pp h) o
  have rd : ResidualDeformationData F T E ρb := ⟨by omega, tF, fE', rT, nT, fun P m o => (out P m o).1, ovr _ le_rfl, fun g hg => by
      have e : (ρb g).val.det = i (s g).val.det := (RingHom.map_det i (s g).val).symm
      rw [e, residue_cyclotomic_eq_map i g, ← map_mul, hd g hg, map_one],
    fun P m o g hg => hb1 _ (s1 _ (unrF P m (out P m o).2 g hg)),
    Pg.irr_mono bg.1 (inf_le_inf_right _ (Gal_anti gL.1))⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE' (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 4 else 3
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ Z) ∧ dI (loc F P.1) (Rv P) (ρv P) ≤ van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ V _ (van _ Z), ∀ σ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P.1 σ) ∧
      ((l : Zb) ∉ P.1 → ∀ y ∈ Z, ∀ g ∈ Ine P.1 ⊓ Gal F, s g = 1 → ((ρv P g).val.map y - 1) ^ 2 = 0) := fun P => by
    have m := rT.1 _ P.2
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c', d⟩ := hLL l E F P.1 i r (Rv P) (ρv P) (by omega) fF m lP (spl P m lP) fE' (lg P P.2)
        ⟨hr.mono inf_le_right, Nr, fNr, fun g hg => kr g ⟨hg.1.2, hg.2⟩⟩ (fun g hg => res.det g hg.2) (ord P m lP) (hU P)
      have he : e P = 4 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c'⟩, fun _ => d, fun h => absurd lP h⟩
    · have away : TameTaylorWilesSystems.Away l F P.1 := ⟨fF, m, lP⟩
      have fz : EllipticTateModule.IsOpenKernelHom (loc F P.1) s := ⟨hs.mono inf_le_right, Nr, fNr, fun g hg => s1 _ (kr g ⟨hg.1.2, hg.2⟩)⟩
      have dh : ∀ g ∈ loc F P.1, eb l g * (s g).val.det = 1 := fun g hg => hd g hg.2
      have fm : KhareWintenbergerLifts.T.Fam F P.1 s (Rv P) (ρv P) := (dich l F P.1 s l5 away fz dh).elim
        (fun h => lA l E F P.1 i s _ _ l5 away fE' fz dh (hU P) h) (fun h => lB l E F P.1 i s _ _ l5 away fE' fz dh (hU P) h)
      obtain ⟨Z, a, b, c', d⟩ := fm
      have he : e P = 3 := if_neg lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c'⟩, fun h => absurd h lP, fun _ => d⟩
  choose Z h1 h2 h3 using fam
  have fK : FiniteDimensional ℚ K := inferInstance
  have cnt : 3 * T.card + Module.finrank ℚ F ≤ ∑ P, e P := by
    have a := card_T fF rT (fun P m h => cov P m (.inl h)) spl
    have b : ∑ P, e P = _ := sum_e (l := l) T
    omega
  obtain ⟨σ, hσ, dσ, uσ, pσ⟩ := kw l E F T ρb rd Rv ρv Z e hU h1 cnt
    (fin_F fE' fK inferInstance hM.gal.1 hs hb (fun g _ => hX g) (fun g _ => hb1 g) rT.1 hM.lv.max hM.lv.ne
      (fun P m h => cov P m (.inl h))
      (fun P m nU nl P' a sm => by
        obtain ⟨x, -, rfl⟩ := sm
        rcases mem P' a with h | h
        · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
        · exact nU (hU1 _ m fun o => h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)))
      (fun P h g hg => s1 _ (hM.triv P h g hg)) hU
      (fun P lP y hy σ p => h2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) σ p) h3 (hE₁ E le1 fE'))
  refine ⟨σ, hσ.1, ⟨insert l B₀, fun P m o => uσ P m fun P' a sm => ?_⟩, dσ, fun P m lP => ?_, res, ⟨i, 1, fun g hg => ?_⟩⟩
  · obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact o l (Finset.mem_insert_self _ _) lp ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)
  · have hO := cov P m (.inl lP)
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, x, hx, rfl⟩ := hO
    obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
    have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
    have hom := hσ.1.1
    refine box_tr fF (rT.1 _ a) lP₀ (fun z hz => conj_mem le_rfl hx hz) (h2 ⟨P₀, a⟩ lP₀ y hy _ hp) (X := σ x * γ⁻¹) fun z hz => ?_
    have zF : z ∈ Gal F := hz.2
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem hx) zF) _ hx, hom _ (inv_mem hx) _ zF, AutomorphyLiftingStatement.IsHom.inv hom hx]
    group
  · rw [hσ.2 g hg]
    simp only [inv_one, Units.val_one, one_mul, mul_one]
    rfl
end TotallyRealModularity.FlatLocalFamily
