import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.HyperplanePencilLattice
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.SubgroupsGL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CoefficientExtension
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar eta)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL BlochKatoExponential KummerLocalCohomologyValuation)
open EllipticTateModule (IsOpenKernelHom ez zO)
open TotallyRealModularity.H.r (sg val_triangularRep val_generic_triangularRep eu eo coe_cyclotomicUnit)
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.H.qc.TriangularLocalPoint
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover CocycleLiftClasses UnramifiedCharacterExistence₂ CocycleLiftCharacters PotCrystallineCocycleLift CocycleLiftRepresentation
variable {l : ℕ} [hl : Fact l.Prime] {F : Fld} {P : Ideal Zb}

lemma ex_E (t : At l F P) {S : Set (kl l)} (hS : S.Finite) : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ LocalLiftingRing.Large E F P ∧ S ⊆ Set.range (rs E) ∧
    ∃ z : (OE E)ˣ, z ^ l = 1 ∧ (z : OE E) ≠ 1 := by
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) l
  have f₀ : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {ξ}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨E, le, fE, lar, sr⟩ := PolarisedDeformation.th2.exE _ f₀ {(F, P)} (by simpa using t.1) S hS
  have mE : ξ ∈ E := le (IntermediateField.mem_adjoin_simple_self _ _)
  have nx : ‖ξ‖ = 1 := by
    have h := hξ.pow_eq_one
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hl.out.ne_zero).1 this
  let z : OE E := ⟨ξ, mem_coefficientRing_iff.2 ⟨mE, nx.le⟩⟩
  have zl : z ^ l = 1 := Subtype.ext (by simpa [z] using hξ.pow_eq_one)
  refine ⟨E, fE, lar (F, P) (by simp), sr, Units.ofPowEqOne z l zl hl.out.ne_zero, Units.pow_ofPowEqOne _ _, fun e => ?_⟩
  exact hξ.ne_one hl.out.one_lt (congrArg Subtype.val e)
def io (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
structure CocycleLiftData (F : Fld) (P : Ideal Zb) (ψ τ : G → (Ol l)ˣ) (u : G → Ol l) : Prop where
  hc : ∀ a ∈ loc F P, ∀ b ∈ loc F P, u (a * b) = u a + eo l a * ψ a * u b
  cc : ContinuousOn (fun g => (u g : Ql l)) (loc F P)
  hψ : IsHom (loc F P) ψ
  cψ : ContinuousOn (fun g => ((ψ g : Ol l) : Ql l)) (loc F P)
  bk : IsRep (loc F P) (sg 1 ψ u) → PadicHodge.D.IsPotentiallyCrystalline₂ F P (sg 1 ψ u) ∧ PadicHodge.D.dR 2 l F P (sg 1 ψ u) (eta l 2)
  fz : IsOpenKernelHom (loc F P) τ
  sq : ∀ g ∈ Ine P ⊓ Gal F, τ g * τ g = ψ g
  rt : ∀ g ∈ loc F P, residue _ (τ g : Ol l) = 1
  rp : ∀ g ∈ loc F P, residue _ (ψ g : Ol l) = 1
theorem fin_lift (BK : BlochKatoExponential) (KH : KummerLocalCohomologyValuation) (l2 : l ≠ 2) (t : At l F P) {c : G → kl l} (hc : IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c) (hf : (c '' (loc F P)).Finite) :
    ∃ (ψ τ : G → (Ol l)ˣ) (u : G → Ol l), CocycleLiftData F P ψ τ u ∧ ∀ g ∈ loc F P, residue _ (u g) = c g := by
  obtain ⟨E, fE, La, sr, z, hz, h1⟩ := ex_E t hf
  have zk : IsLocallyConstantCyclotomicCocycle (kE E) (loc F P) c := ⟨hc.1, hc.2.1, fun g hg => sr ⟨g, hg, rfl⟩⟩
  obtain ⟨ψ, τ, u, p, η, rp, ch, lf, e⟩ := core BK KH l2 t fE La hz h1 (cut_mem le_rfl zk)
  have um : ∀ {a b : (OE E)ˣ}, ((Units.map (io E).toMonoidHom a : (Ol l)ˣ) : Ol l) = io E a := fun {_ _} => rfl
  have r1 : ∀ g ∈ loc F P, rs E (ψ g : OE E) = 1 := fun g hg => by
    obtain ⟨y, hy⟩ := ch.res g hg
    have := congrArg (rs E) hy
    simp only [map_sub, map_mul, rp, zero_mul, map_one, sub_zero] at this
    exact sub_eq_zero.1 this
  refine ⟨fun g => Units.map (io E).toMonoidHom (ψ g), fun g => Units.map (io E).toMonoidHom (τ g), fun g => io E (u g),
    ⟨fun a ha b hb => ?_, lf.cont, fun a ha b hb => ?_, ch.cont, fun rp' => ?_, ⟨fun a ha b hb => ?_, ?_⟩, fun g hg => ?_, ch.rt, r1⟩, fun g hg => ?_⟩
  · have := congrArg (io E) (lf.isCocycle₃ a ha b hb)
    simp only [map_add, map_mul] at this
    exact this
  · simp only [ch.hom a ha b hb, map_mul]
  · refine lf.bk _ rp' fun g hg => ?_
    rw [val_generic_triangularRep]
    simp only [Pi.one_apply, Units.val_one, OneMemClass.coe_one, one_mul]
    rfl
  · simp only [ch.fz.1 a ha b hb, map_mul]
  · obtain ⟨N, fN, hN⟩ := ch.fz.2
    exact ⟨N, fN, fun g hg => by simp only [hN g hg, map_one]⟩
  · simp only [← map_mul, ch.sq g hg]
  · have := e g
    have v := cut_val (E := E) le_rfl zk hg
    rw [this, rk_val] at v
    exact v
theorem localPoint_of_blochKato_kummerValuation (BK : BlochKatoExponential) (KH : KummerLocalCohomologyValuation) : Q.PtT := by
  intro l _ w F P ρb R lP ⟨X, hX⟩
  have l2 : l ≠ 2 := by have := R.five; omega
  have t : At l F P := ⟨R.fF, R.max, lP⟩
  obtain ⟨a, b, d, ha⟩ : ∃ a b d : G → kl l, ∀ g, a g = (X * ρb g * X⁻¹).val 0 0 ∧ b g = (X * ρb g * X⁻¹).val 0 1 ∧
    d g = (X * ρb g * X⁻¹).val 1 1 := ⟨_, _, _, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have T : ∀ g ∈ loc F P, (X * ρb g * X⁻¹).val = !![a g, b g; 0, d g] := fun g hg => by
    obtain ⟨e1, e2, e3⟩ := ha g
    ext i j; fin_cases i <;> fin_cases j
    exacts [e1.symm, e2.symm, (hX g hg).1, e3.symm]
  have ae : ∀ g ∈ loc F P, a g = ek l g * d g := fun g hg => by rw [(ha g).1, (ha g).2.2]; exact (hX g hg).2
  have mu : ∀ g ∈ loc F P, ∀ h ∈ loc F P, a (g * h) = a g * a h ∧ b (g * h) = a g * b h + b g * d h ∧
      d (g * h) = d g * d h := fun g hg h hh => by
    have : (X * ρb (g * h) * X⁻¹).val = (X * ρb g * X⁻¹).val * (X * ρb h * X⁻¹).val := by
      rw [← Units.val_mul, R.fz.1 g hg h hh]; congr 1; group
    rw [T g hg, T h hh, T _ (mul_mem hg hh), Matrix.mul_fin_two] at this
    exact ⟨by simpa using congrFun (congrFun this 0) 0, by simpa using congrFun (congrFun this 0) 1,
      by simpa using congrFun (congrFun this 1) 1⟩
  have nr : r.EventuallyNearOne (loc F P) fun g => a g = 1 ∧ b g = 0 ∧ d g = 1 := (r.fz_nr R.fz).mono fun g hg e => by
    have := T g hg
    rw [e, mul_one, mul_inv_cancel] at this
    exact ⟨by simpa using (congrFun (congrFun this 0) 0).symm, by simpa using (congrFun (congrFun this 0) 1).symm,
      by simpa using (congrFun (congrFun this 1) 1).symm⟩
  have dt : ∀ g ∈ loc F P, Q.eK w g * (a g * d g) = 1 := fun g hg => by
    have := congrArg Matrix.det (T g hg)
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj, Matrix.det_fin_two_of, mul_zero, sub_zero] at this
    rw [← this]; exact R.det g hg
  have ad : ∀ g ∈ loc F P, a g ≠ 0 ∧ d g ≠ 0 := fun g hg => mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (dt g hg))
  obtain ⟨μ, fμ, hμ⟩ := TotallyRealModularity.H.w.teich (fun g hg => (ad g hg).1) (TotallyRealModularity.H.w.fz_of (fun g hg h hh => (mu g hg h hh).1) (nr.mono fun _ _ e => e.1))
  have tw : ∀ g ∈ loc F P, Tm ((w g : Ol l) : Ql l) := fun g hg => by
    obtain ⟨m, nm, hm⟩ := R.tch.ord
    refine ⟨m, ((Nat.Prime.coprime_iff_not_dvd (Fact.out : l.Prime)).2 nm).symm, ?_⟩
    simpa using congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hm g hg)
  have wm : ∀ g ∈ loc F P, w g * (μ g * μ g) = 1 := fun g hg => TotallyRealModularity.H.w.teichmuller_unit_ext
    (by push_cast; exact TotallyRealModularity.H.w.teichmuller_mul_mem (tw g hg) (TotallyRealModularity.H.w.teichmuller_mul_mem (hμ g hg).1 (hμ g hg).1)) TotallyRealModularity.H.w.teichmuller_coe_one (by
      have := dt g hg
      simp only [Q.eK] at this
      simp only [Units.val_mul, map_mul, (hμ g hg).2, Units.val_one, map_one]
      linear_combination this + residue _ (w g : Ol l) * a g * ae g hg)
  have cc : ∀ g ∈ loc F P, ∀ h ∈ loc F P, b (g * h) / d (g * h) = b g / d g + ek l g * (b h / d h) := fun g hg h hh => by
    have e1 := (ad g hg).2
    have e2 := (ad h hh).2
    obtain ⟨-, m2, m3⟩ := mu g hg h hh
    rw [m2, m3, ae g hg]; field_simp; ring
  obtain ⟨N, fN, hN⟩ := r.nr_iff.1 nr
  have zk : IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) fun g => b g / d g := ⟨cc, ⟨N, fN, fun g hg h hh => by
    dsimp only
    rw [cc g hg h hh.1, (hN h hh).2.1]; simp⟩, fun _ _ => trivial⟩
  have hf : ((fun g => b g / d g) '' (loc F P)).Finite := by
    refine Set.Finite.subset ((TotallyRealModularity.H.x.fin_img R.fz).image fun m => (X * m * X⁻¹).val 0 1 / (X * m * X⁻¹).val 1 1) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨ρb g, ⟨g, hg, rfl⟩, by simp only [(ha g).2.1, (ha g).2.2]⟩
  obtain ⟨ψ, τ, u, L, hu⟩ := fin_lift BK KH l2 t zk hf
  refine asm l2 t (μ := fun g => μ g * τ g) L.hc L.cc (TotallyRealModularity.H.w.fz_mul fμ L.fz) L.hψ L.cψ L.bk (fun g hg => ?_) X⁻¹ fun g hg => ?_
  · have hg' : g ∈ loc F P := ⟨Ine_le_Dec P hg.1, hg.2⟩
    have : w g * (μ g * τ g) ^ 2 = ψ g := by
      rw [← L.sq g hg, sq, mul_mul_mul_comm, ← mul_assoc, wm g hg', one_mul]
    exact congrArg Units.val this
  · obtain ⟨x, hx⟩ : ∃ x, x = residue _ (((eu l g * ψ g)⁻¹ : (Ol l)ˣ) : Ol l) := ⟨_, rfl⟩
    have i : ek l g * x = 1 := by
      have := congrArg (residue (Ol l)) (eu l g * ψ g).mul_inv
      rw [map_mul, ← hx, Units.val_mul, map_mul, coe_cyclotomicUnit, L.rp g hg, mul_one, TotallyRealModularity.H.w.residue_cyclotomic_eq_zmodMap, map_one] at this
      rw [← this]; exact congrArg (· * x) (TotallyRealModularity.H.w.natCast_val_eq_zmodMap _)
    have ax : a g * x = d g := by linear_combination d g * i + x * ae g hg
    have a1 : residue _ ((μ g * τ g : (Ol l)ˣ) : Ol l) = a g := by
      rw [Units.val_mul, map_mul, (hμ g hg).2, L.rt g hg, mul_one]
    have d0 := (ad g hg).2
    have v : (red (sg (fun g => μ g * τ g) ψ u) g).val = !![a g, b g; 0, d g] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact a1
      · refine (map_mul (residue _) _ _).trans ?_
        rw [map_mul, a1, ← hx, hu g hg]
        change a g * (b g / d g) * x = b g
        field_simp
        linear_combination b g * ax
      · exact map_zero (residue (Ol l))
      · refine (map_mul (residue _) _ _).trans ?_
        rw [a1, ← hx]; exact ax
    have V : red (sg (fun g => μ g * τ g) ψ u) g = X * ρb g * X⁻¹ := Units.ext (v.trans (T g hg).symm)
    rw [V]; group
end TotallyRealModularity.H.qc.TriangularLocalPoint
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ ResidualPotentialAutomorphy LgK ek cT)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.Q
open H.g H.j
variable {l : ℕ} [Fact l.Prime]
theorem ptTOf2 : PtTOf2 := fun BK KH => H.qc.TriangularLocalPoint.localPoint_of_blochKato_kummerValuation BK KH

theorem lift2Of : Lift2Of := by
  intro kw fS fW pL pT lV fC lgk rpa l _ w F ρb k₀ Y hl tF rs' tw ev hdet
  have lp : l.Prime := Fact.out
  have l7 : 7 ≤ l := by omega
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨F₀, sF, tF₀, m0⟩ := H.y.fw0 tF tw ev
  have fF₀ := tF₀.1
  have le0 : F ≤ F₀ := sF.1
  have G0 : Gal F₀ ≤ Gal F := Gal_anti le0
  have w₀ : ∀ g ∈ Gal F₀, w g = 1 := fun g hg => ((m0 g).1 hg).2
  obtain ⟨hb, Nr, fNr, kr⟩ := id rs'.fz
  have lgF := lgk l F ρb k₀ Y l7 fF rs'.fz rs'.lg
  have fzM : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H ρb := fun H h => ⟨hb.mono h, Nr, fNr, fun g hg => kr g ⟨h hg.1, hg.2⟩⟩
  have rs₀ : LargeResidualData cT F₀ ρb k₀ Y := ⟨fzM _ G0, lgF.2.1 F₀ sF, fun g hg => rs'.cnd g (G0 hg)⟩
  have ek₀ : ∀ g ∈ Gal F₀, ek l g * (ρb g).val.det = 1 := fun g hg => by
    have := hdet g (G0 hg)
    simpa [eK, w₀ g hg] using this
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨K, E₀, L, nL, cL, eL, gK, tK, iE, lgL, ra, -⟩ := rpa l F₀ F₀ ι ρb k₀ Y hl tF₀ fF₀ ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ rs₀ ek₀
  have fL : FiniteDimensional ℚ L := inferInstance
  have h0L : F₀ ≤ L := gK.1.trans (eL ▸ le_sup_left)
  have hFL : F ≤ L := le0.trans h0L
  have GLF := Gal_anti hFL
  have bigL : PolarisedDeformation.Big L ρb := (lgk l L ρb k₀ Y l7 fL (fzM _ GLF) lgL).1.2 fun g hg => ek₀ g (Gal_anti h0L hg)
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P ρb := fun P m o g hg => kr g ⟨hg.2, hB P m o hg.1⟩
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B
  have outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m nl o P' a sm => by
    obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)
  have rl : ∀ P : Ideal Zb, P.IsMaximal → TeichmullerResidualLocalData w F P ρb := fun P m =>
    ⟨by omega, fF, m, H.y.teichmullerCharacter_local tw, fzM _ inf_le_right, fun g hg => hdet g hg.2⟩
  have pts' : ∀ P : Ideal Zb, ∃ (σ : Rep 2 (Ol l)) (Ev : Cf l), P.IsMaximal → FiniteDimensional ℚ_[l] Ev ∧ IsRep (loc F P) σ ∧
      (IsTeichmullerDetLocalLift w F P ρb σ ∨ ((l : Zb) ∉ P ∧ H.y.LocalLiftSecondCase w F P ρb Ev)) := fun P => by
    by_cases m : P.IsMaximal
    swap
    · exact ⟨fun _ => 1, ⊥, fun h => absurd h m⟩
    by_cases lP : (l : Zb) ∈ P
    · obtain ⟨σ, h⟩ : ∃ σ, IsTeichmullerDetLocalLift w F P ρb σ := by
        by_cases ns : NSt (loc F P) ρb
        · exact pL l w F P ρb (rl P m) lP ns
        · simp only [NSt, not_forall] at ns
          obtain ⟨X, hs, -⟩ := ns
          exact pT l w F P ρb (rl P m) lP ⟨X, hs⟩
      exact ⟨σ, ⊥, fun _ => ⟨inferInstance, h.lift.1, .inl h⟩⟩
    · rcases lV l w F P ρb (rl P m) lP with ⟨σ, h⟩ | ⟨Ev, f₀, st⟩
      · exact ⟨σ, ⊥, fun _ => ⟨inferInstance, h.lift.1, .inl h⟩⟩
      · exact ⟨fun _ => 1, Ev, fun _ => ⟨f₀, H.j.rep_one _, .inr ⟨lP, st⟩⟩⟩
  choose σ Ev hσ using pts'
  have pnl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsTeichmullerDetLocalLift w F P ρb (σ P) := fun P m lP =>
    (hσ P m).2.2.resolve_right fun h => h.1 lP
  have nv : ∀ P : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (P.IsMaximal → (l : Zb) ∉ P →
      (IsTeichmullerDetLocalLift w F P ρb (σ P) ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → σ P g = 1) ∨
      (H.y.LocalLiftSecondCase w F P ρb (Ev P) ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → ρb g = 1)) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · rcases (hσ P c.1).2.2 with h | h
      · obtain ⟨e, he, hh⟩ := h.off c.2
        obtain ⟨N, fN, hN⟩ := exists_open_trivial_of_torsion h.lift.1 (fun g hg => mem_local_of_mem_inertia hg) l2 he hh
        exact ⟨N, fN, fun _ _ => .inl ⟨h, fun g a b => hN g ⟨a, b⟩⟩⟩
      · exact ⟨Nr, fNr, fun _ _ => .inr ⟨h.2, fun g a b => kr g ⟨a.2, b⟩⟩⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nv fNv hNv using nv
  have nk : ∀ P : Ideal Zb, ∃ M : Fld, FiniteDimensional ℚ M ∧ (P.IsMaximal → (l : Zb) ∉ P →
      ∀ (E : LocalLiftingRing.Cf l) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M → r g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨M, fM, -, h⟩ := N_kill ⟨fF, c.1, c.2⟩ (fNv P)
      exact ⟨M, fM, fun _ _ => h⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nk fNk hNk using nk
  obtain ⟨N₁, fN₁, leN, nN⟩ := N_ex T Nk fun P _ => fNk P
  obtain ⟨T₀, h1, -, h3⟩ := AutomorphyLiftingStatement.reps fL (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l} fun P h =>
    ⟨h.1, fun o => o l (Finset.mem_singleton_self _) lp h.2⟩
  have sY : ∀ P₀ : Ideal Zb, ∃ (P₁ : Ideal Zb) (t : G) (Y : GL (Fin 2) (Ol l)), P₀ ∈ T₀ →
      P₁ ∈ T ∧ (l : Zb) ∈ P₁ ∧ t ∈ Gal F ∧ P₀ = t • P₁ ∧ map (residue (Ol l)) Y = ρb t := fun P₀ => by
    by_cases c : P₀ ∈ T₀
    · have a := h1 P₀ c
      have hO := cov P₀ a.1 (.inl a.2)
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₁, b, t, ht, e⟩ := hO
      obtain ⟨Y, hY⟩ := exists_map_residue_eq (ρb t)
      exact ⟨P₁, t, Y, fun _ => ⟨b, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 (e ▸ a.2), ht, e, hY⟩⟩
    · exact ⟨⊥, 1, 1, fun h => absurd h c⟩
  choose P₁ st Y' hst using sY
  let x : Ideal Zb → Rep 2 (Ol l) := fun P₀ g => Y' P₀ * σ (P₁ P₀) ((st P₀)⁻¹ * g * st P₀) * (Y' P₀)⁻¹
  obtain ⟨E₂, N, f₂, fN, fin⟩ := fC l L N₁ ι ρb B T₀ x l2 ra bigL fN₁
    (fun P m lP => by
      obtain ⟨P', a, t, ht, e⟩ := h3 P ⟨m, lP⟩
      exact ⟨P', a, t, ht, e⟩)
    (fun P hP => by
      obtain ⟨a, b, c, e, f⟩ := hst P hP
      have m := rT.1 _ a
      have pn := pnl _ m b
      exact ⟨(h1 P hP).1, (h1 P hP).2, x_all fL hFL c hb m b e f pn.lift (pn.ell b).1 (pn.ell b).2 fun _ _ => rfl⟩)
  obtain ⟨Ew, fEw, iEw⟩ := H.y.exists_finite_coefficientField_character tw
  obtain ⟨Es, fEs, hEs⟩ := H.y.sup_ex T Ev fun P a => (hσ P (rT.1 P a)).1
  have f₃ : FiniteDimensional ℚ_[l] (E₂ ⊔ (Ew ⊔ Es) : Cf l) := by
    have : FiniteDimensional ℚ_[l] (Ew ⊔ Es : Cf l) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨E, le₃, fE, lar, ent, ovE⟩ := exists_large_coefficientField fF T σ (fun P a => ⟨rT.1 P a, (hσ P (rT.1 P a)).2.1⟩) (E₂ ⊔ (Ew ⊔ Es)) f₃ hb
    ⟨Nr, fNr, fun g hg hN => kr g ⟨hg, hN⟩⟩
  have le₂ : E₂ ≤ E := le_sup_left.trans le₃
  have iE' : InE w E (Gal F) := fun g hg => (le_sup_left.trans (le_sup_right.trans le₃) : Ew ≤ E) (iEw g hg)
  have lEv : ∀ P ∈ T, Ev P ≤ E := fun P a => (hEs P a).trans (le_sup_right.trans (le_sup_right.trans le₃))
  have hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g hg => exists_map_residue_eq_of_mem_range fE _ (ovE g hg)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => kr g ⟨h hg, hN⟩⟩,
    fun g hg a b => ovE g (h hg) a b⟩
  have dE : ∀ g ∈ Gal F, LocalLiftingRing.rs E (eO w E g) * (ρb g).val.det = 1 := fun g hg => by
    rw [H.y.residue_twistedCyclotomic (iE' g hg)]
    exact hdet g hg
  have rd : TeichmullerResidualData w F T E ρb := ⟨l2, tw, iE', ev, tF, fE, rT, nT, fun P m o h => cov P m (.inl h) o, ovr _ le_rfl, dE,
    fun P m o => unrF P m (by
      by_contra c
      exact cov P m (.inr c) o), Pg.irr_mono bigL.1 (inf_le_inf_right _ GLF)⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3
  have ld : ∀ P : T, IsTeichmullerDetLocalLift w F P.1 ρb (σ P.1) → TeichmullerLocalProblemData w E F P.1 ρb (Rv P) (ρv P) (σ P.1) := fun P pn => ⟨l2, fF, rT.1 _ P.2, fE, H.y.teichmullerCharacter_local tw,
    fun g hg => iE' g hg.2, hU P, fun g hg => dE g hg.2, pn, fun g hg a b => ent _ P.2 g hg a b⟩
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (PolarisedDeformation.van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ PolarisedDeformation.van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ PolarisedDeformation.V _ (PolarisedDeformation.van _ Z), ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ → simB PadicHodge.D 2 l F P.1 τ (σ P.1)) ∧
      ((l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, g ∈ Gal (Nv P.1) → ∀ a b,
        (((ρv P g).val - 1 : Matrix (Fin 2) (Fin 2) (Rv P).R) ^ 2) a b ∈ PolarisedDeformation.van _ Z) := fun P => by
    have m := rT.1 _ P.2
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c, d⟩ := fS l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P (pnl _ m lP)) lP (lar _ P.2)
      have he : e P = 3 + PerfectRingCohomology.deg l F P.1 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun _ => d, fun h => absurd lP h⟩
    · have he : e P = 3 := if_neg lP
      rcases hNv P.1 m lP with ⟨pn, h⟩ | ⟨st', h⟩
      · obtain ⟨Z, a, b, c, d⟩ := fW l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P pn) lP
        exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y => sq_mem (d g x (h g x y))⟩
      · obtain ⟨Z, a, b, c, d⟩ := st' E (lEv _ P.2) fE (Rv P) (ρv P) (hU P)
        refine ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y p q => PolarisedDeformation.ca1.mem_van.2 fun t ht => ?_⟩
        exact congrFun₂ ((sq_map (t : (Rv P).R →+* Ql l) (ρv P g).val).symm.trans (d t ht g x (h g x y))) p q
  choose Z z1 z2 z3 using fam
  obtain ⟨σ', hσ', dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU z1 (cnt_T fF tF fun P m h => cov P m (.inl h))
    (H.y.finite_of_finite_over_extension_fixedDet fE fL fN le0 (le_maximalRealSubfield_of_totallyReal₂ tF₀ h0L) w₀ hb hX (fun P m c => cov P m (.inr c)) outB nN (Nv := Nv)
      (fun P a nl A r l0 hr hc hs g hg hg' => hNk P (rT.1 P a) nl E A r l0 hr hc hs g hg (Gal_anti (leN P a) hg')) hU
      (fun P lP y hy τ p => z2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) τ p) z3 (x := x)
      (fun P hP => by
        obtain ⟨a, b, c, d, -⟩ := hst P hP
        exact ⟨_, a, b, _, c, _, d, fun _ _ => rfl⟩)
      (fin E le₂ fE))
  have hom := hσ'.1.1
  have tr : ∀ (γ : GL (Fin 2) (Ol l)) (t : G), t ∈ Gal F → ∀ g ∈ Gal F,
      σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ := fun γ t ht g hg => by
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem ht) hg) _ ht, hom _ (inv_mem ht) _ hg, AutomorphyLiftingStatement.IsHom.inv hom ht]
    group
  refine ⟨σ', ⟨hσ'.1, ⟨insert l B, fun P m o => uσ P m (outB P m (o l (Finset.mem_insert_self _ _) lp)
      fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)⟩, fun P m lP => ?_⟩, dσ, hσ'.2⟩
  have hO := cov P m (.inl lP)
  simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
  obtain ⟨P₀, a, t, ht, rfl⟩ := hO
  have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
  obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
  have m₀ := rT.1 _ a
  have S := z2 ⟨P₀, a⟩ lP₀ y hy _ hp
  obtain ⟨X, -, c1, c2, h, d1, d2, -⟩ := S.2.2.2.2.2 lP₀
  have at₀ : At l F P₀ := ⟨fF, m₀, lP₀⟩
  have pn := pnl _ m₀ lP₀
  have u := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ (σ P₀) h (eta l 2) at₀ pn.lift.1 d2).1 (pn.ell lP₀).2
  have d3 : PadicHodge.D.dR 2 l F P₀ (cj γ σ') (eta l 2) := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ _ h (eta l 2) at₀ S.2.2.1 d1).2 u
  have hτ : ∀ g ∈ loc F (t • P₀), σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ :=
    fun g hg => tr γ t ht g hg.2
  exact ⟨Pcr_smul_of_conj fF m₀ lP₀ c1 hτ, deRham_smul_of_conj fF m₀ lP₀ (fun g hg => conj_mem le_rfl ht hg) d3 hτ⟩
end TotallyRealModularity.Q
namespace TotallyRealModularity.H
theorem ptTOf2 : Q.PtTOf2 := Q.ptTOf2
theorem lift2Of : Q.Lift2Of := Q.lift2Of
end TotallyRealModularity.H
end
end
