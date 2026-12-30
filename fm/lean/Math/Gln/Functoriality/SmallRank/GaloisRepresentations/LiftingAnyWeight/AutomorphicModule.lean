import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
section

open scoped Matrix Classical NumberField Kronecker
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace AutomorphyLifting
namespace X
namespace AutomorphicFormAnyWeight
open AutomorphyLifting.E AutomorphyLifting.E.AutomorphicCongruenceAllRanks
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.S1
noncomputable section

def toE {l : ℕ} [Fact l.Prime] (E : Cf l) {ι : Type} (M : Matrix ι ι (Ql l)) : Matrix ι ι (OE E) :=
  if h : ∀ i j, M i j ∈ OE E then fun i j => ⟨M i j, h i j⟩ else 0

theorem map_coe_toCoefficientRing {l : ℕ} [Fact l.Prime] (E : Cf l) {ι : Type} {M : Matrix ι ι (Ql l)}
    (h : ∀ i j, M i j ∈ OE E) : (toE E M).map (↑) = M := by
  ext i j
  have e : toE E M = fun i j => ⟨M i j, h i j⟩ := dif_pos h
  rw [e]
  rfl

theorem act_tr {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) {m d : ℕ} {l : ℕ} [Fact l.Prime]
    (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l)) (w : Pl L) (h : Gv w a) (h1 : ξ (D.i w h) = 1) :
    D.act (m := m) ξ w h = D.tr w (Ql l) (Fin m × Fin d) h := by
  ext f x i
  simp [Fac.act, Fac.tr, sh, h1]

theorem autOfW' (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.X.AutOfW := by
  intro l a _ K _ ι T 𝒢 wt 𝒟 Q J E ha1 hFd hT hTmax hE hρE hξE hsmall hQ
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho =>
    ⟨fun P' h => absurd h (Finset.notMem_empty _), (hT P hP ho).1, (hT P hP ho).2⟩
  have hG0 : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => goodPlace_base_of_goodPlace hHT hw
  let D' := restrictedFactorDatum 𝒢.D (levelAtPlaces_le 𝒢.D Q J) hG0 (localInclusion_mem_levelAtPlaces 𝒢.D J hHT hQ)
  refine ⟨D', rfl, rfl, fun η hη => ?_⟩
  have hcmp : ∀ x, 𝒟.gd x → AutomorphyLifting.E.LocalGlobalCompatibleEveryRank (𝒟.π x) ι (𝒟.r x) := fun x hx =>
    (hGal l a K ι (𝒟.π x) (by omega) hFd (𝒟.mem x hx).conjSelfDual₂ ⟨wt, (𝒟.mem x hx).wt⟩).2 (𝒟.r x) (𝒟.att x hx) (𝒟.ss x)
  have hnl : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → (l : 𝓞 K) ∉ w.asIdeal := fun w hw h => by
    obtain ⟨P, o⟩ := _root_.TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    exact natCast_not_mem_of_goodPlace hHT hw o ((ReducedTraces.natCast_mem_iff_of_over o l).2 h)
  have hξ1 : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ h, 𝒟.ξ (𝒢.D.i w h) = 1 :=
    fun w hw h => 𝒟.ξ1 w (hG0 w hw) (hnl w hw) h
  have hact : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ h, 𝒢.D.act 𝒟.ξ w h = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h :=
    fun w hw h => act_tr 𝒢.D 𝒟.ξ w h (hξ1 w hw h)
  have hloc : ∀ x (w : Pl K), 𝒟.gd x → Gd (PolarisedDeformation.kp K) T w → 𝒟.V x ≤ Submodule.span (Ql l)
      {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l),
        (∀ y, φ y ∈ 𝒟.V x) ∧ (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) _ h (φ y)) ∧
        ∃ y, f = φ y} := fun x w hx hw => by
    have := 𝒟.loc x w hx (hG0 w hw)
    simpa only [hact w hw] using this
  have hmap : ∀ A B : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E),
      (A * B).map ((↑) : OE E → Ql l) = A.map (↑) * B.map (↑) := fun A B =>
    Matrix.map_mul (f := (OE E).subtype)
  have c1 : cQ 𝒢 E Q η 1 = 1 := Finset.prod_eq_one fun w hw => by
    simpa using (hη.1 w hw).2.2.1
  have cmul : ∀ g ∈ 𝒢.D.levelAtPlaces Q J, ∀ h ∈ 𝒢.D.levelAtPlaces Q J,
      cQ 𝒢 E Q η (g * h) = cQ 𝒢 E Q η g * cQ 𝒢 E Q η h := fun g hg h hh => by
    simp only [cQ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hgw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hg).2 w hw
    have hhw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hh).2 w hw
    have hm := (hη.1 w hw).2.2.2.1 (𝒢.D.p w h⁻¹) (by rw [map_inv]; exact inv_mem hhw) (𝒢.D.p w g⁻¹)
      (by rw [map_inv]; exact inv_mem hgw)
    rw [mul_inv_rev, map_mul]
    exact hm.trans (mul_comm _ _)
  have cinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, cQ 𝒢 E Q η (g * 𝒢.D.i w h) = cQ 𝒢 E Q η g :=
    fun w hw g h => by
      simp only [cQ]
      refine Finset.prod_congr rfl fun w' hw' => ?_
      rw [mul_inv_rev, map_mul, map_inv, 𝒢.D.po w w' (hG0 w hw) (hQ w' hw') (apart_Q hHT hw hw') h, inv_one,
        one_mul]
  have tinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = 𝒢.τ 𝒟.ξ g :=
    fun w hw g h => by simp only [DefiniteUnitaryGroupDatum.τ, 𝒢.inv w (hG0 w hw) g h, map_mul, hξ1 w hw h, mul_one]
  let tW : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E) :=
    fun g => toE E (cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g)
  have tW_map : ∀ g ∈ 𝒢.U, (tW g).map (↑) = cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g := fun g hg =>
    map_coe_toCoefficientRing E fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply]
      exact mul_mem (cQ_mem_OE 𝒢 E Q η g) (mul_mem (hρE g _ _) (hξE g hg _ _))
  have hlevU : ∀ g ∈ 𝒢.D.levelAtPlaces Q J, g ∈ 𝒢.U := fun g hg => levelAtPlaces_le 𝒢.D Q J hg
  have inj : ∀ {A B : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)},
      A.map (↑) = B.map ((↑) : OE E → Ql l) → A = B := fun h =>
    Matrix.map_injective Subtype.val_injective h
  let 𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E tW :=
    { X := 𝒟.X
      V := 𝒟.V
      r := 𝒟.r
      rep := ⟨inj (by
          rw [tW_map 1 (one_mem _), tau_one, c1, one_smul]; ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl),
        fun g hg h hh => inj (by
          rw [hmap, tW_map _ (mul_mem (hlevU g hg) (hlevU h hh)), tW_map g (hlevU g hg), tW_map h (hlevU h hh),
            cmul g hg h hh, tau_mul 𝒢 𝒟.ξ (hlevU g hg) (hlevU h hh), smul_mul_smul_comm])⟩
      inv := fun w hw g h => by
        show toE E (cQ 𝒢 E Q η (g * 𝒢.D.i w h) • 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h)) = toE E _
        rw [cinv w hw, tinv w hw]
      small := hsmall
      stab := fun x w hw h f hf => by
        have := 𝒟.stab x w (hG0 w hw) h f hf
        rwa [hact w hw] at this
      span := fun Q' b χ hAd => by
        have hS : D'.S 𝒢.Δ (fun g => (tW g).map (↑)) Q' b χ =
            D'.S 𝒢.Δ (fun g => cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g) Q' b χ :=
          _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Fm_eq_of_eq_on_subgroup fun u hu => by
            have : u ∈ 𝒢.U := hlevU u hu.1
            simp only [tW_map u this]
        rw [hS, S_eq hHT 𝒢.D D' rfl J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ)
          (fun g => cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g) (fun g => rfl) hAd]
        exact 𝒟.span _ _ _ (isAdmissibleOpenLevel_combinedLevel hF hHT hη hAd)
      cont := 𝒟.cont
      pol := 𝒟.pol
      inert := fun x P hP _ hnot => 𝒟.inert x P hP hnot
      sph := fun x w P hw hOv hne => 𝒟.sph x w P (hG0 w hw) hOv (natCast_not_mem_of_goodPlace hHT hw hOv) hne
      ps := fun x w P ϖ b hb χ u hirr hw hOv hϖ hmono hχ hdist hpar f hf hf0 hu => by
        have hx : 𝒟.gd x := 𝒟.up x (TensorProductLifting.irr_gen hirr)
        exact ps_field0 hF hU hJ hPs hL hG ι K (by omega) (𝒟.π x) (𝒟.r x) (𝒟.cont x) (hcmp x hx)
          w P hOv (natCast_not_mem_of_goodPlace hHT hw hOv) (hw P hOv).2 _ (𝒟.V x) (hloc x w hx hw) ϖ b hb χ u
          hϖ hmono hχ hdist hpar f hf hf0 hu }
  refine ⟨tW, 𝒜, Equiv.refl _, fun g hg i j => ?_, fun x => ⟨rfl, rfl⟩⟩
  have := congrFun (congrFun (tW_map g hg) i) j
  simpa [cQ] using this

end
end AutomorphicFormAnyWeight
end X
end AutomorphyLifting
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.AdmissibleWeightFixedVector
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem rev_cast (i : Fin n) : ((i.rev.val : ℕ) : ℝ) = (n : ℝ) - 1 - i.val := by
  have h : i.rev.val + i.val + 1 = n := by
    have := Fin.val_rev i
    have := i.2
    omega
  have h' : ((i.rev.val : ℕ) : ℝ) + i.val + 1 = n := by exact_mod_cast h
  linarith

theorem wtOk_of_conjSelfDual {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {a : (K →+* ℂ) → Fin n → ℤ} (hc : PolarisedDeformation.IsUnitaryConjSelfDual π) (ha : π.Wt a) : IsDominantConjSelfDualWeight a := by
  obtain ⟨-, hCM, e⟩ := hc
  intro φ
  refine ⟨(ha φ).1, fun i => ?_⟩
  set φ' := NumberField.ComplexEmbedding.conjugate φ with hφ'
  have h1 : π.inf φ' = (π.inf φ).map (-·) := by
    rw [hφ', ← UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_complexConj, e, CyclicBaseChange.A.UnitaryCuspFormDual.inf_dual]
  rw [(ha φ).2, (ha φ').2, Multiset.map_map] at h1
  let f : Fin n → ℝ := fun i => -(a φ' i : ℝ) - ((n : ℝ) - 1) / 2 + i.val
  let g : Fin n → ℝ := fun i => (a φ i.rev : ℝ) + ((n : ℝ) - 1) / 2 - i.rev.val
  have hf : StrictMono f := fun x y h => by
    have h2 : (a φ' y : ℝ) ≤ a φ' x := by exact_mod_cast (ha φ').1 h.le
    have h3 : (x.val : ℝ) < y.val := by exact_mod_cast h
    simp only [f]; linarith
  have hg : StrictMono g := fun x y h => by
    have h2 : (a φ x.rev : ℝ) ≤ a φ y.rev := by exact_mod_cast (ha φ).1 (Fin.rev_le_rev.2 h.le)
    have h3 : (x.val : ℝ) < y.val := by exact_mod_cast h
    simp only [g, rev_cast]; linarith
  have hr : Set.range f = Set.range g := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      have h2 : ((f i : ℝ) : ℂ) ∈ Finset.univ.val.map fun i => -((a φ' i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) :=
        Multiset.mem_map.2 ⟨i, by simp, by simp [f, AutomorphicRepresentationsGL.rhoB]; ring⟩
      rw [h1] at h2
      obtain ⟨j, -, e'⟩ := Multiset.mem_map.1 h2
      refine ⟨j.rev, Complex.ofReal_injective ?_⟩
      rw [← e']
      simp [g, AutomorphicRepresentationsGL.rhoB]; ring
    · rintro ⟨i, rfl⟩
      have h2 : ((g i : ℝ) : ℂ) ∈ Finset.univ.val.map
          ((fun x => -x) ∘ fun i => -((a φ i : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) :=
        Multiset.mem_map.2 ⟨i.rev, by simp, by simp [g, AutomorphicRepresentationsGL.rhoB]; ring⟩
      rw [← h1] at h2
      obtain ⟨j, -, e'⟩ := Multiset.mem_map.1 h2
      refine ⟨j, Complex.ofReal_injective ?_⟩
      rw [← e']
      simp [f, AutomorphicRepresentationsGL.rhoB]; ring
  have h2 := congrFun ((hf.range_inj hg).1 hr) i
  simp only [f, g, rev_cast] at h2
  have h3 : (a φ' i : ℝ) = ((-a φ i.rev : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast h3

variable {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {wt wt' : (K →+* ℂ) → Fin n → ℤ}

theorem first_vec (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) {x : 𝒟.X} (hg : 𝒟.gd x) (hx : 𝒟.π x = π)
    {W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K ∅ W ∅ Q) (J : ∀ w : Pl K, Subgroup (Gv w n))
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)))
    (hiso : ∀ w ∈ Q, ∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ g ∈ J w, (π.loc w).π g y = y)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → P ∉ W → PolarisedDeformation.Sph π P) :
    𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => 1) ≠ ⊥ := by
  refine 𝒟.glob x Q J _ hg hA (fun w hw => ?_) (fun w hg ha => ?_)
  · rw [hx]
    obtain ⟨y, h0, hy⟩ := hiso w hw
    exact iso_ne h0 fun g hg => by simpa using hy g hg
  · rw [hx]
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨-, h2⟩ := hq.back w P o hg ha
    obtain ⟨hP, hv⟩ := hs P o.1 h2
    rwa [S1.place_eq_of_over o hP] at hv

theorem out_sph (hO : AutomorphyLifting.T.Out0) (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) {x : 𝒟.X} (hg : 𝒟.gd x)
    {W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K ∅ W ∅ Q) {J : ∀ w : Pl K, Subgroup (Gv w n)}
    {η : ∀ w : Pl K, Gv w n → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hne : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) {P : Ideal Zb} (hP : P.IsMaximal)
    (hW : P ∉ W) : PolarisedDeformation.Sph (𝒟.π x) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨g, ha⟩ := hq.out _ P (UnitaryFormTowers.liesOver_place₂ hP) (by simp) hW hs
    exact (hO l n K ι 𝒢 wt 𝒟 Q J η x _ hg hA hne).1 P g ha (UnitaryFormTowers.liesOver_place₂ hP)
  · exact (𝒟.mem x hg).inert P hP hs

theorem step (hB : AutomorphyLifting.T.CongB0) (hAt : PolarisedDeformation.K.At) (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) (𝒟' : UD0 𝒢 ι wt')
    (hn : 0 < n) (hfd : PolarisedDeformation.Fd K) (h1 : 𝒢.n = 1) (hρ : ∀ g, 𝒢.ρ g = 1) {r : Rep n (Ol l)}
    (hu : π.Unitary) (hπ : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r) (hirr : Irr (Gal K) (red r)) {x₀ : 𝒟.X} (hg : 𝒟.gd x₀)
    (hx : 𝒟.π x₀ = π) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w n))
    (η η' : ∀ w : Pl K, Gv w n → Ql l) (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) (hA' : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η')
    (hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J))
    (hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1)
    (hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1)
    (hv : 𝒟.V x₀ ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) :
    ∃ x', 𝒟'.gd x' ∧ 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J η' ≠ ⊥ ∧ AutomorphyLiftingStatement.Iso (Gal K) (red (𝒟'.r x')) (red r) := by
  obtain ⟨x', hv', hcg⟩ := hB l n K ι 𝒢 wt wt' 𝒟 𝒟' Q J η η' hfd h1 hρ hA hA' hsm hcl hdeep x₀ hv
  have hatt := 𝒟.att x₀ hg
  rw [hx] at hatt
  obtain ⟨X, hX⟩ := ((hAt l n K ι π (PolarisedDeformation.hf n) r hn hu hπ).2.2.2.1 _ hatt).2.2 hirr
  have htr : ∀ g ∈ Gal K, (red (𝒟'.r x') g).val.trace = (red r g).val.trace := fun g hg' => by
    rw [hcg g hg', show red (𝒟.r x₀) g = red (cj X r) g by simp only [red, hX g hg'], red_conjRep₂]
    have e : ∀ A B : GL (Fin n) (kl l), (A * B * A⁻¹).val.trace = B.val.trace := fun A B => by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    exact e _ _
  have hhom : IsHom (Gal K) (red r) := fun a ha b hb => by
    simp only [red, hπ.1.1 a ha b hb, map_mul]
  obtain ⟨Y, -, hY⟩ := _root_.TameTaylorWilesSystems.TaylorWilesLevels.lift l n (Gal K) (red r) (𝒟'.r x') hn hhom hirr (𝒟'.cont x') htr
  have hiso : AutomorphyLiftingStatement.Iso (Gal K) (red (𝒟'.r x')) (red r) :=
    ⟨Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) Y, fun g hg' => by
      rw [← hY g hg', red_conjRep₂]; rfl⟩
  exact ⟨x', 𝒟'.up x' (TensorProductLifting.irr_gen (hirr.iso hiso.symm)), hv', hiso⟩
end
end AutomorphyLifting.AdmissibleWeightFixedVector
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.AdmissibleWeightFixedVector
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem pow_dvd_residueCard_sub_one {K : Fld} {P : Ideal Zb} {N : ℕ} (hN : 0 < N) (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (h : loc K P ≤ Gal (cyc (l ^ N))) : l ^ N ∣ TameTaylorWilesSystems.residueFieldCard₃ K P - 1 ∧ 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ K P := by
  have : NumberField K := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have lp : l.Prime := Fact.out
  have hM : 1 < l ^ N := Nat.one_lt_pow hN.ne' lp.one_lt
  have : NeZero ((l ^ N : ℕ) : Qb) := ⟨by exact_mod_cast (by omega : l ^ N ≠ 0)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (l ^ N) Qb)
    (Polynomial.degree_cyclotomic_pos (l ^ N) Qb (by omega)).ne.symm
  have hz' : IsPrimitiveRoot z (l ^ N) := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ K P :=
    LocalLiftingRing.B.pow_fix hP hp hpP (Nat.Coprime.pow_left N (LocalLiftingRing.B.cop_l hl hp hpP)) hz'.pow_eq_one hφ.2
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (h (LocalLiftingRing.B.frob_loc hK hP hφ)) z (IntermediateField.subset_adjoin _ _ hz'.pow_eq_one)
  have hz0 : z ≠ 0 := hz'.ne_zero (by omega)
  have hz1 : z ≠ 1 := fun e => by
    have := hz'.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have := Nat.dvd_one.1 (this.1 e)
    omega
  have hq : 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ K P := by
    by_contra h0
    rw [Nat.lt_one_iff.1 (not_le.1 h0), pow_zero] at h1
    exact hz1 (h2.symm.trans h1)
  have h3 : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) = 1 := by
    have e : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hq, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e
  exact ⟨hz'.dvd_of_pow_eq_one _ h3, hq⟩

theorem splitPlaces_empty : IsStableSplitPrimeSet K ∅ := ⟨by simp, by simp, ⟨∅, by simp⟩, by simp⟩

def UnionPrimesOverEll (l : ℕ) (U : Set (Ideal Zb)) : Set (Ideal Zb) := {P | P ∈ U ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)}

theorem Ws_Wl_of_split {U : Set (Ideal Zb)} (hU : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K U)
    (hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P) : IsStableSplitPrimeSet K (UnionPrimesOverEll l U) := by
  obtain ⟨B, hB⟩ := hU.fin
  refine ⟨fun P h => h.elim (hU.max P) (·.1), fun P h => h.elim (hU.spl P) fun h => hspl P h.1 h.2,
    ⟨insert l B, fun P h hO => ?_⟩, fun P h g hg => ?_⟩
  · rcases h with h | h
    · exact hB P h fun p hp hp' => hO p (Finset.mem_insert_of_mem hp) hp' 
    · exact hO l (by simp) Fact.out h.2
  · rcases h with h | h
    · exact .inl (hU.inv P h g hg)
    · exact .inr ⟨WeilDeligneTheory.max_smul g h.1, (UnitaryFormTowers.same_nat ⟨g, hg, rfl⟩ l).1 h.2⟩

def IwahoriOrPrincipalCongruence (l n m : ℕ) (w : Pl K) : Subgroup (Gv w n) :=
  if (l : 𝓞 K) ∈ w.asIdeal then SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m else IwahoriSubgroup₃ w n

def ee (ι : Ql l ≃+* ℂ) (ψ : ∀ w : Pl K, AddChar (Fv w) ℂ) (β : ∀ w : Pl K, Fin n → Fv w)
    (χ : ∀ w : Pl K, Fin n → Fv w → Ql l) (w : Pl K) (g : Gv w n) : Ql l :=
  if (l : 𝓞 K) ∈ w.asIdeal then ellAdicTransportedChar ι ψ β w g else chB w (fun i : Fin n => i.val) (χ w) g

variable {m : ℕ} {w : Pl K}

theorem JJ_eq_principalCongruenceSubgroup_of_mem (h : (l : 𝓞 K) ∈ w.asIdeal) : IwahoriOrPrincipalCongruence l n m w = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m := if_pos h
theorem JJ_eq_iwahori_of_not_mem (h : (l : 𝓞 K) ∉ w.asIdeal) : IwahoriOrPrincipalCongruence l n m w = IwahoriSubgroup₃ w n := if_neg h

variable {ι : Ql l ≃+* ℂ} {ψ : ∀ w : Pl K, AddChar (Fv w) ℂ} {β : ∀ w : Pl K, Fin n → Fv w}
  {χ : ∀ w : Pl K, Fin n → Fv w → Ql l}

theorem levelCharacter_of_mem (h : (l : 𝓞 K) ∈ w.asIdeal) : ee ι ψ β χ w = ellAdicTransportedChar ι ψ β w := funext fun _ => if_pos h
theorem levelCharacter_of_not_mem (h : (l : 𝓞 K) ∉ w.asIdeal) : ee ι ψ β χ w = chB w (fun i : Fin n => i.val) (χ w) :=
  funext fun _ => if_neg h

theorem isOpen_iwahoriOrPrincipalCongruence (w : Pl K) : IsOpen (IwahoriOrPrincipalCongruence l n m w : Set (Gv w n)) := by
  by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open m
  · rw [JJ_eq_iwahori_of_not_mem h]; exact par_open _

theorem isCompact_JJ (w : Pl K) : IsCompact (IwahoriOrPrincipalCongruence l n m w : Set (Gv w n)) := by
  by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_compact m
  · rw [JJ_eq_iwahori_of_not_mem h]; exact par_compact _

theorem admissible_iwahoriOrPrincipalCongruence_one {Q : Finset (Pl K)} (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun _ _ => (1 : Ql l)) := by
  refine adm_one hgd hap (fun w _ => ?_) (fun w _ => ?_)
  all_goals by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx m
  · rw [JJ_eq_iwahori_of_not_mem h]; exact UnitaryFormTowers.parahoric_le_integral _
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact ⟨m, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL m⟩
  · rw [JJ_eq_iwahori_of_not_mem h]; exact ⟨1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩

theorem admissible_iwahoriOrPrincipalCongruence {Q : Finset (Pl K)} (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') (hm : 0 < m)
    (hS : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → TensorProductLifting.W.Setup (pw w m) (ψ w) (β w))
    (hχ : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ j, IsTameChar w (χ w j)) :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (ee ι ψ β χ) := by
  refine ⟨fun w hw => ?_, hap⟩
  have hg : ∀ w' ∈ ({w} : Finset (Pl K)), Gd (PolarisedDeformation.kp K) ∅ w' := fun w' h => by
    rw [Finset.mem_singleton.1 h]; exact hgd w hw
  have ha : ∀ w₁ ∈ ({w} : Finset (Pl K)), ∀ w₂ ∈ ({w} : Finset (Pl K)), w₁ ≠ w₂ → Apart (PolarisedDeformation.kp K) w₁ w₂ :=
    fun w₁ h₁ w₂ h₂ e => absurd ((Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm) e
  by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h, levelCharacter_of_mem h]
    exact (adm_w1 (ι := ι) (ψ := ψ) (β := β) hg ha hm fun w' h' => by
      rw [Finset.mem_singleton.1 h']; exact hS w hw h).1 w (Finset.mem_singleton_self w)
  · rw [JJ_eq_iwahori_of_not_mem h, levelCharacter_of_not_mem h]
    exact (admissible_iwahori_tameChar hg ha χ fun w' h' => by
      rw [Finset.mem_singleton.1 h']; exact hχ w hw h).1 w (Finset.mem_singleton_self w)

theorem fix_vec (hG : BaseChangeAndInduction.Glob) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (w : Pl K) (hn : 0 < n) :
    ∃ (m : ℕ) (y : (π.loc w).Y), y ≠ 0 ∧ ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m, (π.loc w).π g y = y := by
  obtain ⟨⟨hs, hnt, -⟩, -⟩ := hG K n π w hn
  obtain ⟨y, hy⟩ := exists_ne (0 : (π.loc w).Y)
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := w) (ι := Fin n) ((hs y).mem_nhds (by simp))
  exact ⟨m, y, hy, hm⟩
end
end AutomorphyLifting.AdmissibleWeightFixedVector
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.E.SphericalVectorStep
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {wt wt' : (K →+* ℂ) → Fin n → ℤ}

theorem inf_levelForms_ne_bot_of_fixed_of_spherical (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) {x : 𝒟.X} (hg : 𝒟.gd x) (hx : 𝒟.π x = π)
    {W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K ∅ W ∅ Q) (J : ∀ w : Pl K, Subgroup (Gv w n))
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)))
    (hiso : ∀ w ∈ Q, ∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ g ∈ J w, (π.loc w).π g y = y)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → P ∉ W → PolarisedDeformation.Sph π P) :
    𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => 1) ≠ ⊥ := by
  refine 𝒟.glob x Q J _ hg hA (fun w hw => ?_) (fun w hg ha => ?_)
  · rw [hx]
    obtain ⟨y, h0, hy⟩ := hiso w hw
    exact iso_ne h0 fun g hg => by simpa using hy g hg
  · rw [hx]
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨-, h2⟩ := hq.back w P o hg ha
    obtain ⟨hP, hv⟩ := hs P o.1 h2
    rwa [S1.place_eq_of_over o hP] at hv

theorem spherical_of_inf_levelForms_ne_bot (hO : AutomorphyLifting.E.T.Out0) (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) {x : 𝒟.X} (hg : 𝒟.gd x)
    {W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K ∅ W ∅ Q) {J : ∀ w : Pl K, Subgroup (Gv w n)}
    {η : ∀ w : Pl K, Gv w n → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hne : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) {P : Ideal Zb} (hP : P.IsMaximal)
    (hW : P ∉ W) : PolarisedDeformation.Sph (𝒟.π x) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨g, ha⟩ := hq.out _ P (UnitaryFormTowers.liesOver_place₂ hP) (by simp) hW hs
    exact (hO l n K ι 𝒢 wt 𝒟 Q J η x _ hg hA hne).1 P g ha (UnitaryFormTowers.liesOver_place₂ hP)
  · exact (𝒟.mem x hg).inert P hP hs

theorem exists_good_constituent_iso_reduction (hB : AutomorphyLifting.E.T.CongB0) (hAt : AutomorphyLifting.E.At) (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) (𝒟' : UD0 𝒢 ι wt')
    (hn : 0 < n) (hfd : PolarisedDeformation.Fd K) (h1 : 𝒢.n = 1) (hρ : ∀ g, 𝒢.ρ g = 1) {r : Rep n (Ol l)}
    (hu : π.Unitary) (hπ : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r) (hirr : Irr (Gal K) (red r)) {x₀ : 𝒟.X} (hg : 𝒟.gd x₀)
    (hx : 𝒟.π x₀ = π) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w n))
    (η η' : ∀ w : Pl K, Gv w n → Ql l) (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) (hA' : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η')
    (hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J))
    (hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1)
    (hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1)
    (hv : 𝒟.V x₀ ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) :
    ∃ x', 𝒟'.gd x' ∧ 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J η' ≠ ⊥ ∧ AutomorphyLiftingStatement.Iso (Gal K) (red (𝒟'.r x')) (red r) := by
  obtain ⟨x', hv', hcg⟩ := hB l n K ι 𝒢 wt wt' 𝒟 𝒟' Q J η η' hfd h1 hρ hA hA' hsm hcl hdeep x₀ hv
  have hatt := 𝒟.att x₀ hg
  rw [hx] at hatt
  obtain ⟨X, hX⟩ := (((hAt l n K ι π (AutomorphyLifting.E.hf n) r).2 hn hu hπ).2.2.2.1 _ hatt).2.2 hirr
  have htr : ∀ g ∈ Gal K, (red (𝒟'.r x') g).val.trace = (red r g).val.trace := fun g hg' => by
    rw [hcg g hg', show red (𝒟.r x₀) g = red (cj X r) g by simp only [red, hX g hg'], red_conjRep₂]
    have e : ∀ A B : GL (Fin n) (kl l), (A * B * A⁻¹).val.trace = B.val.trace := fun A B => by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    exact e _ _
  have hhom : IsHom (Gal K) (red r) := fun a ha b hb => by
    simp only [red, hπ.1.1 a ha b hb, map_mul]
  obtain ⟨Y, -, hY⟩ := _root_.TameTaylorWilesSystems.TaylorWilesLevels.lift l n (Gal K) (red r) (𝒟'.r x') hn hhom hirr (𝒟'.cont x') htr
  have hiso : AutomorphyLiftingStatement.Iso (Gal K) (red (𝒟'.r x')) (red r) :=
    ⟨Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) Y, fun g hg' => by
      rw [← hY g hg', red_conjRep₂]; rfl⟩
  exact ⟨x', 𝒟'.up x' (TensorProductLifting.irr_gen (hirr.iso hiso.symm)), hv', hiso⟩
end
end AutomorphyLifting.E.SphericalVectorStep
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.E
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep

theorem residual_jacobiWeightsMetabelianRigidity_of_torsionFree (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hB : AutomorphyLifting.E.T.CongB0) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hAt : AutomorphyLifting.E.At) (hP : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (hP' : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (hT : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree)
    (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.E.JacobiSumWeightsMetabelianRigidity := by
  intro l n _ K _ ι π r U wt hr hBf hw hatt hirr hUd hUi hl hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨𝒢, h1, hρ, hE⟩ := hU l n K ι hr.one hBf
  obtain ⟨a, ha⟩ := hr.ra
  obtain ⟨𝒟⟩ := hE a (wtOk_of_conjSelfDual hr.conjSelfDual₂ ha)
  obtain ⟨𝒟'⟩ := hE wt hw
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, ha, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP h => (hBf.ell P hP h).1
  have hW := Ws_Wl_of_split hUd hspl
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty hW (by simp) (by simp) (by simp)
  have hov : ∀ {w : Pl K} {P}, Ov w P → ((l : 𝓞 K) ∈ w.asIdeal ↔ (l : Zb) ∈ P) := fun {w P} o => by
    rw [← o.2]
    exact nat_mem_under K P l
  obtain ⟨P₀, hP₀, hl₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w₀, hw₀, P₁, o₁, hs₁⟩ := hq.cov P₀ (.inr ⟨hP₀, hl₀⟩)
  have hl₁ : (l : 𝓞 K) ∈ w₀.asIdeal := (hov o₁).2 ((UnitaryFormTowers.same_nat hs₁ l).2 hl₀)
  obtain ⟨m₁, h₁⟩ := 𝒟.deep
  obtain ⟨m₂, h₂⟩ := 𝒟'.deep
  obtain ⟨m₃, h₃⟩ := hT K w₀ n
  choose m₄ y₄ hy₀ hy₄ using fun w : Pl K => fix_vec hG π w hn0
  obtain ⟨m, hmdef⟩ : ∃ m, m = m₁ + m₂ + m₃ + Q.sup m₄ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  have hlw : ∀ w ∈ Q.filter (fun w : Pl K => (l : 𝓞 K) ∈ w.asIdeal), (l : 𝓞 K) ∈ w.asIdeal :=
    fun w hw => (Finset.mem_filter.1 hw).2
  have hnw : ∀ w ∈ Q.filter (fun w : Pl K => (l : 𝓞 K) ∈ w.asIdeal), n ≤ Ideal.absNorm w.asIdeal := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    rw [← S1.residueCard_eq_absNorm₁₀ o]
    exact hl P o.1 ((hov o).1 (hlw w hw))
  obtain ⟨ψ, β, hψ'⟩ := w1_all (l := l) (n := n) _ hm hlw hnw
  have hψ : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → _ := fun w hw h => hψ' w (Finset.mem_filter.2 ⟨hw, h⟩)
  have hU' : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ P, Ov w P → P ∈ U := fun w hw h P o =>
    (hq.mem w hw P o).resolve_right fun h' => h ((hov o).2 h'.2)
  have hchi : ∀ w : Pl K, ∃ χ : Fin n → Fv w → Ql l, w ∈ Q → (l : 𝓞 K) ∉ w.asIdeal → (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := fun w => by
    by_cases hw : w ∈ Q ∧ (l : 𝓞 K) ∉ w.asIdeal
    · obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hPU := hU' w hw.1 hw.2 P o
      have h2 := (pow_dvd_residueCard_sub_one hn0 inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2).1
      have h3 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
      rw [h3] at h2
      obtain ⟨χ, h⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w n n
        ((Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le) h2
      exact ⟨χ, fun _ _ => h⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hw⟩
  choose χ hχ using hchi
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun _ _ => (1 : Ql l)) := admissible_iwahoriOrPrincipalCongruence_one hq.gd hq.apart
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (ee ι ψ β χ) := admissible_iwahoriOrPrincipalCongruence hq.gd hq.apart hm
    (fun w hw h => (hψ w hw h).1) fun w hw h => (hχ w hw h).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m)) := small_level_of_torsionFree 𝒢 Q _ hq.gd (fun w _ => isOpen_iwahoriOrPrincipalCongruence w) hw₀
    fun g hg k hk e => h₃ g (principalCongruenceSubgroupGL_le m₃ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) (JJ_eq_principalCongruenceSubgroup_of_mem hl₁ ▸ hg))) k hk e
  have hv0 := inf_levelForms_ne_bot_of_fixed_of_spherical 𝒢 𝒟 hg₀ hx₀ hq (IwahoriOrPrincipalCongruence l n m) hA1 (fun w hw => by
    by_cases h : (l : 𝓞 K) ∈ w.asIdeal
    · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]
      have hle : m₄ w ≤ m := by
        have : m₄ w ≤ Q.sup m₄ := Finset.le_sup hw
        omega
      exact ⟨y₄ w, hy₀ w, fun g hg => hy₄ w g (SymplecticTransfer.principalCongruenceSubgroupGL_anti hle hg)⟩
    · rw [JJ_eq_iwahori_of_not_mem h]
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      obtain ⟨⟨hP, y, h0, hy⟩, -⟩ := hUi P (hU' w hw h P o)
      have e := S1.place_eq_of_over o hP
      subst e
      exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩)
    (fun P hP h => hout P hP (fun h' => h (.inl h')) fun h' => h (.inr ⟨hP, h'⟩))
  have hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m), (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1 := by
    intro u hu''
    obtain ⟨huU, hQu⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 hu''
    have key : ∀ m', m' ≤ m → ∀ w : Pl K, (l : 𝓞 K) ∈ w.asIdeal →
        ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' n m' := fun m' hm' w hw => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hlP := (hov o).1 hw
      obtain ⟨w', hw', P', o', hs⟩ := hq.cov P (.inr ⟨o.1, hlP⟩)
      have hl' : (l : 𝓞 K) ∈ w'.asIdeal := (hov o').2 ((UnitaryFormTowers.same_nat hs l).2 hlP)
      exact ⟨w', fun ha => ha P P' o o' (UnitaryFormTowers.same_symm hs),
        principalCongruenceSubgroupGL_le m' (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' (JJ_eq_principalCongruenceSubgroup_of_mem hl' ▸ hQu w' hw'))⟩
    exact ⟨h₁ u huU (key m₁ (by omega)), h₂ u huU (key m₂ (by omega))⟩
  have hcl : ∀ w ∈ Q, ∀ g ∈ IwahoriOrPrincipalCongruence l n m w, ‖(1 : Ql l) - 1‖ < 1 ∧ ‖ee ι ψ β χ w g - 1‖ < 1 := fun w hw g hg => by
    refine ⟨by simp, ?_⟩
    by_cases h : (l : 𝓞 K) ∈ w.asIdeal
    · rw [levelCharacter_of_mem h]; exact eta_close (hψ w hw h).2 g
    · rw [levelCharacter_of_not_mem h, norm_sub_rev]
      rw [JJ_eq_iwahori_of_not_mem h] at hg
      have := ReductionIsomorphism.norm_blockChar_sub_one_lt_one (hχ w hw h).1 (hχ w hw h).2.1 hg
      rwa [norm_sub_rev] at this
  obtain ⟨x', hg', hv', hiso⟩ := exists_good_constituent_iso_reduction hB hAt 𝒢 𝒟 𝒟' hn0 hfd h1 hρ hr.conjSelfDual₂.1 hatt hirr hg₀ hx₀ Q (IwahoriOrPrincipalCongruence l n m) _ _
    hA1 hA2 hsm hcl hdeep hv0
  have hm' := 𝒟'.mem x' hg'
  refine ⟨𝒟'.π x', 𝒟'.r x', hm'.conjSelfDual₂, hm'.wt, 𝒟'.att x' hg', hiso, fun P hPm => ⟨fun h => ?_,
    fun h1 h2 => spherical_of_inf_levelForms_ne_bot hO 𝒢 𝒟' hg' hq hA2 hv' hPm fun h' => h'.elim h1 fun h'' => h2 h''.2⟩⟩
  refine forall_exists_principalSeries_of_over hLo hfd hn0 hm'.conjSelfDual₂ hq (fun w hw P o => ?_) P (h.elim .inl fun h' => .inr ⟨hPm, h'⟩)
  obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟' Q _ _ x' w hg' hA2 hv').2 hw (isCompact_JJ w)
  by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · refine hP' n K (𝒟'.π x') w P (pw w m) (ψ w) (β w) hn0 hm'.conjSelfDual₂.1 o (hψ w hw h).1 ⟨z, h0, fun g hg => ?_⟩
    rw [hz g (JJ_eq_principalCongruenceSubgroup_of_mem h ▸ (near_iff w hm g).1 hg), levelCharacter_of_mem h]
    simp [ellAdicTransportedChar]
  · refine hP n K (𝒟'.π x') w P (fun i y => ι (χ w i y)) hn0 hm'.conjSelfDual₂.1 o
      (fun i => S1.tame_map ι ((hχ w hw h).1 i)) (fun i j hij => ?_) (iso_ne h0 fun g hg => ?_)
    · obtain ⟨y, h1, h2⟩ := (hχ w hw h).2.2 i j hij
      exact ⟨y, h1, fun e => h2 (ι.injective e)⟩
    · rw [hz g (JJ_eq_iwahori_of_not_mem h ▸ hg), levelCharacter_of_not_mem h, S1.map_blockCharacter₂]

theorem cong10_of (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hB : AutomorphyLifting.E.T.CongB0) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hAt : AutomorphyLifting.E.At) (hP : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (_hP' : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (_hT : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree)
    (_hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.E.CongruenceWeightZero := by
  intro n
  refine ⟨n + 1, ?_⟩
  intro l _ K _ ι π r U hr hwt hBf hL hatt hirr hUd hUi hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨𝒢, h1, hρ, hE⟩ := hU l n K ι hr.one hBf
  obtain ⟨𝒟⟩ := hE 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, hwt, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hUd) (by simp) (by simp) (by simp)
  have hdiv : ∀ w ∈ Q, l ∣ Ideal.absNorm w.asIdeal - 1 := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    have hPU := hq.mem w hw P o
    have h1 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2
    have h2 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
    rw [h2] at h1
    exact (Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))).1 h1.symm
  have hchi : ∀ w : Pl K, ∃ χ : Fin n → Fv w → Ql l, w ∈ Q → (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := fun w => by
    by_cases hw : w ∈ Q
    · obtain ⟨χ, h⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w n 1 (by have := hL.1; rw [pow_one]; omega)
        (by rw [pow_one]; exact hdiv w hw)
      exact ⟨χ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose χ hχ using hchi
  let J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => IwahoriSubgroup₃ w n
  let η' : ∀ w : Pl K, Gv w n → Ql l := fun w => chB w (fun i : Fin n => i.val) (χ w)
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) := adm_one hq.gd hq.apart
    (fun _ _ => UnitaryFormTowers.parahoric_le_integral _) (fun _ _ => ⟨1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩)
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η' := admissible_iwahori_tameChar hq.gd hq.apart χ fun w hw => (hχ w hw).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
    small_lev 𝒢 (by have := hL.1; omega) hL.2 Q J hq.gd fun _ _ => par_open _
  have hv0 := inf_levelForms_ne_bot_of_fixed_of_spherical 𝒢 𝒟 hg₀ hx₀ hq J hA1 (fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨⟨hP, y, h0, hy⟩, -⟩ := hUi P (hq.mem w hw P o)
    have e := S1.place_eq_of_over o hP
    subst e
    exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩) hout
  have hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖(1 : Ql l) - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1 := fun w hw g hg => by
    refine ⟨by simp, ?_⟩
    exact ReductionIsomorphism.norm_blockChar_sub_one_lt_one (hχ w hw).1 (hχ w hw).2.1 hg
  have hξ : ∀ u : 𝒢.Γ, ∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1 := fun u i j => by
    simp [(𝒟.zero rfl).2]
  obtain ⟨x', hg', hv', hiso⟩ := exists_good_constituent_iso_reduction hB hAt 𝒢 𝒟 𝒟 hn0 hfd h1 hρ hr.conjSelfDual₂.1 hatt hirr hg₀ hx₀ Q J _ _
    hA1 hA2 hsm hcl (fun u _ => ⟨hξ u, hξ u⟩) hv0
  have hm := 𝒟.mem x' hg'
  refine ⟨𝒟.π x', 𝒟.r x', ⟨hm.conjSelfDual₂, hm.wt⟩, 𝒟.att x' hg', hiso, ?_,
    fun P hPm h => spherical_of_inf_levelForms_ne_bot hO 𝒢 𝒟 hg' hq hA2 hv' hPm h⟩
  refine forall_exists_principalSeries_of_over hLo hfd hn0 hm.conjSelfDual₂ hq fun w hw P o => ?_
  obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟 Q J η' x' w hg' hA2 hv').2 hw (par_compact _)
  refine hP n K (𝒟.π x') w P (fun i y => ι (χ w i y)) hn0 hm.conjSelfDual₂.1 o
    (fun i => S1.tame_map ι ((hχ w hw).1 i)) (fun i j hij => ?_) (iso_ne h0 fun g hg => ?_)
  · obtain ⟨y, h1, h2⟩ := (hχ w hw).2.2 i j hij
    exact ⟨y, h1, fun e => h2 (ι.injective e)⟩
  · rw [hz g hg, S1.map_blockCharacter₂]
end
end AutomorphyLifting.E
end
section

open scoped NumberField Classical Matrix Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.UnitaryFormTowers
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X
namespace AutomorphicFormAnyWeight
open AutomorphyLifting.E
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

variable {a : ℕ}

theorem of_globW {ι : Ql l ≃+* ℂ} (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt)
    {T : Finset (Ideal Zb)} (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) {w : Pl K} (hw : w ∉ Q)
    (b : Fin a → ℕ) (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J)) (hDp : D'.p = 𝒢.D.p) {E : Cf l}
    {τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)} (𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ)
    (e : 𝒜.X ≃ 𝒟.X) (hτ : ∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j) (hV : ∀ x, 𝒜.V x = 𝒟.V (e x))
    (x : 𝒜.X) (hg : 𝒟.V (e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (insert w Q) (Function.update J w (Par w b)) 1 ≠ ⊥) :
    𝒜.OccursAtLevel {w} (fun _ => b) 1 x := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [hV]
  convert hg using 2
  unfold Fac.S Fac.CharacterIsotypicForms
  rw [levelAtPlaces_insert 𝒢.D Q J hw]
  have hl : D'.lev {w} (fun _ => b) = 𝒢.D.levelAtPlaces Q J ⊓ (Par w b).comap (𝒢.D.p w) := by
    simp [Fac.lev, hDp]
  rw [hl]
  refine _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Fm_eq_of_eq_on_subgroup fun g hg' => ?_
  have hgU : g ∈ 𝒢.U := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg').1).1
  simp only [Finset.prod_singleton, Pi.one_apply, Finset.prod_const_one, one_smul]
  have : chB w b (1 : Fin a → Fv w → Ql l) (D'.p w g⁻¹) = 1 := by simp [chB]
  rw [this, one_smul]
  ext i j
  simp [hτ g hgU]

theorem step1W (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutomorphyLifting.X.AutOfW) (hI : AutomorphyLifting.LR.T.InterpolationModPower) (hAt : AutomorphyLifting.E.At) (hLo : PolarisedDeformation.K.Lo)
    (hGl : BaseChangeAndInduction.Glob) {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {P : Ideal Zb} (hP : P.IsMaximal) (β : SymplecticTransfer.Blocks n) (k : ℕ)
    (hRg : Rg π) (hAtt : IsAttachedHalfExponent π ι (hf n) R) (hln : n < l) (hB : IsDefiniteUnitaryBaseField l n K)
    (hIrr : Irr (Gal K) (red R)) (hlP : (l : Zb) ∉ P) (hsP : PolarisedDeformation.Spl K P)
    (hfix : AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt K P hP).v) (AutomorphicTensorProduct.Par _ β))
    (hq : Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal ≡ 1 [MOD l ^ k]) :
    ∀ g ∈ Ine P ⊓ Gal K, tyI (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card)
      (fun _ => (1 : Ol l)) (R g).val ≤ Ideal.span {(l : Ol l) ^ (k - 1)} := by
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨B, hB'⟩ := (hLo n K π P hn0 hRg.fd hunit).2.2.1
  obtain ⟨S⟩ := UnitaryLevelSystem.setup0_ex (l := l) hP hlP hsP B
  obtain ⟨wP, hwP⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
  have hapP : ∀ w ∈ S.Q, Apart (PolarisedDeformation.kp K) w wP := fun w hw => hwP ▸ S.apP w hw
  have hgdP : Gd (PolarisedDeformation.kp K) S.T wP := hwP ▸ S.gdP
  have hgdP0 : Gd (PolarisedDeformation.kp K) ∅ wP := hwP ▸ S.good_basePlace
  have hsph : ∀ w'' : Pl K, Gd (PolarisedDeformation.kp K) ∅ w'' → Apart (PolarisedDeformation.kp K) w'' wP →
      (∀ q ∈ S.Q, Apart (PolarisedDeformation.kp K) w'' q) → ∀ P'', Ov w'' P'' → Off B P'' := hwP ▸ S.sph
  have hfix' : AutomorphicRepresentationsGL.Fixes (π.loc wP) (AutomorphicTensorProduct.Par wP β) := hwP ▸ hfix
  have hovP : Ov wP P := hwP ▸ liesOver_place₂ hP
  have hq' : Ideal.absNorm wP.asIdeal ≡ 1 [MOD l ^ k] := hwP ▸ hq
  obtain ⟨𝒢, -, -, h𝒢⟩ := hU l n K ι hRg.one hB
  obtain ⟨wt, hW⟩ := hRg.ra
  obtain ⟨𝒟⟩ := h𝒢 wt (AutomorphyLifting.AdmissibleWeightFixedVector.wtOk_of_conjSelfDual hRg.conjSelfDual₂ hW)
  have hm : ∀ w : Pl K, ∃ m, ∀ m', m ≤ m' → ∀ ψ : Gv w n → ℂ, (∀ g, ψ g = 1) →
      Iso (π.loc w).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m') ψ ≠ ⊥ := fun w => iso_deep (hGl K n π w hn0).1
  choose mf hmf using hm
  set M := 1 + S.Q.sup mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  have hMw : ∀ w ∈ S.Q, mf w ≤ M := fun w hw => (Finset.le_sup hw).trans (Nat.le_add_left _ _)
  set J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) M
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₂, hE₂, hξ₂⟩ := 𝒟.int
  haveI : FiniteDimensional ℚ_[l] E₁ := hE₁
  haveI : FiniteDimensional ℚ_[l] E₂ := hE₂
  obtain ⟨E, hE₀E, hE, hOver⟩ := exists_over K hfd hAtt.1 (E₁ ⊔ E₂) inferInstance
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE₀E (le_sup_left (a := E₁) this.1), this.2⟩
  have hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E := fun u hu i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hξ₂ u hu i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE₀E (le_sup_right (b := E₂) this.1), this.2⟩
  have hsm := small 𝒢 E S.Q S.gd hM1 S.w₀Q S.l₀
  obtain ⟨D', hDi, hDp, hη⟩ := hA l n K ι S.T 𝒢 wt 𝒟 S.Q J E hRg.one hRg.fd S.out S.maxT hE hρE hξE hsm S.gd
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ S.Q J (fun w g => (((fun _ _ => (1 : OE E)) : ∀ w : Pl K, Gv w n → OE E) w g : Ql l)) := by
    refine ⟨fun w hw => ⟨S.gd w hw, principalCongruenceSubgroupGL_le_Kx M, by simp, fun _ _ _ _ => by simp, M, principalCongruence_le_principalCongruenceGL M, fun _ _ => by simp⟩,
      S.pw⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (fun _ _ => 1) hAdm
  obtain ⟨x₀, hgd₀, hx₀⟩ := 𝒟.desc π ⟨hRg.conjSelfDual₂, hW, fun P' hP' hs => (hRg.gd P' hP').resolve_left hs⟩
  set x := e.symm x₀
  have hex : e x = x₀ := e.apply_symm_apply x₀
  have hwQ : wP ∉ S.Q := fun h => not_apart_self wP (hapP wP h)
  set blk : Fin n → ℕ := fun i => (β.blk i : ℕ)
  set J' := Function.update J wP (Par wP blk)
  have hAdm' : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rcases Finset.mem_insert.1 hw with e1 | hw
      · subst e1
        refine ⟨hgdP0, ?_, rfl, fun _ _ _ _ => by simp, 1, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_self]; exact parahoric_le_integral _
        · simp only [J', Function.update_self]; exact principalCongruence_le_parahoric le_rfl _
      · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
        refine ⟨S.gd w hw, ?_, rfl, fun _ _ _ _ => by simp, M, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_of_ne hne]; exact principalCongruenceSubgroupGL_le_Kx M
        · simp only [J', Function.update_of_ne hne]; exact principalCongruence_le_principalCongruenceGL M
    · rcases Finset.mem_insert.1 hw with e1 | hw <;> rcases Finset.mem_insert.1 hw' with e2 | hw'
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1]; exact apart_symm (hapP w' hw')
      · rw [e2]; exact hapP w hw
      · exact S.pw w hw w' hw' hne
  have hglob := 𝒟.glob x₀ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) hgd₀ hAdm' (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hx₀]
    rcases Finset.mem_insert.1 hw with e1 | hw
    · subst e1
      simp only [J', Function.update_self]
      exact iso_par β hfix' _ fun _ => by simp
    · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
      simp only [J', Function.update_of_ne hne]
      exact hmf w M (hMw w hw) _ fun _ => by simp
  · rw [hx₀]
    obtain ⟨P'', hP'', e''⟩ := WeilDeligneTheory.exists_over K w
    have hov : Ov w P'' := ⟨hP'', e''⟩
    have hoff := hsph w hgd (hap wP (Finset.mem_insert_self _ _))
      (fun q hq => hap q (Finset.mem_insert_of_mem hq)) P'' hov
    obtain ⟨hP''', hsph⟩ := hB' P'' hP'' hoff
    rwa [(liesOver_iff_place_eq w hP''').1 hov] at hsph
  have hτ' : ∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j := fun g hg i j => by rw [hτ g hg]; simp
  have hocc := of_globW 𝒢 𝒟 S.Q J hwQ blk D' hDp 𝒜 e hτ' (fun y => (hx y).1) x (by rwa [hex])
  have hAx : IsAttachedHalfExponent π ι (hf n) (𝒜.r x) := by
    have h := 𝒟.att x₀ hgd₀
    rw [hx₀] at h
    rw [(hx x).2, hex]; exact h
  have hIso : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen (𝒜.r x)) :=
    ((((hAt l n K ι π (hf n) R).2 hn0 hunit hAtt).2.2.2.1 _ hAx).2.1 (TensorProductLifting.irr_gen hIrr))
  have hAdmI : Adm (PolarisedDeformation.kp K) S.T {wP} (fun _ => blk) (1 : ∀ w : Pl K, Fin n → Fv w → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rw [Finset.mem_singleton] at hw; subst hw
      exact ⟨hgdP, fun i j h => β.mono h, blk_lt β, fun _ => isTameChar_one⟩
    · rw [Finset.mem_singleton] at hw hw'; exact absurd (hw.trans hw'.symm) hne
  intro g hg
  have := hI l n E (PolarisedDeformation.kp K) K S.T (red R) 𝒢.Γ (𝒢.D.levelAtPlaces S.Q J) 𝒢.Δ D' _ τ 𝒜 wP P (fun _ => blk) k 1 x R
    hRg.fd.1 hE (fun P' hP' hout => (S.out P' hP' hout).1) hOver hIrr hAdmI hovP hq'
    (by simpa using hln.le) hocc ⟨hAtt.1, fun _ _ => rfl⟩ hIso g hg
  exact this


end AutomorphicFormAnyWeight
end AutomorphyLifting.X
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut

theorem AutomorphicFormAnyWeight.regularAlgebraic_baseChange (hUp : PolarisedDeformation.K.Up) {n : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (fa : PolarisedDeformation.Fd K) (tw : PolarisedDeformation.FieldTower₃ K K')
    {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (u : π.Unitary) (u' : π'.Unitary) (bc : PolarisedDeformation.IsWeakBaseChangeOf π π') (ra : π.IsRegularAlgebraic) :
    π'.IsRegularAlgebraic := by
  have U := hUp n K K' π π' fa tw u u' bc
  obtain ⟨wt, hw⟩ := ra
  refine ⟨fun τ => wt (PolarisedDeformation.rsC K (Classical.choose (AutomorphicRepresentationsGL.exists_ext K' τ))), fun τ => ⟨(hw _).1, ?_⟩⟩
  have hφ := Classical.choose_spec (AutomorphicRepresentationsGL.exists_ext K' τ)
  exact (congrArg π'.inf hφ.symm).trans ((U.2.2.1 _).trans (hw _).2)

theorem autOfW (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGl : BaseChangeAndInduction.Glob) : AutOfW :=
  AutomorphicFormAnyWeight.autOfW' hG hF hU hJ hPs hL hGl

theorem g4W (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutOfW) (hI : AutomorphyLifting.LR.T.InterpolationModPower) (hB : AutomorphyLifting.T.BfF) (hAt : AutomorphyLifting.E.At)
    (hLo : PolarisedDeformation.K.Lo) (hG : BaseChangeAndInduction.Glob) (hFl : PolarisedDeformation.K.Fl) (hUp : PolarisedDeformation.K.Up) : G4W := by
  intro n
  refine ⟨n, fun l _ K _ ι π R P s b τ hRg hAtt hBf hln hIrr hlP hsP hcyc _ hLG hPar => ?_⟩
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨hP, β, hr, hsz, hfix⟩ := hPar
  subst hr
  have hIwa : PolarisedDeformation.HasIwahoriFixedVector π P := (hLo n K π P hn0 hRg.fd hunit).2.2.2.2.2.1 β.r b ⟨hP, β, rfl, hsz, hfix⟩
  have hq1 : GaloisComparison.qq K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod hfd hP hlP hcyc
  show JordanTypeEquations b (fun _ => (1 : Ql l)) ((R τ).val.map (algebraMap (Ol l) (Ql l)))
  refine UnitaryFormTowers.jordanTypeEquations_of β (R τ).val (fun j => ?_) b hsz
  have hD0 : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K (∅ : Set (Ideal Zb)) :=
    ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, ⟨∅, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  obtain ⟨K', htw, hFd', hfd', hle, himg, -, hIne, hsplP, hqq⟩ :=
    UnitaryFormTowers.tower hFl hRg.fd hAtt.1 hD0 hP (Set.notMem_empty P) (l ^ j) (pow_pos (Fact.out : l.Prime).pos j)
  haveI : NumberField K' := CharactersWithLocalConditions.nf K'
  have hIrr' : Irr (Gal K') (red R) := hIrr.of_im fun g hg => himg g hg
  have hBf' : IsDefiniteUnitaryBaseField l n K' := (hB l n K (Fact.out : l.Prime)).1 K' hBf htw
  have hAt₀ := (hAt l n K ι π (hf n) R).2 hn0 hunit hAtt
  obtain ⟨π', hπ'u, hBC⟩ := hAt₀.2.2.2.2.2.2 K' htw (TensorProductLifting.irr_gen hIrr')
  have hU' := hUp n K K' π π' hRg.fd htw hunit hπ'u hBC
  have hCsd' : PolarisedDeformation.IsUnitaryConjSelfDual π' := hU'.2.1 hRg.conjSelfDual₂
  have hRg' : Rg π' := ⟨hRg.one, hU'.1, hCsd', AutomorphicFormAnyWeight.regularAlgebraic_baseChange hUp hRg.fd htw hunit hπ'u hBC hRg.ra, hU'.2.2.2.1 hRg.gd⟩
  have hAtt' : IsAttachedHalfExponent π' ι (hf n) R := (hAt₀.1 K' π' hle).1 hBC
  obtain ⟨hP', β', hr', hsz', hfix'⟩ :=
    (((hU'.2.2.2.2.2.2 P).2.2.2.2.1 hIwa).1 β.r b).1 ⟨hP, β, rfl, hsz, hfix⟩
  have hq' : Ideal.absNorm (PolarisedDeformation.pt K' P hP').v.asIdeal ≡ 1 [MOD l ^ (j + 1)] := by
    rw [UnitaryFormTowers.absNorm_pt, hqq]; exact UnitaryFormTowers.pow_mod hq1 j
  have key := AutomorphicFormAnyWeight.step1W hU hA hI hAt hLo hG hP' β' (j + 1) hRg' hAtt' hln hBf' hIrr' hlP
    hsplP hfix' hq' τ ⟨hLG.1.1, hIne hLG.1⟩
  rw [Nat.add_sub_cancel] at key
  have e : (fun j : Fin n => (Finset.univ.filter fun i => (β'.blk i : ℕ) = j).card) =
      (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card) := by
    funext m
    exact UnitaryFormTowers.sz_eq β β' hr' (fun m => (hsz' m).trans (hsz m).symm) m
  rw [e] at key
  exact key


end AutomorphyLifting.X

end
