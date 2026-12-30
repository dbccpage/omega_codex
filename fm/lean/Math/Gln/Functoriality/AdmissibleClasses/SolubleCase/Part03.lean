import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part02
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PairOfPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.AlmostEverywhereMatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MonomialRepresentationOfCocycle Coc Chf ExU MtE MatchesAlmostEverywhere₂ PrimeWithFrobenius IsEigenvalueMultiset RtG Eig Kap Trs RelativeGaloisSubgroup inc)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.CocycleCharacterValues
export _root_.SolubleTowers.PointCocycles (cocycle_character_eq_one_of_trivial stab_field prim_root isTotallyComplex_mono root_char close_lvl gal_sup exists_cocycle_pow_character_eq exists_place_above_degree_one)
end AdmissibleClasses.P.SO.CocycleCharacterValues
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SO.CocycleCharacterValues
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem chf (hMon : MonomialRepresentationOfCocycle) (c : Cfg) {X : Type} [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X) (a : c.sys.Adm e) (x : X) :
    Chf c.F (subgroupExtendByZero₃ e.ch) := by
  obtain ⟨fin, fix, N, ⟨L, fL, gL, rfl⟩, kill⟩ := a
  exact (hMon c.F c.F c.M L X e x le_rfl c.sol.1 ⟨c.sol.1, fun g hg h hh => by
    obtain ⟨-, -, nm, -⟩ := c.sol
    exact nm.conj_mem ⟨h, Gal_anti c.sol.1 hh⟩ hh ⟨g, hg⟩⟩ fL kill fix).1
theorem ev_at (hMon : MonomialRepresentationOfCocycle) (hExU : ExU) (hMtE : MtE) (c : Cfg) {X : Type} [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X)
    (a : c.sys.Adm e) (x : X) (Y : CF c.F) (m : MatchesAlmostEverywhere₂ {Y} (subgroupExtendByZero₃ e.ch)) (w : PrimeWithFrobenius c.F) (gd : c.sys.Good e w) :
    IsEigenvalueMultiset (satI {Y} w.v) e.ch w.g := by
  have cf := chf hMon c e a x
  refine (hMtE c.F).2.2.2 {Y} e.ch cf |>.1 w (hExU c.F {Y} _ w.P w.hP cf m fun g hg => ?_).2
  have g1 : g ∈ Gal c.F := hg.2
  have e1 : subgroupExtendByZero₃ e.ch g = e.ch ⟨g, g1⟩ := dif_pos g1
  have e2 : subgroupExtendByZero₃ e.ch 1 = e.ch 1 := dif_pos (one_mem _)
  rw [e1, e2]
  exact cocycle_character_eq_one_of_trivial e fun x => gd.2 ⟨g, g1⟩ hg.1 x
theorem key (hRt : RtG) (hE : Eig) (hMon : MonomialRepresentationOfCocycle) (hExU : ExU) (hKap : Kap) (hUp : Up) (hMtE : MtE) (hTw : TwF) (n : ℕ)
    (H : ∀ c : Cfg, c.F.relfinrank c.M ≤ n → c.sys.Ax ∧ TransitivePowerMatching c) (c : Cfg) (hc : c.F.relfinrank c.M ≤ n) {X : Type}
    [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X) (ok : c.sys.Ok e) (tr : Trs X c.sys.η.ker) (L : Fld)
    (fL : FiniteDimensional ℚ L) (gal : GalOver c.F L) (ML : c.M ≤ L) (kill : e.Kill (RelativeGaloisSubgroup c.F L)) (S : Finset (AutomorphicTensorProduct.Pl c.F))
    (hS : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∉ S → Ine P ⊓ Gal c.F ≤ Gal L) (y : CF c.F) (dn : c.sys.Dn y e.ch) (w w₀ : PrimeWithFrobenius c.F)
    (vw : w.v ∉ S) (vw₀ : w₀.v ∉ S) (gw : c.sys.Good e w) (gw₀ : c.sys.Good e w₀) (sw : SphI {y} w.v) (sw₀ : SphI {y} w₀.v) :
    ∃ j : ℕ, IsEigenvalueMultiset ((satI {y} w.v).map (((c.sys.η w.g : ℂˣ) : ℂ) ^ j * ·)) e.ch w.g ∧
      IsEigenvalueMultiset ((satI {y} w₀.v).map (((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j * ·)) e.ch w₀.g := by
  have finX : Finite X := ok.1.1
  obtain ⟨x₁⟩ := ok.2.1.1
  obtain ⟨K, fK, hFK, hKM, hK⟩ := stab_field c.sol.1 x₁ ok.1.2.1
  have nK : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨ζ, z1, z2⟩ := prim_root c.pp (Nat.card X)
  let z : AutomorphicTensorProduct.Pl c.F → ℂˣ := fun v => if v ∈ S then ζ else 1
  have zf : ∀ v ∈ S ∪ {w.v, w₀.v}, IsOfFinOrder (z v) := fun v _ => by
    by_cases h : v ∈ S
    · simp only [z, if_pos h]; exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos c.pp.pos _, z1⟩
    · simp [z, if_neg h]
  obtain ⟨F', κ, sol', ker, dis, val⟩ := hKap c.F L _ z fL gal zf
  have nF' : NumberField F' := { to_finiteDimensional := sol'.2.1 }
  have fr : ∀ u : PrimeWithFrobenius c.F, u.v ∈ S ∪ {w.v, w₀.v} → u.v ∉ S → (u.g : G) ∈ Gal F' := fun u m nm => (ker _).2 (by
    rw [val u.P u.hP m u.g u.mem, u.dg]; simp [z, nm])
  have m1 := fr w (by simp) vw
  have m0 := fr w₀ (by simp) vw₀
  have val' : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∈ S → ∀ g : Gal c.F, (g : G) ∈ WW c.F P → κ g = ζ ^ (-deg c.F P g) := fun P hP m g hg => by
    rw [val P hP (Finset.mem_union_left _ m) g hg]
    have t : z (PolarisedDeformation.pt c.F P hP).v = ζ := if_pos m
    rw [t]
  obtain ⟨c', h', eF, ep, hr, eη, eA, hU⟩ := hUp c F' L sol'.1 sol' fL gal ML dis
  subst eF
  obtain ⟨ax', t10⟩ := H c' (hr.trans hc)
  have nK' : NumberField (K ⊔ c'.F : Fld) := { to_finiteDimensional := inferInstance }
  have tc : IsTotallyComplex (K ⊔ c'.F : Fld) := isTotallyComplex_mono le_sup_right ((hTw.2.2.2.2.2.1 c'.F).2.2 c'.tc)
  obtain ⟨φ₀, ⟨N₀, fN₀, hN₀⟩, hφ₀⟩ := root_char hRt hMtE e x₁ hFK hK fL kill S hS κ ker c.pp tc ζ z1 z2 val'
  obtain ⟨L', fL', gL', lL'⟩ := close_lvl (F := c'.F) (N := N₀ ⊔ c'.M)
  let _ := MulAction.compHom X (inc h')
  obtain ⟨ok', tr', hy⟩ := hU X e kill ok tr
  have sm : ∀ h : MulAction.stabilizer (Gal c'.F) x₁, (h.1 : G) ∈ Gal (K ⊔ c'.F) := fun h => by
    rw [gal_sup]; exact ⟨(hK (inc h' h.1)).2 h.2, h.1.2⟩
  let μ : MulAction.stabilizer (Gal c'.F) x₁ →* ℂˣ := φ₀.comp (MonoidHom.mk' (fun h => ⟨h.1, sm h⟩) (fun _ _ => rfl))
  have hμ : ∀ h, μ h ^ c'.sys.p = (e.comp (inc h')).1 h x₁ := fun h => by
    show φ₀ _ ^ c'.p = _
    rw [ep]; exact hφ₀ _ (Gal_anti h' h.1.2) h.2
  have hk : ∀ n ∈ RelativeGaloisSubgroup c'.F L', ∃ hn : n ∈ MulAction.stabilizer (Gal c'.F) x₁, μ ⟨n, hn⟩ = 1 := fun n hn => by
    have nM : (n : G) ∈ Gal c'.M := Gal_anti (le_sup_right.trans lL') hn
    have nN : (n : G) ∈ Gal N₀ := Gal_anti (le_sup_left.trans lL') hn
    exact ⟨ok'.1.2.1 n nM x₁, hN₀ _ nN⟩
  obtain ⟨φ, adm, okp, ech⟩ := exists_cocycle_pow_character_eq c'.sys hE ax'.base (e.comp (inc h')) ok' x₁ μ hμ _ ⟨L', fL', gL', rfl⟩ hk
  have ech' : (φ ^ c'.p).ch = (e.comp (inc h')).ch := ech
  obtain ⟨Y, dY, mY⟩ := t10 X φ adm okp tr'
  rw [ech'] at dY mY
  obtain ⟨y₁, d₁, s₁⟩ := hy y dn
  obtain ⟨j, hj⟩ := ax'.uq X (e.comp (inc h')) ok' y₁ Y d₁ dY
  have fin : ∀ u : PrimeWithFrobenius c.F, (u.g : G) ∈ Gal c'.F → c.sys.Good e u → SphI {y} u.v →
      IsEigenvalueMultiset ((satI {y} u.v).map (((c.sys.η u.g : ℂˣ) : ℂ) ^ j * ·)) e.ch u.g := fun u m gd sp => by
    obtain ⟨u', eP, eg, eu, ef⟩ := exists_place_above_degree_one h' u m
    have mi : ∀ g ∈ c'.sys.In u', inc h' g ∈ c.sys.In u := fun g hg => by
      show (g : G) ∈ Ine u.P
      rw [← eP]; exact hg
    have gd' : c'.sys.Good (e.comp (inc h')) u' := by
      refine ⟨fun g hg => ?_, fun g hg x => gd.2 _ (mi g hg) x⟩
      rw [eA]; exact gd.1 (mi g hg)
    have ev := ev_at hMon hExU hMtE c' _ ok'.1 x₁ Y mY u' gd'
    have s2 := s₁ u'.v (eu.symm ▸ sp)
    have s3 : satI {Y} u'.v = (satI {y} u.v).map (((c.sys.η u.g : ℂˣ) : ℂ) ^ j * ·) := by
      have t := hj u' gd'
      change satI {Y} u'.v = (satI {y₁} u'.v).map (((c'.sys.η u'.g : ℂˣ) : ℂ) ^ j * ·) at t
      rw [t, s2, eu, ef, eη]
      simp [MonoidHom.comp_apply, eg]
      rfl
    intro i
    have t := ev i
    rw [s3] at t
    refine t.trans ?_
    show e.ch (inc h' (u'.g ^ i)) = _
    rw [map_pow, eg]
  exact ⟨j, fin w m1 gw sw, fin w₀ m0 gw₀ sw₀⟩
end SO.CocycleCharacterValues
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MtE MonomialRepresentationOfCocycle Kap)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
noncomputable section
namespace SO
theorem m9 (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) : M9 := M9.m9_aux hR hE hM
theorem m10 (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) (hK : Kap) (hU : Up) : TransitivePowerMatchingStep := M9.transitivePowerMatchingStep_of hR hE hM hK hU
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.CocycleCharacterValues
end AdmissibleClasses.P.SO.CocycleCharacterValues
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (RtG Eig MonomialRepresentationOfCocycle ExU Kap MtE Trs RelativeGaloisSubgroup PrimeWithFrobenius IsEigenvalueMultiset)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.PointCocycles hiding chf key ev_at in
open _root_.AdmissibleClasses.P.SO.CocycleCharacterValues in
theorem m11 (hRt : RtG) (hE : Eig) (hMon : MonomialRepresentationOfCocycle) (hExU : ExU) (hKap : Kap) (hUp : Up) (hMtE : MtE) (hTw : TwF) (hRef : Ref) :
    CocycleMatchingStep := by
  intro n H c hc X _ e ok
  obtain ⟨ax, t10, ind⟩ := H c hc
  by_cases tr : Trs X c.sys.η.ker
  swap
  · obtain ⟨y, -, m⟩ := ind X e ok tr
    exact ⟨y, m⟩
  obtain ⟨y, dn⟩ := ax.ex X e ok
  have finX : Finite X := ok.1.1
  obtain ⟨x₁⟩ := ok.2.1.1
  obtain ⟨-, -, N, ⟨L₀, f₀, g₀, rfl⟩, kill₀⟩ := ok.1
  obtain ⟨L, fL, gal, lL⟩ := close_lvl (F := c.F) (N := L₀ ⊔ c.M)
  have nL : NumberField L := { to_finiteDimensional := fL }
  have ML : c.M ≤ L := le_sup_right.trans lL
  have kill : e.Kill (RelativeGaloisSubgroup c.F L) := fun g hg => kill₀ g (Gal_anti (le_sup_left.trans lL) hg)
  have f1 := CMBaseChange.f1 c.F L gal
  have fin := Filter.eventually_cofinite.1 f1.2.2.1
  let S : Finset (AutomorphicTensorProduct.Pl c.F) := fin.toFinset
  have hS : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∉ S → Ine P ⊓ Gal c.F ≤ Gal L := fun P hP h => (f1.2.1 P hP).1 (by
    by_contra q
    exact h (fin.mem_toFinset.2 q))
  obtain ⟨R1, R2, R3⟩ := hRef c X e ok
  obtain ⟨w₀, vw₀, -, gw₀, ηw₀, cw₀⟩ := R3 tr L S fL gal
  obtain ⟨B, hB⟩ := (hMtE c.F).2.2.1 S
  have good : ∀ u : PrimeWithFrobenius c.F, u.v ∉ S → c.sys.Good e u := fun u h => by
    have m : ∀ g ∈ c.sys.In u, (g : G) ∈ Gal L := fun g hg => hS u.P u.hP h ⟨hg, g.2⟩
    exact ⟨fun g hg => Gal_anti ML (m g hg), fun g hg => kill g (m g hg)⟩
  have K := fun u vu => key hRt hE hMon hExU hKap hUp hMtE hTw n (fun c hc => ⟨(H c hc).1, (H c hc).2.1⟩) c hc e ok tr L fL gal ML kill S hS y dn
    u w₀ vu vw₀ (good u vu) gw₀ (R1 y u dn (good u vu)).1 (R1 y w₀ dn gw₀).1
  have cf := chf hMon c e ok.1 x₁
  have MT := fun (y' : CF c.F) (u : c.sys.Dn y' e.ch) => ((hMtE c.F).2.2.2 {y'} e.ch cf).2.1 (fun π h => by
    rw [Multiset.mem_singleton] at h; rw [h]; exact u.1)
  by_cases hj : ∃ j : ℕ, IsEigenvalueMultiset ((satI {y} w₀.v).map (((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j * ·)) e.ch w₀.g
  · obtain ⟨j₀, e₀⟩ := hj
    obtain ⟨(y' : CF c.F), d', s'⟩ := R2 y j₀ dn
    refine ⟨y', MT y' d' ⟨B, fun u o => ?_⟩⟩
    have vu := hB u.P u.hP o
    obtain ⟨j, e1, e2⟩ := K u vu
    have hp := ax.base.2.1
    have pe : ∀ g, c.sys.η g ^ c.p = 1 := fun g => by
      have t := congrArg (fun f => f g) hp
      have t' : c.sys.η g ^ c.sys.p = 1 := by simpa using t
      exact t'
    have eq := eta_eq c.pp (pe w₀.g) ηw₀ cw₀ e₀ e2 (pe u.g)
    have s1 : satI {y'} u.v = (satI {y} u.v).map (((c.sys.η u.g : ℂˣ) : ℂ) ^ j * ·) := by
      rw [← eq]; exact s' u (good u vu)
    rw [s1]; exact e1
  · refine ⟨y, MT y dn ⟨B, fun u o => ?_⟩⟩
    obtain ⟨j, e1, e2⟩ := K u (hB u.P u.hP o)
    exact (hj ⟨j, e2⟩).elim
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (RelativeGaloisSubgroup HasFiniteLevel₅ PrimeCyclicTowerLe Coc Fix Trs MonomialRepresentationOfCocycle MtA MatchesAlmostEverywhere₂ chO Chf)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.ArtinCharacterKernel
export _root_.SolubleTowers.InductionConfiguration (stab_le)
end AdmissibleClasses.P.SO.ArtinCharacterKernel
namespace AdmissibleClasses.P.SO.TwN
export _root_.SolubleTowers.PrimeCyclicTowerLe (step)
end AdmissibleClasses.P.SO.TwN
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.ArtinCharacterKernel
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
section
variable (c : Cfg)
theorem kerη (g : Gal c.F) : c.sys.η g = 1 ↔ (g : G) ∈ Gal c.F₁ := c.C.eta.choose_spec.1 g
theorem isArtin_eta : AutomorphicRepresentationsGL.IsArt c.sys.η c.η := c.C.eta.choose_spec.2
theorem ker_eq : c.sys.η.ker = RelativeGaloisSubgroup c.F c.F₁ := by
  ext g
  rw [MonoidHom.mem_ker, kerη]
  rfl
theorem flη : HasFiniteLevel₅ c.sys.η := ⟨c.F₁, inferInstance, fun g h => (kerη c g).2 h⟩
theorem normal₁ : (RelativeGaloisSubgroup c.F c.F₁).Normal := by
  rw [← ker_eq]; exact MonoidHom.normal_ker _
theorem gal_over : GalOver c.F c.M := by
  obtain ⟨le, -, hn, -⟩ := c.sol
  refine ⟨le, fun g hg h hh => ?_⟩
  have : (⟨h, IntermediateField.fixingSubgroup_le le hh⟩ : Gal c.F) ∈ (Gal c.M).subgroupOf (Gal c.F) := hh
  exact hn.conj_mem _ this ⟨g, hg⟩
theorem finite_gal_quotient : Finite (Gal c.F ⧸ RelativeGaloisSubgroup c.F c.F₁) := by
  obtain ⟨ξ, hξ, -⟩ := c.C.hom
  have : NeZero c.p := ⟨c.pp.ne_zero⟩
  have e : RelativeGaloisSubgroup c.F c.F₁ = ξ.ker := by
    ext g
    rw [MonoidHom.mem_ker, hξ]
    rfl
  rw [e]
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective ξ)
theorem rank_lt : c.F₁.relfinrank c.M < c.F.relfinrank c.M := by
  have e := IntermediateField.relfinrank_mul_relfinrank c.C.le c.le
  have p : c.F.relfinrank c.M ≠ 0 := fun h => by
    have d := IntermediateField.relfinrank_dvd_of_le_left (C := c.M) (bot_le : (⊥ : Fld) ≤ c.F)
    rw [h, zero_dvd_iff, IntermediateField.relfinrank_bot_left] at d
    exact Module.finrank_pos.ne' d
  have o : c.F.relfinrank c.F₁ ≠ 1 := fun h => by
    have l : c.F₁ ≤ c.F := IntermediateField.relfinrank_eq_one_iff.1 h
    obtain ⟨ξ, hξ, h1⟩ := c.C.hom
    have : Fact (1 < c.p) := ⟨c.pp.one_lt⟩
    have m : ξ ⟨c.s, c.C.mem⟩ = 1 := (hξ _).2 (IntermediateField.fixingSubgroup_le l c.C.mem)
    rw [h1] at m
    exact one_ne_zero (Multiplicative.ofAdd.injective m)
  have z : c.F.relfinrank c.F₁ ≠ 0 := fun h => p (by rw [← e, h, zero_mul])
  have t : 2 ≤ c.F.relfinrank c.F₁ := by omega
  have q : 0 < c.F₁.relfinrank c.M := Nat.pos_of_ne_zero fun h => p (by rw [← e, h, mul_zero])
  calc c.F₁.relfinrank c.M < 2 * c.F₁.relfinrank c.M := by omega
    _ ≤ c.F.relfinrank c.F₁ * c.F₁.relfinrank c.M := Nat.mul_le_mul_right _ t
    _ = _ := e
theorem tc₁ : IsAdmissibleTotallyComplex c.F₁ := totallyComplex_of_prime_cyclic c.C c.pp c.tc
theorem sol₁ (hT : TwF) : SolStep c.F₁ c.M := by
  have := (hT.2.2.2.1 c.F c.M c.F₁ inferInstance c.C.le c.sol).1
  rwa [sup_eq_left.2 c.le] at this
theorem adm (hT : TwF) : Adm c.F := ((hT.2.2.2.2.2.1 c.F).2.1) (Or.inr c.tc)
variable {c} {X : Type} [MulAction (Gal c.F) X] {e : Coc (Gal c.F) X}
theorem finite_fixed_transitive_of_admissibleCocycle (he : c.sys.Ok e) : Finite X ∧ Fix X (RelativeGaloisSubgroup c.F c.M) ∧ (∃ L : Fld, FiniteDimensional ℚ L ∧ e.Kill (RelativeGaloisSubgroup c.F L)) ∧
    Trs X (⊤ : Subgroup (Gal c.F)) ∧ e.Reg (RelativeGaloisSubgroup c.F c.M) := by
  obtain ⟨⟨f, x, N, ⟨L, hL, -, rfl⟩, k⟩, t, r⟩ := he
  exact ⟨f, x, ⟨L, hL, k⟩, t, r⟩
theorem stab (x : X) (hT : Trs X (⊤ : Subgroup (Gal c.F))) (hn : ¬ Trs X c.sys.η.ker) :
    MulAction.stabilizer (Gal c.F) x ≤ RelativeGaloisSubgroup c.F c.F₁ := by
  obtain ⟨ξ, hξ, -⟩ := c.C.hom
  rw [ker_eq] at hn
  exact stab_le c.pp ξ _ (fun g => hξ g) x hT hn
theorem match₁ (hM : MonomialRepresentationOfCocycle) (hT : TwF) (hA : MtA) {n : ℕ} (ih : SolubleInductionHypothesis n) (hc : c.F.relfinrank c.M ≤ n) [Finite X]
    {L : Fld} (hL : FiniteDimensional ℚ L) (hK : e.Kill (RelativeGaloisSubgroup c.F L)) (hf : Fix X (RelativeGaloisSubgroup c.F c.M)) (hR : e.Reg (RelativeGaloisSubgroup c.F c.M)) (x : X) :
    ∃ π : CF c.F₁, MatchesAlmostEverywhere₂ {π} (subgroupExtendByZero₃ (chO e (RelativeGaloisSubgroup c.F c.F₁) x)) ∧ Chf c.F₁ (subgroupExtendByZero₃ (chO e (RelativeGaloisSubgroup c.F c.F₁) x)) := by
  obtain ⟨-, m, ρ, fl, co, tr, irr⟩ := hM c.F c.F₁ c.M L X e x c.C.le c.le (gal_over c) hL hK hf
  obtain ⟨π, hπ⟩ := ih c.F₁ c.M (tc₁ c) (sol₁ c hT) ((rank_lt c).trans_le hc) m ρ fl (irr hR) co
  refine ⟨π, (hA c.F₁ {π} {π} _ _ hπ).1 fun g hg => (tr g hg).symm, m, ρ, fl, fun g => ?_⟩
  rw [← tr g g.2, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ g.2]
end
end SO.ArtinCharacterKernel
end
end
end AdmissibleClasses.P
