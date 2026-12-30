import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.UnramifiedField
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SphericalAtResidualPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.SL2Perfect
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.CharacteristicZeroLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.UnramifiedTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Finiteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.TeichmullerLift
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.HilbertNinety
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryLiftDeterminant
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoDeterminant
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open scoped commutatorElement
noncomputable section
namespace TotallyRealModularity.NebentypusAwayFromL
variable {l : ℕ} [Fact l.Prime]

lemma det_ne_zero_zmod (g : GL (Fin 2) (ZMod l)) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma tri_of {h : GL (Fin 2) (ZMod l)} {b : ZMod l} (b0 : b ≠ 0) (z : (h * Up 1 1 b * h⁻¹).val 1 0 = 0) :
    h.val 1 0 = 0 := by
  have e := congrArg (fun u => u.val 1 1) (inv_mul_cancel_right (h * Up 1 1 b) h)
  have e' := congrArg (fun u => u.val 1 0) (inv_mul_cancel_right (h * Up 1 1 b) h)
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, z] at e e'
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e e'
  by_contra c
  rw [mul_left_eq_self₀, or_iff_left c] at e'
  simp [e', c, b0] at e

lemma grp' (hl : 5 ≤ l) {p : ℕ} (c : l.Coprime p) (H : Subgroup (GL (Fin 2) (ZMod l)))
    (com : ∀ g ∈ H, ∀ h ∈ H, ∃ j, (g * h * g⁻¹ * h⁻¹) ^ p ^ j = 1)
    {b : ZMod l} (b0 : b ≠ 0) (hb : Up 1 1 b ∈ H) : ∀ h ∈ H, h.val 1 0 = 0 ∧ h.val 0 0 = h.val 1 1 := by
  have G1 := grp hl c (H ⊓ SLTwoPerfect.Sg l) (fun h m => SLTwoPerfect.mem_SL2Subgroup.1 m.2)
    (fun g m h m' => com g m.1 h m'.1) b0 ⟨hb, SLTwoPerfect.mem_SL2Subgroup.2 (by simp [Matrix.det_fin_two])⟩
  intro h m
  have km : h * Up 1 1 b * h⁻¹ ∈ H := mul_mem (mul_mem m hb) (inv_mem m)
  have z : h.val 1 0 = 0 := tri_of b0 (G1 _ (Subgroup.mem_inf.2 ⟨km, SLTwoPerfect.mem_SL2Subgroup.2 (by
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]; simp [Matrix.det_fin_two])⟩)).1
  refine ⟨z, ?_⟩
  have d := det_ne_zero_zmod h
  rw [Matrix.det_fin_two, z, mul_zero, sub_zero] at d
  have d1 := right_ne_zero_of_mul d
  obtain ⟨j, hj⟩ := com h m _ hb
  rw [upperTriangular_conj_scalarUnipotent z (y := h.val 0 0 * b * (h.val 1 1)⁻¹) (by field_simp), U_div] at hj
  have := sub_eq_zero.1 (eq_zero_of_unipotent_pow_eq_one c hj)
  field_simp at this
  exact this

variable {F : Fld} {P : Ideal Zb} {s : Rep 2 (ZMod l)}

lemma core' (hl : 5 ≤ l) (K : TameTaylorWilesSystems.Away l F P) (hs : IsOpenKernelHom (loc F P) s) {τ : G} (hτ : τ ∈ Ine P ⊓ Gal F) {b : ZMod l}
    (b0 : b ≠ 0) (hb : s τ = Up 1 1 b) : ∀ g ∈ loc F P,
      (s g).val 1 0 = 0 ∧ eb l g * (s g).val 1 1 = (s g).val 0 0 := by
  have := K.2.1
  have := K.1
  classical
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨h, N, fN, hN⟩ := id hs
  have rel : ∀ g ∈ loc F P, ∀ a : ℕ, (∀ x : Zb, g • x - x ^ a ∈ P) → ∀ σ ∈ Ine P ⊓ Gal F,
      ∃ j, (s g * s σ * (s g)⁻¹ * (s σ ^ a)⁻¹) ^ p ^ j = 1 := fun g hg a ha σ hσ => by
    obtain ⟨j, hj⟩ := (tm p P N hp K.2.1 hpP fN).1 g a hg.1 ha σ hσ.1
    have m0 := ile hσ
    have m1 := mul_mem (mul_mem hg m0) (inv_mem hg)
    have m2 := inv_mem (pow_mem m0 a)
    have := hN _ ⟨pow_mem (mul_mem m1 m2) _, hj⟩
    rw [h.pow (mul_mem m1 m2), h _ m1 _ m2, AutomorphyLiftingStatement.IsHom.inv h (pow_mem m0 a), h.pow m0,
      h _ (mul_mem hg m0) _ (inv_mem hg), h _ hg _ m0, AutomorphyLiftingStatement.IsHom.inv h hg] at this
    exact ⟨j, this⟩
  let H : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := s '' (Ine P ⊓ Gal F : Subgroup G)
      mul_mem' := by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, mul_mem x y, h _ (ile x) _ (ile y)⟩
      one_mem' := ⟨1, one_mem _, AutomorphyLiftingStatement.IsHom.one h⟩
      inv_mem' := by rintro _ ⟨a, x, rfl⟩; exact ⟨_, inv_mem x, AutomorphyLiftingStatement.IsHom.inv h (ile x)⟩ }
  have c := cop_l K.2.2 hp hpP
  have G1 := grp' hl c H
    (by rintro _ ⟨a, x, rfl⟩ _ ⟨b, y, rfl⟩
        simpa using rel a (ile x) 1 (fun z => by simpa using x.1 z) b y) b0 ⟨τ, hτ, hb⟩
  have tri : ∀ g ∈ loc F P, (s g).val 1 0 = 0 := fun g hg => by
    have := (G1 _ ⟨_, cI hg hτ, rfl⟩).1
    rw [h _ (mul_mem hg (ile hτ)) _ (inv_mem hg), h _ hg _ (ile hτ), AutomorphyLiftingStatement.IsHom.inv h hg, hb] at this
    exact tri_of b0 this
  have dd : ∀ g ∈ loc F P, (s g).val 0 0 * (s g).val 1 1 ≠ 0 := fun g hg => by
    have := det_ne_zero_zmod (s g)
    rwa [Matrix.det_fin_two, tri g hg, mul_zero, sub_zero] at this
  have n0 : ∀ g ∈ loc F P, (s g).val 0 0 ≠ 0 := fun g hg => left_ne_zero_of_mul (dd g hg)
  have n1 : ∀ g ∈ loc F P, (s g).val 1 1 ≠ 0 := fun g hg => right_ne_zero_of_mul (dd g hg)
  have m0 : IsHom (loc F P) fun g => (s g).val 0 0 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri y hy]
  have m1 : IsHom (loc F P) fun g => (s g).val 1 1 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri x hx]
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have f1 := B.frob_loc K.1 K.2.1 hφ
  let f : G → (ZMod l)ˣ := fun g => if z : g ∈ loc F P then Units.mk0 _ (n0 g z) else 1
  let f' : G → (ZMod l)ˣ := fun g => if z : g ∈ loc F P then modCyclotomicCharacter l g * Units.mk0 _ (n1 g z) else 1
  have fc := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have e := det_eq K.1 K.2.1 hφ (f := f) (f' := f')
    (fun x hx y hy => Units.ext (by simp [f, hx, hy, mul_mem hx hy, m0 x hx y hy]))
    (fun x hx y hy => Units.ext (by
      simp [f', hx, hy, mul_mem hx hy, m1 x hx y hy]; ring))
    ⟨N, fN, fun g a b => Units.ext (by simp [f, a, hN g ⟨a, b⟩])⟩
    ⟨N ⊔ cyc l, fd_sup fN fc, fun g a b => Units.ext (by
      have b' := mem_Gal_sup.1 b
      have := SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc (l := l) b'.2
      simp only [f', a, dif_pos]
      simp [hN g ⟨a, b'.1⟩, ← SLTwoPerfect.eb_eq_modCyclotomicCharacter, this])⟩ (Units.ext ?_)
    (fun σ a => Units.ext (by
      have a' := ile a
      simp only [f, f', a', dif_pos]
      simp [← SLTwoPerfect.eb_eq_modCyclotomicCharacter, eb_eq_one_of_Away_of_mem_Ine K a, (G1 _ ⟨σ, a, rfl⟩).2]))
  · intro g hg
    have := congrArg Units.val (e g hg)
    simp only [f, f', hg, dif_pos] at this
    simpa [← SLTwoPerfect.eb_eq_modCyclotomicCharacter] using ⟨tri g hg, this.symm⟩
  · obtain ⟨j, hj⟩ := rel φ f1 _ hφ.2 τ hτ
    have a1 := n1 φ f1
    rw [hb, upperTriangular_conj_scalarUnipotent (tri φ f1) (y := (s φ).val 0 0 * b * ((s φ).val 1 1)⁻¹) (by field_simp), U_pow, U_div] at hj
    have e1 := eq_zero_of_unipotent_pow_eq_one c hj
    have e3 : eb l φ = (GaloisComparison.qq F P : ZMod l) := by rw [eb_eq_toZMod_epsH, WeilDeligneTheory.padicCyclotomicCharacter_frobenius₂ K.2.2 hφ]; simp
    simp only [f, f', f1, dif_pos]
    simp only [Units.val_mk0, Units.val_mul, ← SLTwoPerfect.eb_eq_modCyclotomicCharacter, e3, GaloisComparison.qq]
    field_simp at e1
    exact mul_left_cancel₀ b0 (by linear_combination e1)

theorem nebentypusInertiaDichotomy_proof : SerreNebentypus.T.NebentypusInertiaDichotomy := by
  intro l _ F P s hl K hs
  classical
  by_cases c : ∀ g ∈ Ine P ⊓ Gal F, ¬ l ∣ orderOf (s g)
  · refine .inl ⟨∏ x : GL (Fin 2) (ZMod l) with ¬ l ∣ orderOf x, orderOf x, ?_, fun g hg => ?_⟩
    · rw [(Fact.out : l.Prime).prime.dvd_finsetProd_iff]; simp
    · exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (by simpa using c g hg))
  push Not at c
  obtain ⟨g, hg, n, hn⟩ := c
  have o0 := (orderOf_pos (s g)).ne'
  have n0 : n ≠ 0 := by rintro rfl; simp at hn; exact o0 (by simpa using hn)
  obtain ⟨X, b, b0, hb⟩ := unip (u := s g ^ n) (by rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one])
    (pow_ne_one_of_lt_orderOf n0 (by rw [hn]; nlinarith [Nat.pos_of_ne_zero n0]))
  rw [← hs.1.pow (ile hg)] at hb
  have e := core' (s := cj X s) hl K ⟨fun x hx y hy => by simp [cj, hs.1 x hx y hy, mul_assoc],
    hs.2.imp fun _ h => ⟨h.1, fun g hg => by simp [cj, h.2 g hg]⟩⟩ (pow_mem hg n) b0 hb
  exact .inr ⟨X, e, _, pow_mem hg n, by rw [hb]; simp, by rw [hb]; simpa using b0⟩

theorem fw : SerreNebentypus.T.NebentypusFieldStatement := by
  intro l _ w F r hl tr un nb res
  obtain ⟨hw, N, fN, hN⟩ := nb.tch.fz
  have fF := tr.1
  let wK : Gal F →* ℤ_[l]ˣ := MonoidHom.mk' (fun g => w g) fun a b => hw a a.2 b b.2
  let rK : Gal F →* GL (Fin 2) (ZMod l) := MonoidHom.mk' (fun g => r g) fun a b => res.fz.1 a a.2 b b.2
  let H : Subgroup G := wK.ker.map (Gal F).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal F ∧ w g = 1 := fun g => ⟨by
    rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩⟩
  have fS := fd_sup fF fN
  obtain ⟨F₀, f0, e0⟩ := SLTwoPerfect.fix (L := F ⊔ N) H fun g hg => by
    have := mem_Gal_sup.1 hg
    exact (mH g).2 ⟨this.1, hN g ⟨this.1, this.2⟩⟩
  have m0 : ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal F ∧ w g = 1 := fun g => by rw [e0, mH]
  have HF : Gal F₀ ≤ Gal F := fun g hg => ((m0 g).1 hg).1
  have ek : (Gal F₀).subgroupOf (Gal F) = wK.ker := by
    ext x; rw [Subgroup.mem_subgroupOf, m0]; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have com : ∀ x y : Gal F, ⁅x, y⁆ ∈ wK.ker := fun x y => by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have nm : ((Gal F₀).subgroupOf (Gal F)).Normal := ek ▸ wK.normal_ker
  have key : derivedSeries (Gal F) 1 ≤ (Gal F₀).subgroupOf (Gal F) := by
    rw [ek, derivedSeries_succ]
    exact Subgroup.commutator_le.2 fun a _ b _ => com a b
  refine ⟨F₀, ⟨SLTwoPerfect.gal_le HF, f0, nm, SLTwoPerfect.sol_of _ key⟩, SLTwoPerfect.tr_of f0 fun c cc => (m0 c).2
      ⟨SLTwoPerfect.cc_mem tr cc, nb.even c (SLTwoPerfect.cc_mem tr cc) cc⟩, fun P hP hl' g hg => (m0 g).2
      ⟨un P hP hl' hg, nb.unr P hP hl' g ⟨hg, un P hP hl' hg⟩⟩, fun g hg => ((m0 g).1 hg).2,
      ⟨fun a ha b hb => res.fz.1 a (HF ha) b (HF hb), ?_⟩, fun g hg => ?_, fun t ht => ?_⟩
  · obtain ⟨M, fM, hM⟩ := res.fz.2
    exact ⟨M, fM, fun g hg => hM g ⟨HF hg.1, hg.2⟩⟩
  · rw [res.det g (HF hg), SerreNebentypus.eZ, ((m0 g).1 hg).2]; simp
  · have le : SLTwoPerfect.Sg l ≤ wK.ker.map rK := (SLTwoPerfect.perf hl).trans (Subgroup.commutator_le.2 fun a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := res.full a (SLTwoPerfect.mem_SL2Subgroup.1 ha)
      obtain ⟨y, hy, rfl⟩ := res.full b (SLTwoPerfect.mem_SL2Subgroup.1 hb)
      exact ⟨_, com ⟨x, hx⟩ ⟨y, hy⟩, map_commutatorElement rK _ _⟩)
    obtain ⟨x, hx, rfl⟩ := le (SLTwoPerfect.mem_SL2Subgroup.2 ht)
    exact ⟨x, (m0 _).2 ⟨x.2, hx⟩, rfl⟩
end TotallyRealModularity.NebentypusAwayFromL
end
end
section

namespace TotallyRealModularity.SerreNebentypus
theorem nebentypusInertiaDichotomy_holds : T.NebentypusInertiaDichotomy := NebentypusAwayFromL.nebentypusInertiaDichotomy_proof
theorem locBOf : T.LocBOf := NebentypusAwayFromL.locBOf
theorem fw : T.NebentypusFieldStatement := NebentypusAwayFromL.fw
end TotallyRealModularity.SerreNebentypus
end
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusAutomorphicForms
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc
variable {F : Type} [Field F] [NumberField F]

theorem realCharacter_half_mul_neg_half (e : ℕ) (y : ℝˣ) : chR (1 + 1 + e) (1 / 2) y * chR e (-1 / 2) y = 1 := by
  have h0 : (y : ℝ) ≠ 0 := y.ne_zero
  have a0 : ((|(y : ℝ)| : ℝ) : ℂ) ≠ 0 := by simp [h0]
  have s2 : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
    rcases h0.lt_or_gt with p | p
    · simp [sign_neg p]
    · simp [sign_pos p]
  have c : ((|(y : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((|(y : ℝ)| : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ a0, show (1 / 2 : ℂ) + -1 / 2 = 0 by ring, Complex.cpow_zero]
  simp only [chR]
  have e2 : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ (1 + 1 + e) * ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ e = 1 := by
    rw [← pow_add, show 1 + 1 + e + e = 2 * (1 + e) by ring, pow_mul, s2, one_pow]
  linear_combination ((|(y : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((|(y : ℝ)| : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * e2 + c

theorem re_one {π : Cusp F (Fin 2)} (hW : QuaternionJacquetLanglands.IsWeightTwo π) {ω : Hecke F} (hω : π.IsCC ω) (w : RP F) (y : ℝˣ) :
    (ω.re w y : ℂ) = 1 := by
  have hp : HasRealParameter (jR w) π.1 {(.inr (1, 0), 0)} := (LocalHarmonicAnalysis.parR_iff π w _).2 (hW.2 w).symm
  obtain ⟨β, a, ε, a0, -, ha, hM⟩ := hp
  obtain ⟨i, hi⟩ : ∃ i, β.blk 0 = i := ⟨_, rfl⟩
  have ai : a i = (.inr (1, 0), 0) := by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [← ha] at this
    simpa using this
  have c2 : Fintype.card (β.B i) = 2 := by
    rw [a0 i, ai]; rfl
  obtain ⟨x, z, h1, h2⟩ := AutomorphicRepresentationsGL.Loc.two c2
  have b1 : β.blk 1 = i := by
    have x0 : x.1 = 0 := by omega
    have z1 : z.1 = 1 := by omega
    rw [← z1]; exact z.2
  have s0 : realInducingCharacter β a ε 0 = chR (1 + 1 + ε i) (1 / 2) := by
    have : ∃ b, (0 : Fin 2) < b ∧ β.blk b = i := ⟨1, by decide, b1⟩
    rw [realInducingCharacter, hi, ai]
    dsimp only
    rw [if_pos this]
    congr 1
    simp
  have s1 : realInducingCharacter β a ε 1 = chR (ε i) (-1 / 2) := by
    have : ¬ ∃ b, (1 : Fin 2) < b ∧ β.blk b = i := by
      rintro ⟨b, hb, -⟩; omega
    rw [realInducingCharacter, b1, ai]
    dsimp only
    rw [if_neg this]
    congr 1
    simp; ring
  obtain ⟨p, q⟩ := BaseChangeAndInduction.ThetaCharacterExistence.ccn (χ := realInducingCharacter β a ε) (1 : ℝ →* ℂ) contDiffOn_const (fun y => by
      rw [Fin.prod_univ_two, s0, s1, realCharacter_half_mul_neg_half]; rfl) ((Units.coeHom ℂ).comp (ω.re w)) (fun φ hφ z g => by
      rw [jR_scalar_eq_scA_detA, ← AutomorphicRepresentationsGL.adelicScalar_comm, hω φ hφ, hecke_det_realInclusion]; rfl)
    ⟨_, Submodule.span_mono (fun _ h => h.1), AutomorphicRepresentationsGL.CM.isLieKModule_realStandardModule β a ε, hM⟩
  have pos : ∀ y : ℝˣ, 0 < (y : ℝ) → (ω.re w y : ℂ) = 1 := fun y h =>
    p (Real.log y) y (by rw [← Real.exp_eq_exp_ℝ, Real.exp_log h])
  rcases y.ne_zero.lt_or_gt with h | h
  · have e : y = -1 * -y := by simp
    rw [e, map_mul, Units.val_mul, pos (-y) (by simpa using h)]
    simpa using q
  · exact pos y h
theorem sc_fix {π : Cusp F (Fin 2)} (hW : QuaternionJacquetLanglands.IsWeightTwo π) {ψ : GA F (Fin 2) → ℂ} (hψ : ψ ∈ π.1) (w : RP F) (t : ℝˣ)
    (g : GA F (Fin 2)) : ψ (g * jR w (GT.diag t t)) = ψ g := by
  obtain ⟨ω, hω⟩ := π.exists_cc
  have d : (GT.diag t t : GL (Fin 2) ℝ) = GeneralLinearGroup.scalar (Fin 2) t := Units.ext (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [GT.diag, GeneralLinearGroup.scalar])
  rw [d, jR_scalar_eq_scA_detA, ← AutomorphicRepresentationsGL.adelicScalar_comm, hω ψ hψ, hecke_det_realInclusion, re_one hW hω w t, one_mul]
theorem up0 : SerreNebentypus.T.WeightTwoCasimirZeroFormExists := by
  intro F _ _ _ π hW
  have hU := hW.1
  obtain ⟨e, hE⟩ := GT.isoA F
  have hE' : RamanujanSelberg.IsAdelicModelComparison (n := 2) e := hE
  obtain ⟨ψ, hψ, h0, hk⟩ := RamanujanSelberg.upV F 2 π
  have hcb := GT.bdd F π hU ψ hψ h0
  obtain ⟨-, hjF, hjR, -, -⟩ := GT.isoB F e hE
  refine ⟨fun g => ψ (e g), ⟨GT.isoD GT.isoB GT.sanDom F e ψ hE hcb, ?_⟩, Up.lev_open hE hψ, ?_⟩
  · intro w hw
    obtain ⟨τ, rfl⟩ : ∃ τ, w = InfinitePlace.mk τ := ⟨w.embedding, (InfinitePlace.mk_embedding w).symm⟩
    have hI := (RamanujanSelberg.infE RamanujanSelberg.isoB F 2 e ψ τ _ hE').2 (RamanujanSelberg.fin_inf F 2 π ψ hψ τ)
    rw [Up.inf_wt π hW τ hw] at hI
    have h1 := hI.1 (ringEquivRealOfIsReal hw)
    refine ⟨h1.2.1, Up.casimir_eq_zero_of_infinitesimalCharacter _ h1, fun t g => ?_⟩
    show ψ (e (g * _)) = ψ (e g)
    rw [map_mul, hjR ⟨_, hw⟩]
    exact NebentypusAutomorphicForms.sc_fix hW hψ.1 ⟨_, hw⟩ t (e g)
  · intro v hs
    obtain ⟨-, hu, -, -, hK⟩ := GT.locF F v
    have hfix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, (fun g => ψ (e g)) (g * GT.jFin v k) = ψ (e g) := fun k hk' g => by
      show ψ (e (g * GT.jFin v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hk v hs k hk') (e g)
    refine ⟨fun k g => hfix _ ((hK _).2 ⟨k, rfl⟩) g, fun ϖ hϖ g => ?_⟩
    rw [← Up.hecke_eq ((hu ϖ).2.2 hϖ) hfix g]
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v
    obtain ⟨α, hα⟩ := hsph.1 hs
    have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v α hα ψ hψ (hk v hs) ϖ hϖ 1 (by norm_num) (e g)
    rw [hsat α hα, ← Up.esymm_one]
    have e1 : ∀ k, e (g * RamanujanSelberg.finitePlaceEmbedding v k) = e g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k := fun k => by
      rw [map_mul]; exact congrArg _ (hjF v k)
    simp only [RamanujanSelberg.hecke, e1]
    rw [h]
    have q1 : RamanujanSelberg.q v = (TotallyRealModularity.q v : ℝ) := rfl
    rw [q1]
    simp
end TotallyRealModularity.NebentypusAutomorphicForms
namespace TotallyRealModularity.NebentypusAutomorphicForms
section
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false
theorem ft0 : SerreNebentypus.T.FormTOf := by
  intro tr inf up tw F _ _ _ k _ σ π hW
  have hk : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  obtain ⟨p, hp, h⟩ := tr F k σ.symm
  obtain ⟨⟨⟨n, ρ⟩, hn, hu⟩, e, hi, hv⟩ := h ⟨⟨2, π⟩, two_pos, hW.1⟩
  have e' : n = 2 := e
  subst e'
  have hW2 : QuaternionJacquetLanglands.IsWeightTwo ρ := by
    refine (inf F ρ hu).2 fun τ => ?_
    have h1 := hi (τ.comp (σ : k →+* F))
    have h2 : (τ.comp (σ : k →+* F)).comp (σ.symm : F →+* k) = τ := by ext; simp
    rw [h2] at h1
    exact h1.trans (((inf k π hW.1).1 hW) _)
  obtain ⟨φ, h0, hl, hs⟩ := up F ρ hW2
  obtain ⟨ψ, h1, hk', hw⟩ := tw F φ h0
  have hlev := ModularityStatementComparison.keep_open hk' hl
  refine ⟨ψ, ⟨h1.1, fun w hw' => ⟨hw w hw', (h1.2 w hw').2.2⟩, fun v => ?_⟩, fun v u hiff hS => ?_⟩
  · simp only [ModularityStatementComparison.jFin_eq]
    exact hlev.preimage (ModularityStatementComparison.continuous_kk v)
  · have hpu : p u = v := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
      rw [hp, hiff]
      have : RingOfIntegers.mapRingHom (σ : k →+* F) (RingOfIntegers.mapRingHom (σ.symm : F →+* k) y) = y := by
        ext; simp
      rw [this]
    subst hpu
    have hq : q u = q (p u) := (goodModelTransport_holds k F σ _ u hiff).1
    obtain ⟨h2, h3⟩ := hs (p u) ((hv u).1.2 hS)
    have e2 : RamanujanSelberg.satR ρ (p u) = RamanujanSelberg.satR π u := (hv u).2.1 hS
    refine ⟨ModularityStatementComparison.keep_unr hk' h2, ?_⟩
    have h4 := ModularityStatementComparison.keep_hecke hk' h3
    rw [e2, ← hq] at h4
    exact h4
end
end TotallyRealModularity.NebentypusAutomorphicForms
end
end
section
open NumberField MeasureTheory Matrix Complex Set Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusAutomorphicForms
open AutomorphicRepresentationsGL hiding IsCusp
open TotallyRealModularity.SmoothingRotationAverages
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open GT (cv AdelicGLTwo₄ G2 M2 IsAdelicCuspFormGLTwo IsE jInf)
open SerreNebentypus (IsCasimirZeroCentralInvariant)
variable {K : Type} [Field K] [NumberField K] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} {e : GT.G K ≃ₜ* AdelicGLTwo₄ K}
theorem dg (t : ℝˣ) : (GT.diag t t : G2 ℝ) = GeneralLinearGroup.scalar (Fin 2) t := Units.ext (by
  ext a b; fin_cases a <;> fin_cases b <;> simp [GT.diag, GeneralLinearGroup.scalar])
theorem continuous_smoothing_of_casimirZero (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (hE : IsE e) (ta : IsArchimedeanTestFunction a) :
    Continuous (ps e ν a φ) := by
  have hC : IsAdelicCuspFormGLTwo (GT.RealPlaceSelbergFunctional.pb e φ) := GT.isoC GT.isoB K e φ hE h.1
  exact (RankinSelbergTheory.S1.isBoundedCuspidal_convolution ν (cuB hC) ⟨RankinSelbergTheory.S1.tcc ta, RankinSelbergTheory.S1.tcs ta⟩).cont.comp e.continuous
theorem casimir_smoothing_eq_zero₂ (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (hE : IsE e) (ta : IsArchimedeanTestFunction a) (w : RP K) (g) :
    GT.casimir (GT.lie (jInf w.1 (ringEquivRealOfIsReal w.2))) (ps e ν a φ) g = 0 := by
  have hj := (GT.isoB K e hE).2.2.1 w
  have hc : Continuous (GT.RealPlaceSelbergFunctional.pb e φ) := h.1.cont.comp e.symm.continuous
  have hs : RankinSelbergTheory.Sm (cv ν a (GT.RealPlaceSelbergFunctional.pb e φ)) := RankinSelbergTheory.S1.smooth_convolution_test ta hc
  obtain ⟨ι, _, c, X, Y, hA, hCas, -⟩ := GT.realCasimir_invariantTensor
  obtain ⟨sm, hl, -⟩ := h.2 w.1 w.2
  obtain ⟨s2, ev⟩ := GT.ConjugationInvariantBump₂.inheritsInvariantEigenvalues_cv (GT.ConjugationInvariantBump₂.plR w) ν hc ta hs ι c X Y 0 hA (GT.RealPlaceSelbergFunctional.contDiffTwoAlong_pullback hj sm) (fun g => by
    rw [← hCas, GT.RealPlaceSelbergFunctional.casimir_pullback (GT.RealPlaceSelbergFunctional.lie_pullback hj), hl]; simp)
  have := GT.RealPlaceSelbergFunctional.casimir_pullback (GT.RealPlaceSelbergFunctional.lie_pullback hj) (ps e ν a φ) (e g)
  rw [pb_ps_eq_cv_pb, hCas, ev, e.symm_apply_apply] at this
  simpa using this.symm
theorem sc_ps (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) (w : RP K) {φ : GT.G K → ℂ}
    (hs : ∀ (t : ℝˣ) g, φ (g * jw w (GT.diag t t)) = φ g) (t : ℝˣ) (g : GT.G K) :
    ps e ν a φ (g * jw w (GT.diag t t)) = ps e ν a φ g := by
  have c : ∀ y : AdelicGLTwo₄ K, e (jw w (GT.diag t t)) * y = y * e (jw w (GT.diag t t)) := fun y => by
    rw [map_jw_eq_jR hE, dg, AutomorphicRepresentationsGL.Loc.jR_scalar_eq_scA_detA, AutomorphicRepresentationsGL.adelicScalar_comm]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have m : e.symm (e (g * jw w (GT.diag t t)) * (x, 1)) = e.symm (e g * (x, 1)) * jw w (GT.diag t t) := by
    apply e.injective
    rw [e.apply_symm_apply, map_mul e (e.symm _), e.apply_symm_apply, map_mul, mul_assoc, c, mul_assoc]
  show a (rI x) * φ (e.symm (e (g * jw w (GT.diag t t)) * (x, 1))) = a (rI x) * φ (e.symm (e g * (x, 1)))
  rw [m, hs]
theorem isCasimirZeroCentralInvariant_ps (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (ta : IsArchimedeanTestFunction a)
    (hne : ps e ν a φ ≠ 0) : IsCasimirZeroCentralInvariant (ps e ν a φ) :=
  ⟨GT.isoD GT.isoB GT.sanDom K e _ hE (cb_cv_of_ne_zero ν (GT.isoC GT.isoB K e φ hE h.1) ta (ps_ne hne)),
    fun w hw => ⟨smooth_ps ν h.1.cont hE ta ⟨w, hw⟩, casimir_smoothing_eq_zero₂ ν h hE ta ⟨w, hw⟩, sc_ps hE ν ⟨w, hw⟩ (h.2 w hw).2.2⟩⟩
theorem even_weight_of_scalar_invariant {u : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant u) (w : RP K) (m : ℤ)
    (hw : ∀ (t : ℝ) g, u (g * jw w (RotationMatrix t)) = exp (m * t * I) * u g) : Even m := by
  obtain ⟨g₀, hg⟩ : ∃ g, u g ≠ 0 := Function.ne_iff.1 h.1.ne
  have c : (-1 : G2 ℝ) = GT.diag (-1 : ℝˣ) (-1 : ℝˣ) := Units.ext (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [GT.diag])
  have := hw Real.pi g₀
  rw [Rt_pi_eq_neg_one, c, (h.2 w.1 w.2).2.2] at this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (mul_right_cancel₀ hg ((one_mul _).trans this)).symm
  have pi : (Real.pi : ℂ) * I ≠ 0 := by simp
  have : (m : ℂ) = ((n + n : ℤ) : ℂ) := by
    apply mul_right_cancel₀ pi
    push_cast
    linear_combination hn
  exact ⟨n, by exact_mod_cast this⟩
theorem two_le_abs_weight_of_casimirZero [IsTotallyReal K] (hM : GT.Main) {u : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant u) (w : RP K) (m : ℤ)
    (hw : ∀ (t : ℝ) g, u (g * jw w (RotationMatrix t)) = exp (m * t * I) * u g) : 2 ≤ |m| := by
  obtain ⟨sm, hc, -⟩ := h.2 w.1 w.2
  rcases (hM K (Or.inl inferInstance)).2.2.1 u w.1 w.2 m 0 h.1 sm hw (fun g => by rw [hc, zero_mul]) with ⟨x, h1, h2⟩ | ⟨k, h1, h2, -⟩
  · have : x = 0 := by exact_mod_cast h2.symm
    linarith
  · exact h1.trans h2
theorem step [IsTotallyReal K] (hM : GT.Main) (hL : TotallyRealModularity.Low) (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν]
    {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (ta : IsArchimedeanTestFunction a) (hne : ps e ν a φ ≠ 0) (w : RP K) :
    ∃ a' : ArchimedeanMatrixAlgebra₂ K 2 → ℂ, IsArchimedeanTestFunction a' ∧ ps e ν a' φ ≠ 0 ∧ (∀ (t : ℝ) g, ps e ν a' φ (g * jw w (RotationMatrix t)) = exp (2 * t * I) * ps e ν a' φ g) ∧
      ∀ w', w ≠ w' → ∀ k s, (∀ g, ps e ν a φ (g * jw w' k) = s * ps e ν a φ g) →
        ∀ g, ps e ν a' φ (g * jw w' k) = s * ps e ν a' φ g := by
  have hφ := h.1.cont
  have hu := continuous_smoothing_of_casimirZero ν h hE ta
  obtain ⟨g₀, hg⟩ : ∃ g, ps e ν a φ g ≠ 0 := Function.ne_iff.1 hne
  obtain ⟨m, hm⟩ := four hE ν ta w hφ hu hg
  have hz (x : G2 ℝ) : Continuous fun θ => RotationMatrix θ * x := continuous_Rt.mul continuous_const
  set a₁ := av (ch m) (yy w fun θ => RotationMatrix θ * 1) a with ha₁
  have t₁ : IsArchimedeanTestFunction a₁ := tst_av_of_continuous ta (continuous_angleCharacter m) (continuous_yy₂ w (hz 1))
  have n₁ : ps e ν a₁ φ ≠ 0 := fun z => hm (congrFun z g₀)
  have C₁ := isCasimirZeroCentralInvariant_ps hE ν h t₁ n₁
  have u₁ := continuous_smoothing_of_casimirZero ν h hE t₁
  have w₁ := wt_same hE ν ta m w 1 hφ hu
  obtain ⟨sm, hc, -⟩ := C₁.2 w.1 w.2
  obtain ⟨g₁, hg₁⟩ : ∃ g, ps e ν a₁ φ g ≠ 0 := Function.ne_iff.1 n₁
  set f : G2 ℝ → ℂ := fun x => ps e ν a₁ φ (g₁ * jw w x) with hf
  have f0 : f ≠ 0 := fun z => hg₁ (by simpa [hf] using congrFun z 1)
  obtain ⟨x, y, hxy⟩ := hL f m (fun g => by
      obtain ⟨Φ, c1, c2⟩ := sm (g₁ * jw w g)
      exact ⟨Φ, c1, fun k => by simpa [hf, mul_assoc] using c2 k⟩) f0 (two_le_abs_weight_of_casimirZero hM C₁ w m w₁) (even_weight_of_scalar_invariant C₁ w m w₁)
    (fun θ g => by
      show ps e ν a₁ φ (g₁ * jw w (g * RotationMatrix θ)) = _ * ps e ν a₁ φ (g₁ * jw w g)
      rw [map_mul, ← mul_assoc]
      exact w₁ θ _) (fun g => by
      have := hc (g₁ * jw w g)
      simp only [GT.casimir, lie_pull (jw w) g₁, hf] at this ⊢
      exact this)
  set a₂ := av (ch 2) (yy w fun θ => RotationMatrix θ * y) a₁ with ha₂
  refine ⟨a₂, tst_av_of_continuous t₁ (continuous_angleCharacter 2) (continuous_yy₂ w (hz y)), fun z => hxy ?_, fun t g => ?_, fun w' hw k s hk g => ?_⟩
  · have := congrFun z (g₁ * jw w x)
    rw [smoothing_average_eq_integral hE ν t₁ (continuous_angleCharacter 2) w (hz y) hφ, integral_angleInterval_eq] at this
    refine Eq.trans (intervalIntegral.integral_congr fun θ _ => ?_) this
    simp [hf, ch, mul_assoc]
  · simpa using wt_same hE ν t₁ 2 w y hφ u₁ t g
  · exact weight_smoothing_average hE ν t₁ (continuous_angleCharacter 2) hw (hz y) hφ k s (weight_smoothing_average hE ν ta (continuous_angleCharacter m) hw (hz 1) hφ k s hk) g
theorem all [IsTotallyReal K] (hM : GT.Main) (hL : TotallyRealModularity.Low) (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν]
    {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (ta : IsArchimedeanTestFunction a) (hne : ps e ν a φ ≠ 0) (S : Finset (RP K)) :
    ∃ a' : ArchimedeanMatrixAlgebra₂ K 2 → ℂ, IsArchimedeanTestFunction a' ∧ ps e ν a' φ ≠ 0 ∧
      ∀ w ∈ S, ∀ (t : ℝ) g, ps e ν a' φ (g * jw w (RotationMatrix t)) = exp (2 * t * I) * ps e ν a' φ g := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a, ta, hne, by simp⟩
  | insert w S hw ih =>
    obtain ⟨a₁, t₁, n₁, h₁⟩ := ih
    obtain ⟨a₂, t₂, n₂, h₂, h₃⟩ := step hM hL hE ν h t₁ n₁ w
    refine ⟨a₂, t₂, n₂, fun w' hw' t g => ?_⟩
    rcases Finset.mem_insert.1 hw' with rfl | hS
    · exact h₂ t g
    · exact h₃ w' (fun e => hw (e ▸ hS)) _ _ (h₁ w' hS t) g
theorem tw0 : SerreNebentypus.T.ToWeightTwoOfLowering := fun hM hL F _ _ _ φ h => by
  obtain ⟨e, hE⟩ := GT.isoA F
  have h0 : GT.RealPlaceSelbergFunctional.pb e φ ≠ 0 := fun z => h.1.ne (funext fun g => by simpa [GT.RealPlaceSelbergFunctional.pb] using congrFun z (e g))
  obtain ⟨ν, a, hν, ta, hc, -⟩ := GT.bump F (GT.RealPlaceSelbergFunctional.pb e φ) (h.1.cont.comp e.symm.continuous) h0
  have := hν
  have hne : ps e ν a φ ≠ 0 := fun z => hc (funext fun g => by simpa [ps] using congrFun z (e.symm g))
  obtain ⟨a', t', n', hw⟩ := all hM hL hE ν h ta hne Finset.univ
  have C := isCasimirZeroCentralInvariant_ps hE ν h t' n'
  exact ⟨ps e ν a' φ, C, keep_ps hE ν t' h.1.cont, fun w hw' =>
    ⟨(C.2 w hw').1, hw ⟨w, hw'⟩ (Finset.mem_univ _), (C.2 w hw').2.1⟩⟩
end TotallyRealModularity.NebentypusAutomorphicForms
namespace TotallyRealModularity.SerreNebentypus
theorem upC : T.WeightTwoCasimirZeroFormExists := NebentypusAutomorphicForms.up0
theorem toWeightTwoOfLowering_holds₂ : T.ToWeightTwoOfLowering := NebentypusAutomorphicForms.tw0
theorem formTOf : T.FormTOf := NebentypusAutomorphicForms.ft0
end TotallyRealModularity.SerreNebentypus
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp UC incl)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und)
open BaseChangeAndInduction (ipI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.NebentypusDescent
open Pg TwoFieldGluing Bx
theorem sph_down {F L : Fld} [NumberField F] [IsTotallyReal F] [NumberField L] [IsTotallyReal L] (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (hA : CyclicBaseChange.Adj) (g : GalOver F L) {π : Cusp F (Fin 2)} {σ : Cusp L (Fin 2)} (uπ : π.Unitary) (uσ : σ.Unitary)
    (bc : WBC g.1 {cf π two_pos} {cf σ two_pos}) {P : Ideal Zb} (hP : P.IsMaximal) (hu : Ine P ⊓ Gal F ≤ Gal L)
    (hs : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 F) = P.under (𝓞 F) → Sph σ Q) : Sph π P := by
  letI := (incl g.1).toAlgebra
  let uL : UC L := ⟨⟨2, σ⟩, two_pos, uσ⟩
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 RamanujanSelberg.parU RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F L (fun _ => rfl) (.inl ‹_›) C uL
  have wa : IsWeakAutomorphicInduction g.1 {cf σ two_pos} (toI S) := weakInduction_of_satake_eq g.1 uL uS h1
  have us : ∀ {k : Fld} [NumberField k] (ρ : Cusp k (Fin 2)), ρ.Unitary → AutomorphicTensorProduct.Unit {cf ρ two_pos} := fun ρ u c hc => by
    rw [Multiset.mem_singleton.1 hc]; exact u
  have ip := hA F L g.1 {cf π two_pos} (toI S) {cf σ two_pos} {cf σ two_pos} (us π uπ) (unitary_toI₂ S) (us σ uσ) (us σ uσ) bc wa
  have one : ipI ({cf σ two_pos} : Isob L) {cf σ two_pos} = 1 := by simp [ipI]
  obtain ⟨a, ha, ca⟩ := PairingOfInductions.exists_count_eq_one_of_ipI_eq_one₂ (ip.trans one)
  have e : a = cf π two_pos := by
    by_contra ne
    rw [Multiset.count_singleton, if_neg ne] at ca
    omega
  obtain ⟨p, hp, ep⟩ := Multiset.mem_map.1 ha
  obtain ⟨v, hvP, hv⟩ : ∃ v : AutomorphicTensorProduct.Pl F, P.under (𝓞 F) = v.asIdeal ∧ v = (pt F P hP).v := ⟨_, rfl, rfl⟩
  have un : AutomorphicTensorProduct.UnrIn g.1 v := (CMBaseChange.unramifiedIn_iff_inertia_inf_le g g.1 P hP v hvP).2 hu
  have hw : ∀ w : RamanujanSelberg.Pl L, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.sph uL w := fun w hw => by
    refine ⟨(BaseChangeAndInduction.Q.ramification_inertia_unramified_place g.1 _).1 un w.asIdeal ⟨w.isPrime, RamanujanSelberg.CuspFormClausesFromReps.lo.1 hw⟩, ?_⟩
    have o : und g.1 w = v := (IsDedekindDomain.HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ g.1 w _).1 rfl)).symm.trans hw
    have ov : (WeilDeligneTheory.ptV L w).P.under (𝓞 L) = w.asIdeal := (WeilDeligneTheory.ptV L w).ov
    have eF : (WeilDeligneTheory.ptV L w).P.under (𝓞 F) = v.asIdeal := (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := g.1) ov).trans (by rw [o])
    obtain ⟨q, t⟩ := hs _ (WeilDeligneTheory.ptV L w).max (eF.trans hvP.symm)
    have : (pt L (WeilDeligneTheory.ptV L w).P q).v = w := IsDedekindDomain.HeightOneSpectrum.ext ov
    exact this ▸ t
  have sv := (h1 _ hw).1 p hp
  have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, π⟩ : Σ n : ℕ, Cusp F (Fin n)) := congrArg Subtype.val (ep.trans e)
  have ep' : p.1 = ⟨⟨2, π⟩, two_pos, uπ⟩ := Subtype.ext e0
  rw [ep'] at sv
  subst hv
  exact ⟨hP, sv⟩
variable {l : ℕ} [Fact l.Prime]
theorem weakBaseChange_of_same_galoisRep {F F₀ : Fld} [NumberField F] [IsTotallyReal F] [NumberField F₀] [IsTotallyReal F₀] (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (T : TrEq) (Tb : BaseChangeInductionTraces) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (h : F ≤ F₀) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} (rep : IsRep (Gal F) R)
    {π : Cusp F (Fin 2)} {π₀ : Cusp F₀ (Fin 2)} (u : π.Unitary) (u₀ : π₀.Unitary) {B B₀ : Finset ℕ}
    (hB : ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP))
    (hB₀ : ∀ P hP, Off B₀ P → Sph π₀ P ∧ UnramifiedWithFrobeniusCharpoly ι F₀ P R (hp2 π₀ P hP)) : WBC h {cf π two_pos} {cf π₀ two_pos} := by
  have H : RamanujanSelberg.TemperedSatakeParameter.H := ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre rep
  obtain ⟨A, uA, b⟩ := bw F F₀ h (.inl ‹_›) (.inl ‹_›) {cf π two_pos} (PairingOfInductions.unit_s u)
  obtain ⟨tA, ⟨B₁, sA⟩⟩ := (Tb F F₀ h _ A).1 b
  have e : ({cf π₀ two_pos} : Isob F₀) = A := by
    refine T F₀ _ _ (PairingOfInductions.unit_s u₀) uA (PrimeCyclicDescent.tempered_ae_of_unitary_totallyReal H C u₀) (tA (PrimeCyclicDescent.tempered_ae_of_unitary_totallyReal H C u)) ⟨B ∪ B₀ ∪ B₁, fun P hP o d => ?_⟩
    have oB : Off B P := fun p m => o p (by simp [m])
    have oB₀ : Off B₀ P := fun p m => o p (by simp [m])
    have oB₁ : Off B₁ P := fun p m => o p (by simp [m])
    have f := (hB P hP oB).2
    have f₀ := (hB₀ P hP oB₀).2
    have s : sI A P hP = sI ({cf π two_pos} : Isob F) P hP := sA P hP oB₁ d
    show (sI ({cf π₀ two_pos} : Isob F₀) P hP).sum = (sI A P hP).sum
    rw [s]
    have e₀ : sI ({cf π₀ two_pos} : Isob F₀) P hP = AutomorphicTensorProduct.sat (π₀.loc (pt F₀ P hP).v) := Bx.satI_singleton₂ _ _ _
    have e₁ : sI ({cf π two_pos} : Isob F) P hP = AutomorphicTensorProduct.sat (π.loc (pt F P hP).v) := Bx.satI_singleton₂ _ _ _
    rw [e₀, e₁, PrimeCyclicDescent.sum_eq_nt_of_degree_one ι h rQ.1 hP (PrimeCyclicDescent.unr_gen f.1) d fun φ x => f₀.2 φ x,
      PrimeCyclicDescent.sum_eq_nt_of_degree_one ι le_rfl rQ.1 hP (PrimeCyclicDescent.unr_gen f.1) (d.trans (Gal_anti h)) fun φ x => f.2 φ x]
  exact e ▸ b
end TotallyRealModularity.NebentypusDescent
namespace TotallyRealModularity.SerreNebentypus
open Pg
theorem descOf : T.DescOf := by
  rintro ⟨C₁, fm⟩ sh ⟨C₂, big⟩ gl cy C hA T Tb bw
  refine ⟨C₁ + C₂ + 5, ?_⟩
  intro l _ F F₀ _ ι R r tF hC ss t₀ u₀ rep un lp dual res det
  have := tF.2
  have := t₀.2
  have fF₀ := t₀.1
  have : NumberField F₀ := { to_finiteDimensional := fF₀ }
  have g : GalOver F F₀ := WeilDeligneTheory.SolStep.galOver ss
  have le := Gal_anti g.1
  have d₀ := dual_mono dual le
  obtain ⟨S, hS⟩ := un
  have tg : CrystallineLiftDatum F₀ R r := ⟨rep.mono le, ⟨S, fun P hP o x hx => hS P hP o x ⟨hx.1, le hx.2⟩⟩, det,
    fun P hP hl => box_up fF₀ g.1 (lp P hP hl).1, res, d₀⟩
  have pf : IsPotentiallyFlat F₀ r := sh l F₀ r (by omega) fF₀ u₀ res.fz res.det fun P hP hl => (lp P hP hl).2
  obtain ⟨π₀, w₀, sl, B₀, hB₀⟩ := fm l F₀ ι R r t₀ (by omega) u₀ tg pf
  have irr := (big l F₀ R r (by omega) res d₀).2
  obtain ⟨π, w, B, hB⟩ := PrimeCyclicDescent.sol_aux gl cy ι t₀ irr ⟨π₀, w₀.1, B₀, hB₀⟩ _ F rfl tF ss rep ⟨S, hS⟩
  have bc := NebentypusDescent.weakBaseChange_of_same_galoisRep C T Tb bw g.1 ι rep w.1 w₀.1.1 hB hB₀
  refine ⟨π, w, fun P hP hl => ?_, B, hB⟩
  refine NebentypusDescent.sph_down C hA g w.1 w₀.1.1 bc hP (fun x hx => u₀ P hP hl hx.1) fun Q hQ e => sl Q hQ ?_
  exact (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
end TotallyRealModularity.SerreNebentypus
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity.NebentypusCharacter
variable {l : ℕ} [Fact l.Prime] {k : Fld} {ρ : Rep 2 (Ql l)}

def eU (g : G) : (Ql l)ˣ := Units.mk0 (eps l g) (AutomorphicRepresentationsGL.eps_ne g)

def chi (hρ : IsHom (Gal k) ρ) : Gal k →* (Ql l)ˣ :=
  MonoidHom.mk' (fun g => Matrix.GeneralLinearGroup.det (ρ g.1) * (eU g.1)⁻¹) fun a b => by
    have e : (eU (a.1 * b.1) : (Ql l)ˣ) = eU a.1 * eU b.1 := Units.ext (LocalLiftingRing.B.eps_mul _ _)
    show Matrix.GeneralLinearGroup.det (ρ (a.1 * b.1)) * _ = _
    rw [hρ _ a.2 _ b.2, map_mul, Subgroup.coe_mul, e, mul_inv, mul_mul_mul_comm]

lemma chi_eq (hρ : IsHom (Gal k) ρ) (g : Gal k) : chi hρ g = 1 ↔ (ρ g.1).val.det = eps l g.1 := by
  show Matrix.GeneralLinearGroup.det (ρ g.1) * (eU g.1)⁻¹ = 1 ↔ _
  rw [mul_inv_eq_one, Units.ext_iff]
  rfl

lemma exists_finite_det_eq_cyclotomic_of_pow_eq (hρ : IsHom (Gal k) ρ) (hc : ContinuousOn (fun g => (ρ g).val) (Gal k)) {n : ℕ} (hn : 0 < n)
    (hd : ∀ g ∈ Gal k, (ρ g).val.det ^ n = eps l g ^ n) :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ ∀ g ∈ Gal k, g ∈ Gal L → (ρ g).val.det = eps l g := by
  let c : G → Ql l := fun g => (ρ g).val.det * (eps l g)⁻¹
  have hcc : ContinuousOn c (Gal k) :=
    ((continuous_id.matrix_det).comp_continuousOn hc).mul
      (LocalLiftingRing.B.eps_cont.inv₀ AutomorphicRepresentationsGL.eps_ne).continuousOn
  let S : Set (Ql l) := {x | x ^ n = 1 ∧ x ≠ 1}
  have fin : S.Finite := (Polynomial.nthRoots n (1 : Ql l)).toFinset.finite_toSet.subset fun x hx => by
    simpa [Polynomial.mem_nthRoots hn] using hx.1
  obtain ⟨U, hU, hU'⟩ := continuousOn_iff'.1 hcc _ fin.isClosed.isOpen_compl
  have r1 : ρ 1 = 1 := by
    have := hρ 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have h1 : (1 : G) ∈ U := by
    have : (1 : G) ∈ c ⁻¹' Sᶜ ∩ (Gal k : Set G) := ⟨fun z => z.2 (by simp [c, r1, LocalLiftingRing.B.eps_one]), one_mem _⟩
    rw [hU'] at this
    exact this.1
  obtain ⟨L, fL, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (hU.mem_nhds h1)
  refine ⟨L, (fL : FiniteDimensional ℚ L), fun g hk hg => ?_⟩
  have hm : g ∈ c ⁻¹' Sᶜ ∩ (Gal k : Set G) := by
    rw [hU']
    exact ⟨hL hg, hk⟩
  have hp : c g ^ n = 1 := by
    simp only [c, mul_pow, inv_pow, hd g hk]
    exact mul_inv_cancel₀ (pow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne g))
  have h2 : c g = 1 := by
    by_contra z
    exact hm.1 ⟨hp, z⟩
  exact (mul_inv_eq_one₀ (AutomorphicRepresentationsGL.eps_ne g)).1 h2

theorem det_fld (fk : FiniteDimensional ℚ k) (hρ : IsHom (Gal k) ρ) (hc : ContinuousOn (fun g => (ρ g).val) (Gal k))
    {n : ℕ} (hn : 0 < n) (hd : ∀ g ∈ Gal k, (ρ g).val.det ^ n = eps l g ^ n) :
    ∃ F₀ : Fld, SolStep k F₀ ∧ (∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal F₀) ∧
      ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal k ∧ (ρ g).val.det = eps l g := by
  obtain ⟨L, fL, hL⟩ := exists_finite_det_eq_cyclotomic_of_pow_eq hρ hc hn hd
  obtain ⟨F₀, f0, e⟩ := fld_of_sub (N := k ⊔ L) ((chi hρ).ker.map (Gal k).subtype) inferInstance fun g hg =>
    ⟨⟨g, Gal_sup_le_left hg⟩, (chi_eq hρ _).2 (hL _ (Gal_sup_le_left hg) (Gal_sup_le_right hg)), rfl⟩
  have mem : ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal k ∧ (ρ g).val.det = eps l g := fun g => by
    rw [e]
    constructor
    · rintro ⟨g', a, rfl⟩
      exact ⟨g'.2, (chi_eq hρ g').1 a⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨g, a⟩, (chi_eq hρ ⟨g, a⟩).2 b, rfl⟩
  have ab : ∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal F₀ := fun a ha b hb => by
    rw [e]
    let A : Gal k := ⟨a, ha⟩
    let B : Gal k := ⟨b, hb⟩
    have h : A * B * A⁻¹ * B⁻¹ ∈ (chi hρ).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    have h2 := Subgroup.mem_map_of_mem (Gal k).subtype h
    simp only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv] at h2
    exact h2
  have le : Gal F₀ ≤ Gal k := fun g hg => ((mem g).1 hg).1
  have nrm : ((Gal F₀).subgroupOf (Gal k)).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    have := mul_mem (ab g.1 g.2 x.1 x.2) hx
    simpa using this⟩
  refine ⟨F₀, ⟨ClassFieldsTheory.R.le_of_Gal le, f0, nrm, Group.isSolvable_of_comm fun a b => ?_⟩, ab, mem⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have := ab b.1⁻¹ (inv_mem b.2) a.1⁻¹ (inv_mem a.2)
  simpa [mul_assoc] using this

theorem full_down (hl : 5 ≤ l) {H U : Subgroup G} {r : Rep 2 (ZMod l)} (hU : U ≤ H) (hr : IsHom H r)
    (ab : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ U)
    (full : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ H, r g = s) :
    ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ U, r g = s := by
  let S : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := {s | ∃ g ∈ U, r g = s}
      mul_mem' := fun ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => ⟨a * b, mul_mem ha hb, by rw [hr _ (hU ha) _ (hU hb), ea, eb]⟩
      one_mem' := ⟨1, one_mem _, by
        have := hr 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at this
        exact left_eq_mul.1 this⟩
      inv_mem' := fun ⟨a, ha, ea⟩ => ⟨a⁻¹, inv_mem ha, by rw [EqualTracesConjugate.hom_inv hr (hU ha), ea]⟩ }
  have hc : ⁅SLTwoPerfect.Sg l, SLTwoPerfect.Sg l⁆ ≤ S := Subgroup.commutator_le.2 fun s hs t ht => by
    obtain ⟨g, hg, rfl⟩ := full s (SLTwoPerfect.mem_SL2Subgroup.1 hs)
    obtain ⟨h, hh, rfl⟩ := full t (SLTwoPerfect.mem_SL2Subgroup.1 ht)
    refine ⟨g * h * g⁻¹ * h⁻¹, ab g hg h hh, ?_⟩
    rw [hr _ (mul_mem (mul_mem hg hh) (inv_mem hg)) _ (inv_mem hh), hr _ (mul_mem hg hh) _ (inv_mem hg), hr _ hg _ hh,
      EqualTracesConjugate.hom_inv hr hg, EqualTracesConjugate.hom_inv hr hh, commutatorElement_def]
  exact fun s hs => hc (SLTwoPerfect.perf hl (SLTwoPerfect.mem_SL2Subgroup.2 hs))
end TotallyRealModularity.NebentypusCharacter
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusCharacter
open Se
variable {l : ℕ} [Fact l.Prime]

lemma norm_eps (g : G) : ‖eps l g‖ = 1 := by
  have h0 : eps l g = (((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := rfl
  rw [h0, PadicAlgCl.norm_extends]
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

lemma fz_mono {A : Type} [Monoid A] {H H' : Subgroup G} {r : G → A} (h : H ≤ H') (f : EllipticTateModule.IsOpenKernelHom H' r) : EllipticTateModule.IsOpenKernelHom H r := by
  obtain ⟨N, a, b⟩ := f.2
  exact ⟨fun x hx y hy => f.1 x (h hx) y (h hy), N, a, fun g hg => b g ⟨h hg.1, hg.2⟩⟩

lemma det_tri {K : Type} [Field K] {X A : GL (Fin 2) K} {x : K} (h : (X * A * X⁻¹).val 1 0 = 0)
    (hb : (X * A * X⁻¹).val 0 0 = x ∧ (X * A * X⁻¹).val 1 1 = 1) : A.val.det = x := by
  have e : (X * A * X⁻¹).val.det = A.val.det := by
    rw [Units.val_mul, Units.val_mul]
    exact Matrix.det_units_conj X A.val
  rw [← e, Matrix.det_fin_two, h, hb.1, hb.2]
  ring

lemma det_ad {K : Type} [Field K] {X A : GL (Fin 2) K} (h : (X * A * X⁻¹).val 1 0 = 0) :
    A.val.det = (X * A * X⁻¹).val 0 0 * (X * A * X⁻¹).val 1 1 := by
  have e : (X * A * X⁻¹).val.det = A.val.det := by
    rw [Units.val_mul, Units.val_mul]
    exact Matrix.det_units_conj X A.val
  rw [← e, Matrix.det_fin_two, h]
  ring

lemma far_dual {a d ε : Ql l} (h0 : a * d ≠ 0) (hn : ‖a * d‖ ≤ 1) (h : ¬ ‖a - ε * d‖ < 1) : ¬ ‖d⁻¹ - ε * a⁻¹‖ < 1 := by
  have a0 := left_ne_zero_of_mul h0
  have d0 := right_ne_zero_of_mul h0
  have e : d⁻¹ - ε * a⁻¹ = (a - ε * d) * (a * d)⁻¹ := by
    field_simp
  rw [e, norm_mul, norm_inv, not_lt]
  have p0 : 0 < ‖a * d‖ := norm_pos_iff.2 h0
  have : 1 ≤ ‖a * d‖⁻¹ := (one_le_inv₀ p0).2 hn
  have h1 := not_lt.1 h
  nlinarith [norm_nonneg (a - ε * d)]

section
variable {K : Type} [Field K]
theorem swap_conj_apply_one_one (N : GL (Fin 2) K) : (swapMatrix₃ * N * swapMatrix₃⁻¹).val 1 1 = N.val 0 0 := by
  have : (swapMatrix₃ * N * swapMatrix₃⁻¹).val = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * N.val * !![0, 1; 1, 0] := rfl
  rw [this]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem upperTriangular_inv_zero_zero {D : GL (Fin 2) K} (h : D.val 1 0 = 0) : (D⁻¹).val 0 0 = (D.val 0 0)⁻¹ := by
  have m : (D⁻¹).val * D.val = 1 := by simp
  have a := congrFun (congrFun m 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, mul_zero, add_zero, Matrix.one_apply, if_true] at a
  exact eq_inv_of_mul_eq_one_left a
end

theorem box_of {ρ : Rep 2 (Ql l)} {R : Rep 2 (Ol l)} {Y X₀ : GL (Fin 2) (Ql l)} {H I : Subgroup G} (hI : I ≤ H)
    (hY : ∀ g ∈ H, (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val)
    (h1 : ∀ g ∈ H, (X₀ * ρ g * X₀⁻¹).val 1 0 = 0) (h2 : ∀ g ∈ I, (X₀ * ρ g * X₀⁻¹).val 1 1 = 1)
    (h3 : ∃ g ∈ H, ¬ ‖(X₀ * ρ g * X₀⁻¹).val 0 0 - eps l g * (X₀ * ρ g * X₀⁻¹).val 1 1‖ < 1)
    (hn : ∀ g ∈ H, ‖(ρ g).val.det‖ ≤ 1) : ∃ X : GL (Fin 2) (Ql l),
    (∀ g ∈ H, (X * gen R g * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ I, (X * gen R g * X⁻¹).val 0 0 = 1) ∧
    ∃ g ∈ H, ¬ ‖(X * gen R g * X⁻¹).val 0 0 - eps l g * (X * gen R g * X⁻¹).val 1 1‖ < 1 := by
  have key : ∀ g ∈ H, (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹ * gen R g * (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹)⁻¹).val 0 0 =
      ((X₀ * ρ g * X₀⁻¹).val 1 1)⁻¹ ∧ (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹ * gen R g * (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹)⁻¹).val 1 0 = 0 ∧
      (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹ * gen R g * (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹)⁻¹).val 1 1 = ((X₀ * ρ g * X₀⁻¹).val 0 0)⁻¹ := by
    intro g hg
    rw [conj_dual X₀ Y (ρ g) _ (gen_eq (hY g hg)), swap_conj_apply_zero_zero, swap_conj_apply_one_zero, swap_conj_apply_one_one]
    obtain ⟨a, b⟩ := tri_inv (h1 g hg)
    exact ⟨b, a, upperTriangular_inv_zero_zero (h1 g hg)⟩
  refine ⟨swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹, fun g hg => (key g hg).2.1, fun g hg => ?_, ?_⟩
  · rw [(key g (hI hg)).1, h2 g hg, inv_one]
  · obtain ⟨g, hg, h⟩ := h3
    refine ⟨g, hg, ?_⟩
    rw [(key g hg).1, (key g hg).2.2]
    have e := det_ad (X := X₀) (A := ρ g) (h1 g hg)
    refine far_dual ?_ ?_ h
    · rw [← e]
      exact (ρ g).isUnit.map (Matrix.detMonoidHom) |>.ne_zero
    · rw [← e]
      exact hn g hg

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F} {p : ℕ} [Fact p.Prime]

lemma padicCyclotomicCharacter_galoisModel (M : NumberFieldGaloisModel F k σ τ e) {g : G} (hg : g ∈ Gal k) : padicCyclotomicCharacter p (e g) = eps p g := by
  rw [padicCyclotomicCharacter, eps]
  exact congrArg (fun x : ℤ_[p]ˣ => algebraMap ℚ_[p] (PadicAlgCl p) ((x : ℤ_[p]) : ℚ_[p])) (cyc_e M p hg)

theorem ordinary_distinguished_galoisModel (M : NumberFieldGaloisModel F k σ τ e) {ρ : Γ F →* GL (Fin 2) (Ql p)}
    (h : ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure F)) ∈ P →
      ∃ X : GL (Fin 2) (PadicAlgCl p), (∀ σ : Γ F, σ • P = P → (X * ρ σ * X⁻¹).val 1 0 = 0) ∧
      (∀ σ : Γ F, Inert P σ → (X * ρ σ * X⁻¹).val 0 0 = padicCyclotomicCharacter p σ ∧ (X * ρ σ * X⁻¹).val 1 1 = 1) ∧
      ∃ σ : Γ F, σ • P = P ∧ ¬ ‖(X * ρ σ * X⁻¹).val 0 0 - padicCyclotomicCharacter p σ * (X * ρ σ * X⁻¹).val 1 1‖ < 1)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : ∃ X : GL (Fin 2) (Ql p),
    (∀ g ∈ loc k P, (X * ρ (e g) * X⁻¹).val 1 0 = 0) ∧
    (∀ g ∈ Ine P ⊓ Gal k, (X * ρ (e g) * X⁻¹).val 0 0 = eps p g ∧ (X * ρ (e g) * X⁻¹).val 1 1 = 1) ∧
    ∃ g ∈ loc k P, ¬ ‖(X * ρ (e g) * X⁻¹).val 0 0 - eps p g * (X * ρ (e g) * X⁻¹).val 1 1‖ < 1 := by
  have hm : (PulledBackClosureIdeal τ P).IsMaximal := Ideal.comap_isMaximal_of_equiv _
  have hq : (p : 𝓞 (AlgebraicClosure F)) ∈ PulledBackClosureIdeal τ P := by
    rw [Ideal.mem_comap, map_natCast]; exact hp
  obtain ⟨X, h1, h2, γ, h3, h4⟩ := h _ hm hq
  refine ⟨X, fun g hg => h1 _ ?_, fun g hg => ?_, Tm M γ, ⟨(dec_iff M γ P).1 h3, galoisTransport_mem M γ⟩, ?_⟩
  · rw [dec_iff M, T_e M hg.2]; exact hg.1
  · have := h2 (e g) fun x => smul_sub_mem_of_galoisTransport_mem_inertia M _ P (by rw [T_e M hg.2]; exact hg.1) x
    rwa [padicCyclotomicCharacter_galoisModel M hg.2] at this
  · have := padicCyclotomicCharacter_galoisModel (p := p) M (galoisTransport_mem M γ)
    rw [e_T M] at this
    rw [e_T M, ← this]
    exact h4

lemma conj_e (M : NumberFieldGaloisModel F k σ τ e) {c : G} (hk : c ∈ Gal k) {φ : Qb →+* ℂ}
    (hφ : ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)) :
    ComplexEmbedding.IsConj (φ.comp (τ.symm : AlgebraicClosure F →+* Qb)) (e c) := by
  refine RingHom.ext fun z => ?_
  obtain ⟨y, rfl⟩ := τ.surjective z
  show (starRingEnd ℂ) (φ (τ.symm (τ y))) = φ (τ.symm (e c (τ y)))
  rw [M.act c hk, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, hφ]
end
end TotallyRealModularity.NebentypusCharacter

namespace TotallyRealModularity.SerreNebentypus
open Se Sm NebentypusCharacter
theorem nebentypus_fontaineMazurOrdImplication : T.FontaineMazurOrdinaryReduction := by
  intro ob bf ds ft mx
  obtain ⟨C1, h1⟩ := ob
  obtain ⟨C2, h2⟩ := bf
  obtain ⟨C3, h3⟩ := ds
  refine ⟨max (max (max C1 C2) C3) 5, fun F _ _ _ p _ ρ r ι hC sp cont unr dt odd lg tr ord => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have c1 : C1 < p := by omega
  have c2 : C2 < p := by omega
  have c3 : C3 < p := by omega
  have p5 : 5 ≤ p := by omega
  have spC := splitsCompletely_of_splits M sp
  obtain ⟨n, hn, dt⟩ := dt
  have hdn : ∀ g ∈ Gal k, (ρ (e g)).val.det ^ n = eps p g ^ n := fun g hg => by rw [dt, padicCyclotomicCharacter_galoisModel M hg]
  have nrm : ∀ g ∈ Gal k, ‖(ρ (e g)).val.det‖ ≤ 1 := fun g hg => by
    have := congrArg norm (hdn g hg)
    rw [norm_pow, norm_pow, norm_eps, one_pow] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this).le
  have q1 : IsHom (Gal k) (fun g => ρ (e g)) := hom_of M ρ
  have q2 : ContinuousOn (fun g => (ρ (e g)).val) (Gal k) :=
    (Units.continuous_val.comp cont).comp_continuousOn (e_cont M)
  have q3 := fz_of M r lg.1
  have q4 := full_of M lg.2
  have q5 : ∀ g ∈ Gal k, ‖(ρ (e g)).val.trace - ((r (e g)).val.trace.val : Ql p)‖ < 1 := fun g _ => tr (e g)
  obtain ⟨F₀, sol, ab, mem⟩ := det_fld fd q1 q2 hn hdn
  have le0 : Gal F₀ ≤ Gal k := fun g hg => ((mem g).1 hg).1
  have ine : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Ine P ≤ Gal F₀ := fun P hP hp g hg => by
    have hk := TotallyRealModularity.Pg.unramIn_of_SplC spC P hP hp hg
    obtain ⟨X, a, b, -⟩ := ordinary_distinguished_galoisModel M ord hP hp
    exact (mem g).2 ⟨hk, det_tri (a g ⟨Ine_le_Dec P hg, hk⟩) (b g ⟨hg, hk⟩)⟩
  have tr0 : TR F₀ := SmoothingRotationAverages.tr_of sol.2.1 fun c cc => by
    have hk : c ∈ Gal k := EllipticTateModule.SolubleExtensionBadPlaces.conj_K ⟨fd, inferInstance⟩ cc
    refine (mem c).2 ⟨?_, ?_⟩
    · exact hk
    · rw [AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation cc]
      obtain ⟨φ, hφ⟩ := cc
      exact odd _ _ (conj_e M hk hφ)
  have un0 : UnramIn p F₀ := fun P hP hp => ine P hP hp
  have dr0 : ∀ g ∈ Gal F₀, (r (e g)).val.det = eb p g := fun g hg =>
    EqualTracesConjugate.det_r (H := Gal F₀) (ρ := fun g => ρ (e g)) (r := fun g => r (e g)) p5
      (fun a ha b hb => q1 a (le0 ha) b (le0 hb)) (fun a ha b hb => q3.1 a (le0 ha) b (le0 hb))
      (fun g hg => q5 g (le0 hg)) (fun g hg => ((mem g).1 hg).2) hg
  have res : IsBigResidualCyclotomicDet F₀ (fun g => r (e g)) := ⟨fz_mono le0 q3, dr0, full_down p5 le0 q3.1 ab q4⟩
  obtain ⟨R, rep, Y, hY⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat 2 p k fd).1 (AutomorphicRepresentationsGL.dualRep₂ fun g => ρ (e g)) (EqualTracesConjugate.rep_dual ⟨q1, q2⟩)
  have hY' : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val := fun g hg => by
    rw [hY g hg, Units.val_mul, Units.val_mul, AutomorphicRepresentationsGL.dualRep_val]
  obtain ⟨X, hX⟩ := EqualTracesConjugate.dual_red p5 q1 q3.1 q5 q4 rep.1 hY'
  have t1 := fin_of M unr hY'
  have dd : ∀ g ∈ Gal F₀, eps p g * (gen R g).val.det = 1 := fun g hg =>
    det_dual (ρ := fun g => ρ (e g)) ((mem g).1 hg).2 (hY' g (le0 hg))
  have t2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R := fun P hP hp => by
    obtain ⟨X₀, a, b, c⟩ := ordinary_distinguished_galoisModel M ord hP hp
    exact h1 p k P R c1 fd hP hp (spC P hP hp) (rep_loc rep) (fun g hg => dd g (ine P hP hp hg))
      (box_of (ρ := fun g => ρ (e g)) (H := loc k P) (I := Ine P ⊓ Gal k)
        (fun g hg => ⟨Ine_le_Dec P hg.1, hg.2⟩) (fun g hg => hY' g hg.2) a (fun g hg => (b g hg).2) c
        fun g hg => nrm g hg.2)
  have fl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsFlatOnInertia P (fun g => r (e g)) := fun P hP hp =>
    h2 p k P R _ c2 fd hP hp (spC P hP hp) (rep_loc rep) (fz_mono (fun _ hg => hg.2) q3)
      (fun g hg => dr0 g (ine P hP hp hg)) ⟨EqualTracesConjugate.io p, X, fun g hg => hX g hg.2⟩ (t2 P hP hp)
  obtain ⟨π, w2, hs, B, hB⟩ := h3 p k F₀ ι R _ ⟨fd, inferInstance⟩ c3 sol tr0 un0 rep t1
    (fun P hP hp => ⟨t2 P hP hp, fl P hP hp⟩) ⟨EqualTracesConjugate.io p, X, hX⟩ res dd
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, prime_to hF hs, (eig_of M hF hB).mono fun v ⟨c, hc, hΦ⟩ Φ => ?_⟩
  rw [← tr_gen M hY', ← hΦ Φ]
  exact hc
end TotallyRealModularity.SerreNebentypus
end
end
section
namespace TotallyRealModularity
theorem fontaineMazurOrd : FontaineMazurOrd := fontaineMazurOrd_of_lift unramifiedLiftingStep_holds FontaineLaffaille.ordBox
theorem fontaineMazurOrdL : FontaineMazurOrdinaryLevelPrimeToP := fontaineMazurOrdL_of_lift unramifiedLiftingStep_holds FontaineLaffaille.ordBox
theorem ordinaryCompatibleSystemModular_holds : OrdinaryCompatibleSystemModular := compatOrd_of_lift unramifiedLiftingStep_holds FontaineLaffaille.ordBox
theorem serreOrdT : SerreOrd := serreOrd_of unramifiedLiftingStep_holds FontaineLaffaille.localCrystallineLift_holds finitenessInCharacteristicL_holds
theorem serreOrdLT : SerreOrdinaryLevelPrimeToP := serreOrdL_of unramifiedLiftingStep_holds FontaineLaffaille.localCrystallineLift_holds finitenessInCharacteristicL_holds
theorem serreConjectureModP_main : SerreModularityOrdinary.Main := finiteFlat_serre_of_lift unramifiedLiftingStep_holds FontaineLaffaille.ordBox FontaineLaffaille.localCrystallineLift_holds finitenessInCharacteristicL_holds
theorem serreFlat : SerreFlat := serreFlat_of curveA2 shapeF unramifiedLiftingStep_holds FontaineLaffaille.localCrystallineLiftSplit_holds finitenessInCharacteristicL_holds
theorem fontaineMazurCrystalline_holds : FontaineMazurCrystalline := fontaineMazur_crystalline_of_lift curveA2 shapeF unramifiedLiftingStep_holds FontaineLaffaille.boxFl
end TotallyRealModularity
end
section
namespace TotallyRealModularity.SerreNebentypus
theorem kw : T.KhareWintenbergerNebentypus := khareWintenberger_implication₂ glob ad0 TotallyRealModularity.pres cnt (obsOf PolarisedDeformation.GreenbergWilesCohomology.obstruction_bound_odd)
theorem flat : T.LocalCrystallineLift ∧ T.CrystallineReductionFlat :=
  flatOf fun p _ => ⟨FontaineLaffaille.h1u p, FontaineLaffaille.rk2 p, FontaineLaffaille.triOf p (FontaineLaffaille.h1u p), FontaineLaffaille.ss p, FontaineLaffaille.u2 p⟩
theorem ordBox : T.OrdBox := ordOf fun p _ => ⟨FontaineLaffaille.h1 p, FontaineLaffaille.rk2 p⟩
theorem lift : T.Lift := liftOf fw shapeF (residualPotentialModularityFlat_of_curve curveA2) inertia_preserves_SL2_holds adequate_conj_SL2_holds kw (locAOf TameTaylorWilesSystems.L.kWloc TotallyRealModularity.minEx retr)
  (locBOf KhareWintenbergerLifts.locB) nebentypusInertiaDichotomy_holds (locLOf TameTaylorWilesSystems.L.fLirr PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimEq retr flat.1) finitenessInCharacteristicL_holds
theorem desc : T.Desc := descOf fontaineMazur_flat_unramified shapeF adequate_conj_SL2_holds galGL cycD LocalLanglandsCorrespondence.Top.theoremC adj trEq' baseChangeInductionTraces_holds CyclicBaseChange.T.op.bcW
theorem nebentypusFormOfModel_holds : T.NebentypusFormOfModel := formTOf RamanujanSelberg.tr weightTwoIffInfinitesimalCharacter_holds upC (toWeightTwoOfLowering_holds₂ GT.main low)
end TotallyRealModularity.SerreNebentypus
namespace TotallyRealModularity
theorem serreFlatN : SerreFiniteFlatAnyCharacter := SerreNebentypus.serreOf SerreNebentypus.lift SerreNebentypus.fw SerreNebentypus.desc SerreNebentypus.nebentypusFormOfModel_holds mdlEx
theorem fontaineMazurOrdN : FontaineMazurOrdinaryAnyCharacter := SerreNebentypus.nebentypus_fontaineMazurOrdImplication SerreNebentypus.ordBox SerreNebentypus.flat.2 SerreNebentypus.desc SerreNebentypus.nebentypusFormOfModel_holds mdlEx
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem serreFlatB : SerreModularityOrdinary.SerreFlat := serreConjectureFlat_of_serreFlat (hol GT.main) serreFlat
theorem top : SerreFiniteFlatAnyCharacter ∧ SerreFlat ∧ FontaineMazurOrdinaryAnyCharacter ∧ FontaineMazurOrdinaryLevelPrimeToP ∧ OrdinaryCompatibleSystemModular ∧ SerreModularityOrdinary.Main ∧ SerreModularityOrdinary.SerreFlat :=
  ⟨serreFlatN, serreFlat, fontaineMazurOrdN, fontaineMazurOrdL, ordinaryCompatibleSystemModular_holds, serreConjectureModP_main, serreFlatB⟩
end TotallyRealModularity
end
