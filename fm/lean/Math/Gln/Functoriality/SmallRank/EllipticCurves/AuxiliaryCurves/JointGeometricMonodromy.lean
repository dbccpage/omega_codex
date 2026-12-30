import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.NodalMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalConditions
import Gln.Functoriality.SmallRank.Curves.MoretBailly.PlaneModels
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main02
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.BasisCover
import Gln.Functoriality.SmallRank.Curves.MoretBailly.SimpleRoots
section
namespace ModularityOverCMFields.Y
theorem jointMonodromyAtNode_holds : JointMonodromyAtNode :=
  NodalJointMonodromy.jointMonodromyAtNode_of EllipticTateModule.pointMap_additivity_holds MoretBaillyTheory.localConditions_first_holds (MoretBaillyTheory.nod EllipticTateModule.pointMap_additivity_holds MoretBaillyTheory.ti) MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds) (MoretBaillyTheory.inf MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds)) MoretBaillyTheory.grp MoretBaillyTheory.torsionBasisReduction_holds
end ModularityOverCMFields.Y
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory MoretBaillyTheory.SimpleRootsOfFibre
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.CoinducedCover

instance algClF (F₀ : Fld) : IsAlgClosure F₀ Qb := alg_sub F₀

variable {F₀ F : Fld}

theorem mem_gal {k : Fld} {σ : G} : σ ∈ Gal k ↔ ∀ x ∈ k, σ x = x := by
  unfold CharactersWithLocalConditions.Gal; exact IntermediateField.mem_fixingSubgroup_iff _ _

def rs (g : ArithmeticGaloisGroup F₀ Qb) : G := (ind g).restrictScalars ℚ

theorem restrictConstants_apply (g : ArithmeticGaloisGroup F₀ Qb) (c : Qb) : rs g c = ind g c := rfl

theorem restrictConstants_mul (g h : ArithmeticGaloisGroup F₀ Qb) : rs (g * h) = rs g * rs h := by
  ext c; simp only [restrictConstants_apply, map_mul, AlgEquiv.mul_apply]

theorem restrictConstants_inv (g : ArithmeticGaloisGroup F₀ Qb) : rs g⁻¹ = (rs g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← restrictConstants_mul, inv_mul_cancel]; ext c; simp [restrictConstants_apply]

theorem restrictConstants_mem_gal (g : ArithmeticGaloisGroup F₀ Qb) : rs g ∈ Gal F₀ := by
  rw [mem_gal]
  intro x hx
  exact (ind g).commutes ⟨x, hx⟩

theorem gal_le (hle : F₀ ≤ F) {σ : G} (h : σ ∈ Gal F) : σ ∈ Gal F₀ := by
  rw [mem_gal] at h ⊢
  exact fun x hx => h x (hle hx)

theorem arithmeticGroup_anti (hle : F₀ ≤ F) : ArithmeticGaloisGroup F Qb ≤ ArithmeticGaloisGroup F₀ Qb := fun g hg p => by
  have := hg (p.map (IntermediateField.inclusion hle).toRingHom)
  rw [Polynomial.map_map] at this
  exact this

theorem mem_H_iff (g : ArithmeticGaloisGroup F₀ Qb) : g.1 ∈ ArithmeticGaloisGroup F Qb ↔ rs g ∈ Gal F := by
  rw [mem_gal]
  constructor
  · intro h x hx
    have e := h (C ⟨x, hx⟩)
    rw [Polynomial.map_C] at e
    have e2 := ind_spec g x
    exact cH_injective _ _ (by rw [← restrictConstants_apply] at e2; rw [← e2, constantHom_apply₂]; exact e)
  · intro h q
    rw [ar_apply_polynomial]
    congr 1
    ext n
    simp only [coeff_map]
    exact h _ (q.coeff n).2

theorem conj_gal (hq : IsQuadraticExtensionFld F₀ F) {s σ : G} (hs : s ∈ Gal F₀) (hσ : σ ∈ Gal F) : s * σ * s⁻¹ ∈ Gal F := by
  by_cases h : s ∈ Gal F
  · exact (Gal F).mul_mem ((Gal F).mul_mem h hσ) ((Gal F).inv_mem h)
  · have h1 : s * σ ∉ Gal F := fun h' => h (by simpa using (Gal F).mul_mem h' ((Gal F).inv_mem hσ))
    have h2 : s⁻¹ ∉ Gal F := fun h' => h (by simpa using (Gal F).inv_mem h')
    exact hq.two _ ((Gal F₀).mul_mem hs (gal_le hq.le hσ)) _ ((Gal F₀).inv_mem hs) h1 h2

theorem two_H (hq : IsQuadraticExtensionFld F₀ F) (g e : ArithmeticGaloisGroup F₀ Qb) (hg : g.1 ∉ ArithmeticGaloisGroup F Qb) (he : e.1 ∉ ArithmeticGaloisGroup F Qb) :
    (g * e).1 ∈ ArithmeticGaloisGroup F Qb := by
  rw [mem_H_iff] at hg he ⊢
  rw [restrictConstants_mul]
  exact hq.two _ (restrictConstants_mem_gal g) _ (restrictConstants_mem_gal e) hg he

theorem inv_H {g : ArithmeticGaloisGroup F₀ Qb} (hg : g.1 ∉ ArithmeticGaloisGroup F Qb) : (g⁻¹).1 ∉ ArithmeticGaloisGroup F Qb := fun h =>
  hg (by simpa using (ArithmeticGaloisGroup F Qb).inv_mem h)

theorem two_H' (hq : IsQuadraticExtensionFld F₀ F) (g e : ArithmeticGaloisGroup F₀ Qb) (hg : g.1 ∉ ArithmeticGaloisGroup F Qb) (he : e.1 ∉ ArithmeticGaloisGroup F Qb) :
    (g * e⁻¹).1 ∈ ArithmeticGaloisGroup F Qb := two_H hq g e⁻¹ hg (inv_H he)

theorem mul_not_mem_arithmeticGroup {h g : ArithmeticGaloisGroup F₀ Qb} (hh : h.1 ∈ ArithmeticGaloisGroup F Qb) (hg : g.1 ∉ ArithmeticGaloisGroup F Qb) : (h * g).1 ∉ ArithmeticGaloisGroup F Qb :=
  fun h' => hg (by simpa using (ArithmeticGaloisGroup F Qb).mul_mem ((ArithmeticGaloisGroup F Qb).inv_mem hh) h')

def Pres {a : Qb} (p : PlaceOverPoint₂ a) (g : ArithmeticGaloisGroup F₀ Qb) : Prop := ∀ z, g.1 z ∈ p.O ↔ z ∈ p.O

theorem pres_mul {a : Qb} {p : PlaceOverPoint₂ a} {g h : ArithmeticGaloisGroup F₀ Qb} (hg : Pres p g) (hh : Pres p h) : Pres p (g * h) :=
  fun z => (hg _).trans (hh z)

theorem pres_inv {a : Qb} {p : PlaceOverPoint₂ a} {g : ArithmeticGaloisGroup F₀ Qb} (hg : Pres p g) : Pres p g⁻¹ := fun z => by
  rw [← hg]; show g.1 (g.1.symm z) ∈ _ ↔ _; rw [RingEquiv.apply_symm_apply]

theorem decOn_restrictConstants {a : Qb} {p : PlaceOverPoint₂ a} {g : ArithmeticGaloisGroup F₀ Qb} (hg : Pres p g) : DecOn p g.1 Set.univ (rs g) :=
  ⟨hg, fun c _ => ind_spec g c⟩

theorem pres_of {a : Qb} {p : PlaceOverPoint₂ a} {g : ArithmeticGaloisGroup F₀ Qb} {s : Set Qb} {σ : Qb → Qb} (h : DecOn p g.1 s σ) :
    Pres p g := h.1

theorem restrictConstants_eq_of_decOn {a : Qb} {p : PlaceOverPoint₂ a} {g : ArithmeticGaloisGroup F₀ Qb} {σ : Qb → Qb} (h : DecOn p g.1 Set.univ σ) (c : Qb) :
    rs g c = σ c := decOn_ind p g σ h c

theorem geometric_of_restrictConstants_eq_one {g : ArithmeticGaloisGroup F₀ Qb} (h : rs g = 1) : Geo g.1 := by
  rw [geo_iff]; ext c; exact DFunLike.congr_fun h c

theorem rs_eq_one_of_geo {g : ArithmeticGaloisGroup F₀ Qb} (h : Geo g.1) : rs g = 1 := by
  rw [geo_iff] at h; ext c; simp [restrictConstants_apply, h]

theorem geo_conj (g h : ArithmeticGaloisGroup F₀ Qb) (hh : Geo h.1) : Geo (g * h * g⁻¹).1 :=
  geometric_of_restrictConstants_eq_one (by rw [restrictConstants_mul, restrictConstants_mul, rs_eq_one_of_geo hh, restrictConstants_inv]; group)

theorem geo_mul {g h : ArithmeticGaloisGroup F₀ Qb} (hg : Geo g.1) (hh : Geo h.1) : Geo (g * h).1 :=
  geometric_of_restrictConstants_eq_one (by rw [restrictConstants_mul, rs_eq_one_of_geo hg, rs_eq_one_of_geo hh, one_mul])

theorem geo_inv {g : ArithmeticGaloisGroup F₀ Qb} (hg : Geo g.1) : Geo (g⁻¹).1 :=
  geometric_of_restrictConstants_eq_one (by rw [restrictConstants_inv, rs_eq_one_of_geo hg, inv_one])

end ModularityOverCMFields.CoinducedCover
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory MoretBaillyTheory.SimpleRootsOfFibre
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.CoinducedCover

variable {F₀ F : Fld} {T : Type} (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T)

@[ext] structure Y (F₀ : Fld) {F : Fld} {T : Type} (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T) : Type where
  val : ArithmeticGaloisGroup F₀ Qb → T
  eqv : ∀ (h g : ArithmeticGaloisGroup F₀ Qb) (hh : h.1 ∈ ArithmeticGaloisGroup F Qb), val (h * g) = act ⟨h.1, hh⟩ (val g)

instance arithmeticMulAction : MulAction (ArithmeticGaloisGroup F₀ Qb) (Y F₀ act) where
  smul γ f := ⟨fun g => f.1 (g * γ), fun h g hh => by show f.1 (h * g * γ) = _; rw [mul_assoc]; exact f.2 h (g * γ) hh⟩
  one_smul f := Y.ext (funext fun g => by show f.1 (g * 1) = f.1 g; rw [mul_one])
  mul_smul a b f := Y.ext (funext fun g => by show f.1 (g * (a * b)) = f.1 (g * a * b); rw [mul_assoc])

theorem smul_val (γ g : ArithmeticGaloisGroup F₀ Qb) (f : Y F₀ act) : (γ • f).1 g = f.1 (g * γ) := rfl

def upF (hle : F₀ ≤ F) (g : ArithmeticGaloisGroup F Qb) : ArithmeticGaloisGroup F₀ Qb := ⟨g.1, arithmeticGroup_anti hle g.2⟩

theorem ev_mul (f : Y F₀ act) (h g : ArithmeticGaloisGroup F₀ Qb) (hh : h.1 ∈ ArithmeticGaloisGroup F Qb) : f.1 (h * g) = act ⟨h.1, hh⟩ (f.1 g) :=
  f.2 h g hh

theorem ev_H (f : Y F₀ act) (h : ArithmeticGaloisGroup F₀ Qb) (hh : h.1 ∈ ArithmeticGaloisGroup F Qb) : f.1 h = act ⟨h.1, hh⟩ (f.1 1) := by
  rw [← f.2 h 1 hh, mul_one]

theorem act_mul (g h : ArithmeticGaloisGroup F₀ Qb) (hg : g.1 ∈ ArithmeticGaloisGroup F Qb) (hh : h.1 ∈ ArithmeticGaloisGroup F Qb) (hgh : (g * h).1 ∈ ArithmeticGaloisGroup F Qb) (z : T) :
    act ⟨(g * h).1, hgh⟩ z = act ⟨g.1, hg⟩ (act ⟨h.1, hh⟩ z) := by
  rw [← Equiv.Perm.mul_apply, ← map_mul]; rfl

theorem act_congr {g h : ArithmeticGaloisGroup F₀ Qb} (e : g = h) (hg : g.1 ∈ ArithmeticGaloisGroup F Qb) (hh : h.1 ∈ ArithmeticGaloisGroup F Qb) :
    act ⟨g.1, hg⟩ = act ⟨h.1, hh⟩ := by subst e; rfl

theorem act_one' (h : ArithmeticGaloisGroup F₀ Qb) (e : h = 1) (hh : h.1 ∈ ArithmeticGaloisGroup F Qb) (z : T) : act ⟨h.1, hh⟩ z = z := by
  subst e; rw [show (⟨(1 : ArithmeticGaloisGroup F₀ Qb).1, hh⟩ : ArithmeticGaloisGroup F Qb) = 1 from rfl, map_one]; rfl

variable (hq : IsQuadraticExtensionFld F₀ F)
include hq

theorem ext2 {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) {f f' : Y F₀ act} (h1 : f.1 1 = f'.1 1) (h2 : f.1 e = f'.1 e) :
    f = f' := by
  apply Y.ext; funext g
  by_cases hg : g.1 ∈ ArithmeticGaloisGroup F Qb
  · rw [ev_H act f g hg, ev_H act f' g hg, h1]
  · have := two_H' hq g e hg he
    rw [show g = g * e⁻¹ * e by group, ev_mul act f _ _ this, ev_mul act f' _ _ this, h2]

omit hq in
theorem mk_aux (hq : IsQuadraticExtensionFld F₀ F) {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (y₁ y₂ : T) (h g : ArithmeticGaloisGroup F₀ Qb) (hh : h.1 ∈ ArithmeticGaloisGroup F Qb) :
    (fun g : ArithmeticGaloisGroup F₀ Qb => if hg : g.1 ∈ ArithmeticGaloisGroup F Qb then act ⟨g.1, hg⟩ y₁ else act ⟨(g * e⁻¹).1, two_H' hq g e hg he⟩ y₂)
      (h * g) = act ⟨h.1, hh⟩ ((fun g : ArithmeticGaloisGroup F₀ Qb => if hg : g.1 ∈ ArithmeticGaloisGroup F Qb then act ⟨g.1, hg⟩ y₁
        else act ⟨(g * e⁻¹).1, two_H' hq g e hg he⟩ y₂) g) := by
  by_cases hg : g.1 ∈ ArithmeticGaloisGroup F Qb
  · have hhg : (h * g).1 ∈ ArithmeticGaloisGroup F Qb := (ArithmeticGaloisGroup F Qb).mul_mem hh hg
    simp only [dif_pos hhg, dif_pos hg]
    exact act_mul act h g hh hg hhg y₁
  · have hhg := mul_not_mem_arithmeticGroup hh hg
    simp only [dif_neg hhg, dif_neg hg]
    rw [← act_mul act h (g * e⁻¹) hh _ ((ArithmeticGaloisGroup F Qb).mul_mem hh (two_H' hq g e hg he))]
    exact DFunLike.congr_fun (act_congr act (mul_assoc h g e⁻¹) _ _) y₂

def mk {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (y₁ y₂ : T) : Y F₀ act :=
  ⟨fun g => if hg : g.1 ∈ ArithmeticGaloisGroup F Qb then act ⟨g.1, hg⟩ y₁ else act ⟨(g * e⁻¹).1, two_H' hq g e hg he⟩ y₂,
   fun h g hh => mk_aux act hq he y₁ y₂ h g hh⟩

theorem mk_one {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (y₁ y₂ : T) : (mk act hq he y₁ y₂).1 1 = y₁ := by
  show (if hg : (1 : ArithmeticGaloisGroup F₀ Qb).1 ∈ ArithmeticGaloisGroup F Qb then _ else _) = _
  rw [dif_pos (show (1 : ArithmeticGaloisGroup F₀ Qb).1 ∈ ArithmeticGaloisGroup F Qb from (ArithmeticGaloisGroup F Qb).one_mem)]; exact act_one' act 1 rfl _ y₁

theorem mk_e {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (y₁ y₂ : T) : (mk act hq he y₁ y₂).1 e = y₂ := by
  show (if hg : e.1 ∈ ArithmeticGaloisGroup F Qb then _ else _) = _
  rw [dif_neg he]; exact act_one' act _ (mul_inv_cancel e) _ y₂

theorem fin_Y [Finite T] {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) : Finite (Y F₀ act) :=
  Finite.of_injective (fun f : Y F₀ act => (f.1 1, f.1 e)) fun _ _ h =>
    ext2 act hq he (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem core (hle : F₀ ≤ F) {O : Set T} (hT : Y.TrO act F₀ O) {x₀ : T} (hx : x₀ ∈ O) {e : ArithmeticGaloisGroup F₀ Qb}
    (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (f : Y F₀ act) (h1 : f.1 1 ∈ O) (h2 : f.1 e ∈ O) :
    ∃ h : ArithmeticGaloisGroup F₀ Qb, Geo h.1 ∧ f = h • mk act hq he x₀ x₀ := by
  obtain ⟨h₁, g₁, m₁, c₁⟩ := hT x₀ hx (f.1 1) h1
  obtain ⟨h₂, g₂, m₂, c₂⟩ := hT x₀ hx (f.1 e) h2
  have gk : Geo (e⁻¹ * upF hle h₂ * e⁻¹⁻¹).1 := geo_conj _ _ g₂
  have gh : Geo (upF hle h₁ * (e⁻¹ * upF hle h₂ * e⁻¹⁻¹)).1 := geo_mul g₁ gk
  refine ⟨_, gh, ext2 act hq he ?_ ?_⟩
  · rw [smul_val, one_mul, ev_H act _ _ (mem_ar_of_geo _ gh), mk_one,
      act_mul act (upF hle h₁) _ h₁.2 (mem_ar_of_geo _ gk)]
    rw [c₂ (e⁻¹).1 (e⁻¹).2 (inv_H he) _ rfl x₀ hx]; exact m₁.symm
  · have hc : e * (upF hle h₁ * (e⁻¹ * upF hle h₂ * e⁻¹⁻¹)) = e * upF hle h₁ * e⁻¹ * upF hle h₂ * e := by group
    have g3 : Geo (e * upF hle h₁ * e⁻¹).1 := geo_conj _ _ g₁
    have m₂' : act ⟨(upF hle h₂).1, h₂.2⟩ x₀ = f.1 e := m₂
    rw [smul_val, hc, ev_mul act _ (e * upF hle h₁ * e⁻¹ * upF hle h₂) e ((ArithmeticGaloisGroup F Qb).mul_mem (mem_ar_of_geo _ g3) h₂.2), mk_e,
      act_mul act _ (upF hle h₂) (mem_ar_of_geo _ g3) h₂.2, m₂']
    exact (c₁ e.1 e.2 he _ rfl _ h2).symm

theorem f0_mem {a : Qb} {p₀ : PlaceOverPoint₂ a} {O : Set T} (hS : Y.StO act p₀ O) {x₀ : T} (hx : x₀ ∈ O) {e : ArithmeticGaloisGroup F₀ Qb}
    (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (hpe : Pres p₀ e) (g : ArithmeticGaloisGroup F₀ Qb) (hg : Pres p₀ g) : (mk act hq he x₀ x₀).1 g ∈ O := by
  by_cases h : g.1 ∈ ArithmeticGaloisGroup F Qb
  · rw [ev_H act _ g h, mk_one]; exact hS ⟨g.1, h⟩ (rs g) (decOn_restrictConstants hg) x₀ hx
  · have h' := two_H' hq g e h he
    rw [show g = g * e⁻¹ * e by group, ev_mul act _ _ _ h', mk_e]
    exact hS ⟨_, h'⟩ (rs (g * e⁻¹)) (decOn_restrictConstants (pres_mul hg (pres_inv hpe))) x₀ hx

end ModularityOverCMFields.CoinducedCover
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory MoretBaillyTheory.SimpleRootsOfFibre
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.CoinducedCover

variable {F₀ F : Fld} {T : Type} (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T)

theorem eval_fix (σ : Qb ≃+* Qb) {a : Qb} (hfix : σ a = a) (q : Qb[X]) :
    eval a (Polynomial.mapEquiv σ q) = σ (eval a q) := by
  rw [Polynomial.mapEquiv_apply, eval_map]
  conv_lhs => rw [← hfix]
  exact eval₂_at_apply _ _

theorem ex_pull {a : Qb} (p : PlaceOverPoint₂ a) (g : ArithmeticGaloisGroup F₀ Qb) (hfix : ind g a = a) :
    ∃ p' : PlaceOverPoint₂ a, ∀ z, z ∈ p'.O ↔ g.1 z ∈ p.O :=
  ⟨ValuationIntegrality.pull p (ind g).toRingEquiv (Polynomial.mapEquiv (ind g).toRingEquiv) (eval_fix _ hfix) g.1
    (fun q => by rw [Polynomial.mapEquiv_apply]; exact ar_apply_polynomial g q), fun _ => ValuationSubring.mem_comap⟩

theorem lift (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) (τ : F₀) (p : PlaceOverPoint₂ (algebraMap F₀ Qb τ)) (σ : Qb ≃ₐ[F₀] Qb) :
    ∃ g : ArithmeticGaloisGroup F₀ Qb, Pres p g ∧ ind g = σ := by
  obtain ⟨g, hg, hp, -⟩ := dec Qb (algebraMap F₀ Qb τ) p σ.toRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
    (eval_fix _ (σ.commutes τ))
  have hA : g ∈ ArithmeticGaloisGroup F₀ Qb := fun q => by
    rw [hg, Polynomial.mapEquiv_apply, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun c => σ.commutes c
  refine ⟨⟨g, hA⟩, hp, ?_⟩
  ext c
  exact ind_eq_of ⟨g, hA⟩ σ (fun c => by
    rw [constantHom_apply₂, constantHom_apply₂]; show g _ = _; rw [hg, Polynomial.mapEquiv_apply, Polynomial.map_C]; rfl) c

theorem decOn_geo {a : Qb} {p : PlaceOverPoint₂ a} {g : ArithmeticGaloisGroup F₀ Qb} (hp : Pres p g) (hg : Geo g.1) :
    DecOn p g.1 Set.univ id := ⟨hp, fun c _ => hg (C c)⟩

theorem cc_two {c : G} (hc : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  exact AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ, star_star]; rfl)

variable (hq : IsQuadraticExtensionFld F₀ F)
include hq

theorem orb (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) {O : Set T} (hT : Y.TrO act F₀ O) {τ₀ : F₀} {p₀ : PlaceOverPoint₂ (algebraMap F₀ Qb τ₀)}
    (hS : Y.StO act p₀ O) {x₀ : T} (hx : x₀ ∈ O) {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (hpe : Pres p₀ e)
    (γ : ArithmeticGaloisGroup F₀ Qb) : ∃ h : ArithmeticGaloisGroup F₀ Qb, Geo h.1 ∧ γ • mk act hq he x₀ x₀ = h • mk act hq he x₀ x₀ := by
  obtain ⟨g, hg, hi⟩ := lift dec τ₀ p₀ (ind γ)
  obtain ⟨h', gh', eh'⟩ := core act hq hq.le hT hx he (g • mk act hq he x₀ x₀)
    (by rw [smul_val, one_mul]; exact f0_mem act hq hS hx he hpe g hg)
    (by rw [smul_val]; exact f0_mem act hq hS hx he hpe _ (pres_mul hpe hg))
  refine ⟨γ * g⁻¹ * h', geo_mul (geometric_of_restrictConstants_eq_one ?_) gh', ?_⟩
  · have : rs γ = rs g := by ext c; simp [restrictConstants_apply, hi]
    rw [restrictConstants_mul, restrictConstants_inv, this, mul_inv_cancel]
  · rw [mul_smul, ← eh', ← mul_smul, inv_mul_cancel_right]

theorem inertia_smul_eq_of_isUnramifiedOver {τ : F₀} (p : PlaceOverPoint₂ (algebraMap F₀ Qb τ)) (hU : Y.IsUnramifiedOver₂ act (algebraMap F₀ Qb τ)) {e : ArithmeticGaloisGroup F₀ Qb}
    (he : e.1 ∉ ArithmeticGaloisGroup F Qb) (h : ArithmeticGaloisGroup F₀ Qb) (hh : DecOn p h.1 Set.univ id) (f : Y F₀ act) : h • f = f := by
  have gh : Geo h.1 := geometric_of_restrictConstants_eq_one (by ext c; exact restrictConstants_eq_of_decOn hh c)
  obtain ⟨p', hp'⟩ := ex_pull p e⁻¹ ((ind e⁻¹).commutes τ)
  have gk : Geo (e * h * e⁻¹).1 := geo_conj _ _ gh
  have hk : DecOn p' (e * h * e⁻¹).1 Set.univ id := by
    refine decOn_geo (fun z => ?_) gk
    rw [hp', hp']
    have : (e⁻¹ * (e * h * e⁻¹)).1 z = (h * e⁻¹).1 z := by rw [show e⁻¹ * (e * h * e⁻¹) = h * e⁻¹ by group]
    exact this ▸ hh.1 _
  apply ext2 act hq he
  · rw [smul_val, one_mul, ev_H act f h (mem_ar_of_geo _ gh), hU p ⟨h.1, _⟩ hh]; rfl
  · rw [smul_val, show e * h = e * h * e⁻¹ * e by group, ev_mul act f _ e (mem_ar_of_geo _ gk),
      hU p' ⟨_, mem_ar_of_geo _ gk⟩ hk]; rfl

end ModularityOverCMFields.CoinducedCover
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory MoretBaillyTheory.SimpleRootsOfFibre
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.CoinducedCover

variable {F₀ F : Fld} {T : Type} (act : ArithmeticGaloisGroup F Qb →* Equiv.Perm T) (hq : IsQuadraticExtensionFld F₀ F)
include hq

theorem coinduced_open_stabilizer (hO : Y.HasOpenKernel₂ act) {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb) :
    ∃ Z : Finset (AlgClosureRatFunc Qb), ∀ g : ArithmeticGaloisGroup F₀ Qb, (∀ z ∈ Z, g.1 z = z) → ∀ f : Y F₀ act, g • f = f := by
  obtain ⟨Z₀, hZ₀⟩ := hO
  have := hq.fd
  let b := Module.finBasis ℚ F
  refine ⟨Z₀ ∪ Z₀.image (e⁻¹).1 ∪ Finset.univ.image (fun i => cH Qb ((b i : F) : Qb)), fun g hg f => ?_⟩
  have hgF : g.1 ∈ ArithmeticGaloisGroup F Qb := by
    rw [mem_H_iff, mem_gal]
    intro x hx
    have hb : ∀ i, rs g ((b i : F) : Qb) = (b i : Qb) := fun i => by
      have h1 := hg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [ind_spec] at h1
      exact cH_injective _ _ h1
    have := Module.Basis.ext b (f₁ := (rs g).toLinearMap ∘ₗ F.val.toLinearMap) (f₂ := F.val.toLinearMap) hb
    exact LinearMap.congr_fun this ⟨x, hx⟩
  have hk : (e * g * e⁻¹).1 ∈ ArithmeticGaloisGroup F Qb := by
    rw [mem_H_iff, restrictConstants_mul, restrictConstants_mul, restrictConstants_inv]; exact conj_gal hq (restrictConstants_mem_gal e) ((mem_H_iff g).1 hgF)
  have hfix : ∀ z ∈ Z₀, (e * g * e⁻¹).1 z = z := fun z hz => by
    show e.1 (g.1 ((e⁻¹).1 z)) = z
    rw [hg _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))]
    exact e.1.apply_symm_apply z
  apply ext2 act hq he
  · rw [smul_val, one_mul, ev_H act f g hgF, hZ₀ ⟨g.1, hgF⟩ (fun z hz => hg z (by simp [hz]))]; rfl
  · rw [smul_val, show e * g = e * g * e⁻¹ * e by group, ev_mul act f _ e hk, hZ₀ ⟨_, hk⟩ hfix]; rfl

theorem exists_coinduced_local_fixed_point {τ : F₀} {p p' : PlaceOverPoint₂ (algebraMap F₀ Qb τ)} {e : ArithmeticGaloisGroup F₀ Qb} (he : e.1 ∉ ArithmeticGaloisGroup F Qb)
    (hpp : ∀ z, e.1 z ∈ p'.O ↔ z ∈ p.O) {P : Ideal Zb} (hloc : AutomorphyLiftingStatement.loc F₀ P ≤ Gal F) {O : Set T}
    (h1 : Y.HasFixedPointOverPlace act p (AutomorphyLiftingStatement.loc F P) O) (h2 : Y.HasFixedPointOverPlace act p' (AutomorphyLiftingStatement.loc F (rs e • P)) O) :
    ∃ f : Y F₀ act, f.1 1 ∈ O ∧ f.1 e ∈ O ∧
      ∀ σ ∈ AutomorphyLiftingStatement.loc F₀ P, ∀ g : ArithmeticGaloisGroup F₀ Qb, DecOn p g.1 Set.univ σ → g • f = f := by
  obtain ⟨y₁, hy₁, fy₁⟩ := h1
  obtain ⟨y₂, hy₂, fy₂⟩ := h2
  refine ⟨mk act hq he y₁ y₂, by rw [mk_one]; exact hy₁, by rw [mk_e]; exact hy₂, fun σ hσ g hg => ?_⟩
  have hrs : rs g = σ := by ext c; exact restrictConstants_eq_of_decOn hg c
  have hσF : σ ∈ Gal F := hloc hσ
  have hσP : σ ∈ Dec P := (Subgroup.mem_inf.1 hσ).1
  have hσP' : σ • P = P := hσP
  have hgH : g.1 ∈ ArithmeticGaloisGroup F Qb := by rw [mem_H_iff, hrs]; exact hσF
  have hk : (e * g * e⁻¹).1 ∈ ArithmeticGaloisGroup F Qb := by
    rw [mem_H_iff, restrictConstants_mul, restrictConstants_mul, restrictConstants_inv, hrs]; exact conj_gal hq (restrictConstants_mem_gal e) hσF
  have hd : (rs e * σ * (rs e)⁻¹) • (rs e • P) = rs e • P := by
    rw [smul_smul, inv_mul_cancel_right, mul_smul, hσP']
  have hmem : rs e * σ * (rs e)⁻¹ ∈ AutomorphyLiftingStatement.loc F (rs e • P) :=
    Subgroup.mem_inf.2 ⟨hd, conj_gal hq (restrictConstants_mem_gal e) hσF⟩
  have hdec : DecOn p' (e * g * e⁻¹).1 Set.univ (rs e * σ * (rs e)⁻¹ : G) := by
    refine ⟨fun z => ?_, fun c _ => ?_⟩
    · show e.1 (g.1 ((e⁻¹).1 z)) ∈ p'.O ↔ z ∈ p'.O
      rw [hpp, hg.1, ← hpp]
      show e.1 (e.1.symm z) ∈ p'.O ↔ _
      rw [RingEquiv.apply_symm_apply]
    · have := ind_spec (e * g * e⁻¹) c
      rw [constantHom_apply₂, constantHom_apply₂] at this
      rw [this, ← restrictConstants_apply, restrictConstants_mul, restrictConstants_mul, restrictConstants_inv, hrs]
  apply ext2 act hq he
  · rw [smul_val, one_mul, ev_H act _ g hgH, mk_one]
    exact fy₁ σ (Subgroup.mem_inf.2 ⟨hσP, hσF⟩) ⟨g.1, hgH⟩ hg
  · rw [smul_val, show e * g = e * g * e⁻¹ * e by group, ev_mul act _ _ e hk, mk_e]
    exact fy₂ _ hmem ⟨_, hk⟩ hdec

theorem smul_mk_self_of_decOn {τ : F₀} {p : PlaceOverPoint₂ (algebraMap F₀ Qb τ)} (hU : Y.IsUnramifiedOver₂ act (algebraMap F₀ Qb τ)) {c : G} (hc : IsComplexConjugation₄ c)
    {E : ArithmeticGaloisGroup F₀ Qb} (hpE : Pres p E) (hE : rs E = c) (hEH : E.1 ∉ ArithmeticGaloisGroup F Qb) (x₀ : T) (g : ArithmeticGaloisGroup F₀ Qb)
    (hg : DecOn p g.1 Set.univ c) : g • mk act hq hEH x₀ x₀ = mk act hq hEH x₀ x₀ := by
  have hrs : rs g = c := by ext z; exact restrictConstants_eq_of_decOn hg z
  have g1 : Geo (g * E⁻¹).1 := geometric_of_restrictConstants_eq_one (by rw [restrictConstants_mul, restrictConstants_inv, hrs, hE, mul_inv_cancel])
  have g2 : Geo (E * g).1 := geometric_of_restrictConstants_eq_one (by rw [restrictConstants_mul, hrs, hE, cc_two hc])
  apply ext2 act hq hEH
  · rw [smul_val, one_mul, show g = g * E⁻¹ * E by group, ev_mul act _ _ E (mem_ar_of_geo _ g1), mk_e, mk_one,
      hU p ⟨_, mem_ar_of_geo _ g1⟩ (decOn_geo (pres_mul (pres_of hg) (pres_inv hpE)) g1)]; rfl
  · rw [smul_val, ev_H act _ (E * g) (mem_ar_of_geo _ g2), mk_one, mk_e,
      hU p ⟨_, mem_ar_of_geo _ g2⟩ (decOn_geo (pres_mul hpE (pres_of hg)) g2)]; rfl

end ModularityOverCMFields.CoinducedCover
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule MoretBaillyTheory MoretBaillyTheory.SimpleRootsOfFibre
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.CoinducedCover

def toF {F₀ : Fld} (s : G) (hs : s ∈ Gal F₀) : Qb ≃ₐ[F₀] Qb :=
  { s with commutes' := fun r => mem_gal.1 hs r r.2 }

theorem rs_eq_of_ind_eq_toF {F₀ : Fld} {s : G} {hs : s ∈ Gal F₀} {g : ArithmeticGaloisGroup F₀ Qb} (h : ind g = toF s hs) : rs g = s := by
  ext c; show ind g c = s c; rw [h]; rfl

end ModularityOverCMFields.CoinducedCover

namespace ModularityOverCMFields.Y
open ModularityOverCMFields.CoinducedCover

theorem moret_bailly_weil_restriction_reduction : MoretBaillyWeilRestrictionReduction := by
  intro moretBaillyTotallyReal_holds placeExtension_holds dec F₀ F S hcm hS hSd T _ act O d τ₀ p₀ hne hO hT hSt hd hU τ m hP
  have hq := hcm.qd
  obtain ⟨s, hs, hsF⟩ := hq.ne
  obtain ⟨e, hpe, hie⟩ := lift dec τ₀ p₀ (toF s hs)
  have he : e.1 ∉ ArithmeticGaloisGroup F Qb := by rw [mem_H_iff, rs_eq_of_ind_eq_toF hie]; exact hsF
  obtain ⟨x₀, hx₀⟩ := hne
  have := fin_Y act hq he
  obtain ⟨f₀, hf₀⟩ : ∃ f, f = mk act hq he x₀ x₀ := ⟨_, rfl⟩
  let X := MulAction.orbit (ArithmeticGaloisGroup F₀ Qb) f₀
  have horb : ∀ x : X, ∃ h : ArithmeticGaloisGroup F₀ Qb, Geo h.1 ∧ x.1 = h • f₀ := fun x => by
    obtain ⟨γ, hγ⟩ := x.2
    obtain ⟨h, gh, eh⟩ := orb act hq dec hT hSt hx₀ he hpe γ
    rw [← hf₀] at eh
    exact ⟨h, gh, hγ.symm.trans eh⟩
  have inX : ∀ f : Y F₀ act, f.1 1 ∈ O → f.1 e ∈ O → f ∈ X := fun f h1 h2 => by
    obtain ⟨h, -, eh⟩ := core act hq hq.le hT hx₀ he f h1 h2
    rw [← hf₀] at eh
    exact ⟨h, eh.symm⟩
  let φ := MulAction.toPermHom (ArithmeticGaloisGroup F₀ Qb) X
  have pe : ∀ g : ArithmeticGaloisGroup F₀ Qb, (∀ f : Y F₀ act, g • f = f) → φ g = 1 := fun g h =>
    Equiv.ext fun x => Subtype.ext (h x.1)
  have hopn : ∃ Z : Finset (AlgClosureRatFunc Qb), ∀ g : ArithmeticGaloisGroup F₀ Qb, (∀ z ∈ Z, g.1 z = z) → φ g = 1 := by
    obtain ⟨Z, hZ⟩ := coinduced_open_stabilizer act hq hO he
    exact ⟨Z, fun g hg => pe g (hZ g hg)⟩
  have htr : ∀ x y : X, ∃ h : ArithmeticGaloisGroup F₀ Qb, Geo h.1 ∧ φ h • x = y := fun x y => by
    obtain ⟨hx, gx, ex⟩ := horb x
    obtain ⟨hy, gy, ey⟩ := horb y
    refine ⟨hy * hx⁻¹, geo_mul gy (geo_inv gx), Subtype.ext ?_⟩
    show (hy * hx⁻¹) • x.1 = y.1
    rw [ex, ey, smul_smul, inv_mul_cancel_right]
  have href : ∀ P, ∃ (p : PlaceOverPoint₂ (algebraMap F₀ Qb (τ P))) (x : X),
      P ∈ S → m P ≠ 0 ∧ ReferencePoint φ d (AutomorphyLiftingStatement.loc F₀ P) (τ P) p x := by
    intro P
    by_cases hPS : P ∈ S
    · obtain ⟨hm, hdP, hUP, alt⟩ := hP P hPS
      have key : ∀ {τ' : F₀} (p p' : PlaceOverPoint₂ (algebraMap F₀ Qb τ')), Y.IsUnramifiedOver₂ act (algebraMap F₀ Qb τ') →
          d.eval τ' ≠ 0 → (∀ z, e.1 z ∈ p'.O ↔ z ∈ p.O) → Y.HasFixedPointOverPlace act p (AutomorphyLiftingStatement.loc F P) O →
          Y.HasFixedPointOverPlace act p' (AutomorphyLiftingStatement.loc F (rs e • P)) O → ∃ x : X, ReferencePoint φ d (AutomorphyLiftingStatement.loc F₀ P) τ' p x := by
        intro τ' p p' hU' hd' hpp h1 h2
        obtain ⟨f, f1, f2, hf⟩ := exists_coinduced_local_fixed_point act hq he hpp (hS P hPS).2 h1 h2
        exact ⟨⟨f, inX f f1 f2⟩, ⟨fun h hh => pe h (inertia_smul_eq_of_isUnramifiedOver act hq p hU' he h hh),
          fun σ hσ g hg => Subtype.ext (hf σ hσ g hg), hd'⟩⟩
      rcases alt with ⟨hτ, hfx⟩ | hfx
      · have h1 := hfx 1 (Gal F₀).one_mem
        rw [one_smul] at h1
        obtain ⟨x, hx⟩ := key p₀ p₀ hU hd hpe h1 (hfx _ (restrictConstants_mem_gal e))
        rw [hτ]
        exact ⟨p₀, x, fun _ => ⟨hm, hx⟩⟩
      · obtain ⟨p⟩ := (placeExtension_holds Qb).1 (algebraMap F₀ Qb (τ P))
        obtain ⟨p', hp'⟩ := ex_pull p e⁻¹ ((ind e⁻¹).commutes (τ P))
        have h1 := hfx p 1 (Gal F₀).one_mem
        rw [one_smul] at h1
        obtain ⟨x, hx⟩ := key p p' hUP hdP (fun z => by
          rw [hp']; show e.1.symm (e.1 z) ∈ _ ↔ _; rw [RingEquiv.symm_apply_apply]) h1 (hfx p' _ (restrictConstants_mem_gal e))
        exact ⟨p, x, fun _ => ⟨hm, hx⟩⟩
    · obtain ⟨p⟩ := (placeExtension_holds Qb).1 (algebraMap F₀ Qb (τ P))
      exact ⟨p, ⟨f₀, MulAction.mem_orbit_self f₀⟩, fun h => absurd h hPS⟩
  choose pP xP hPx using href
  have hcc : ∀ c : G, IsComplexConjugation₄ c → ∃ (τ' : F₀) (p : PlaceOverPoint₂ (algebraMap F₀ Qb τ')) (x : X), ReferencePoint φ d {c} τ' p x := by
    intro c hc
    by_cases hcF : c ∈ Gal F₀
    · obtain ⟨E, hpE, hiE⟩ := lift dec τ₀ p₀ (toF c hcF)
      have hrE : rs E = c := rs_eq_of_ind_eq_toF hiE
      have hEH : E.1 ∉ ArithmeticGaloisGroup F Qb := by rw [mem_H_iff, hrE]; exact hcm.cx c hc
      have hin : mk act hq hEH x₀ x₀ ∈ X :=
        inX _ (by rw [mk_one]; exact hx₀) (f0_mem act hq hSt hx₀ hEH hpE e hpe)
      refine ⟨τ₀, p₀, ⟨_, hin⟩, ⟨fun h hh => pe h (inertia_smul_eq_of_isUnramifiedOver act hq p₀ hU he h hh), fun σ hσ g hg => ?_, hd⟩⟩
      have hg' : DecOn p₀ g.1 Set.univ c := by
        have e1 : σ = c := hσ
        rw [← e1]; exact hg
      exact Subtype.ext (smul_mk_self_of_decOn act hq hU hc hpE hrE hEH x₀ g hg')
    · refine ⟨τ₀, p₀, ⟨f₀, MulAction.mem_orbit_self f₀⟩,
        ⟨fun h hh => pe h (inertia_smul_eq_of_isUnramifiedOver act hq p₀ hU he h hh), fun σ hσ g hg => ?_, hd⟩⟩
      have e1 : rs g = c := (AlgEquiv.ext (restrictConstants_eq_of_decOn hg)).trans hσ
      exact absurd (e1 ▸ restrictConstants_mem_gal g) hcF
  obtain ⟨N, a, p, x, hGO, hTR, haN, hda, hfix, hPs⟩ := moretBaillyTotallyReal_holds F₀ hcm.tr S (fun P hP => (hS P hP).1) hSd
    (Equiv.Perm X) X φ d hopn htr τ m pP xP (fun P hP => hPx P hP) hcc
  obtain ⟨h, gh, eh⟩ := horb x
  obtain ⟨p', hp'⟩ := ex_pull p h (by rw [(geo_iff h).1 gh]; rfl)
  refine ⟨N, a, p', x₀, hx₀, hGO, hTR, haN, hda, fun g hg => ?_, fun P hP g hgP => (hPs P hP).1 g hgP⟩
  have hc : DecOn p (h * upF hq.le g * h⁻¹).1 N id := by
    refine ⟨fun z => ?_, fun c hc => ?_⟩
    · show h.1 (g.1 ((h⁻¹).1 z)) ∈ p.O ↔ z ∈ p.O
      rw [← hp', hg.1, hp']
      show h.1 (h.1.symm z) ∈ p.O ↔ _
      rw [RingEquiv.apply_symm_apply]
    · show h.1 (g.1 ((h⁻¹).1 _)) = _
      rw [geo_inv gh (C c), hg.2 c hc]; exact gh _
  have e1 := congrArg Subtype.val (hfix _ hc)
  change (h * upF hq.le g * h⁻¹) • x.1 = x.1 at e1
  rw [eh, smul_smul, inv_mul_cancel_right, mul_smul, smul_left_cancel_iff] at e1
  have e2 := congrArg (fun f : Y F₀ act => f.1 1) e1
  simp only [smul_val, one_mul] at e2
  rw [ev_H act f₀ (upF hq.le g) g.2, hf₀, mk_one] at e2
  exact e2

end ModularityOverCMFields.Y

end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve MoretBaillyTheory MoretBaillyTheory.WeierstrassNormalFormTorsion
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.MoretBaillyTwistedModularLemmas

lemma conj_mem_localGroup_of_smul {F : Fld} {P : Ideal Zb} {g x : G} (hg : g ∈ Gal F) (hx : x ∈ AutomorphyLiftingStatement.loc F (g • P)) :
    g⁻¹ * x * g ∈ AutomorphyLiftingStatement.loc F P := by
  refine ⟨?_, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) hx.2) hg⟩
  have : x • g • P = g • P := hx.1
  change (g⁻¹ * x * g) • P = P
  rw [mul_smul, mul_smul, this, inv_smul_smul]

lemma hom_eq_conj_map_conj {F : Fld} {M : Type} [Group M] {r : G → M} (hr : IsHom (Gal F) r) {g x : G} (hg : g ∈ Gal F)
    (hx : x ∈ Gal F) : r x = r g * r (g⁻¹ * x * g) * (r g)⁻¹ := by
  have h1 : g⁻¹ * x * g ∈ Gal F := (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) hx) hg
  rw [← hr g hg _ h1, show g * (g⁻¹ * x * g) = x * g by group, hr x hx g hg]
  group

lemma local_iso_smul {l : ℕ} {F : Fld} {P : Ideal Zb} {g : G} {a b : Rep 2 (ZMod l)} (ha : IsHom (Gal F) a)
    (hb : IsHom (Gal F) b) (hg : g ∈ Gal F) (h : Iso (AutomorphyLiftingStatement.loc F P) a b) : Iso (AutomorphyLiftingStatement.loc F (g • P)) a b := by
  obtain ⟨X, hX⟩ := h
  refine ⟨b g * X * (a g)⁻¹, fun x hx => ?_⟩
  rw [hom_eq_conj_map_conj hb hg hx.2, hom_eq_conj_map_conj ha hg hx.2, hX _ (conj_mem_localGroup_of_smul hg hx)]
  group

lemma local_centralizer_smul {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {g : G} {r : Rep 2 (ZMod l)}
    (hr : IsHom (Gal F) r) (hg : g ∈ Gal F) (h : Cen (AutomorphyLiftingStatement.loc F P) r) : Cen (AutomorphyLiftingStatement.loc F (g • P)) r := by
  intro d
  obtain ⟨Z, hZ, hc⟩ := h d
  refine ⟨r g * Z * (r g)⁻¹, ?_, fun x hx => ?_⟩
  · have e : Matrix.GeneralLinearGroup.det (r g * Z * (r g)⁻¹) = Matrix.GeneralLinearGroup.det Z := by
      rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det (r g)), mul_inv_cancel_right]
    rw [← hZ]
    exact congrArg Units.val e
  · have hy := hc _ (conj_mem_localGroup_of_smul hg hx)
    rw [hom_eq_conj_map_conj hr hg hx.2]
    generalize r (g⁻¹ * x * g) = y at hy
    calc r g * Z * (r g)⁻¹ * (r g * y * (r g)⁻¹) = r g * (Z * y) * (r g)⁻¹ := by group
      _ = r g * (y * Z) * (r g)⁻¹ := by rw [hy]
      _ = _ := by group

lemma isHom_reduction {l : ℕ} [Fact l.Prime] {F : Fld} {ρ : Rep 2 ℤ_[l]} (hρ : IsHom (Gal F) ρ) : IsHom (Gal F) (md ρ) :=
  fun a ha b hb => by simp [md, hρ a ha b hb]

lemma torIso_local_smul (existenceProperty : EllipticTateModule.T.TateModuleExistence) {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {g : G} {A : WeierstrassCurve Qb}
    {r : Rep 2 (ZMod l)} (hA : IsEllipticCurveOver F A) (hr : IsHom (Gal F) r) (hg : g ∈ Gal F)
    (h : TorIso F (AutomorphyLiftingStatement.loc F P) A r) : TorIso F (AutomorphyLiftingStatement.loc F (g • P)) A r := fun e ρ hT =>
  local_iso_smul (isHom_reduction (((existenceProperty F A hA).2.2.2.2 l).2 e ρ hT).1) hr hg (h e ρ hT)

lemma basis_equivariance_local_smul (hpm : EllipticTateModule.T.PointMapAdditive) (existenceProperty : EllipticTateModule.T.TateModuleExistence) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb}
    {g : G} {A : WeierstrassCurve Qb} {r : Rep 2 (ZMod l)} (hA : IsEllipticCurveOver F A) (hr : IsHom (Gal F) r) (hg : g ∈ Gal F)
    (hi : TorIso F (AutomorphyLiftingStatement.loc F P) A r) (hc : Cen (AutomorphyLiftingStatement.loc F P) r) :
    ∀ γ, IsTorsionBasis₂ (nf A) l γ → SEq (nf A) γ (AutomorphyLiftingStatement.loc F (g • P)) r :=
  loc_seq hpm existenceProperty torsionBasisReduction_of hA inf_le_right (torIso_local_smul existenceProperty hA hr hg hi) (local_centralizer_smul hr hg hc)

lemma localGroup_smul_le_gal {F N : Fld} {P : Ideal Zb} {g : G} (hN : GalOver F N) (hg : g ∈ Gal F)
    (h : AutomorphyLiftingStatement.loc F P ≤ Gal N) : AutomorphyLiftingStatement.loc F (g • P) ≤ Gal N := fun x hx => by
  have := hN.2 g hg _ (h (conj_mem_localGroup_of_smul hg hx))
  simpa [mul_assoc] using this

lemma exists_goodAt_smul {F : Fld} {P : Ideal Zb} {g : G} {A : WeierstrassCurve Qb} {a : ℤ} (hA : IsEllipticCurveOver F A) (hP : P.IsMaximal)
    (hg : g ∈ Gal F) (h : GoodAt F A P a) : ∃ a, GoodAt F (nf A) (g • P) a := by
  obtain ⟨a', h'⟩ := EllipticTateModule.GoodReductionValuationRing.conj hA hP h hg
  exact ⟨a', goodAt_nf hA h'⟩

lemma sl_move {p : ℕ} [Fact p.Prime] (w : Fin 2 → ZMod p) (hw : w ≠ 0) :
    ∃ s : GL (Fin 2) (ZMod p), s.val.det = 1 ∧ ∀ c : ZMod p, s.val *ᵥ w ≠ c • w := by
  by_cases hb : w 1 = 0
  · have ha : w 0 ≠ 0 := fun h => hw (by ext i; fin_cases i <;> simp [h, hb])
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [Matrix.det_fin_two]),
      by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two], fun c e => ha ?_⟩
    have := congrFun e 1
    simpa [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb] using this
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two], fun c e => hb ?_⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have c1 : c = 1 := by
      have : (c - 1) * w 1 = 0 := by linear_combination -e1
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact (hb h).elim
    subst c1
    linear_combination e0

lemma irb {l : ℕ} [Fact l.Prime] {F : Fld} {E : WeierstrassCurve Qb} {β : (Fin 2 → ZMod l) →+ Pt E}
    {ρ : Rep 2 ℤ_[l]} (hE : ∀ g ∈ Gal F, Eqv E β 1 g (md ρ g).val) (hf : Full F ρ) : Y.Irb F E β := by
  intro w hw
  obtain ⟨s, hs, hm⟩ := sl_move w hw
  obtain ⟨g, hg, rfl⟩ := hf s hs
  exact ⟨g, hg.1, _, hE g hg.1, hm⟩

end ModularityOverCMFields.MoretBaillyTwistedModularLemmas
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve MoretBaillyTheory MoretBaillyTheory.WeierstrassNormalFormTorsion
open PolarisedDeformation (kp Spl)
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.MoretBaillyTwistedModularLemmas

lemma definedOver_one {F : Fld} (h : FiniteDimensional ℚ F) : IsEllipticCurveOver F E₁ :=
  ⟨h, zero_mem F, zero_mem F, zero_mem F, neg_mem (one_mem F), zero_mem F, by
    simp [E₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]⟩

theorem core (hpm : EllipticTateModule.T.PointMapAdditive) (existenceProperty : EllipticTateModule.T.TateModuleExistence) (tdet : EllipticTateModule.T.TateDeterminantCyclotomic) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) (yq : Y.YQc) : MoretBaillyTwistedModularCM := by
  intro l l' _ _ F W e ρ e' ρ' r S A hF hW hl hl' hll hT hfull hT' hfull' hrz hrdet hS
  have hl2 : l ≠ 2 := by omega
  have hl'2 : l' ≠ 2 := by omega
  obtain ⟨tk, Q, hcc, -, -, -, -⟩ := FrobeniusEigenvalueRoots.p3 F hF
  have hGle : Gal F ≤ Gal (kp F) := Gal_anti Q.le
  obtain ⟨hadd, -, -, htf, htl⟩ := existenceProperty F W hW
  obtain ⟨hρhom, -, hρtf, -⟩ := (htl l).2 e ρ hT
  obtain ⟨hρ'hom, -, -, -⟩ := (htl l').2 e' ρ' hT'
  obtain ⟨β₁, hβ₁, hβ₁E⟩ := tate_basis hT hadd
  obtain ⟨ε, hε⟩ := nf_e hpm hW
  have hβ := isTorsionBasis_comp_addEquiv_symm ε hβ₁
  have hβE : ∀ g ∈ Gal F, Eqv (nf W) (ε.symm.toAddMonoidHom.comp β₁) 1 g (md ρ g).val :=
    fun g hg => eqv_e ε (hε g hg) (hβ₁E g hg)
  obtain ⟨β₁', hβ₁', hβ₁'E⟩ := tate_basis hT' hadd
  have hβ' := isTorsionBasis_comp_addEquiv_symm ε hβ₁'
  have hβ'E : ∀ g ∈ Gal F, Eqv (nf W) (ε.symm.toAddMonoidHom.comp β₁') 1 g (md ρ' g).val :=
    fun g hg => eqv_e ε (hε g hg) (hβ₁'E g hg)
  have hmd1 : ∀ g ∈ Gal F, g ∈ Gal (tf F W l) → md ρ g = 1 := fun g hg hg' =>
    md_eq_one_of_dvd_sub_one₂ ρ g ((hρtf 1 g hg).1 (by rw [pow_one]; exact hg'))
  have hmh := isHom_reduction hρhom
  have hmdz : IsOpenKernelHom (Gal F) (md ρ) := ⟨hmh, tf F W l,
    (htf l (Fact.out : l.Prime).ne_zero).1, fun g hg => hmd1 g hg.1 hg.2⟩
  have hE₁ : IsEllipticCurveOver F E₁ := definedOver_one hW.fd
  have d0 : ∀ g ∈ Gal F, ∀ M, Eqv (nf W) (ε.symm.toAddMonoidHom.comp β₁) 1 g M → M.det = (md ρ g).val.det :=
    fun g hg M hM => by rw [eqv_unique hβ.1 hM (hβE g hg)]
  have d1 : ∀ g ∈ Gal F, ∀ M, Eqv (nf W) (ε.symm.toAddMonoidHom.comp β₁') 1 g M → M.det = (r g).val.det :=
    fun g hg M hM => by
      rw [eqv_unique hβ'.1 hM (hβ'E g hg), det_reduction_eq_toZMod_det, tdet l' F W e' ρ' hW hT' g hg, hrdet g hg]; rfl
  have p0 : l.Prime ∧ l ≠ 2 := ⟨Fact.out, hl2⟩
  have p1 : l'.Prime ∧ l' ≠ 2 := ⟨Fact.out, hl'2⟩
  have i0 := irb hβE hfull
  have i1 := irb hβ'E hfull'
  obtain ⟨S', hS'S, hS'p, hS'c⟩ := reps (kp F) S
  obtain ⟨N, A', hle, hTR, hOv, hloc', hα⟩ := yq (kp F) F ![l, l']
    (AbsoluteGaloisTransfer.pr (T := fun n => Rep 2 (ZMod n)) (md ρ) r) (nf W) (nf E₁)
    (AbsoluteGaloisTransfer.pr (T := fun n => (Fin 2 → ZMod n) →+ Pt (nf W)) (ε.symm.toAddMonoidHom.comp β₁)
      (ε.symm.toAddMonoidHom.comp β₁')) S'
    ⟨tk, Q, fun c hc => (hcc c hc).2⟩
    ⟨hW.fd, AbsoluteGaloisTransfer.forall_fin_two_of p0 p1, hll, AbsoluteGaloisTransfer.forall_fin_two_of hmdz hrz⟩
    (definedOver_normalForm hW) (definedOver_normalForm hE₁) (nf_a₁ W) (nf_a₃ W) (nf_a₁ _) (nf_a₃ _)
    (AbsoluteGaloisTransfer.forall_fin_two_of ⟨hβ, i0⟩ ⟨hβ', i1⟩)
    (AbsoluteGaloisTransfer.forall_fin_two_of d0 d1)
    hS'p
    (fun P hP => by
      obtain ⟨hmax, hspl, hconj, hor, -, -, -, -⟩ := hS P (hS'S hP)
      refine ⟨hmax, hspl, ?_⟩
      by_cases hAW : A P = W
      · left
        intro s hs
        obtain ⟨P', hP', ⟨g, hg, hgs⟩, hA'⟩ := hconj s hs
        obtain ⟨m', -, -, -, ⟨a, ha⟩, -, hi, hc⟩ := hS P' hP'
        rw [hA', hAW] at ha hi
        rw [hgs]
        exact ⟨exists_goodAt_smul hW m' hg ha, AbsoluteGaloisTransfer.forall_fin_two_of ⟨1, Matrix.det_one, fun σ hσ =>
          hβE σ ((inf_le_right : AutomorphyLiftingStatement.loc F (g • P') ≤ Gal F) hσ)⟩
          (basis_equivariance_local_smul hpm existenceProperty torsionBasisReduction_of hW hrz.1 hg hi hc _ hβ')⟩
      · have hAE : A P = E₁ := hor.resolve_left hAW
        right
        intro s hs
        obtain ⟨P', hP', ⟨g, hg, hgs⟩, hA'⟩ := hconj s hs
        obtain ⟨m', -, -, -, ⟨a, ha⟩, hlc, hi, hc⟩ := hS P' hP'
        have hlc' := hlc.resolve_left fun h => hAW (hA'.symm.trans h)
        rw [hA', hAE] at ha hi hlc'
        rw [hgs]
        have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
        have t1 := localGroup_smul_le_gal (htf l hl0).2.1 hg (hlc'.trans inf_le_left)
        have t2 := localGroup_smul_le_gal ((existenceProperty F E₁ hE₁).2.2.2.1 l hl0).2.1 hg (hlc'.trans inf_le_right)
        have q1 : ∀ γ, IsTorsionBasis₂ (nf E₁) l' γ → SEq (nf E₁) γ (AutomorphyLiftingStatement.loc F (g • P')) r :=
          basis_equivariance_local_smul hpm existenceProperty torsionBasisReduction_of hE₁ hrz.1 hg hi hc
        exact ⟨exists_goodAt_smul hE₁ m' hg ha, AbsoluteGaloisTransfer.forall_fin_two_of
          (triv_seq hpm existenceProperty hE₁ inf_le_right t2 fun σ hσ => hmd1 σ hσ.2 (t1 hσ)) q1⟩)
  have haddF := (existenceProperty (F ⊔ N) A' hOv).1
  have α0 : ∃ α, IsTorsionBasis₂ A' l α ∧ ∀ σ ∈ Gal (F ⊔ N), Eqv A' α 1 σ (md ρ σ).val := hα 0
  have α1 : ∃ α, IsTorsionBasis₂ A' l' α ∧ ∀ σ ∈ Gal (F ⊔ N), Eqv A' α 1 σ (r σ).val := hα 1
  refine ⟨N, A', hle, hTR, hOv, fun P hP g hg => ?_, torIso_of torsionBasisReduction_of hOv haddF α0, torIso_of torsionBasisReduction_of hOv haddF α1⟩
  obtain ⟨g₀, hg₀, P', hP', rfl⟩ := hS'c P hP
  rw [smul_smul]
  obtain ⟨h1, h2⟩ := hloc' P' hP' (g * g₀) ((Gal (kp F)).mul_mem (hGle hg) hg₀)
  exact ⟨(inf_le_inf_left _ hGle).trans h1, h2⟩

end ModularityOverCMFields.MoretBaillyTwistedModularLemmas

namespace ModularityOverCMFields.Y

theorem twisted_modular_cm_reduction : TwistedModularCMReduction :=
  ModularityOverCMFields.MoretBaillyTwistedModularLemmas.core EllipticTateModule.pointMap_additivity_holds MoretBaillyTheory.tateModuleExistence_holds MoretBaillyTheory.elTdet MoretBaillyTheory.torsionBasisReduction_holds

end ModularityOverCMFields.Y

end
end
section
namespace ModularityOverCMFields
theorem moret_bailly_twisted_modular_cm : MoretBaillyTwistedModularCM :=
  Y.twisted_modular_cm_reduction (Y.yQcOf_holds (Y.moret_bailly_weil_restriction_reduction MoretBaillyTheory.moretBaillyTotallyReal_holds MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds)) Y.jointMonodromyAtNode_holds Y.componentTransitivity_holds Y.torsionCoverExists_holds Y.torsionCoverLocalProperties_holds Y.fam Y.goodReductionIsOpen_holds)
end ModularityOverCMFields
end
