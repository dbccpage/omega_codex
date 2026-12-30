import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.BoundaryVariable
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.TwistRetraction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.LocalUnit
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ExplicitLocalUnit
open scoped Classical Matrix PowerSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open Gal (wildLev)
open scoped An Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {X S T : F.Lev} {R W G H : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing W] [IsCNL W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
open ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation (Spot)
open ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues (IsExplicitLocalUnit At onU)
variable [Fact (7 ≤ p)] {u : B.PrimesAboveP F.K} {𝒯 : Companions₂.Torus u.K} {𝔈 : Curve p} {M : L.Loc.Model 𝔈 u.K} {V : Vec.Vectors M .one} {f : W →+* R} [IsLocalHom f]

variable (R G) in
def flat : Iwasawa R G →+* Iwasawa R G := (algebraMap R _).comp (aug R G).toRingHom
@[simp] theorem flat_of (g) : flat R G (of R g) = 1 := by simp [flat]
@[simp] theorem flat_alg (a) : flat R G (algebraMap R _ a) = algebraMap R _ a := by simp [flat]
instance : IsLocalHom (flat R G) := Det.isLocal (p := p) (by simp) (by simp)

variable (p) in
include p in
theorem flat_inc : (flat (𝕆 R) G).comp (inc R G) = (inc R G).comp (flat _ G) := by refine Det.hom_ext (p := p) ?_ ?_ ?_ <;> simp [inc]

variable (f) in
structure Pair (Φ : 𝔸 W H →+* 𝔸 R G) (Ψ : 𝕀 W H →+* 𝕀 R G) : Prop where
  loc : IsLocalHom Φ
  loc' : IsLocalHom Ψ
  sq : Φ.comp (inc W H) = (inc R G).comp Ψ
  alg : ∀ s : W⟦X⟧, Ψ (algebraMap _ _ s) = algebraMap _ _ (s.map f)

scoped instance instIsCNLSubtypePadicComplexMemSubringWiPadicAlgClPFieldK : IsCNL (CompletedUnramifiedIntegers p u.K) := {}

namespace Loc
variable (l : Loc t W V)
instance : IsLocalHom l.j := ⟨fun w h => notMem_maximalIdeal.1 fun m => l.a_le _ (l.E.algebraMap_mem_I m) (by rw [← IsScalarTower.algebraMap_apply, l.map_algebraMap_witt]; exact h.map _)⟩

theorem unit_b (t) : IsUnit (l.b t) := by
  obtain ⟨a, un, e⟩ := l.pair.unit
  have := IsUnit.mul_iff.1 (e ▸ un.map _ : IsUnit (l.b true * l.b false))
  cases t; exacts [this.2, this.1]

theorem comp_eq {Φ : _ →+* 𝔸 R G} {Ψ} (P : Pair f Φ Ψ) (D : l.E.𝔸 (CompletedUnramifiedIntegers p u.K) →+* 𝔸 R G) (d : Iwasawa (CompletedUnramifiedIntegers p u.K) l.G →+* 𝕀 R G) (e : ∀ x, D (algebraMap _ _ x) = inc R G (d x))
    (wi : ∀ w, d (algebraMap _ _ w) = algebraMap R⟦X⟧ _ (.C (f (l.j w)))) (gr : ∀ g, d (of _ (l.π g)) = Ψ (Det.taut W fixingCyclotomicCharacter (Det.lπ u) g)) (x) : Φ (l.a x) = D x := by
  obtain ⟨a, _, h, hw, hg⟩ := l.a_eq
  obtain rfl : Ψ.comp a = d := have := P.loc'; loc_ext (p := p) (fun w => by rw [RingHom.comp_apply, hw, wi, P.alg, PowerSeries.map_C]) (l.onto.forall.2 fun g => by rw [RingHom.comp_apply, hg, gr])
  have := P.loc
  exact RingHom.congr_fun (Bdry.hom_ext (F := Φ.comp l.a) (F' := D) (maximalIdeal _) (fun a m => map_nonunit Φ _ (l.a_le a m))
    fun x => by rw [RingHom.comp_apply, h, e]; exact RingHom.congr_fun P.sq _) x

theorem const {Φ : _ →+* 𝔸 R G} {Ψ} (P : Pair f Φ Ψ) (off : ∀ g, flat _ G (Ψ (of _ (Det.lπ u g))) = Ψ (of _ (Det.lπ u g))) (x) : flat _ G (Φ (l.a x)) = Φ (l.a x) := by
  obtain ⟨a, -, h, hw, hg⟩ := l.a_eq
  have s₁ := P.sq; have s₂ := flat_inc p (R := R) (G := G)
  simp only [RingHom.ext_iff, RingHom.comp_apply] at s₁ s₂
  exact (l.comp_eq P ((flat _ G).comp (Φ.comp l.a)) ((flat _ G).comp (Ψ.comp a)) (fun _ => by simp only [RingHom.comp_apply, h, s₁, s₂])
    (fun _ => by simp only [RingHom.comp_apply, hw, P.alg, flat_alg, PowerSeries.map_C]) (fun g => by simp [hg, Det.taut, off g, P.alg]) x).symm

variable (𝒯) in
theorem exists_hom : ∃ ψ : l.G →ₜ* 𝒯.G, ψ.comp l.π = 𝒯.π ∧ l.E.IsHom 𝒯.E₀ ψ ∧ l.E.IsHom 𝒯.E ψ ∧ ∀ z, ψ (l.S.π z) = 𝒯.S.π z := by
  obtain ⟨ψ, e⟩ := l.univ _ 𝒯.π
  have s (z) : ψ (l.S.π z) = 𝒯.S.π z := by rw [l.π_eq, 𝒯.π_eq, ← e]; rfl
  have k {E : Edge p 𝒯.G} (S : Vec.Site u.K E) (e : S.π = 𝒯.S.π) : l.E.IsHom E ψ := by
    refine ⟨fun g m => ?_, fun g m => ?_⟩ <;> obtain ⟨z, n, rfl⟩ := l.units g m <;> rw [s, ← e]
    exacts [S.mem z n, by rw [S.ker z n, l.S.ker z n]]
  exact ⟨ψ, e, k _ 𝒯.π₀, k _ rfl, s⟩

set_option maxHeartbeats 800000 in
theorem here {Φ : _ →+* 𝔸 R 𝒯.G} {Ψ} (P : Pair f Φ Ψ) (on : ∀ g, Ψ (of _ (Det.lπ u g)) = of _ (𝒯.π g)) (m : An.Two.Maps 𝒯.E₀ R 𝒯.d) {ψ} (k : l.E.IsHom 𝒯.E₀ ψ) (e : ψ.comp l.π = 𝒯.π) (x) :
    Φ (l.a x) = m.mc.comp m.here (Edge.map k (f.comp l.j) x) :=
  l.comp_eq P ((m.mc.comp m.here).comp (Edge.map k (f.comp l.j))) (((An.Two.Aux.tw R 𝒯.d).comp (mapCoeff _ PowerSeries.C)).comp ((Det.pu R ψ).comp (mapCoeff _ (f.comp l.j))))
    (fun x => by simp only [RingHom.comp_apply, Edge.map_algebraMap, m.here_of]; exact m.mc_of _) (fun _ => by simp [An.Two.Aux.tw_alg])
    (fun g => by simp [An.Two.Aux.tw_of, Det.taut, on g, P.alg, show ψ (l.π g) = 𝒯.π g from DFunLike.congr_fun e g, 𝒯.d_π g, Det.map_onePow] <;> exact mul_comm _ _) x

set_option maxHeartbeats 800000 in
theorem isExact [Algebra (Z2 p) R] {ψ} (k : l.E.IsHom 𝒯.E₀ ψ) (k' : l.E.IsHom 𝒯.E ψ) (e : ψ.comp l.π = 𝒯.π) (s : ∀ z, ψ (l.S.π z) = 𝒯.S.π z) (j : CompletedUnramifiedIntegers p u.K →+* R) [IsLocalHom j] {β}
    (h : ∀ α, β * (Edge.map k j (l.b t) * V.a 𝒯.S₀ R t (EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.ind M R) α) = EF.Op.mu M t 𝒯.S₀ R (algebraMap R _ ∘ onU 1) α) :
    Companions₂.IsExact (𝒯 := 𝒯) t (Companions₂.baseCoefficientHom j) M 1 0 (fun i => Form.map (Edge.map 𝒯.hom (algebraMap R (𝕆 R))) (Form.map (Edge.map k j) ((l.H.c (l.e i)).mapDomain (·, ()))))
      (Edge.map 𝒯.hom (algebraMap R (𝕆 R)) β) := by
  obtain ⟨H, hH⟩ := CharacterCase.HalfMap.exists_push l.H k' (.id _) e
  have sm (g : 𝒯.G) : ((1 : 𝒯.G →* (𝕆 R)ˣ) g).1 - 1 ∈ maximalIdeal _ := by simp
  have one (x) : 𝒯.E.twist 1 sm x = x := RingHom.congr_fun (Bdry.hom_ext (𝒯.E.𝕀 _) (F := .id _) (F' := 𝒯.E.twist 1 sm) (fun a m => Ideal.mem_map_of_mem _ m) fun a => by
    rw [(𝒯.E.extends_twist 1 sm).eq, ← loc_ext (p := p) (φ := .id _) (ψ := Edge.twist₀ (p := p) 1 sm) (by simp) (by simp)]; rfl).symm x
  have mm (x) : 𝒯.E.spec (Companions₂.baseCoefficientHom j) (Edge.map k' (.id _) x) = Edge.map 𝒯.hom (algebraMap R (𝕆 R)) (Edge.map k j x) :=
    (Edge.map_map (.id _) k' 𝒯.E.isHom_id (Companions₂.baseCoefficientHom j) k' x).trans (Edge.map_map j k 𝒯.hom (algebraMap R (𝕆 R)) k' x).symm
  refine ⟨inferInstance, sm, l.Fr, l.D, l.κ, V, _, H, l.e, EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.ind M _, l.scales, pair_map k' (fun z _ => s z) l.pair, rfl, fun i g => ?_, fun α => ?_⟩
  · refine .trans ?_ (one _).symm
    refine .trans ?_ ((congrArg (𝒯.E.spec (Companions₂.baseCoefficientHom j)) (DFunLike.congr_fun (hH (l.e i)) g)).trans (mm _)).symm
    simp only [Form.map, Finsupp.mapRange_apply, Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective ()) _ g]
  have := congrArg (Edge.map 𝒯.hom (algebraMap R (𝕆 R))) (h α)
  rw [RingHom.map_mul, RingHom.map_mul, EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.map_a (S' := 𝒯.S) 𝒯.hom (fun z _ => DFunLike.congr_fun 𝒯.π₀ z) (algebraMap R (𝕆 R)) fun _ => rfl,
    EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.map_mu (S' := 𝒯.S) 𝒯.hom (fun z _ => DFunLike.congr_fun 𝒯.π₀ z) (algebraMap R (𝕆 R)) fun _ => rfl] at this
  rw [one, mm, EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.referenceFunction_eq_of_weight_zero M _ rfl]; exact this
end Loc

variable [Algebra (Z2 p) W] {la : u.Kˣ →* Multiplicative ℤ_[p]} {ι : u.Kˣ → H} {x : 𝔸 W H}
  (h : IsExplicitLocalUnit t V (inc W H) ((algebraMap W⟦X⟧ _).comp (PowerSeries.C.comp (algebraMap (Z2 p) W))) (fun z => algebraMap W⟦X⟧ _ (onePow W (la z))) (fun z => of _ (ι z)) x)

include h in
theorem unit_const {Φ : _ →+* 𝔸 R G} {Ψ} (P : Pair f Φ Ψ) (off : ∀ z, flat _ G (Ψ (of _ (ι z))) = Ψ (of _ (ι z))) : flat _ G (Φ x) = Φ x := by
  have := P.loc; have := P.loc'
  have k := h.map (i' := Ψ.comp _) Ψ Φ P.sq (fun _ => (RingHom.comp_apply ..).symm) (fun _ _ => rfl) fun _ _ => rfl
  refine (k.unique (k.map (flat _ G) (flat _ G) (flat_inc p) (fun _ => ?_) (fun _ _ => ?_) fun z _ => off z)).symm <;> simp only [RingHom.comp_apply, P.alg, flat_alg]

variable [Algebra (Z2 p) R]
theorem evaluatesAt_diamond_factor (m : An.Two.Maps 𝒯.E₀ R 𝒯.d) : At 𝒯.S₀ (inc R 𝒯.G) ((algebraMap R⟦X⟧ _).comp (PowerSeries.C.comp (algebraMap (Z2 p) R)))
    ((fun z => of _ (𝒯.S₀.π z)) * fun z => algebraMap R⟦X⟧ _ (onePow R (𝒯.d (𝒯.S₀.π z)))) (m.mc.comp m.here) := by
  refine ⟨fun a i => ?_, (An.Two.Aux.tw R 𝒯.d).comp (mapCoeff _ PowerSeries.C), ?_, fun a => (congrArg m.mc (m.here_of a)).trans (m.mc_of _),
    by simp [An.Two.Aux.tw_alg], by simp [An.Two.Aux.tw_of, mul_comm]⟩
  · obtain ⟨Λ, _, _, _, j, _, η, ψ, h⟩ := An.ContinuationRules.exists_atInf (𝒯 := 𝒯.an) m
    rw [Ideal.mem_comap, RingHom.comp_apply, ← h.twist]
    exact h.le ((𝒯.E₀.extends_twist η h.small).mem ((𝒯.E₀.extends_spec j).mem i))
  have : IsLocalHom (An.Two.Aux.tw R 𝒯.d) := .of_surjective _ (An.Two.Aux.tw_bij R 𝒯.d).2
  have : IsLocalHom (mapCoeff 𝒯.G (PowerSeries.C (R := R))) := Det.isLocal (p := p) (fun g => by simpa using Det.of_sub (p := p) (R := R⟦X⟧) g) fun a h => unit_C a (by simpa using h)
  infer_instance

set_option maxHeartbeats 800000 in
include h in
theorem unit_here (σ : Spot la) (z2 : ∀ z : Z2 p, f (algebraMap _ W z) = algebraMap _ R z) {Φ : _ →+* 𝔸 R 𝒯.G} {Ψ} (P : Pair f Φ Ψ) (on : ∀ z, Ψ (of _ (ι z)) = of _ (𝒯.S₀.π z))
    (z : 𝒯.an.Ext M t (onU (1 : u.Kˣ → R)) 0) {l} (hl : ∀ α, l * EF.Op.mu M t 𝒯.S₀ R (algebraMap R _ ∘ onU 1) α = V.a 𝒯.S₀ R t (EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.ind M R) α) :
    Φ x * z.u = z.m.mc.comp z.m.here l := by
  have := P.loc; have := P.loc'
  have c := EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.cen_one M R
  obtain ⟨α, un⟩ := An.mu_unit (F := M) (s := t) (S := 𝒯.S₀) c.cont (EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.support_onUnits_subset _) ((congrArg IsUnit c.one).mpr isUnit_one)
  have k := h.map (i' := (algebraMap R⟦X⟧ _).comp (PowerSeries.C.comp (algebraMap (Z2 p) R))) (ε' := fun z => algebraMap R⟦X⟧ _ (onePow R (𝒯.d (𝒯.S₀.π z)))) Ψ Φ P.sq
    (fun _ => by simp only [RingHom.comp_apply, P.alg, PowerSeries.map_C, z2]) (fun z n => by
      rw [P.alg, Det.map_onePow, ← σ.l_π, 𝒯.π₀, show σ.D.l (σ.S.π z) = 𝒯.d (𝒯.S.π z) from Subtype.ext ((σ.log z n).trans ((𝒯.ℓ_eq _).trans (𝒯.ℓ_unit n)).symm)]) fun z _ => on z
  have e := k.eq ((evaluatesAt_diamond_factor (𝒯 := 𝒯) z.m).map (flat _ _) (flat _ _) (flat_inc p) (fun _ => flat_alg _) (by simp)) (evaluatesAt_diamond_factor (𝒯 := 𝒯) z.m) α
  have ev : (aug (𝕆 R) 𝒯.G).toRingHom = evAt 1 := have : IsLocalHom (aug (𝕆 R) 𝒯.G).toRingHom := Det.isLocal (p := p) (by simp) (by simp)
    loc_ext (p := p) (fun a => .trans (by simp) (An.ContinuationRules.evAt_one_algebraMap (𝒯 := 𝒯.an) a).symm) fun g => .trans (by simp) (An.ContinuationRules.evAt_one_of (𝒯 := 𝒯.an) g).symm
  refine (un.map (z.m.mc.comp z.m.here)).mul_right_cancel ?_
  rw [← RingHom.map_mul, hl, ← e, mul_assoc]
  refine congrArg _ ((z.vec α).symm.trans (congrArg₂ (EF.Op.adic _) (by rw [flat, ev]; rfl) (funext fun g => ?_)))
  simp [onU, inc]

end ArtinAllFields.EF.MC.ExplicitLocalUnit
