import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.LocalFactors
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.Limit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.Interpolation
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
open ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues (onU)
open Companions₂ (Retr)
variable [Fact (7 ≤ p)] {u : B.PrimesAboveP F.K} {𝒯 : Companions₂.Torus u.K} (f : W →+* R) [IsLocalHom f]
set_option maxHeartbeats 800000

def IsSupportedAwayFromP (γ : 𝔸 W X.H) : Prop := ∀ (A : Type) [CommRing A] (Φ Ψ : 𝔸 W X.H →+* A), (∀ a : 𝕆 W, Φ (algebraMap _ _ a) = Ψ (algebraMap _ _ a)) →
  (∀ w ∈ X, w ∉ pPlaces p → ∀ g ∈ w.D ⊓ F.G, Φ (of _ (X.loc w g)) = Ψ (of _ (X.loc w g))) → Φ γ = Ψ γ

variable (X) in
def via (Φ : 𝔸 R T.LevelClassGroup →+* 𝔸 R G) : 𝔸 W X.H →+* 𝔸 R G := (Φ.comp (glob X T)).comp (measureRingMap f)

theorem exists_const {a : Iwasawa R G} (u : IsUnit a) (e : flat R G a = a) : ∃ y : Rˣ, a = algebraMap R _ y := ⟨(u.map (aug R G)).unit, e.symm⟩

section
variable {η : T.LevelClassGroup →* Rˣ} (r : Retr 𝒯 X T) {Φ : 𝔸 R T.LevelClassGroup →+* 𝔸 R 𝒯.G} (h : IsTwistedPushforward (fun g => algebraMap R (𝕆 R) (η g)) r.φ Φ)
include h

theorem IsSupportedAwayFromP.const {γ : 𝔸 W X.H} (o : IsSupportedAwayFromP γ) (le : X ≤ T) : flat _ _ (via X f Φ γ) = via X f Φ γ := by
  refine o _ ((flat _ _).comp (via X f Φ)) (via X f Φ) (by simp [via, glob, measureRingMap, h.alg]) fun w m n g i => ?_
  have e : T.art (X.mapH T le_rfl (X.loc w g)) = _ := Det.toS_loc le m i
  have := r.away.triv w ⟨m, fun ⟨_, _, e⟩ => n (e ▸ Place.smul_mem_pPlaces.2 (B.place_mem _))⟩ ⟨g, i.2⟩ i.1
  simp [via, glob, measureRingMap, h.grp, e, this]

theorem exists_pair (hη : Near η) (one : ∀ g, η (T.toCl (B.loc F.K u.emb g)) = 1) : ∃ Ψ, Pair f (via (wildLev F) f Φ) Ψ ∧ (∀ g, Ψ (of _ (Det.lπ u g)) = of _ (𝒯.π g)) ∧
    ∀ v ≠ u, ∀ g, flat _ _ (Ψ (of _ (Det.lπ v g))) = Ψ (of _ (Det.lπ v g)) := by
  obtain ⟨Ψ, k⟩ := exists_sh (p := p) hη PowerSeries.C unit_C r.φ.toMonoidHom
  have := k.loc; have := h.loc
  have : IsLocalHom (measureRingMap (G := (wildLev F).H) f) := Det.isLocal (p := p) (fun g => by simpa [measureRingMap] using Det.of_sub (R := 𝕆 R) g) (by simp [measureRingMap])
  have o (v : B.PrimesAboveP F.K) (g) : (Ψ.comp (Det.pu _ (Det.toS (wildLev F) T))).comp (Det.imap _ f) (of _ (Det.lπ v g)) =
      algebraMap R⟦X⟧ _ (.C (η (T.toCl (B.loc F.K v.emb g))).1) * of _ (r.φ (T.toCl (B.loc F.K v.emb g))) := by rw [← toS_lπ]; simp [k.grp]
  rw [via, show glob (wildLev F) T = Det.pu (𝕆 R) (Det.toS _ T) from rfl]
  refine ⟨(Ψ.comp (Det.pu _ (Det.toS (wildLev F) T))).comp (Det.imap _ f), ⟨inferInstance, inferInstance, ?_, by simp [k.alg]⟩, fun g => ?_, fun v ne g => ?_⟩
  · rw [RingHom.comp_assoc, Det.measureRingMap_comp_inc, ← RingHom.comp_assoc, RingHom.comp_assoc _ _ Φ, Det.pu_comp_inc_eq_inc_comp_pu, ← RingHom.comp_assoc, h.comp_inc (p := p) k]
    simp only [RingHom.comp_assoc]
  · rw [o, one, r.here]; simp
  rw [o, r.away.triv (B.place v.emb) ⟨Gal.wildLev_le X (B.place_mem _), fun m => ne (by simpa using ((B.pr_eq_iff_place_mem_prime (L := F.K)).2 m).symm)⟩ _ (Det.dec_mem g).1, map_one, mul_one, flat_alg]
end

variable {𝔫 : EF.Sh.Num F} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [Algebra (Z2 p) W] [Algebra (Z2 p) R]

structure Formula [Ints p W] (θ : Sys F W) where
  V : ∀ v, Vec.Vectors (𝔬.M v) .one
  l : ∀ v, Loc 𝔨.s W (V v)
  isLoc : IsLoc l
  x : B.PrimesAboveP F.K → 𝔸 W (wildLev F).H
  isU : ∀ v, IsUnitAt 𝔬 V v (x v)
  γ : (𝔸 W 𝔬.X.H)ˣ
  off : IsSupportedAwayFromP γ.1
  eq : ∀ S, Mod 𝔬.X S → ∃ v, IsUnit v ∧ glob _ S γ.1 * glob _ S (∏ v, x v) * θ S = inc W _ v * xiLoc l S

namespace Formula
variable {𝔬 f} [Ints p W] {θ : Sys F W} (𝔣 : Formula 𝔬 θ)

theorem solve : ∃ b, Det.pu _ ((wildLev F).mapH 𝔬.X le_rfl) (∏ v, (𝔣.l v).a (Ring.inverse ((𝔣.l v).b 𝔨.s))) = 𝔣.γ.1 * Det.pu _ ((wildLev F).mapH 𝔬.X le_rfl) (∏ v, 𝔣.x v) * b ∧
    ∀ S, Mod 𝔬.X S → ∃ u, IsUnit u ∧ θ S = inc W _ u * glob 𝔬.X S b * xi₁ (halves 𝔣.l) S := by
  have un := 𝔣.γ.isUnit.mul ((IsUnit.prod_univ_iff.2 fun v => (𝔣.isU v).unit).map (Det.pu (𝕆 W) ((wildLev F).mapH 𝔬.X le_rfl)))
  refine Exists.imp (fun b e => ⟨e, fun S md => (𝔣.eq S md).imp fun v => And.imp_right fun k => (un.map (glob 𝔬.X S)).mul_left_cancel ?_⟩) un.dvd
  rw [xiLoc, ← glob_push 𝔬.X, ← glob_push 𝔬.X, e, ← RingHom.map_mul, RingHom.map_mul _ _ b] at k
  have key {A : Type} [CommRing A] (a c b x : A) : a * (c * b * x) = c * (a * b * x) := by ring
  exact k.trans (key ..)

theorem unit_eq {Φ : _ →+* 𝔸 R 𝒯.G} {Ψ} (P : Pair f Φ Ψ) (off : ∀ v ≠ u, ∀ g, flat _ _ (Ψ (of _ (Det.lπ v g))) = Ψ (of _ (Det.lπ v g))) {b c} {g : (𝕆 R)ˣ}
    (e : Φ (∏ v, (𝔣.l v).a (Ring.inverse ((𝔣.l v).b 𝔨.s))) = algebraMap (𝕆 R) _ g * Φ (∏ v, 𝔣.x v) * b) (k : Φ ((𝔣.l u).a (Ring.inverse ((𝔣.l u).b 𝔨.s))) = Φ (𝔣.x u) * c) :
    ∃ y : (𝕆 R)ˣ, b = algebraMap (𝕆 R) _ y * c := by
  have pr {x : B.PrimesAboveP F.K → 𝔸 W (wildLev F).H} (un : ∀ v, IsUnit (x v)) (c : ∀ v ≠ u, flat _ _ (Φ (x v)) = Φ (x v)) : ∃ y : (𝕆 R)ˣ, Φ (∏ v, x v) = Φ (x u) * algebraMap (𝕆 R) _ y := by
    refine (exists_const (a := ∏ v ∈ Finset.univ.erase u, Φ (x v)) (IsUnit.prod_iff.2 fun v _ => (un v).map Φ) ?_).imp fun y e => ?_
    · rw [map_prod]; exact Finset.prod_congr rfl fun v m => c v (Finset.ne_of_mem_erase m)
    rw [← e, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
  obtain ⟨y₁, e₁⟩ := pr (fun v => (𝔣.isU v).unit) fun v ne => unit_const (𝔣.isU v) P fun z => off v ne (art _ z)
  obtain ⟨y₂, e₂⟩ := pr (fun v => ((𝔣.l v).unit_b 𝔨.s).ringInverse.map (𝔣.l v).a) fun v ne => (𝔣.l v).const P (off v ne) _
  rw [e₁, e₂, k] at e
  have key {O A : Type} [CommRing O] [CommRing A] (i : O →+* A) {x b c : A} {g y z : Oˣ} (un : IsUnit x) (e : x * c * i z = i g * (x * i y) * b) : ∃ w : Oˣ, b = i w * c := by
    obtain ⟨w, rfl⟩ := mul_left_surjective (g * y) z
    refine ⟨w, ((g.isUnit.map i).mul (un.mul (y.isUnit.map i))).mul_left_cancel ?_⟩
    rw [← e]; simp only [Units.val_mul, map_mul]; ring
  exact key _ ((𝔣.isU u).unit.map Φ) e

theorem untwist {χ : F.G →* Rˣ} (s : Small T (.ofChar χ)) {δ : 𝒯.G →* Rˣ} (hδ : ∀ g, δ (𝒯.π g) = χ (B.loc F.K u.emb g)) (r : Retr 𝒯 X T) : Near δ⁻¹ ∧ ∃ (η : T.LevelClassGroup →* Rˣ) (Φ : _), Near η ∧
    IsTwistedPushforward (fun g => algebraMap R (𝕆 R) (η g)) r.φ Φ ∧ (∀ g, η (T.toCl g) = χ g * δ⁻¹ (r.φ (T.toCl g))) ∧ ∀ a, tw δ⁻¹ (push _ r.φ a) = Φ (tw (T.desc χ)⁻¹ a) := by
  obtain ⟨d, m⟩ := Det.desc_spec s
  generalize T.desc χ = ψ at d m
  have n : Near δ⁻¹ := Near.inv (𝒯.onto.forall.2 fun g => by rw [hδ, ← d]; exact m _)
  generalize δ⁻¹ = δ' at n
  have hη : Near (ψ * δ'.comp r.φ.toMonoidHom) := Near.mul m fun _ => n _
  obtain ⟨Φ, h⟩ := exists_sh (p := p) hη (algebraMap R (𝕆 R)) (by simp) r.φ.toMonoidHom
  have a := sh_tw (p := p) n; have b := sh_tw (p := p) (Near.inv m); have := a.loc
  refine ⟨n, _, Φ, hη, h, fun g => congrArg (· * _) (d g), RingHom.congr_fun (f := (tw δ').comp (Det.pu _ r.φ)) (g := Φ.comp (tw ψ⁻¹))
    (loc_ext (p := p) (by simp [a.alg, b.alg, h.alg]) fun g => ?_)⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, b.grp, Φ.map_mul, h.alg, h.grp, ← mul_assoc, ← RingHom.map_mul, ← RingHom.map_mul]; simp [a.grp]

variable (𝔬) in
theorem tame : (tames 𝔬.X).Nonempty := by
  obtain ⟨P, e⟩ := QPlace.exists_char_eq 𝔨.prime.2
  refine ⟨.ofQ p P, (𝔬.mem_X _).2 ⟨_, by simp [e], EF.Op.EulerCycleRatio.RatioDeterminant.char_ofQ P⟩, fun h => ?_⟩
  simpa [e.symm.trans (EF.Op.EulerCycleRatio.RatioDeterminant.ofQ_wild.1 h)] using 𝔨.ne

include 𝔣 in
variable (𝒯) in
theorem exact (y : UltraRing W →+* R) [IsLocalHom y] (hf : y.comp (algebraMap W _) = f) (z2 : ∀ z : Z2 p, f (algebraMap _ W z) = algebraMap _ R z) {j : CompletedUnramifiedIntegers p u.K →+* W}
    (hj : ∀ a, Ints.e (j a) = a.1) : ∃ (c : Half u × Unit → _) (β : _), Companions₂.IsExact (𝒯 := 𝒯) 𝔨.s (Companions₂.baseCoefficientHom (f.comp j)) (𝔬.M u) 1 0 c β ∧
    ∀ (χ : F.G →* Rˣ) (Θ : Sys F R) (δ : 𝒯.G →* Rˣ) (T) (r : Retr 𝒯 𝔬.X T), 𝔬.X ≤ T → Small T (.ofChar χ) → (∀ g, δ (𝒯.π g) = χ (B.loc F.K u.emb g)) →
      (∀ (c : ThetaCoefficientIndex F) c', c.S = T → c.Terms c' → c.of (fun T => tw (T.desc χ)⁻¹ (Θ T)) = y (UltraRing.mk fun m => (c' m).of θ)) →
      ∃ (e : 𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref R ![0]) (tw δ⁻¹ (push _ r.φ (Θ T)))) (a : (Iwasawa (𝕆 R) 𝒯.G)ˣ),
        (Edge.map 𝒯.hom (.id _) (e.m.edge e.θ) : 𝒯.E.𝔸 (𝕆 R)) = a • (β * r.xi 𝔨.s (f.comp j) (.ofChar χ) ((algebraMap _ _).comp (tw δ⁻¹)) c) := by
  have unr : Ints.unr = j.comp (CharacterCase.CharacterBoundary.unr u.K) := RingHom.ext fun a => Ints.inj (p := p) (by rw [RingHom.comp_apply, hj, Ints.e_unr]; rfl)
  obtain rfl : j = (𝔣.l u).j := RingHom.ext fun a => Ints.inj ((hj a).trans (𝔣.isLoc.wi u a).symm)
  obtain ⟨ψ, eψ, k, k', sψ⟩ := (𝔣.l u).exists_hom 𝒯
  obtain ⟨q, uq, hq⟩ := EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.exists_ratio 𝔨.s (𝔣.V u) R 𝒯.S₀
  obtain ⟨β, hβ⟩ := uq.dvd (a := Edge.map k (f.comp (𝔣.l u).j) (Ring.inverse ((𝔣.l u).b 𝔨.s)))
  refine ⟨_, _, (𝔣.l u).isExact k k' eψ sψ (f.comp (𝔣.l u).j) (β := β) fun α => ?_, fun χ Θ δ T r le s hδ one => ?_⟩
  · have key {A : Type} [CommRing A] {β b q m : A} (h : b * (q * β) = 1) : β * (b * (q * m)) = m := by linear_combination m * h
    rw [← hq]; exact key (by rw [← hβ, ← RingHom.map_mul, Ring.mul_inverse_cancel _ ((𝔣.l u).unit_b _), RingHom.map_one])
  rw [EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.referenceFunction_eq_of_weight_zero (𝔬.M u) R rfl]
  obtain ⟨z⟩ := An.ContinuationRules.ext_zero 𝒯.an 𝔨.s (EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.cen_one (𝔬.M u) R) (EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues.support_onUnits_subset _)
  obtain ⟨n, η, Φ, hη, h, eη, eΦ⟩ := untwist s hδ r
  obtain ⟨Ψ, P, on, off⟩ := exists_pair f r h hη fun g => by rw [eη, r.here, ← hδ]; exact mul_inv_cancel _
  obtain ⟨b, eb, sel⟩ := 𝔣.solve
  obtain ⟨v, uv, lim⟩ := limit (Th.fixedField 𝔫) y one (fun w m => ((𝔬.mem_X w).1 m).imp fun _ => And.right) (tame 𝔬) le 𝔣.isLoc.good sel f hf
  obtain ⟨g, eg⟩ := exists_const (𝔣.γ.isUnit.map _) (𝔣.off.const f r h le)
  have vp (a) : via 𝔬.X f Φ (Det.pu _ ((wildLev F).mapH 𝔬.X le_rfl) a) = via _ f Φ a := by simp only [via, RingHom.comp_apply, ← CoreGluing.MemberSystems.amap_glob_comm, glob_push]
  obtain ⟨y₁, e₁⟩ := 𝔣.unit_eq P off (b := via 𝔬.X f Φ b) (g := g) (c := z.u * z.m.mc.comp z.m.here β) (by rw [← vp, eb, RingHom.map_mul, RingHom.map_mul, vp, eg]) (by
    rw [(𝔣.l u).here P on z.m k eψ, hβ, RingHom.map_mul, ← unit_here (𝔣.isU u) (spotAtPlace 𝔬 u) z2 P (fun z => by rw [𝒯.π₀, 𝒯.π_eq]; exact on (art _ z)) z hq, mul_assoc])
  obtain ⟨τ, hτ⟩ := exists_sh (p := p) n PowerSeries.C unit_C (.id _)
  have good := 𝔣.isLoc.good.map (S := T) ⟨.one (PComplete.mem_maximalIdeal p W), by simp, s.3⟩ f
  rw [Interpolation₂.one_map, unr, ← RingHom.comp_assoc] at good
  obtain ⟨a, y₂, ua, uy, e₂⟩ := retr_xi hη s good r h hτ (fun g => congrArg Units.val (eη g)) (d := (halves 𝔣.l).map (via _ f Φ)) (by rw [Det.conds_map, Det.conds_map, via])
    fun v ne i g => by simp only [Conds.map, halves, Form.map, Finsupp.mapRange_apply]; exact ⟨_, ((𝔣.l v).const P (off v ne) _).symm.trans (RingHom.comp_apply ..)⟩
  obtain ⟨Ψ', hΨ⟩ := exists_sh (p := p) hη PowerSeries.C unit_C r.φ.toMonoidHom
  refine exists_ext z r _ ((sh_tw (p := p) n).comp_inc (p := p) hτ) (sh_tw (p := p) n).alg ((uv.map Ψ').mul ua) (y₁.isUnit.mul uy) β _ ?_
  have e₀ := RingHom.congr_fun (h.comp_inc (p := p) hΨ) v
  have ec : (halves 𝔣.l).map (via _ f Φ) u = fun i => Form.map (z.m.mc.comp z.m.here) (Form.map (Edge.map k (f.comp (𝔣.l u).j)) (((𝔣.l u).H.c ((𝔣.l u).e i)).mapDomain (·, ()))) := by
    ext i g : 2; simp only [Conds.map, halves, Form.map, Finsupp.mapRange_apply, (𝔣.l u).here P on z.m k eψ]
  simp only [via, RingHom.comp_apply] at e₀ e₁
  have key {A : Type} [CommRing A] (v y u β a w x : A) : v * (y * (u * β)) * (a * w * x) = u * (v * a * (y * w) * (β * x)) := by ring
  rw [eΦ, lim, Φ.map_mul, Φ.map_mul, e₀, e₁, xi₁, e₂, ec, (inc R 𝒯.G).map_mul, (algebraMap (𝕆 R) (𝔸 R 𝒯.G)).map_mul, key]
end Formula

end ArtinAllFields.EF.MC.ExplicitLocalUnit
