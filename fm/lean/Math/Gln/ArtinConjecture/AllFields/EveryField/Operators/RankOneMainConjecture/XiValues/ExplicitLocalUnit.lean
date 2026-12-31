import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.LocalHalves
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.CharacterMainConjecture
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter
open scoped Det
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation (far ed₀ root evH pts Pts PowerSeriesMaxIdealExtension BB)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.Gal (wildLev)
open ArtinSoluble.L.Fam.FamilyRankOne (places)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} {𝔬 : FieldChoices 𝔨 𝔫} {S : F.Lev}
  {W : Type} [CommRing W] [IsCNL W] [PComplete p W] [Ints p W] {d : S.LevelClassGroup →* Multiplicative ℤ_[p]} (hd : ∀ g, d (S.toCl g) = unitLog₂ (F.ε g))

theorem xi_mem {Λ A C I : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing A] [CommRing C] {𝓥 : Subring (A × (I → C))} (f : Λ →+* A) (e : I → Λ →+* C)
    (hf : ∀ a, (f a, fun ξ => e ξ a) ∈ 𝓥) (ρ S T) {x : ∀ v : B.PrimesAboveP F.K, Half v → v.K.fixingSubgroup → A} {y : ∀ v : B.PrimesAboveP F.K, Half v → v.K.fixingSubgroup → I → C}
    (h : ∀ v i g, (x v i g, y v i g) ∈ 𝓥) : (xi f ρ S (ch T x), fun ξ => xi (e ξ) ρ S (ch T (y · · · ξ))) ∈ 𝓥 := by
  refine Set.mem_of_eq_of_mem (.symm ?_) (xi ((f.prod (RingHom.pi e)).codRestrict 𝓥 hf) ρ S (ch T fun v i g => ⟨_, h v i g⟩)).2
  refine Prod.ext ((map_xi ((RingHom.fst ..).comp 𝓥.subtype) ..).trans ?_)
    (funext fun ξ => (map_xi ((Pi.evalRingHom _ ξ).comp ((RingHom.snd ..).comp 𝓥.subtype)) ..).trans ?_) <;> rw [character_map_ringHom] <;> rfl

variable (𝔬 W) in
theorem small (le : 𝔬.X ≤ S) : MC.Small S (1 : MatRep F.G Unit W) := ⟨.one (PComplete.mem_maximalIdeal p W), by simp, tame 𝔬 le⟩

namespace Lc
variable {t : Bool} {𝔈 : L.Loc.Curve p} {v : B.PrimesAboveP F.K} {M : L.Loc.Model 𝔈 v.K} {V : Vec.Vectors M .one} (l : Lc t W V)
variable (S) in
def up : l.G →ₜ* S.LevelClassGroup := (Det.toS (wildLev F) S).comp l.φ
theorem up_π (g) : l.up S (l.π g) = S.toCl (B.loc F.K v.emb g) :=
  (congrArg (Det.toS (wildLev F) S) ((l.φ_π g).trans (congrFun Det.coe_lπ g))).trans (Det.toS_loc (Gal.wildLev_le S) (B.place_mem _) (Det.dec_mem g))
abbrev co (i : Half v) := l.H.c (CharacterCase.resEmb v.K (l.s (!t) i))

variable {δ : Chars S.LevelClassGroup ℂ_[p]} {χ} (h : IsTw d δ χ)
include hd h
theorem isTw : IsTw l.d (δ.comp (l.up S)) fun ξ => (χ ξ).comp (l.up S) := h.comp _ (l.onto.forall.2 fun g => by rw [l.up_π, hd, l.d_π, Det.ε_loc])

theorem mem (x : OneSidedWeightCharacter k 𝔨 S W) (eδ : ∀ g, Ints.e (x.ψ g).1 = (δ g).1) {y} (o : Bdry.IsOver y) :
    (glob (wildLev F) S (l.a y), fun ξ => l.E.val (CompletedUnramifiedIntegers p v.K).subtype y ((χ ξ).comp (l.up S))) ∈ vals p (evB p x.i x.ψ) := by
  obtain ⟨τ, T, e⟩ : ∃ τ, IsTay l.j l.d l.φ.toMonoidHom τ ∧ ∀ a, l.a (algebraMap _ _ a) = inc W _ (τ a) := ⟨_, isTay .., l.a_tay ▸ tay_alg _ _ _⟩
  have := T.loc
  have T' : IsTay l.j l.d (l.up S).toMonoidHom ((Det.pu W⟦X⟧ (Det.toS (wildLev F) S)).comp τ) := ⟨RingHom.isLocalHom_comp _ _, by simp [T.alg], by simp [T.of, up]⟩
  exact (T'.vals x.i x.small (l.isTw hd h) (fun _ => eδ _) (CharacterCase.CharacterBoundary.pt v.K) fun a => (x.e_i _).trans (l.wi a)).2 l.E l.log ((glob (wildLev F) S).comp l.a)
    (fun a => by rw [RingHom.comp_apply, e]; exact Iwasawa.push_mapCoeff ..) y o
end Lc

variable {V : ∀ v, Vec.Vectors (𝔬.M v) .one} (l : ∀ v, Lc 𝔨.s W (V v)) (v₀ : B.PrimesAboveP F.K)

def num (χ : Chars S.LevelClassGroup ℂ_[p]) : ℂ_[p] := (∏ v, (l v).E.val (CompletedUnramifiedIntegers p v.K).subtype (Ring.inverse ((l v).b 𝔨.s)) (χ.comp ((l v).up S))) *
  xi ((CharacterCase.CharacterBoundary.pt v₀.K).evHom χ) (rho S (CompletedUnramifiedIntegers p v₀.K)) S (ch (fun v i => ((l v).co i).support) fun v i g => (l v).E.val (CompletedUnramifiedIntegers p v.K).subtype ((l v).co i g) (χ.comp ((l v).up S)))

theorem isLoc : ExplicitLocalUnit.IsLoc fun v => (l v).toLoc := ⟨fun v => (l v).wi, fun v => (l v).good⟩

theorem halves_eq : ExplicitLocalUnit.halves (fun v => (l v).toLoc) = ch (fun v i => ((l v).co i).support) fun v i g => (l v).a ((l v).co i g) := funext₂ fun v i => by
  rw [ExplicitLocalUnit.halves, (l v).e_eq]
  exact (map_sum (Finsupp.mapRange.addMonoidHom (l v).a.toAddMonoidHom) ..).trans (Finset.sum_congr rfl fun _ _ => Finsupp.mapRange_single (hf := (l v).a.map_zero))

include hd in
theorem exists_vals (le : 𝔬.X ≤ S) : ∃ u : (𝕀 W S.LevelClassGroup)ˣ, ∀ (x : OneSidedWeightCharacter k 𝔨 S W) δ χ, IsTw d δ χ → (∀ g, Ints.e (x.ψ g).1 = (δ g).1) →
    (inc _ _ u.1 * ExplicitLocalUnit.xiLoc (fun v => (l v).toLoc) S, fun ξ => num l v₀ (χ ξ)) ∈ vals p (evB p x.i x.ψ) := by
  obtain ⟨τ, T⟩ := exists_tay (l v₀).j d (.id S.LevelClassGroup)
  have := T.loc
  obtain ⟨u, H⟩ := xi_map (B := B) (isRep_rho (Λ := CompletedUnramifiedIntegers p v₀.K)) (tame 𝔬 le) τ
  have e : universalTwist F.ε S.toCl.toMonoidHom (1 : MatRep F.G Unit W) = (rho S _).map τ := MonoidHom.ext fun g => Matrix.ext fun i j =>
    show _ = τ (rho S _ g i j) by rw [Det.universalTwist_apply, rho_apply, T.of, hd]; simp [Det.taut]
  have cyc (v) := ((isLoc l).good.glob (small 𝔬 W le) v).cycle
  rw [e] at cyc
  refine ⟨u⁻¹, fun x δ χ h eδ => ?_⟩
  rw [ExplicitLocalUnit.xiLoc, ExplicitLocalUnit.xi₁, e, H _ (inc W S.LevelClassGroup) _ cyc, mul_left_comm, ← mul_assoc (inc W _ _), ← RingHom.map_mul, u.inv_mul, RingHom.map_one, one_mul, halves_eq, character_map_ringHom, map_prod]
  have a := Subring.prod_mem _ fun v (_ : v ∈ Finset.univ) => (l v).mem hd h x eδ (l v).isOver
  rw [← prod_mk_prod, Finset.prod_fn] at a
  have b := xi_mem ((inc W S.LevelClassGroup).comp τ) (fun ξ => (CharacterCase.CharacterBoundary.pt v₀.K).evHom (χ ξ)) (T.vals x.i x.small h eδ (CharacterCase.CharacterBoundary.pt v₀.K) fun a => (x.e_i _).trans ((l v₀).wi a)).1
    (rho S _) S (fun v i => ((l v).co i).support) fun v i g => (l v).mem hd h x eδ (y := (l v).co i g) ((l v).H.over_c _ g)
  have := Subring.mul_mem _ a b
  exact this

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
include hd in
theorem exists_num (md : Mod 𝔬.X S) : ∃ (𝒞 : Fam.Coef p) (c : (Iwasawa 𝒞.WW S.LevelClassGroup)ˣ), ∀ (x : OneSidedWeightCharacter k 𝔨 S W) δ χ, IsTw d δ χ → ∀ᶠ ξ in far p, ∀ ζ, x.IsAt ξ.1 ζ (χ ξ) →
    scal 𝔬 V ξ.1 (χ ξ) ≠ 0 ∧ ∀ y, IsPartialLValueAtZero B (χ ξ) y → algebraMap _ (Ultra ℂ_[p]) (gam k 𝔬 * y) = 𝒞.isPoint_ultralimitRing.evHom (χ ξ) c.1 * algebraMap _ _ (scal 𝔬 V ξ.1 (χ ξ) * num l v₀ (χ ξ)) := by
  have hs (v) := (l v).list
  obtain ⟨K, _, u, mc⟩ := (places hs).holds_one 𝔨.s (ground 𝔫) (isStd 𝔨)
  obtain ⟨𝒞, -, big⟩ := (⊥ : Fam.Coef p).exists_big (K ⊔ ⨆ v : B.PrimesAboveP F.K, v.K)
  obtain ⟨_, _, sm⟩ := Fam.Coef.exists_mix B 𝒞
  choose w lw hw using fun v : B.PrimesAboveP F.K => Fam.FamilyRankOne.exists_hom (big.mono (le_sup_of_le_right (le_iSup (fun v : B.PrimesAboveP F.K => v.K) v)))
  choose D hD e far using fun v => (l v).dagger 𝒞.isPoint_ultralimitRing (w v) (hw v) ((l v).up S) (π := S.toCl.comp (B.loc F.K v.emb)) (ContinuousMonoidHom.ext (l v).up_π)
  obtain ⟨Δ, hΔ, eΔ⟩ := exists_form (A := Ultra ℂ_[p]) hs (tame 𝔬 md.le) (w v₀)
  obtain ⟨c, H⟩ := at_point k 𝔬 W md ((mc 𝒞.WW (big.mono le_sup_left) sm).2 _ S.isLevel) (d := D) hD hΔ fun i =>
    CharacterCase.mem_half.2 ((B.side_eq (Base.PrimesAboveP.emb_mem i.1) _).symm.trans ((hs i.1).side _ i.2))
  refine ⟨𝒞, c * ∏ v, e v, fun x δ χ tw => ?_⟩
  filter_upwards [eventually_all.2 fun v => far v k (le_trans (by simp) x.big) _ χ ((l v).isTw hd tw)] with ξ far ζ at'
  generalize χ ξ = η at far at' ⊢
  obtain ⟨wt, f, h, hf, exp, mc⟩ := H x _ ζ η at'
  choose z dg ne hz using fun v => far v (wt v) (f v) (hf v) (h v) (exp v)
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ => ne v, fun y hy => ?_⟩
  refine (mc z (fun v i => CharacterCase.chainAt (𝒞.WW.subtype.comp (w v)) ((l v).co i) (η.comp ((l v).up S))) dg y hy).trans ?_
  rw [num, scal, ← mul_assoc (G := ℂ_[p]), ← Finset.prod_mul_distrib, Units.val_mul, RingHom.map_mul, RingHom.map_mul, mul_assoc]
  refine congrArg _ ?_
  rw [← mul_assoc, Units.coe_prod, map_prod, map_prod, ← Finset.prod_mul_distrib, map_xi, character_map_ringHom]
  refine congrArg₂ _ (Finset.prod_congr rfl fun v _ => hz v) ((eΔ _ _ _).trans (congrArg₂ (fun a b => xi a _ S (ch _ b)) (RingHom.ext fun a => ?_) (funext₃ fun v i g => ?_)))
  · rw [RingHom.comp_apply, IsPoint.evHom_apply, ev_mapCoeff (p := p), hw]
    exact ((CharacterCase.CharacterBoundary.pt v₀.K).map_ev (p := p) (Algebra.ofId ℂ_[p] (Ultra ℂ_[p])) (continuous_algebraMap _ _) a η).symm
  · rw [hw, CharacterCase.CharacterBoundary.val_comp _ (CharacterCase.CharacterBoundary.pt v.K)]

variable (𝔬 V) in
theorem _root_.ArtinAllFields.EF.MC.RankOneMainConjecture.exists_xiLoc (j : ∀ v : B.PrimesAboveP F.K, CompletedUnramifiedIntegers p v.K →+* W) (hj : ∀ v w, Ints.e (j v w) = w.1) : ∃ l : ∀ v, ExplicitLocalUnit.Loc 𝔨.s W (V v), ExplicitLocalUnit.IsLoc l ∧
    ∀ S, Mod 𝔬.X S → ∀ k, ∃ (𝒞 : Fam.Coef p) (c : (Iwasawa 𝒞.WW S.LevelClassGroup)ˣ) (u : (𝕀 W S.LevelClassGroup)ˣ), ∀ x : OneSidedWeightCharacter k 𝔨 S W, x.Has (x.ev (inc _ _ u.1 * ExplicitLocalUnit.xiLoc l S)) fun n χ y =>
      scal 𝔬 V n χ ≠ 0 ∧ ∀ l, IsPartialLValueAtZero B χ l → algebraMap _ (Ultra ℂ_[p]) (gam k 𝔬 * l) = 𝒞.isPoint_ultralimitRing.evHom χ c.1 * algebraMap _ _ (scal 𝔬 V n χ * y) := by
  have l (v) := (nonempty_lc 𝔨.s (V v) (j v) (hj v)).some
  refine ⟨_, isLoc l, fun S md k => ?_⟩
  obtain ⟨d, hd⟩ := exists_log S
  obtain ⟨𝒞, c, N⟩ := exists_num (k := k) (d := d.toMonoidHom) hd l (B.pr F.K 1) md
  obtain ⟨u, H⟩ := exists_vals (k := k) (d := d.toMonoidHom) hd l (B.pr F.K 1) md.le
  refine ⟨𝒞, c, u, fun x => ?_⟩
  generalize inc W _ u.1 * ExplicitLocalUnit.xiLoc (fun v => (l v).toLoc) S = y at H
  obtain ⟨δ, eδ⟩ := Op.EulerCycleRatio.KernelInterpolation.exists_chars (Ints.point (p := p)) x.ψ x.small
  obtain ⟨χ, tw⟩ : ∃ χ, IsTw d δ χ := ⟨fun ξ => ((ed₀ p).θ ξ).comp d * δ, fun _ _ => rfl⟩
  obtain ⟨⟨a, b, o⟩, val⟩ := H x δ χ tw eδ
  refine ⟨⟨a, b, o ()⟩, ?_⟩
  filter_upwards [eventually_comap.1 (val.and (N x δ χ tw)), eventually_gt_atTop 0] with n h pos ζ η at'
  obtain ⟨z, rfl⟩ := Op.EulerCycleRatio.KernelInterpolation.exists_root 𝔨.𝔈 pos at'.root
  obtain rfl : η = χ (n, z) := ContinuousMonoidHom.ext <| (toCl_surjective _ _).forall.2 fun g => Units.ext <| by
    rw [at'.eq, tw, Units.val_mul, eδ, hd, ← (ed₀ p).evalAtRoot_onePow (O := x.O)]; rfl
  obtain ⟨val, N⟩ := h (n, z) rfl
  rw [show boundaryValueAtZeta (root (n, z)) (x.ev y) = num l (B.pr F.K 1) (χ (n, z)) from val ()]
  exact N _ at'

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
