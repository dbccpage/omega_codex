import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TwistedLineCharacter
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open Sh (StageRingProduct TruncatedStageRing FactorsThroughGerm sqMap red)
open Function Iwasawa
open scoped RankInduction₂.Fr
variable {p : ℕ} [Fact p.Prime] {W R P Λ σ : Type} [CommRing W] [IsScal p W] [CommRing R] [IsCNL R] [CommRing P] [IsLocalRing P] [CommRing Λ] [IsLocalRing Λ] [Fintype σ]

def stMap (φ : P →+* Λ) [IsLocalHom φ] (i : StageIndex₂) : TruncatedStageRing P i.1 →+* TruncatedStageRing Λ i.1 :=
  Ideal.quotientMap (I := maximalIdeal P ^ (i.1 + 1)) (maximalIdeal Λ ^ (i.1 + 1)) φ ((Ideal.pow_right_mono (maximalIdeal_comap φ).ge _).trans (Ideal.le_comap_pow _ _))

theorem seq_span {P : Type} [CommRing P] {b : σ → P} {a : StageIndex₂ → P} (h : ∀ i, a i ∈ Ideal.span (.range b)) : ∃ c : σ → StageIndex₂ → P, ∑ t, c t * (fun _ => b t) = a := by
  choose c e using fun i => Ideal.mem_span_range_iff_exists_fun.1 (h i)
  exact ⟨swap c, funext fun i => (Finset.sum_apply ..).trans (e i)⟩

theorem seq_ext {x y : (StageIndex₂ → MvPowerSeries σ W) →+* R} (c : ∀ w : StageIndex₂ → W, x (MvPowerSeries.C ∘ w) = y (MvPowerSeries.C ∘ w)) (v : ∀ t, x (fun _ => .X t) = y fun _ => .X t)
    (m : ∀ t, y (fun _ => .X t) ∈ maximalIdeal R) : x = y := RingHom.ext fun a => sub_eq_zero.1 <| Iwasawa.Adic.eq_zero (maximalIdeal R) fun e => by
  induction e generalizing a with
  | zero => simp
  | succ e ih =>
    obtain ⟨b, k⟩ := seq_span (b := MvPowerSeries.X) (a := a - MvPowerSeries.C ∘ MvPowerSeries.constantCoeff ∘ a) fun i => ArtinSoluble.Iwasawa.Adic.sub_C_mem (a i)
    rw [← add_eq_of_eq_sub k]
    simp only [map_add, map_sum, map_mul, c, v, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul, pow_succ]
    exact sum_mem fun t _ => Ideal.mul_mem_mul (ih _) (m t)

theorem char_ext (hp : (p : R) ∈ maximalIdeal R) {m} {a b : Multiplicative (Fin m → ℤ_[p]) →* Rˣ} (i : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) (j : ∀ g, (b g).1 - 1 ∈ maximalIdeal R)
    (h : ∀ t, a (.ofAdd (Pi.single t 1)) = b (.ofAdd (Pi.single t 1))) (g) : (a g).1 = b g := sub_eq_zero.1 <| Iwasawa.Adic.eq_zero (maximalIdeal R) fun e => by
  obtain ⟨⟨U, u⟩, V, v⟩ := And.intro (AdicCont.of_sub_one_mem hp i e) (AdicCont.of_sub_one_mem hp j e)
  obtain ⟨k, o⟩ := IsFiniteZpModule.exists_pow_mem (U ⊓ V)
  choose y q using fun t => Ideal.mem_span_singleton.1 ((g.toAdd t).appr_spec k)
  rw [show g = (∏ t, .ofAdd (Pi.single t 1) ^ (g.toAdd t).appr k) * .ofAdd y ^ p ^ k from Multiplicative.toAdd.injective (funext fun t => by simp [← q, Pi.single_apply])]
  have := sub_mem (u _ (o (.ofAdd y)).1) (v _ (o (.ofAdd y)).2)
  simp only [sub_sub_sub_cancel_right, map_mul, map_prod, map_pow, h, Units.val_mul, ← mul_sub] at this ⊢
  exact Ideal.mul_mem_left _ _ this

theorem exists_onto (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : ∃ (m : ℕ) (π : Multiplicative (Fin m → ℤ_[p]) →* G), Surjective π := by
  obtain ⟨ι, _, f, s⟩ := IsFiniteZpModule.exists_surjective (G := G)
  have e := (LinearEquiv.funCongrLeft ℤ ℤ_[p] (Fintype.equivFin ι)).toAddEquiv.toMultiplicative
  exact ⟨_, f.toMonoidHom.comp e.toMonoidHom, s.comp e.surjective⟩

variable [Algebra (OO W) R]

variable (W) in
structure Hull (z : σ → R) where
  Λ : Type
  [ring : CommRing Λ]
  [isLocal : IsLocalRing Λ]
  [noeth : IsNoetherianRing Λ]
  q : MvPowerSeries σ W →+* Λ
  x : StageRingProduct (TruncatedStageRing Λ) →+* R
  ψ : Λ →+* R
  isLocalHomQ : IsLocalHom q
  loc : IsLocalHom ψ
  inj : Injective ψ
  ae : FactorsThroughGerm x
  const : ∀ a, x (algebraMap Λ _ a) = ψ a
  var : ∀ t, ψ (q (.X t)) = z t
  scalar : ∀ w : StageIndex₂ → W, x (red Λ fun i => q (.C (w i))) = algebraMap _ _ (ultraLimitHom W w)

attribute [instance] Hull.ring Hull.isLocal Hull.noeth Hull.loc Hull.isLocalHomQ

theorem exists_down [IsNoetherianRing P] {x : StageRingProduct (TruncatedStageRing P) →+* R} (ae : FactorsThroughGerm x) {q : P →+* Λ} (s : Surjective q) (le : ∀ a, q a = 0 → x (red P fun _ => a) = 0) :
    ∃ y : StageRingProduct (TruncatedStageRing Λ) →+* R, FactorsThroughGerm y ∧ ∀ a : StageIndex₂ → P, y (red Λ fun i => q (a i)) = x (red P a) := by
  let π := (red Λ).comp (q.compLeft StageIndex₂)
  have su : Surjective π := (Sh.red_surjective Λ).comp s.comp_left
  have z (a) (h : ∀ᶠ i in StageUltrafilter₃, π a i = 0) : x (red P a) = 0 := by
    have (i : StageIndex₂) : ∃ u, q u = q (a i) ∧ (π a i = 0 → u ∈ maximalIdeal P ^ (i.1 + 1)) := by
      obtain k | k := em' (π a i = 0); exact ⟨a i, rfl, (absurd · k)⟩
      have m : q (a i) ∈ maximalIdeal Λ ^ (i.1 + 1) := Ideal.Quotient.eq_zero_iff_mem.1 k
      rw [← map_maximalIdeal_of_surjective q s, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective q s] at m
      exact m.imp fun _ h => ⟨h.2, fun _ => h.1⟩
    choose u e m using this
    obtain ⟨_, b, (k : Ideal.span _ = _)⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker q))
    obtain ⟨c, l⟩ := seq_span (b := b) (a := a - u) fun i => by simp [k, e]
    rw [← add_eq_of_eq_sub l]
    simp only [map_add, map_sum, map_mul, ae (red P u) (h.mono fun i h => Ideal.Quotient.eq_zero_iff_mem.2 (m i h)), fun t => le (b t) (k.le Ideal.mem_span_range_self),
      mul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨y, e⟩ := LValueAlgebra.factor su (g := x.comp (red P)) fun a h => z a (.of_forall (congrFun h))
  exact ⟨y, su.forall.2 fun a h => (RingHom.congr_fun e a).trans (z a h), RingHom.congr_fun e⟩

variable (W) in
theorem nonempty_hull [IsLocalHom (algebraMap (OO W) R)] {z : σ → R} (m : ∀ t, z t ∈ maximalIdeal R) : Nonempty (Hull W z) := by
  obtain ⟨h, l, c, v⟩ : ∃ h : OO (MvPowerSeries σ W) →+* R, IsLocalHom h ∧ (∀ c : StageIndex₂ → W, h (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = algebraMap _ _ (ultraLimitHom W c)) ∧
      ∀ t, h (RankInduction₂.Fr.const _ (.X t)) = z t := by
    obtain ⟨e, a, b⟩ := RankInduction₂.Fr.exists_ser W σ
    have := (Ser.isLocalHom_iff (Ser.ev (OO W) z)).2 fun t => by rw [Ser.ev_X m]; exact m t
    exact ⟨(Ser.ev (OO W) z).toRingHom.comp e.toRingHom, ⟨fun a u => isUnit_of_map_unit e a (this.1 _ u)⟩, fun c => (congrArg _ (a c)).trans (AlgHom.commutes _ _),
      fun t => (congrArg _ (b t)).trans (Ser.ev_X m t)⟩
  let ψ := h.comp (RankInduction₂.Fr.const _)
  have s := ψ.rangeRestrict_surjective
  have := IsLocalRing.of_surjective' _ s
  have := isNoetherianRing_of_surjective _ _ _ s
  have ae : FactorsThroughGerm (Sh.lim (MvPowerSeries σ W)) := Sh.factorsThroughGerm_of_isLim (A := UltraRing (UltraRing (MvPowerSeries σ W))) (Sh.isLim_lim _)
  obtain ⟨x, ae, e⟩ := exists_down (ae.comp h) s fun a k => (congrArg h (Sh.lim_red _ _)).trans (congrArg Subtype.val k)
  simp only [RingHom.comp_apply, Sh.lim_red] at e
  exact ⟨⟨ψ.range, ψ.rangeRestrict, x, ψ.range.subtype, s.isLocalHom, ⟨s.forall.2 fun a u => (isUnit_of_map_unit ψ a u).map _⟩, Subtype.val_injective, ae,
    s.forall.2 fun a => e fun _ => a, v, fun w => (e _).trans (c w)⟩⟩

namespace Hull
variable {z : σ → R} (H : Hull W z)

theorem exists_char {G : Type} [Group G] (hp : (p : R) ∈ maximalIdeal R) {a : G →* Rˣ} (sm : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {m}
    {π : Multiplicative (Fin m → ℤ_[p]) →* G} (s : Surjective π) (k : Fin m → σ) (e : ∀ t, z (k t) = a (π (.ofAdd (Pi.single t 1))) - 1) : ∃ f : G →* H.Λˣ, ∀ g, H.ψ (f g) = a g := by
  obtain ⟨χ, i, j⟩ := RankInduction₂.Fr.exists_char (p := p) (B := MvPowerSeries σ W)
    (fun u => IsScal.p_mem (O := W) (map_natCast (MvPowerSeries.constantCoeff (σ := σ) (R := W)) p ▸ u.map _)) _ fun t => RankInduction₂.Fr.X_mem (k t)
  have : ∀ g, ∃ u, H.ψ u = a g := s.forall.2 fun g => ⟨H.q (χ g), char_ext hp (a := (Units.map (H.ψ.comp H.q).toMonoidHom).comp χ) (b := a.comp π)
    (fun g => by simpa using map_nonunit (H.ψ.comp H.q) _ (i g)) (fun _ => sm _) (fun t => Units.ext (by simp [j, H.var, e])) g⟩
  choose f e using this
  exact ⟨MonoidHom.toHomUnits ⟨⟨f, H.inj (by simp [e])⟩, fun _ _ => H.inj (by simp [e])⟩, e⟩

theorem exists_frame [Algebra ℤ_[p] W] {n} {E : ImagQuad p} {F : Fld E} {S : F.Lev} (𝔣 : RankInduction₂.Frame W n S) (g : RankInduction₂.𝕋 (OO W) F n →ₐ[OO W] R) [l : IsLocalHom g] (k : Fin 𝔣.r → σ)
    (e : ∀ t, z (k t) = g (Ser.X _ (𝔣.var t))) : ∃ (φ : 𝔣.Λ →+* H.Λ) (_ : IsLocalHom φ), (∀ w, φ (.C w) = H.q (.C w)) ∧
      (∀ a, H.ψ (φ a) = g (𝔣.ι (ultraLimitHom _ fun _ => a))) ∧ H.x.comp (sqMap (stMap φ)) = g.toRingHom.comp 𝔣.x := by
  obtain ⟨φ, c, v⟩ : ∃ φ : 𝔣.Λ →+* H.Λ, (∀ w, φ (.C w) = H.q (.C w)) ∧ ∀ t, φ (.X t) = H.q (.X (k t)) := by
    obtain ⟨φ, v⟩ := exists_eval (R := W) (maximalIdeal (MvPowerSeries σ W)) _ fun t => RankInduction₂.Fr.X_mem (k t)
    exact ⟨H.q.comp φ, fun w => congrArg H.q (φ.commutes w), fun t => congrArg H.q (v t)⟩
  have : ∀ a : StageIndex₂ → 𝔣.Λ, H.x (red _ fun i => φ (a i)) = g (𝔣.ι (ultraLimitHom _ a)) := by
    refine RingHom.congr_fun (seq_ext (x := H.x.comp ((red _).comp (φ.compLeft StageIndex₂))) (y := g.toRingHom.comp (𝔣.ι.comp (ultraLimitHom _))) (fun w => ?_) (fun t => ?_) fun t => ?_) <;>
      simp only [RingHom.comp_apply, 𝔣.scalar, 𝔣.ι_X]
    · exact (congrArg (fun a => H.x (red _ a)) (funext fun i => c (w i))).trans ((H.scalar w).trans (g.commutes _).symm)
    · exact (H.const (φ (.X t))).trans (by rw [v, H.var, e]; rfl)
    · exact mt (l.1 _) (Ser.X_mem _)
  have q (a) := (H.const (φ a)).symm.trans (this fun _ => a)
  refine ⟨φ, ⟨fun a u => isUnit_of_map_unit (RankInduction₂.Fr.const _) a (isUnit_of_map_unit 𝔣.ι _ (l.1 _ ((congrArg IsUnit (q a)).mp (u.map H.ψ))))⟩, c, q,
    RingHom.ext ((Sh.red_surjective _).forall.2 fun a => (this a).trans (congrArg (fun a => g (𝔣.ι a)) (Sh.lim_red _ a).symm))⟩

end ArtinAllFields.EF.MC.TwistedLineCharacter.Hull
