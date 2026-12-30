import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology
open scoped MvPowerSeries.WithPiTopology
section
variable {Q R S : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] {O : Subgroup Q}
theorem coboundaryDefect_ringHom_comp (χ : O →* R) (ev : R →+* S) (w : O → R) (q) : coboundaryDefect (ev.toMonoidHom.comp χ) (ev ∘ w) q = ev (coboundaryDefect χ w q) := by simp [coboundaryDefect]
theorem ringHom_comp_mem_boundingCocycles {χ : O →* R} (ev : R →+* S) (c : Continuous ev) {𝓐 : Set (Subgroup Q)} {w : O → R} (h : w ∈ MemberwiseBoundingCocycles χ 𝓐) : ev ∘ w ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) 𝓐 :=
  mem_memberwiseBoundingCocycles_iff.2 ⟨mem_Zc_iff_continuous_cocycle.2 ⟨c.comp (mem_Zc_iff_continuous_cocycle.1 (mem_memberwiseBoundingCocycles_iff.1 h).1).1, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 (mem_memberwiseBoundingCocycles_iff.1 h).1).2]⟩, fun A m y z hy hz => by
    rw [coboundaryDefect_ringHom_comp, (mem_memberwiseBoundingCocycles_iff.1 h).2 A m y z hy hz, map_zero]⟩
theorem coboundaryDefect_eq_zero_of_mem_coboundaries {ψ : O →* R} {z : O → R} (h : z ∈ TwistedCoboundaries ψ) (q) : coboundaryDefect ψ z q = 0 := by
  obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.1 h
  simp only [coboundaryDefect, Pi.smul_apply, smul_eq_mul]; ring
theorem coboundaryDefect_conj {ψ : O →* R} {z : O → R} (h : z ∈ ContinuousTwistedCocycles ψ) (q y y' : O) : coboundaryDefect ψ z (q * y * q⁻¹, q * y' * q⁻¹) = ψ q * coboundaryDefect ψ z (y, y') := by
  have g : ∀ t : O, ψ (q * t * q⁻¹) = ψ t := fun t => by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have f : ∀ t : O, z (q * t * q⁻¹) = z q + ψ q * z t - ψ t * z q := fun t => by
    have a := (mem_Zc_iff_continuous_cocycle.1 h).2 (q * t * q⁻¹) q
    rw [inv_mul_cancel_right, (mem_Zc_iff_continuous_cocycle.1 h).2 q t, g t] at a
    rw [a]; ring
  simp only [coboundaryDefect, f, g]; ring
end
variable {p : ℕ} [Fact p.Prime]
theorem primitiveRoot_pow_appr_eq_one_iff₂ {θ : ℂ_[p]} {m : ℕ} (h : IsPrimitiveRoot θ (p ^ m)) (z : ℤ_[p]) : θ ^ z.appr m = 1 ↔ (p : ℤ_[p]) ^ m ∣ z := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have v : z.appr m = (PadicInt.toZModPow m z).val := (ZMod.val_natCast_of_lt (z.appr_lt m)).symm
  rw [h.pow_eq_one_iff_dvd, v, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
theorem exists_character_eq_primitiveRoot_pow_appr {V : Type} [Group V] (l : V →* Multiplicative ℤ_[p]) (m : ℕ) : ∃ (θ : ℂ_[p]) (ψ : V →* ℂ_[p]), IsPrimitiveRoot θ (p ^ m) ∧ ∀ y, ψ y = θ ^ (l y).toAdd.appr m := by
  have pp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ pp.ne_zero⟩
  have : NeZero ((p ^ m : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨θ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
  have v : ∀ t : ℤ_[p], t.appr m = (PadicInt.toZModPow m t).val := fun t => (ZMod.val_natCast_of_lt (t.appr_lt m)).symm
  refine ⟨θ, ⟨⟨fun y => θ ^ (l y).toAdd.appr m, by simp [v]⟩, fun a b => ?_⟩, h, fun _ => rfl⟩
  simp only [v, map_mul, toAdd_mul, map_add]
  rw [ZMod.val_add, ← pow_eq_pow_mod _ h.pow_eq_one, pow_add]
theorem eventually_not_prime_pow_dvd {z : ℤ_[p]} (h : z ≠ 0) : ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ m ∣ z := by
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.2 h)
  filter_upwards [eventually_ge_atTop k] with m hm d
  have := (PadicInt.norm_le_pow_iff_mem_span_pow z k).2 (Ideal.mem_span_singleton.2 ((pow_dvd_pow _ hm).trans d))
  exact absurd hk (not_lt.2 this)
section
variable {V : Type} [Group V] [TopologicalSpace V] (ψ : V →* ℂ_[p])
theorem cohomologyClass_add {z z' : V → ℂ_[p]} (hz : z ∈ ContinuousTwistedCocycles ψ) (hz' : z' ∈ ContinuousTwistedCocycles ψ) (h) : k3c ψ (z + z') h = k3c ψ z hz + k3c ψ z' hz' := rfl
theorem cohomologyClass_smul (a : ℂ_[p]) {z : V → ℂ_[p]} (hz : z ∈ ContinuousTwistedCocycles ψ) (h) : k3c ψ (a • z) h = a • k3c ψ z hz := rfl
theorem cohomologyClass_congr {z z' : V → ℂ_[p]} (e : z = z') (hz : z ∈ ContinuousTwistedCocycles ψ) (hz') : k3c ψ z hz = k3c ψ z' hz' := by subst e; rfl
end
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] (α : E →* MulAut Q) (O : Subgroup Q)
variable (p) in
def actsTriviallyOnHomology (s : E) : Prop := ∃ k : O → O, (∀ y, (k y).1 = α s y) ∧ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y
variable {α O}
theorem actsTriviallyOnHomology_iff {s : E} : actsTriviallyOnHomology p α O s ↔ ∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y :=
  ⟨fun ⟨k, a, b⟩ => ⟨k, ⟨⟨_, rfl, a⟩, b⟩, a⟩, fun ⟨k, ⟨_, b⟩, a⟩ => ⟨k, a, b⟩⟩
theorem actsTriviallyOnHomology_pow {s : E} (h : actsTriviallyOnHomology p α O s) (b : ℕ) : actsTriviallyOnHomology p α O (s ^ b) := by
  obtain ⟨k, a, t⟩ := h
  induction b with
  | zero => exact ⟨id, fun y => by simp, fun _ _ _ => rfl⟩
  | succ b i =>
    obtain ⟨k', a', t'⟩ := i
    exact ⟨k' ∘ k, fun y => by rw [Function.comp_apply, a', a, pow_succ, map_mul, MulAut.mul_apply], fun l cl y => by rw [Function.comp_apply, t' l cl, t l cl]⟩
theorem actsTriviallyOnHomology_conj {s u : E} {c c' : O → O} (cc' : Continuous c') (hc : ∀ y, (c y).1 = α u y) (hc' : ∀ y, (c' y).1 = α u⁻¹ y) (h : actsTriviallyOnHomology p α O s) : actsTriviallyOnHomology p α O (u⁻¹ * s * u) := by
  obtain ⟨k, a, t⟩ := h
  have c2 : ∀ y, c' (c y) = y := fun y => Subtype.ext (by rw [hc', hc, map_inv, MulAut.inv_apply_self])
  refine ⟨c' ∘ k ∘ c, fun y => by simp only [Function.comp_apply, hc', a, hc, map_mul, MulAut.mul_apply], fun l cl y => ?_⟩
  have := t (l.comp (MonoidHom.mk' c' (restricted_automorphism_map_mul hc'))) (cl.comp cc') (c y)
  simpa [c2] using this
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ)
include p2 hQ u
theorem character_comp_eq_of_padic_hom_invariant {k : O → O} (t : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y) (y : O) : χ (k y) = χ y :=
  universal_character_eq_of_padicInt_homs_eq u (fun ψ c h1 => (exists_ringHom_character_eq_of_constantCoeff_one p2 hQ u ψ c h1).imp fun _ a => ⟨a.1, MonoidHom.ext a.2⟩) fun l cl => t l cl y
theorem commute_projector_of_preserves_families {D : Subgroup Q} {𝓥 : Set (Subgroup Q)} {d : SurfacePowerSeriesRing p h} (mva : ∀ c ∈ ContinuousTwistedCocycles χ, ∃ a ∈ MemberwiseBoundingCocycles χ {D}, d • c - a ∈ MemberwiseBoundingCocycles χ 𝓥) {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (cev : Continuous ev)
    (n1 : ev.toMonoidHom.comp χ ≠ 1) (d0 : ev d ≠ 0) {π : Module.End ℂ_[p] (IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ))}
    (hπ : ∀ c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) {D} → π (Submodule.Quotient.mk c) = 0) ∧ (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) 𝓥 → π (Submodule.Quotient.mk c) = Submodule.Quotient.mk c))
    {k : O → O} (kD : ∀ w ∈ MemberwiseBoundingCocycles χ {D}, w ∘ k ∈ MemberwiseBoundingCocycles χ {D}) (kV : ∀ w ∈ MemberwiseBoundingCocycles χ 𝓥, w ∘ k ∈ MemberwiseBoundingCocycles χ 𝓥) {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ))}
    (hA : IsActionOnCohomology (ev.toMonoidHom.comp χ) k A) : Commute π A := by
  have zz : ∀ {𝓐 : Set (Subgroup Q)} {w : O → SurfacePowerSeriesRing p h}, w ∈ MemberwiseBoundingCocycles χ 𝓐 → ev ∘ w ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := fun hw => (mem_memberwiseBoundingCocycles_iff.1 (ringHom_comp_mem_boundingCocycles ev cev hw)).1
  have gen : ∀ w (hw : w ∈ ContinuousTwistedCocycles χ) (hz), π (A (k3c _ (ev ∘ w) hz)) = A (π (k3c _ (ev ∘ w) hz)) := fun w hw hz => by
    obtain ⟨a, ha, hb⟩ := mva w hw
    obtain ⟨zw, ew, Aw⟩ := hA ⟨ev ∘ w, hz⟩
    obtain ⟨zb, eb, Ab⟩ := hA ⟨ev ∘ (d • w - a), zz hb⟩
    have e1 : ev d • k3c _ (ev ∘ w) hz = k3c _ (ev ∘ a) (zz ha) + k3c _ (ev ∘ (d • w - a)) (zz hb) :=
      (cohomologyClass_smul _ _ hz (Submodule.smul_mem _ _ hz)).symm.trans ((cohomologyClass_congr _ (funext fun y => by simp) _ (add_mem (zz ha) (zz hb))).trans (cohomologyClass_add _ _ _ _))
    have e2 : ev d • k3c _ zw.1 zw.2 = k3c _ (ev ∘ (a ∘ k)) (zz (kD a ha)) + k3c _ (ev ∘ ((d • w - a) ∘ k)) (zz (kV _ hb)) :=
      (cohomologyClass_smul _ _ zw.2 (Submodule.smul_mem _ _ zw.2)).symm.trans ((cohomologyClass_congr _ (funext fun y => by simp [ew]) _ (add_mem (zz (kD a ha)) (zz (kV _ hb)))).trans (cohomologyClass_add _ _ _ _))
    have p1 : π (ev d • k3c _ (ev ∘ w) hz) = k3c _ (ev ∘ (d • w - a)) (zz hb) := by
      rw [e1, map_add]
      exact (congrArg₂ (· + ·) ((hπ ⟨_, zz ha⟩).1 (ringHom_comp_mem_boundingCocycles ev cev ha)) ((hπ ⟨_, zz hb⟩).2 (ringHom_comp_mem_boundingCocycles ev cev hb))).trans (zero_add _)
    have p2' : π (ev d • k3c _ zw.1 zw.2) = k3c _ (ev ∘ ((d • w - a) ∘ k)) (zz (kV _ hb)) := by
      rw [e2, map_add]
      exact (congrArg₂ (· + ·) ((hπ ⟨_, zz (kD a ha)⟩).1 (ringHom_comp_mem_boundingCocycles ev cev (kD a ha))) ((hπ ⟨_, zz (kV _ hb)⟩).2 (ringHom_comp_mem_boundingCocycles ev cev (kV _ hb)))).trans (zero_add _)
    have H : ev d • π (A (k3c _ (ev ∘ w) hz)) = ev d • A (π (k3c _ (ev ∘ w) hz)) := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_smul π, p1, map_smul]
      refine (congrArg (fun t => π (ev d • t)) Aw).trans (p2'.trans ?_)
      exact (cohomologyClass_congr _ eb.symm _ zb.2).trans Ab.symm
    have H' := congrArg (fun t => (ev d)⁻¹ • t) H
    simp only [smul_smul, inv_mul_cancel₀ d0, one_smul] at H'
    exact H'
  have zp := (VirtuallySolubleAction.cocycles_eq_g3Z_and_finrank p2 hQ u cev n1).1
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨z, hz, rfl⟩ := exists_eq_cohomologyClass ξ
  show π (A _) = A (π _)
  have hs : z ∈ Submodule.span ℂ_[p] ((ev ∘ ·) '' (ContinuousTwistedCocycles χ : Set (O → SurfacePowerSeriesRing p h))) := (zp ▸ hz : z ∈ cocycleImageSpan ev χ)
  have le : ∀ {t}, t ∈ Submodule.span ℂ_[p] ((ev ∘ ·) '' (ContinuousTwistedCocycles χ : Set (O → SurfacePowerSeriesRing p h))) → t ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := fun {t} ht => zp.symm ▸ (ht : t ∈ cocycleImageSpan ev χ)
  induction hs using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨w, hw, rfl⟩ := ht
    exact gen w hw hz
  | zero => exact (congrArg π (map_zero A)).trans ((map_zero π).trans ((map_zero A).symm.trans (congrArg A (map_zero π).symm)))
  | add s t hs ht i j => rw [cohomologyClass_add _ (le hs) (le ht), map_add, map_add, map_add, map_add, i, j]
  | smul r t ht i => rw [cohomologyClass_smul _ r (le ht), map_smul, map_smul, map_smul, map_smul, i]
theorem series_eq_zero_of_eval_eq_zero_on_ball (l₀ : O →* Multiplicative ℤ_[p]) (n : ℕ) (c0 : Continuous l₀) (f : SurfacePowerSeriesRing p h) (H : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → (∀ y, (p : ℤ_[p]) ^ n ∣ (l y).toAdd - (l₀ y).toAdd) →
    ∀ᶠ m in atTop, ∀ (θ : ℂ_[p]) (ψ : O →* ℂ_[p]) (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]), IsPrimitiveRoot θ (p ^ m) → (∀ y, ψ y = θ ^ (l y).toAdd.appr m) → Continuous ev → ev.toMonoidHom.comp χ = ψ → ev f = 0) : f = 0 := by
  let tt : O →* (⊤ : Subgroup O) := (MonoidHom.id O).codRestrict ⊤ fun _ => trivial
  have ct : Continuous tt := continuous_id.subtype_mk _
  refine VirtuallySolubleAction.t_conj_range_of_uv CurveTowers.dn_holds p2 hQ u (fun Ψ => ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ev.toMonoidHom.comp (χ.comp (Subgroup.subtype _)) = Ψ → ev f = 0) f
    ⟨l₀.comp (Subgroup.subtype _), n, c0.comp continuous_subtype_val, fun L cL hL => ?_⟩ fun ev c r _ => r ev c rfl
  filter_upwards [H (L.comp tt) (cL.comp ct) fun y => hL ⟨y, trivial⟩] with m hm
  obtain ⟨θ, Ψ, h1, h2⟩ := exists_character_eq_primitiveRoot_pow_appr L m
  exact ⟨θ, Ψ, h1, h2, fun ev c e => hm θ (Ψ.comp tt) ev h1 (fun y => h2 _) c (by rw [← e]; rfl)⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
