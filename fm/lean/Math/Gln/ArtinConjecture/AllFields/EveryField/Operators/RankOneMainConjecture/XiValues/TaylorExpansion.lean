import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.BoundaryRingPoints
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter
open scoped Det
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation (far ed₀ root evH pts Pts PowerSeriesMaxIdealExtension BB)
variable {p : ℕ} [Fact p.Prime] {Λ O G H : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing O] [IsCNL O] [PComplete p O]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]

theorem mul_small {R : Type} [CommRing R] {I : Ideal R} {a b : R} (h : a - 1 ∈ I) (k : b - 1 ∈ I) : a * b - 1 ∈ I := by simpa using I.mul_sub_mul_mem h k
theorem map_small {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (f : R →+* R') [IsLocalHom f] {a : R} (h : a - 1 ∈ maximalIdeal R) :
    f a - 1 ∈ maximalIdeal R' := by simpa only [map_sub, map_one] using map_nonunit f _ h
scoped instance instIsLocalHomPowerSeriesRingHomC : IsLocalHom (PowerSeries.C (R := O)) := ⟨fun a u => by simpa using u.map PowerSeries.constantCoeff⟩

section
variable (f : Λ →+* O) [IsLocalHom f] (d : G →* Multiplicative ℤ_[p]) (φ : G →* H)

structure IsTay (τ : Iwasawa Λ G →+* 𝕀 O H) : Prop where
  loc : IsLocalHom τ
  alg : ∀ a, τ (algebraMap Λ _ a) = algebraMap O⟦X⟧ _ (.C (f a))
  of : ∀ g, τ (Iwasawa.of Λ g) = Iwasawa.of _ (φ g) * algebraMap O⟦X⟧ _ (onePow O (d g)).1

theorem exists_tay : ∃ τ, IsTay f d φ τ := by
  obtain ⟨τ, a, b, c⟩ := Det.exists_hom (p := p) ((algebraMap O⟦X⟧ (𝕀 O H)).comp (PowerSeries.C.comp f))
    (fun r u => ((IsUnit.of_map (algebraMap O⟦X⟧ (𝕀 O H)) _ u).of_map PowerSeries.C _).of_map f _)
    ((Iwasawa.univChar O⟦X⟧ H).comp φ * (Units.map (algebraMap O⟦X⟧ (𝕀 O H)).toMonoidHom).comp ((onePow O).comp d))
    fun g => mul_small (Det.of_sub (p := p) (φ g)) (map_small (algebraMap O⟦X⟧ (𝕀 O H)) (Det.onePow_sub (d g)))
  exact ⟨τ, a, b, c⟩

def tay₀ : Iwasawa Λ G →+* 𝕀 O H := (exists_tay f d φ).choose
theorem isTay : IsTay f d φ (tay₀ f d φ) := (exists_tay f d φ).choose_spec

def IsLog (E : Edge p G) : Prop := ∀ g, ((d g).toAdd : ℚ_[p]) = (E.ℓ g).toAdd

variable {d} {E : Edge p G} (l : IsLog d E)
include l

theorem IsLog.ker {g} : E.ℓ g = 1 ↔ d g = 1 := by rw [← toAdd_eq_zero, ← l, PadicInt.coe_eq_zero, toAdd_eq_zero]

theorem IsLog.mem_iff {g} : inc O H (tay₀ f d φ (Iwasawa.of Λ g - 1)) ∈ maximalIdeal _ ↔ E.ℓ g = 1 := by
  have : Det.red O H (tay₀ f d φ (Iwasawa.of Λ g)) = (onePow O (d g)).1.map (residue O) := by rw [(isTay f d φ).of]; simp [Det.red]
  refine (Det.isUnit_inc (p := p)).not_left.trans ?_
  rw [RingHom.map_sub, RingHom.map_sub, this, RingHom.map_one, RingHom.map_one, sub_eq_zero, l.ker]
  exact ⟨Det.eq_one_of_onePow, fun h => by simp [h]⟩

theorem IsLog.le : (E.I Λ).map ((inc O H).comp (tay₀ f d φ)) ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.2 <| E.I_le
  (fun a m => by
    rw [Ideal.mem_comap, RingHom.comp_apply, (isTay f d φ).alg]
    exact (Det.isUnit_inc (p := p)).not_left.2 (by simp [Det.red, (residue_eq_zero_iff _).2 (map_nonunit f a m)]))
  fun _ _ => (l.mem_iff f φ).2

def tay : E.𝔸 Λ →+* 𝔸 O H := Bdry.lift (maximalIdeal _) _ (l.le f φ) (notMem_maximalIdeal.1 (mt (l.mem_iff f φ).1 E.ℓ_γ))
theorem tay_alg (a) : tay f φ l (algebraMap (Iwasawa Λ G) _ a) = inc O H (tay₀ f d φ a) := by unfold tay; rw [Bdry.lift_algebraMap]; rfl
theorem tay_mem (x) (m : x ∈ E.𝕀 Λ) : tay f φ l x ∈ maximalIdeal _ := l.le f φ <| by
  rw [← show (tay f φ l).comp (algebraMap (Iwasawa Λ G) _) = (inc O H).comp (tay₀ f d φ) from RingHom.ext (tay_alg f φ l), ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ m
end

def IsTw (d : G → Multiplicative ℤ_[p]) (δ : Chars G ℂ_[p]) (χ : Op.EulerCycleRatio.KernelInterpolation.RootOfUnityPoint p → Chars G ℂ_[p]) : Prop := ∀ ξ g, χ ξ g = (ed₀ p).θ ξ (d g) * δ g

section
variable {d : G →* Multiplicative ℤ_[p]} {δ : Chars G ℂ_[p]} {χ : Op.EulerCycleRatio.KernelInterpolation.RootOfUnityPoint p → Chars G ℂ_[p]} {E : Edge p G} (h : IsTw d δ χ)
include h
theorem IsTw.comp (φ : H →ₜ* G) {d' : H → _} (e : ∀ g, d (φ g) = d' g) : IsTw d' (δ.comp φ) fun ξ => (χ ξ).comp φ := fun ξ g => e g ▸ h ξ (φ g)
theorem IsTw.eq (l : IsLog d E) (ξ : Op.EulerCycleRatio.KernelInterpolation.RootOfUnityPoint p) : E.θ ξ.2 (2 * ξ.1) * δ = χ ξ := ContinuousMonoidHom.ext fun g => by
  rw [h, ContinuousMonoidHom.mul_apply, E.θ_apply, ← l]; rfl
theorem IsTw.near (l : IsLog d E) : Tendsto χ (far p) (E.near ℂ_[p]) := by
  obtain ⟨r, -, lt, m⟩ := Chars.exists_ball (p := p) δ
  have t : Tendsto (fun ξ : Op.EulerCycleRatio.KernelInterpolation.RootOfUnityPoint p => (ξ.2, δ)) (far p) (𝓟 {y | y.2 ∈ Chars.ball ℂ_[p] (E.D : Set G) r}) := tendsto_principal.2 (.of_forall fun _ d _ => m d trivial)
  have := (Vec.FarTwistSite.near_all (E := E) (C := ℂ_[p]) lt).comp (Op.EulerCycleRatio.KernelInterpolation.tendsto_two.prodMk t)
  simpa only [Function.comp_def, h.eq l] using this
end

variable [Ints p O]

variable (p) in
def vals {A : Type} [CommRing A] (e : A →+* BB O) : Subring (A × (Op.EulerCycleRatio.KernelInterpolation.RootOfUnityPoint p → ℂ_[p])) where
  carrier := {y | (pts p O).Has (fun _ : Unit => e y.1) fun ξ _ => y.2 ξ}
  zero_mem' := (Pts.Has.alg (pts p O) fun _ => 0).congr (fun _ => (map_zero _).trans e.map_zero.symm) fun ξ _ => (evH O ξ).map_zero
  one_mem' := (Pts.Has.alg (pts p O) fun _ => 1).congr (fun _ => (map_one _).trans e.map_one.symm) fun ξ _ => (evH O ξ).map_one
  neg_mem' a := ((Pts.Has.alg (pts p O) fun _ => -1).mul a).congr (fun _ => by simp) fun ξ _ => by simp [pts]
  add_mem' a b := (Pts.Has.add a b).congr (fun _ => (e.map_add ..).symm) fun _ _ => rfl
  mul_mem' a b := (Pts.Has.mul a b).congr (fun _ => (e.map_mul ..).symm) fun _ _ => rfl

variable {W : Type} [CommRing W] [IsCNL W] [PComplete p W] (i : W →+* O) [IsLocalHom i] {ψ : H →* Oˣ} (sm : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal O)

variable (p ψ) in
def evB : 𝔸 W H →+* BB O := (evAt (p := p) ψ).comp (measureRingMap i)

include sm

theorem exists_ev : ∃ e : 𝕀 W H →+* O⟦X⟧, IsLocalHom e ∧ (∀ s, e (algebraMap W⟦X⟧ _ s) = s.map i) ∧ (∀ g, e (Iwasawa.of _ g) = .C (ψ g).1) ∧
    ∀ a, evB p i ψ (inc W H a) = algebraMap _ _ (e a) := by
  obtain ⟨e, a, b, c : ∀ g, _ = PowerSeries.C (ψ g).1⟩ := Det.exists_hom (p := p) (PowerSeries.map i) (fun _ u => u.of_map _ _) ((Units.map (PowerSeries.C (R := O)).toMonoidHom).comp ψ)
    fun g => map_small PowerSeries.C (sm g)
  have s (g) : algebraMap O (𝕆 O) (ψ g) - 1 ∈ maximalIdeal _ := by
    simpa only [𝕆.maximalIdeal_eq, map_sub, map_one] using Ideal.mem_map_of_mem (algebraMap O (𝕆 O)) (sm g)
  refine ⟨e, a, b, c, fun a => ?_⟩
  change evAt ψ (measureRingMap i (inc W H a)) = (𝕆.of O).comp e a
  rw [evAt, measureRingMap, inc, ArtinAllFields.Pt.ofChr_mapCoeff, ArtinAllFields.Pt.ofChr_mapCoeff]
  exact RingHom.congr_fun (ArtinAllFields.Pt.ofChr_eq (η := (Units.map (algebraMap O (𝕆 O)).toMonoidHom).comp ψ) _ (Det.small p s) (by simp [b]) (by simp [c])).symm a

variable {f : Λ →+* W} [IsLocalHom f] {d : G →* Multiplicative ℤ_[p]} {φ : G →* H} {τ : Iwasawa Λ G →+* 𝕀 W H} (t : IsTay f d φ τ) {δ : Chars G ℂ_[p]}
  {χ : Op.EulerCycleRatio.KernelInterpolation.RootOfUnityPoint p → Chars G ℂ_[p]} (h : IsTw d δ χ) (eδ : ∀ g, Ints.e (ψ (φ g)).1 = (δ g).1) {ι : Λ →+* ℂ_[p]} (pt : IsPoint ι) (eι : ∀ a, Ints.e (i (f a)) = ι a)
include t h eδ pt eι

theorem IsTay.vals : (∀ a, (inc W H (τ a), fun ξ => ev ι a (χ ξ)) ∈ vals p (evB p i ψ)) ∧ ∀ E : Edge p G, IsLog d E → ∀ T : E.𝔸 Λ →+* 𝔸 W H,
    (∀ a, T (algebraMap _ _ a) = inc W H (τ a)) → ∀ x : E.𝔸 Λ, x.IsOver → (T x, fun ξ => E.val ι x (χ ξ)) ∈ vals p (evB p i ψ) := by
  obtain ⟨e, _, a, b, c⟩ : ∃ e : Iwasawa Λ G →+* O⟦X⟧, IsLocalHom e ∧ (∀ s, e (algebraMap Λ _ s) = .C (i (f s))) ∧
      (∀ g, e (Iwasawa.of _ g) = .C (ψ (φ g)).1 * (onePow O (d g)).1) ∧ ∀ a, evB p i ψ (inc W H (τ a)) = algebraMap _ _ (e a) := by
    obtain ⟨e, _, a, b, c⟩ := exists_ev (p := p) i sm
    have := t.loc
    exact ⟨e.comp τ, inferInstance, fun _ => by rw [RingHom.comp_apply, t.alg, a, PowerSeries.map_C],
      fun _ => by rw [RingHom.comp_apply, t.of, e.map_mul, a, b, Det.map_onePow], fun _ => c _⟩
  have key (ξ x) : evH O ξ (e x) = ev ι x (χ ξ) := RingHom.congr_fun (IsPoint.ext (p := p) ((Op.EulerCycleRatio.KernelInterpolation.isPoint_evalAtRoot ξ).comp e) (pt.isPoint_evHom (p := p) (χ ξ))
    (fun _ => by rw [RingHom.comp_apply, a, Op.EulerCycleRatio.KernelInterpolation.evalAtRoot_C, eι]; exact (ev_algebraMap (p := p) _ _ _).symm)
    fun g => by
      rw [RingHom.comp_apply, b, map_mul, Op.EulerCycleRatio.KernelInterpolation.evalAtRoot_C, eδ, show evH O ξ (onePow O (d g)).1 = _ from (ed₀ p).evalAtRoot_onePow ξ (d g), mul_comm, ← Units.val_mul, ← h]
      exact (ev_of (p := p) ι g (χ ξ)).symm) x
  refine ⟨fun x => (Pts.Has.alg (pts p O) fun _ => e x).congr (fun _ => (c x).symm) fun ξ _ => key ξ x, fun E l T eT x o => ?_⟩
  let P : Pts p (E.I Λ) (E.T Λ) (far p) := ⟨fun ξ a => ev ι a (χ ξ), fun ξ => E.t (χ ξ), fun c => (h.near l).eventually (E.eventually_conv pt c)⟩
  have ex : Bdry.Extends ((evB p i ψ).comp T) e := ⟨fun _ => by rw [RingHom.comp_apply, eT, c], E.I_le
    (fun _ m => by rw [Ideal.mem_comap, a]; exact Ideal.mem_map_of_mem _ (map_nonunit i _ (map_nonunit f _ m)))
    fun g _ z => by simpa [b, l.ker.1 z] using Ideal.mem_map_of_mem (PowerSeries.C (R := O)) (sm (φ g))⟩
  have : P.Has (fun _ : Unit => x) fun ξ _ => E.val ι x (χ ξ) := ⟨o.imp fun _ => .imp fun _ h _ => h, .of_forall fun _ _ => rfl⟩
  exact this.map (pts p O) ex key

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
