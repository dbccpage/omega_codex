import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Arc
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Coordinates
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.ThetaValue
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LocalLines
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Transverse

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFields.CommonAxis
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble Gal Iwasawa IsLocalRing ArtinAllFields.Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {γ : 𝔾 p → ℤ_[p]} {f f' : 𝔾 p → ℤ}

theorem isTestFn_mono (h : IsTestFn S f) (le : F' ≤ F) {S' : F'.Lev} (hS : S.set ⊆ S'.set) : IsTestFn S' f := by
  obtain ⟨U, ht, he⟩ := h
  let φ : S'.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map (K := F.G) (L := F'.G) le hS
  have e : ∀ g : F'.G, φ (S'.toCl g) = S.toCl ⟨g, le g.2⟩ := fun g => congrArg S.toCl (Subtype.ext (by simp))
  refine ⟨U.comap φ.toMonoidHom φ.continuous, fun g hg => ht (φ.toMonoidHom.isOfFinOrder hg), fun g h hh => ?_⟩
  exact he ⟨g, le g.2⟩ ⟨h, le h.2⟩ (e h ▸ hh)

theorem isTestFn_mul (h : IsTestFn S f) (h' : IsTestFn S f') : IsTestFn S (f * f') := by
  obtain ⟨U, ht, he⟩ := h
  obtain ⟨U', ht', he'⟩ := h'
  exact ⟨U ⊓ U', le_inf ht ht', fun g h hh => by simp [he g h hh.1, he' g h hh.2]⟩

theorem isTestFn_of_hom {η} (hη : η ∈ S.homs ℤ_[p]) (a : ZMod p → ℤ) (h : ∀ g : F.G, f g = a (BaseChange₃.bar η g)) : IsTestFn S f := by
  obtain ⟨c, hc⟩ := S.mem_homs_iff.1 hη
  let k : S.LevelClassGroup →* Multiplicative (ZMod p) := (AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom).comp c
  have ho : IsOpen (k.ker : Set S.LevelClassGroup) := by
    have : (k.ker : Set S.LevelClassGroup) = (fun x => (c x).toAdd) ⁻¹' Metric.ball 0 1 := by
      ext x
      simp [k, MonoidHom.mem_ker, BaseChange₃.Probe.toZMod_eq_zero]
      exact (PadicInt.norm_lt_one_iff_dvd _).symm
    rw [this]
    exact Metric.isOpen_ball.preimage (continuous_toAdd.comp (IsFiniteZpModule.continuous c))
  refine ⟨⟨k.ker, ho⟩, fun x hx => ?_, fun g g' hg => ?_⟩
  · obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set x
    show k (S.toCl g) = 1
    simp [k, ← hc, BaseChange₃.Probe.hom_tors hη hx]
  · have z : BaseChange₃.bar η g' = 0 := by
      have : k (S.toCl g') = 1 := hg
      simpa [k, ← hc, BaseChange₃.bar] using this
    rw [h g, ← Subgroup.coe_mul, h (g * g'), (BaseChange₃.Probe.bar_mem hη).1, z, add_zero]

theorem dvd_push_iff {c : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} (hs : Function.Surjective c) {φ : F.G → ℤ_[p]}
    (e : ∀ g, (c (S.toCl g)).toAdd = φ g) (μ : S.Λ) :
    (p : Iwasawa ℤ_[p] (Multiplicative ℤ_[p])) ∣ push ℤ_[p] c μ ↔ μ ∈ BaseChange₃.arcIdeal S φ := by
  have k : {x | c x = 1} = S.toCl '' {g | φ g = 0} := by
    rw [← Set.image_preimage_eq {x | c x = 1} (toCl_surjective F.G S.set)]
    congr 1; ext g; simp [← e]
  have s : Function.Surjective (push ℤ_[p] c).toRingHom := push_surjective hs
  rw [BaseChange₃.arcIdeal, ← k, ← ker_push, ← Ideal.mem_span_singleton]
  refine Iff.of_eq ?_
  rw [show RingHom.ker (push ℤ_[p] c) = RingHom.ker (push ℤ_[p] c).toRingHom from rfl, ← Ideal.comap_map_of_surjective' _ s,
    Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_comap]
  rfl

theorem axis_iff : Axis S γ ↔ (fun g : F.G => γ g) ∈ S.homs ℤ_[p] ∧ (∃ g ∈ F.G, γ g = 1) ∧
    S.zeta ∉ BaseChange₃.arcIdeal S fun g => γ g := by
  constructor
  · rintro ⟨c, ax, e⟩
    refine ⟨S.mem_homs_iff.2 ⟨c.toMonoidHom, fun g => (e g).symm⟩, ?_, fun h => ax.zeta ((dvd_push_iff ax.surj e _).2 h)⟩
    obtain ⟨x, hx⟩ := ax.surj (.ofAdd 1)
    obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set x
    exact ⟨g, g.2, by rw [← e, hx]; rfl⟩
  · rintro ⟨h, ⟨g₁, m, e₁⟩, hz⟩
    obtain ⟨c, hc⟩ := S.mem_homs_iff.1 h
    have s : Function.Surjective c := fun a => by
      obtain ⟨g, hg⟩ := BaseChange₃.Probe.surjective h (fun z => by simpa [BaseChange₃.bar, e₁] using congrFun z ⟨g₁, m⟩) a.toAdd
      exact ⟨S.toCl g, Multiplicative.toAdd.injective ((hc g).symm.trans hg)⟩
    let c' : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p] := ⟨c, IsFiniteZpModule.continuous c⟩
    have e : ∀ g : F.G, (c' (S.toCl g)).toAdd = γ g := fun g => (hc g).symm
    exact ⟨c', ⟨s, fun d => hz ((dvd_push_iff (c := c') s e _).1 d)⟩, e⟩

theorem axis_subset (hS : S.Full) (h : Axis S γ) : S.set ⊆ nonvanishingPlaces γ F := by
  intro w hw
  obtain ⟨hh, ⟨g₁, m, e₁⟩, hz⟩ := axis_iff.1 h
  by_contra hl
  obtain ⟨x, a⟩ := BaseChange₃.Probe.exists_arc hh (fun z => by simpa [BaseChange₃.bar, e₁] using congrFun z ⟨g₁, m⟩)
  have : (BaseChange₃.arcIdeal S fun g : F.G => γ g).IsPrime := a.ker ▸ RingHom.ker_isPrime x
  obtain ⟨v, hv, hd⟩ := BaseChange₃.exists_deep hS
  refine hz (BaseChange₃.zeta_mem_of_collides ⟨v, hv, hd.1.not_mem_pPlaces⟩ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) hw fun g hg => ?_)
  refine Ideal.mem_sup_right (of_sub_one_mem_augIdeal ⟨g, ?_, rfl⟩)
  by_contra hne
  exact hl ⟨g, ⟨hg, g.2⟩, hne⟩

theorem exists_surj_of_push {θ : S.Λ} {π : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} {x₀ : S.LevelClassGroup} (h0 : π x₀ ≠ 1)
    (h : ¬ (p : Iwasawa ℤ_[p] (Multiplicative ℤ_[p])) ∣ push ℤ_[p] π θ) :
    ∃ c : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p], Function.Surjective c ∧ ¬ (p : Iwasawa ℤ_[p] (Multiplicative ℤ_[p])) ∣ push ℤ_[p] c θ := by
  classical
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hex : ∃ n : ℕ, ∃ x, ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (π x).toAdd := by
    obtain ⟨u, n, e⟩ : ∃ (u : ℤ_[p]ˣ) (n : ℕ), (π x₀).toAdd = u * (p : ℤ_[p]) ^ n :=
      ⟨_, _, PadicInt.unitCoeff_spec (fun z => h0 (Multiplicative.toAdd.injective z))⟩
    refine ⟨n, x₀, fun d => ?_⟩
    rw [e, Units.dvd_mul_left, pow_dvd_pow_iff hp PadicInt.irreducible_p.not_isUnit] at d
    omega
  obtain ⟨x₁, hx₁⟩ := Nat.find_spec hex
  have hall : ∀ x, (p : ℤ_[p]) ^ Nat.find hex ∣ (π x).toAdd := by
    intro x
    rcases Nat.eq_zero_or_pos (Nat.find hex) with z | z
    · simp [z]
    · by_contra d
      exact Nat.find_min hex (Nat.sub_lt z one_pos) ⟨x, by rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find hex from z)]⟩
  choose q hq using hall
  have hn : (p : ℤ_[p]) ^ Nat.find hex ≠ 0 := pow_ne_zero _ hp
  let c₀ : S.LevelClassGroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun x => .ofAdd (q x)) fun a b => by
    apply Multiplicative.toAdd.injective
    apply mul_left_cancel₀ hn
    simp [mul_add, ← hq]
  let c : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p] := ⟨c₀, IsFiniteZpModule.continuous c₀⟩
  let m : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
    ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ Nat.find hex)),
      IsFiniteZpModule.continuous (p := p) _⟩
  have mc : m.comp c = π := ContinuousMonoidHom.ext fun x => Multiplicative.toAdd.injective (hq x).symm
  refine ⟨c, fun a => ?_, fun d => h ?_⟩
  · have hu : IsUnit (q x₁) := by
      by_contra k
      apply hx₁
      rw [hq x₁, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le ((mem_maximalIdeal _).2 k)))
    have hm : (fun g : F.G => (c (S.toCl g)).toAdd) ∈ S.homs ℤ_[p] := S.mem_homs_iff.2 ⟨c₀, fun _ => rfl⟩
    obtain ⟨g₁, rfl⟩ := toCl_surjective F.G S.set x₁
    obtain ⟨g, hg⟩ := BaseChange₃.Probe.surjective hm (fun z => by
      have := congrFun z g₁
      exact (hu.map (PadicInt.toZMod (p := p))).ne_zero this) a.toAdd
    exact ⟨S.toCl g, Multiplicative.toAdd.injective hg⟩
  · rw [← mc, ← push_push]
    simpa using map_dvd (push ℤ_[p] m) d

theorem exists_axis (hS : S.Large) (le : S ≤ T) (hi : S.InfOrder S T) : ∃ γ, Axis S γ ∧ Axis T γ := by
  classical
  obtain ⟨e, he, H⟩ := BaseChange₃.exists_euler le
  have := charP_residueField ℤ_[p] (Fact.out : p.Prime)
  obtain ⟨co⟩ := BaseChange₃.FormalExpansion.nonempty_co (p := p) S.LevelClassGroup
  have hk := co.ker_red (A := ℤ_[p])
  have pr : (RingHom.ker (co.red ℤ_[p])).IsPrime := RingHom.ker_isPrime _
  have ee : e ∉ RingHom.ker (co.red ℤ_[p]) := by
    refine (H _ pr).2 fun w a b k => ?_
    obtain ⟨g, m, i⟩ := hi w a b
    refine co.red_ne.2 (isPrimitive_aeval i (P := .X - 1) (by simpa using Polynomial.X_sub_C_ne_zero (1 : ResidueField ℤ_[p]))) ?_
    simpa using k g m
  have ez : S.zeta ∉ RingHom.ker (co.red ℤ_[p]) := by
    rw [← hk]
    refine fun k => hS.l2 (Ideal.mem_sup_left ?_)
    simpa [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span] using k
  obtain ⟨π, hπ⟩ := isPrimitive_iff_exists.1 (co.red_ne.1 (pr.mul_notMem ee ez))
  have hd : ¬ (p : Iwasawa ℤ_[p] (Multiplicative ℤ_[p])) ∣ push ℤ_[p] π (e * S.zeta) := fun d => by
    refine hπ (zero_dvd_iff.1 ?_)
    have := map_dvd (mapCoeff (Multiplicative ℤ_[p]) (residue ℤ_[p])) d
    rwa [map_natCast, CharP.cast_eq_zero] at this
  obtain ⟨x₀, hx₀⟩ : ∃ x, π x ≠ 1 := by
    by_contra! one
    apply hd
    obtain ⟨v, hv, hdv⟩ := BaseChange₃.exists_deep hS.toFull
    have mz : S.zeta ∈ maximalIdeal S.Λ :=
      BaseChange₃.zeta_mem_of_collides ⟨v, hv, hdv.1.not_mem_pPlaces⟩ (PComplete.mem_maximalIdeal p _) hv fun g _ => by
        rw [mem_maximalIdeal, mem_nonunits_iff, Iwasawa.isUnit_iff, map_sub, map_one, aug_of, sub_self]
        exact not_isUnit_zero
    have ma : aug ℤ_[p] S.LevelClassGroup (e * S.zeta) ∈ maximalIdeal ℤ_[p] := by
      have := Ideal.mul_mem_left _ e mz
      rwa [mem_maximalIdeal, mem_nonunits_iff, Iwasawa.isUnit_iff, ← mem_nonunits_iff, ← mem_maximalIdeal] at this
    have kk : push ℤ_[p] π (e * S.zeta - algebraMap _ _ (aug ℤ_[p] S.LevelClassGroup (e * S.zeta))) = 0 := by
      rw [← RingHom.mem_ker, ker_push, show {g | π g = 1} = (Set.univ : Set S.LevelClassGroup) from Set.eq_univ_of_forall one, ← ker_aug]
      simp
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at kk
    rw [kk, ← map_natCast (algebraMap ℤ_[p] _)]
    exact map_dvd _ (Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le ma))
  obtain ⟨c, hs, hc⟩ := exists_surj_of_push hx₀ hd
  refine ⟨fun g => if hg : g ∈ F.G then (c (S.toCl ⟨g, hg⟩)).toAdd else 0, ⟨c, ⟨hs, fun d => hc ?_⟩, fun g => ?_⟩,
    ⟨c.comp (Fld.Lev.lower le), ⟨fun a => ?_, fun d => hc ?_⟩, fun g => ?_⟩⟩
  · rw [map_mul]; exact d.mul_left _
  · simp
  · obtain ⟨x, rfl⟩ := hs a
    obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set x
    exact ⟨T.toCl g, congrArg c (Sd.lower_toCl le g)⟩
  · rw [← push_push] at d
    rw [← he]; exact d
  · simp [Sd.lower_toCl]

end ArtinAllFields.CommonAxis

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble Iwasawa Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {γ : 𝔾 p → ℤ_[p]}

theorem live_eq_and_isStable (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (le : F' ≤ F) : nonvanishingPlaces γ F' = nonvanishingPlaces γ F ∧ IsStable F.G (nonvanishingPlaces γ F) := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  refine ⟨Set.ext fun w => ⟨fun ⟨g, hg, ne⟩ => ⟨g, ⟨hg.1, le hg.2⟩, ne⟩, fun ⟨g, hg, ne⟩ => ?_⟩, fun a ha w ⟨g, hg, ne⟩ => ?_⟩
  · obtain ⟨n, hn, -, hm⟩ := F'.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
    refine ⟨g ^ n, ⟨w.D.pow_mem hg.1 n, hm⟩, ?_⟩
    have e : γ (g ^ n) = n * γ g := BaseChange₃.Probe.hom_pow h ⟨g, hg.2⟩ n
    rw [e]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') ne
  · refine ⟨a * g * a⁻¹, ⟨Place.conj_mem_D_smul.2 hg.1, (Place.Aux.conj_iff ha g).2 hg.2⟩, ?_⟩
    have e : γ (a * g * a⁻¹) = γ g := by
      have e₁ := h.1 (⟨a, ha⟩ * ⟨g, hg.2⟩) (⟨a, ha⟩⁻¹ : F.G)
      have e₂ := h.1 ⟨a, ha⟩ ⟨g, hg.2⟩
      have e₃ := BaseChange₃.Probe.hom_inv h ⟨a, ha⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e₁ e₂ e₃
      rw [e₁, e₂, e₃]; ring
    rwa [e]

theorem map_toCl (le : F' ≤ F) (g : F'.G) : Cl.map (K := F.G) (L := F'.G) (S := S.set) (T := (S.above le).set) le le_rfl ((S.above le).toCl g) = S.toCl (Fld.res le g) :=
  congrArg S.toCl (Subtype.ext (by simp [Fld.res]; rfl))

theorem bar_ne_zero (onto : ∃ g ∈ F.G, γ g = 1) : BaseChange₃.bar (fun g : F.G => γ g) ≠ 0 := fun e => by
  obtain ⟨g, hg, h1⟩ := onto
  simpa [BaseChange₃.bar, h1] using congrFun e ⟨g, hg⟩

theorem p_mem_arc (φ : F.G → ℤ_[p]) : (p : S.Λ) ∈ BaseChange₃.arcIdeal S φ := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

theorem arc_prime {φ : F.G → ℤ_[p]} (h : φ ∈ S.homs ℤ_[p]) (h0 : BaseChange₃.bar φ ≠ 0) : (BaseChange₃.arcIdeal S φ).IsPrime := by
  obtain ⟨x, a⟩ := BaseChange₃.Probe.exists_arc h h0
  rw [← a.ker]; exact RingHom.ker_isPrime x

theorem mem_arc {φ : F.G → ℤ_[p]} (h : φ ∈ S.homs ℤ_[p]) (h0 : BaseChange₃.bar φ ≠ 0) (g : F.G) :
    of ℤ_[p] (S.toCl g) - 1 ∈ BaseChange₃.arcIdeal S φ ↔ φ g = 0 := by
  refine ⟨fun m => by_contra fun ne => ?_, fun e => Ideal.mem_sup_right (of_sub_one_mem_augIdeal ⟨g, e, rfl⟩)⟩
  obtain ⟨x, a⟩ := BaseChange₃.Probe.exists_arc h h0
  rw [← a.ker, RingHom.mem_ker, map_sub, map_one, a.eq] at m
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p]ˣ, φ g = u * (p : ℤ_[p]) ^ (φ g).valuation := ⟨_, PadicInt.unitCoeff_spec ne⟩
  rw [hu, mul_comm] at m
  have := BaseChange₃.Probe.lead_dvd (BaseChange₃.Probe.lead_pw_pow_mul_sub_one (φ g).valuation (u : ℤ_[p])) ((u.isUnit.map _).ne_zero)
  rw [m, zero_dvd_iff] at this
  exact pow_ne_zero _ PowerSeries.X_ne_zero this

theorem not_collides_iff (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (h0 : BaseChange₃.bar (fun g : F.G => γ g) ≠ 0) (w : Place p) :
    ¬ S.Collides (BaseChange₃.arcIdeal S fun g : F.G => γ g) w ↔ w ∈ nonvanishingPlaces γ F := by
  refine ⟨fun c => by_contra fun n => c fun g hg => (mem_arc h h0 g).2 (by_contra fun ne => n ⟨g, ⟨hg, g.2⟩, ne⟩),
    fun ⟨g, hg, ne⟩ c => ne ((mem_arc h h0 ⟨g, hg.2⟩).1 (c ⟨g, hg.2⟩ hg.1))⟩

theorem fresh (hS : S.Full) (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (onto : ∃ g ∈ F.G, γ g = 1)
    (hz : S.zeta ∉ BaseChange₃.arcIdeal S fun g : F.G => γ g) : nonvanishingPlaces γ F ∈ BaseChange₃.fresh F := by
  have h0 := bar_ne_zero onto
  have := arc_prime h h0
  have pl : BaseChange₃.IsPlain S (BaseChange₃.arcIdeal S fun g : F.G => γ g) := ⟨this, p_mem_arc _, by_contra fun n => by
    simp only [not_exists, not_and, not_not] at n
    obtain ⟨w, hw, d⟩ := BaseChange₃.exists_deep hS
    refine hz (BaseChange₃.zeta_mem_of_collides ⟨w, hw, d.1.not_mem_pPlaces⟩ (p_mem_arc _) hw fun g hg => n g ?_)
    exact d.2 ⟨hg, g.2⟩⟩
  exact Filter.mem_of_superset (BaseChange₃.IsPlain.fresh pl) fun w hw => (not_collides_iff h h0 w).1 hw

theorem zeta_iff (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (onto : ∃ g ∈ F.G, γ g = 1) (le : S ≤ T)
    (hl : ∀ w ∈ T, w ∉ S → w ∈ nonvanishingPlaces γ F) :
    T.zeta ∈ (BaseChange₃.arcIdeal T fun g : F.G => γ g) ↔ S.zeta ∈ BaseChange₃.arcIdeal S fun g : F.G => γ g := by
  have h0 := bar_ne_zero onto
  have pr := arc_prime h h0
  have sp : BaseChange₃.arcIdeal T (fun g : F.G => γ g) = (BaseChange₃.arcIdeal S fun g : F.G => γ g).comap (BaseChange₃.down le) := by
    have im : (BaseChange₃.arcIdeal T fun g : F.G => γ g).map (push ℤ_[p] (lower le)) = BaseChange₃.arcIdeal S fun g : F.G => γ g := by
      rw [BaseChange₃.arcIdeal, BaseChange₃.arcIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, Sd.map_augIdeal, ← Set.image_comp]
      congr 3
      exact funext (Sd.lower_toCl le)
    have surj : Function.Surjective (push ℤ_[p] (lower le)) := push_surjective fun a => by
      obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set a
      exact ⟨T.toCl g, Sd.lower_toCl le g⟩
    show _ = Ideal.comap (push ℤ_[p] (lower le)) _
    rw [← im, Ideal.comap_map_of_surjective' _ surj, eq_comm, sup_eq_left, ker_push]
    refine le_trans (augIdeal_le.2 fun a ha => ?_) le_sup_right
    obtain ⟨g, rfl⟩ := toCl_surjective F.G T.set a
    refine of_sub_one_mem_augIdeal ⟨g, h.2 g ?_, rfl⟩
    exact (QuotientGroup.eq_one_iff g).1 ((Sd.lower_toCl le g).symm.trans ha)
  obtain ⟨e, he, spare⟩ := BaseChange₃.exists_euler le
  have ne : e ∉ BaseChange₃.arcIdeal S fun g : F.G => γ g :=
    (spare _ pr).2 fun w hw nw => (not_collides_iff h h0 w).2 (hl w hw nw)
  rw [sp, Ideal.mem_comap, he, pr.mul_mem_iff_mem_or_mem, or_iff_right ne]

theorem hom_above (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (le : F' ≤ F) : (fun g : F'.G => γ g) ∈ (S.above le).homs ℤ_[p] := by
  refine ⟨fun a b => h.1 (Fld.res le a) (Fld.res le b), fun g hg => h.2 (Fld.res le g) ?_⟩
  have e := congrArg (Cl.map (K := F.G) (L := F'.G) (S := S.set) (T := (S.above le).set) le le_rfl) ((QuotientGroup.eq_one_iff g).2 hg)
  exact (QuotientGroup.eq_one_iff _).1 ((map_toCl le g).symm.trans (e.trans (map_one _)))

theorem zeta_step (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (onto : ∃ g ∈ F'.G, γ g = 1)
    (hz : S.zeta ∉ BaseChange₃.arcIdeal S fun g : F.G => γ g) {ψ : F.G → ZMod p} (s : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) :
    (S.above s.le).zeta ∉ BaseChange₃.arcIdeal (S.above s.le) fun g : F'.G => γ g := fun m => by
  have pr := arc_prime h (bar_ne_zero (onto.imp fun g hg => ⟨s.le hg.1, hg.2⟩))
  obtain ⟨u, hu⟩ := BaseChange₃.kida (S := S) s.le s.galois fun w hw g hg => (s.ker ⟨g, hg.2⟩).2 ((S.mem_homs_zmod.1 hψ).2.2 w hw ⟨g, hg.2⟩ hg.1)
  have le : BaseChange₃.arcIdeal (S.above s.le) (fun g : F'.G => γ g) ≤ (BaseChange₃.arcIdeal S fun g : F.G => γ g).comap (BaseChange₃.norm S s.le) := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by rw [Ideal.mem_comap, map_natCast]; exact p_mem_arc _)) (augIdeal_le.2 ?_)
    rintro _ ⟨g, hg, rfl⟩
    rw [Ideal.mem_comap, map_sub, map_one]
    show push ℤ_[p] _ (of _ _) - 1 ∈ _
    erw [push_of]
    exact Ideal.mem_sup_right (of_sub_one_mem_augIdeal ⟨Fld.res s.le g, hg, (map_toCl s.le g).symm⟩)
  have q := sub_mem (show BaseChange₃.norm S s.le (S.above s.le).zeta ∈ BaseChange₃.arcIdeal S fun g : F.G => γ g from le m) (Ideal.mem_of_dvd _ hu (p_mem_arc _))
  rw [sub_sub_cancel] at q
  exact hz (pr.mem_of_pow_mem _ ((pr.mem_or_mem q).resolve_left fun c => pr.ne_top (Ideal.eq_top_of_isUnit_mem _ c u.isUnit)))

end ArtinAllFields.MovingPairCrossing

set_option autoImplicit false
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open Matrix Module
variable {B k : Type} [CommRing B] [Field k] {n : ℕ}

theorem exists_compl (W : Submodule k (Fin n → k)) : ∃ t : Fin (finrank k ((Fin n → k) ⧸ W)) → Fin n,
    LinearIndependent k fun i => W.mkQ (Pi.single (t i) 1) := by
  obtain ⟨κ, f, hf, hs, li⟩ := exists_linearIndependent' k fun i : Fin n => W.mkQ (Pi.single i 1)
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have top : Submodule.span k (Set.range fun i : Fin n => W.mkQ (Pi.single i 1)) = ⊤ := by
    rw [show (fun i : Fin n => W.mkQ (Pi.single i 1)) = W.mkQ ∘ Pi.basisFun k (Fin n) by funext i; simp, Set.range_comp,
      Submodule.span_image, (Pi.basisFun k (Fin n)).span_eq, Submodule.map_top, Submodule.range_mkQ]
  have c := finrank_span_eq_card li
  rw [hs, top, finrank_top] at c
  let e : Fin (finrank k ((Fin n → k) ⧸ W)) ≃ κ := (finCongr c).trans (Fintype.equivFin κ).symm
  exact ⟨f ∘ e, li.comp e e.injective⟩

set_option maxHeartbeats 1000000 in
theorem exists_border (D : Matrix (Fin n) (Fin n) B) (x : B →+* k) (y : B →+* DualNumber k) (hy : ∀ μ, (y μ).fst = x μ) {v : Fin n → k}
    (hv : D.map x *ᵥ v = 0) (nl : ∀ v', D.map x *ᵥ v' + D.map (fun μ => (y μ).snd) *ᵥ v ≠ 0) :
    ∃ z : B, y z ≠ 0 ∧ ∀ {K : Type} [Field K] (x' : B →+* K), x' z ≠ 0 →
      finrank K (LinearMap.ker (D.map x').mulVecLin) < finrank k (LinearMap.ker (D.map x).mulVecLin) := by
  classical
  let L := (D.map x).mulVecLin
  let r := finrank k (LinearMap.ker L)
  have h1 : finrank k ((Fin n → k) ⧸ LinearMap.range L) = r := by
    have a := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
    have b := L.finrank_range_add_finrank_ker
    omega
  have h2 : finrank k ((Fin n → k) ⧸ LinearMap.range (D.map x)ᵀ.mulVecLin) = r := by
    have a := Submodule.finrank_quotient_add_finrank (LinearMap.range (D.map x)ᵀ.mulVecLin)
    have b := L.finrank_range_add_finrank_ker
    have c := (D.map x).rank_transpose
    simp only [Matrix.rank, L, r] at b c ⊢
    omega
  obtain ⟨t, ht⟩ := exists_compl (LinearMap.range L)
  obtain ⟨s, hs⟩ := exists_compl (LinearMap.range (D.map x)ᵀ.mulVecLin)
  let t' : Fin r → Fin n := t ∘ finCongr h1.symm
  let s' : Fin r → Fin n := s ∘ finCongr h2.symm
  let N : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) B :=
    fromBlocks D (Matrix.of fun i a => if i = t' a then 1 else 0) (Matrix.of fun a j => if j = s' a then 1 else 0) 0
  let P := N.adjugate
  have Nmap {K : Type} [CommRing K] (φ : B →+* K) : N.map φ =
      fromBlocks (D.map φ) (Matrix.of fun i a => if i = t' a then (1 : K) else 0) (Matrix.of fun a j => if j = s' a then (1 : K) else 0) 0 := by
    ext (i | i) (j | j) <;> simp [N, fromBlocks, apply_ite φ]
  have det : x N.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Nmap]
    refine fun h => ?_
    obtain ⟨u, ne, hu⟩ := exists_mulVec_eq_zero_iff.2 h
    rw [fromBlocks_mulVec] at hu
    have hl := fun i => congrFun hu (.inl i)
    have hr := fun a => congrFun hu (.inr a)
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.zero_mulVec, add_zero] at hl hr
    have F0 (a) : u (.inl (s' a)) = 0 := by simpa [mulVec, dotProduct] using hr a
    have E (c : Fin r → k) : (Matrix.of fun i a => if i = t' a then (1 : k) else 0) *ᵥ c = ∑ a, c a • Pi.single (t' a) 1 := by
      funext i; simp [mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
    have c0 : ∀ a, u (.inr a) = 0 := by
      refine Fintype.linearIndependent_iff.1 (ht.comp _ (finCongr h1.symm).injective) (fun a => u (.inr a)) ?_
      have m : ∑ a, u (.inr a) • Pi.single (t' a) (1 : k) ∈ LinearMap.range L :=
        ⟨-(fun i => u (.inl i)), by
          funext i
          have := hl i
          rw [Pi.add_apply, E] at this
          simp only [L, mulVecLin_apply, mulVec_neg, Pi.neg_apply]
          exact (eq_neg_of_add_eq_zero_right this).symm⟩
      have := (Submodule.Quotient.mk_eq_zero _).2 m
      simpa [← Submodule.mkQ_apply, map_sum, t'] using this
    have ker : D.map x *ᵥ (fun i => u (.inl i)) = 0 := funext fun i => by
      simpa [c0, mulVec, dotProduct, Function.comp_def] using hl i
    have orth : ∀ a ∈ LinearMap.range (D.map x)ᵀ.mulVecLin, a ⬝ᵥ (fun i => u (.inl i)) = 0 := by
      rintro _ ⟨a, rfl⟩
      rw [mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec, ker, dotProduct_zero]
    have span : LinearMap.range (D.map x)ᵀ.mulVecLin ⊔ Submodule.span k (Set.range fun a => Pi.single (s' a) (1 : k)) = ⊤ := by
      refine (Submodule.map_mkQ_eq_top _ _).1 ?_
      rw [Submodule.map_span, ← Set.range_comp]
      exact (hs.comp _ (finCongr h2.symm).injective).span_eq_top_of_card_eq_finrank' (by simp [h2])
    refine ne (funext fun i => ?_)
    rcases i with i | a
    · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (span ▸ Submodule.mem_top (x := Pi.single i (1 : k)))
      have b0 : b ⬝ᵥ (fun i => u (.inl i)) = 0 := by
        clear e
        induction hb using Submodule.span_induction with
        | mem _ h => obtain ⟨a, rfl⟩ := h; simpa using F0 a
        | zero => simp
        | add _ _ _ _ h h' => simp [add_dotProduct, h, h']
        | smul c _ _ h => simp [smul_dotProduct, h]
      simpa [← e, add_dotProduct, orth a ha, b0, eq_comm] using (single_dotProduct (fun i => u (.inl i)) (1 : k) i).symm
    · exact c0 a
  have blk {K : Type} [CommRing K] (φ : B →+* K) : N.map φ * P.map φ = φ N.det • 1 ∧ P.map φ * N.map φ = φ N.det • 1 := by
    simp only [← RingHom.mapMatrix_apply, ← map_mul, P, mul_adjugate, adjugate_mul]
    constructor <;> (ext i j; simp [Matrix.one_apply, apply_ite φ])
  obtain ⟨a, b, hab⟩ : ∃ a b, y (P (.inr a) (.inr b)) ≠ 0 := by
    by_contra! h
    obtain ⟨u, hu⟩ : IsUnit (y N.det) := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rw [hy]; exact det.isUnit)
    let c : Fin n ⊕ Fin r → DualNumber k := Sum.elim 0 fun a => (↑u⁻¹ : DualNumber k) * TrivSqZeroExt.inl (v (s' a))
    let w := P.map y *ᵥ c
    have hw : N.map y *ᵥ w = Sum.elim (0 : Fin n → DualNumber k) fun a => TrivSqZeroExt.inl (v (s' a)) := by
      rw [mulVec_mulVec, (blk y).1, smul_mulVec, one_mulVec, ← hu]
      funext i; cases i <;> simp [c]
    have w0 : ∀ a, w (.inr a) = 0 := fun a => by simp [w, c, mulVec, dotProduct, h]
    rw [Nmap, fromBlocks_mulVec] at hw
    have hl (i) : (D.map y *ᵥ fun j => w (.inl j)) i = 0 := by
      simpa [Function.comp_def, w0, mulVec, dotProduct] using congrFun hw (.inl i)
    have hr (a) : w (.inl (s' a)) = TrivSqZeroExt.inl (v (s' a)) := by
      simpa [mulVec, dotProduct, Function.comp_def] using congrFun hw (.inr a)
    have e : (fun j => (w (.inl j)).fst) = v := by
      by_contra ne
      refine det ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Nmap]
      refine exists_mulVec_eq_zero_iff.1 ⟨Sum.elim ((fun j => (w (.inl j)).fst) - v) (0 : Fin r → k), fun z => ne (sub_eq_zero.1 (funext fun j => congrFun z (.inl j))), ?_⟩
      rw [fromBlocks_mulVec]
      funext i; rcases i with i | a
      · have := congrArg TrivSqZeroExt.fst (hl i)
        have hv := congrFun hv i
        simp only [mulVec, dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, Matrix.map_apply, hy, Pi.zero_apply] at this hv
        simp [mulVec, dotProduct, Function.comp_def, mul_sub, Finset.sum_sub_distrib, this, hv]
      · simp [mulVec, dotProduct, Function.comp_def, hr]
    refine nl (fun j => (w (.inl j)).snd) (funext fun i => ?_)
    have := congrArg TrivSqZeroExt.snd (hl i)
    simpa [mulVec, dotProduct, TrivSqZeroExt.snd_sum, hy, ← e, Finset.sum_add_distrib, mul_comm] using this
  refine ⟨N.det * P (.inr a) (.inr b), fun e => hab ?_, fun {K} _ x' hz => ?_⟩
  · rw [map_mul] at e
    exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rw [hy]; exact det.isUnit)).mul_right_eq_zero.1 e
  obtain ⟨d0, p0⟩ := mul_ne_zero_iff.1 (by rwa [map_mul] at hz)
  let Φ : (Fin r → K) →ₗ[K] (Fin r → K) := (Matrix.of fun a b => x' (P (.inr a) (.inr b))).mulVecLin
  let G : LinearMap.ker (D.map x').mulVecLin →ₗ[K] (Fin r → K) := (LinearMap.pi fun a => LinearMap.proj (s' a)) ∘ₗ Submodule.subtype _
  have key (u : LinearMap.ker (D.map x').mulVecLin) : x' N.det • Sum.elim u.1 (0 : Fin r → K) = P.map x' *ᵥ Sum.elim (0 : Fin n → K) (G u) := by
    have : N.map x' *ᵥ Sum.elim u.1 (0 : Fin r → K) = Sum.elim (0 : Fin n → K) (G u) := by
      rw [Nmap, fromBlocks_mulVec]
      funext i; rcases i with i | a
      · have e : (D.map x' *ᵥ fun j => u.1 j) i = 0 := congrFun (LinearMap.mem_ker.1 u.2) i
        simp [Function.comp_def, e, mulVec, dotProduct] at e ⊢
        exact e
      · simp [G, mulVec, dotProduct, Function.comp_def]
    rw [← this, mulVec_mulVec, (blk x').2, smul_mulVec, one_mulVec]
  have inj : Function.Injective G := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => Subtype.ext (funext fun j => by
    have := congrFun (key u) (.inl j)
    rw [hu] at this
    simpa [d0, mulVec, dotProduct] using this))
  have le : LinearMap.range G ≤ LinearMap.ker Φ := by
    rintro _ ⟨u, rfl⟩
    funext a
    have := congrFun (key u) (.inr a)
    simp only [Pi.smul_apply, Sum.elim_inr, Pi.zero_apply, smul_zero] at this
    simpa [Φ, mulVec, dotProduct] using this.symm
  have ne : LinearMap.ker Φ ≠ ⊤ := fun h => p0 (by
    have := congrFun (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top (x := Pi.single b (1 : K)))) a
    simpa [Φ] using this)
  calc finrank K (LinearMap.ker (D.map x').mulVecLin) = finrank K (LinearMap.range G) := (LinearMap.finrank_range_of_inj inj).symm
    _ ≤ finrank K (LinearMap.ker Φ) := Submodule.finrank_mono le
    _ < finrank K (Fin r → K) := Submodule.finrank_lt ne
    _ = _ := finrank_fin_fun K

end ArtinAllFields.MovingPairCrossing

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.BaseChange₃
open MvPowerSeries hiding C
open ArtinAllFields.Fld
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

def ev (a : ℕ) : Multiplicative (Fin 2 → ℤ_[p]) →ₜ* Multiplicative (Unit → ℤ_[p]) where
  toFun v := .ofAdd fun _ => v.toAdd 0 + (p : ℤ_[p]) ^ (a + 1) * v.toAdd 1
  map_one' := by ext; simp
  map_mul' v w := by
    apply Multiplicative.toAdd.injective
    funext u
    simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply]
    ring
  continuous_toFun := by
    refine continuous_ofAdd.comp (continuous_pi fun _ => ?_)
    fun_prop

def snd : Multiplicative (Fin 2 → ℤ_[p]) →ₜ* Multiplicative (Unit → ℤ_[p]) where
  toFun v := .ofAdd fun _ => v.toAdd 1
  map_one' := by ext; simp
  map_mul' v w := by
    apply Multiplicative.toAdd.injective
    funext u
    simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply]
  continuous_toFun := by
    refine continuous_ofAdd.comp (continuous_pi fun _ => ?_)
    fun_prop

theorem exists_line_ne_zero {x : Iwasawa (ZMod p) (Multiplicative (Fin 2 → ℤ_[p]))} (hx : x ≠ 0) :
    ∃ a₀ : ℕ, ∀ a, a₀ ≤ a → push (ZMod p) (ev a) x ≠ 0 := by
  classical
  let e : Multiplicative (Fin 2 → ℤ_[p]) ≃ₜ* Multiplicative (Fin 2 → ℤ_[p]) := .refl _
  let G := coords (p := p) (ZMod p) e x
  obtain ⟨d₀, hd₀⟩ := (ne_zero_iff_exists_coeff_ne_zero G).1 (by simpa [G] using hx)
  have ex1 : ∃ j, ∃ d : Fin 2 →₀ ℕ, d 1 = j ∧ coeff d G ≠ 0 := ⟨_, d₀, rfl, hd₀⟩
  have ex0 : ∃ i, ∃ d : Fin 2 →₀ ℕ, d 1 = Nat.find ex1 ∧ d 0 = i ∧ coeff d G ≠ 0 :=
    let ⟨d, h1, h⟩ := Nat.find_spec ex1; ⟨_, d, h1, rfl, h⟩
  obtain ⟨d, d1, d0, hd⟩ := Nat.find_spec ex0
  refine ⟨d 0, fun a ha h0 => hd ?_⟩
  let w : Fin 2 → ℕ := ![1, p ^ (a + 1)]
  have big : d 0 < p ^ (a + 1) := ha.trans_lt ((Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.1.one_lt))
  have uniq : ∀ d' : Fin 2 →₀ ℕ, coeff d' G ≠ 0 → ∑ i, d' i * w i = ∑ i, d i * w i → d' = d := fun d' h' eq => by
    have m1 : d 1 ≤ d' 1 := d1 ▸ Nat.find_min' ex1 ⟨d', rfl, h'⟩
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at eq
    have e1 : d' 1 = d 1 := by
      by_contra ne
      have : (d 1 + 1) * p ^ (a + 1) ≤ d' 1 * p ^ (a + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this
      omega
    rw [e1] at eq
    ext i
    fin_cases i
    · simpa using eq
    · simpa using e1
  have : CharP (MvPowerSeries Unit (ZMod p)) p := charP_of_injective_algebraMap' (ZMod p) p
  have hs : HasSubst fun i => (X () : MvPowerSeries Unit (ZMod p)) ^ w i :=
    hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> simp [w, hp.1.ne_zero]
  let u : Multiplicative (Unit → ℤ_[p]) ≃ₜ* Multiplicative (Unit → ℤ_[p]) := .refl _
  have := PComplete.out (p := p) (A := ZMod p)
  let J := (Ideal.span {(p : ZMod p)}).comap (constantCoeff (σ := Unit) (R := ZMod p))
  have one : coords (p := p) (ZMod p) u (of _ (.ofAdd fun _ => (1 : ℤ_[p]))) = 1 + X () := by
    rw [← coords_of_basis (A := ZMod p) u ()]
    congr 2
  have pow : coords (p := p) (ZMod p) u (of _ (.ofAdd fun _ => (p : ℤ_[p]) ^ (a + 1))) = 1 + X () ^ p ^ (a + 1) := by
    rw [show (fun _ : Unit => (p : ℤ_[p]) ^ (a + 1)) = (p ^ (a + 1)) • fun _ : Unit => (1 : ℤ_[p]) from
      funext fun _ => by simp, ofAdd_nsmul, map_pow, map_pow, one, add_pow_char_pow, one_pow]
  have key : ((substAlgHom (R := ZMod p) hs).comp (coords (p := p) (ZMod p) e).toAlgHom).toRingHom =
      ((coords (p := p) (ZMod p) u).toAlgHom.comp (push (ZMod p) (ev a))).toRingHom := by
    refine ringHom_ext_basis e J (fun i => ?_) (fun a => by simp [-substAlgHom_apply]) fun i => ?_
    · refine Ideal.mem_comap.2 ?_
      convert (Ideal.span {(p : ZMod p)}).zero_mem
      fin_cases i <;> simp [e, -substAlgHom_apply, -coe_substAlgHom, substAlgHom_X, hp.1.ne_zero, w]
    · have e0 : ev (p := p) a (e.symm (.ofAdd (Pi.single 0 1))) = .ofAdd fun _ => 1 :=
        Multiplicative.toAdd.injective (funext fun _ => by
          show (Pi.single 0 1 : Fin 2 → ℤ_[p]) 0 + (p : ℤ_[p]) ^ (a + 1) * (Pi.single 0 1 : Fin 2 → ℤ_[p]) 1 = 1
          simp)
      have e1 : ev (p := p) a (e.symm (.ofAdd (Pi.single 1 1))) = .ofAdd fun _ => (p : ℤ_[p]) ^ (a + 1) :=
        Multiplicative.toAdd.injective (funext fun _ => by
          show (Pi.single 1 1 : Fin 2 → ℤ_[p]) 0 + (p : ℤ_[p]) ^ (a + 1) * (Pi.single 1 1 : Fin 2 → ℤ_[p]) 1 = _
          simp)
      fin_cases i <;> simp [-substAlgHom_apply, -coe_substAlgHom, substAlgHom_X, w, e0, e1, one, pow]
  have h2 : subst (fun i => (X () : MvPowerSeries Unit (ZMod p)) ^ w i) G = 0 := by
    simpa [h0, G] using DFunLike.congr_fun key x
  have h3 := congrArg (coeff (Finsupp.single () (∑ i, d i * w i))) h2
  have h4 : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => ((X () : MvPowerSeries Unit (ZMod p)) ^ w i) ^ k) = X () ^ ∑ i, d i * w i :=
    fun d => by rw [Finsupp.prod_pow, ← Finset.prod_pow_eq_pow_sum]; simp only [pow_mul']
  rw [coeff_subst hs, finsum_eq_single _ d] at h3
  · rwa [h4, coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one] at h3
  · intro d' hne
    by_cases hd' : coeff d' G = 0
    · rw [hd', zero_smul]
    rw [h4, coeff_X_pow, if_neg, smul_zero]
    exact fun h => hne (uniq d' hd' (Finsupp.single_injective _ h).symm)

theorem mem_arcIdeal_iff {φ : F.G → ℤ_[p]} (h : φ ∈ S.homs ℤ_[p]) (h0 : bar φ ≠ 0) (π : S.LevelClassGroup →ₜ* Multiplicative (Unit → ℤ_[p]))
    (e : ∀ g, π (S.toCl g) = .ofAdd fun _ => φ g) (z : S.Λ) :
    z ∈ arcIdeal S φ ↔ mapCoeff _ PadicInt.toZMod (push ℤ_[p] π z) = 0 := by
  have s : Function.Surjective (push ℤ_[p] π) := push_surjective fun a =>
    let ⟨g, hg⟩ := Probe.surjective h h0 (a.toAdd ()); ⟨S.toCl g, by rw [e, hg]; rfl⟩
  have k : {c | π c = 1} = S.toCl '' {g | φ g = 0} := by
    rw [← Set.image_preimage_eq {c | π c = 1} (toCl_surjective F.G S.set)]
    congr 1; ext g; simp [e, funext_iff]
  suffices H : RingHom.ker ((mapCoeff _ (PadicInt.toZMod (p := p))).comp (push ℤ_[p] π).toRingHom) = arcIdeal S φ by
    rw [← H]; rfl
  rw [← RingHom.comap_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), arcIdeal, ← k, ← ker_push]
  refine .trans (congrArg (Ideal.comap (push ℤ_[p] π)) ?_) (Ideal.comap_map_of_surjective' _ s _)
  simp [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]

theorem exists_near {η γ : F.G → ℤ_[p]} (hη : η ∈ S.homs ℤ_[p]) (hγ : γ ∈ S.homs ℤ_[p]) (η0 : bar η ≠ 0) (γ0 : bar γ ≠ 0)
    (hz : S.zeta ∉ arcIdeal S γ) : ∃ c : ℤ_[p], S.zeta ∉ arcIdeal S (η + ((p : ℤ_[p]) * c) • γ) := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
  obtain ⟨f', hf'⟩ := S.mem_homs_iff.1 hγ
  obtain ⟨π, hπ⟩ : ∃ π : S.LevelClassGroup →ₜ* Multiplicative (Fin 2 → ℤ_[p]), ∀ g, π (S.toCl g) = .ofAdd ![η g, γ g] := by
    let π' : S.LevelClassGroup →* Multiplicative (Fin 2 → ℤ_[p]) := MonoidHom.mk' (fun c => .ofAdd ![(f c).toAdd, (f' c).toAdd]) fun a b => by
      simp [← ofAdd_add]
    exact ⟨⟨π', IsFiniteZpModule.continuous π'⟩, fun g => by rw [hf, hf']; rfl⟩
  let y := mapCoeff _ PadicInt.toZMod (push ℤ_[p] π S.zeta)
  have ne : y ≠ 0 := fun h => hz ((mem_arcIdeal_iff hγ γ0 (snd.comp π) (fun g => by exact (congrArg snd (hπ g)).trans (by ext; rfl)) _).2 (by
    rw [← push_push, ← push_mapCoeff, show mapCoeff _ PadicInt.toZMod (push ℤ_[p] π S.zeta) = 0 from h, map_zero]))
  obtain ⟨a, ha'⟩ := exists_line_ne_zero ne
  have ha := ha' a le_rfl
  refine ⟨(p : ℤ_[p]) ^ a, fun hm => ha ?_⟩
  have hb : bar (η + ((p : ℤ_[p]) * (p : ℤ_[p]) ^ a) • γ) = bar η := funext fun g => by simp [bar]
  have m := add_mem hη (Submodule.smul_mem _ ((p : ℤ_[p]) * (p : ℤ_[p]) ^ a) hγ)
  rw [push_mapCoeff, push_push]
  exact (mem_arcIdeal_iff m (hb ▸ η0) ((ev a).comp π) (fun g => by exact (congrArg (ev a) (hπ g)).trans (Multiplicative.toAdd.injective (funext fun _ => by simp [ev, pow_succ']; rfl))) _).1 hm

end ArtinAllFields.MovingPairCrossing

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.BaseChange₃ ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {T : F.Lev} {R : Type} [CommRing R]

theorem surjective₂ {γ η : F.G → ℤ_[p]} (hγ : γ ∈ T.homs ℤ_[p]) (hη : η ∈ T.homs ℤ_[p]) (γ0 : bar γ ≠ 0) {τ : F.G}
    (τγ : γ τ = 0) (τη : η τ = 1) (v : Fin 2 → ℤ_[p]) : ∃ g, ![γ g, η g] = v := by
  obtain ⟨g, hg⟩ := Probe.surjective hγ γ0 (v 0)
  suffices H : ∀ b : ℤ_[p], ∃ k, γ k = 0 ∧ η k = b by
    obtain ⟨k, k1, k2⟩ := H (v 1 - η g)
    refine ⟨g * k, funext fun i => ?_⟩
    fin_cases i <;> simp [hγ.1, hη.1, hg, k1, k2]
  have cl : IsClosed (η '' {k | γ k = 0}) := by
    refine ((?_ : IsClosed {k : F.G | γ k = 0}).isCompact.image (T.mem_homs_padic.1 hη).2.1).isClosed
    exact isClosed_eq (T.mem_homs_padic.1 hγ).2.1 continuous_const
  intro b
  exact PadicInt.denseRange_natCast.induction_on (p := fun b => b ∈ η '' {k | γ k = 0}) b cl fun n =>
    ⟨τ ^ n, by simp [Probe.hom_pow hγ, τγ], by simp [Probe.hom_pow hη, τη]⟩

theorem exists_moved {γ η : F.G → ℤ_[p]} (hγ : γ ∈ T.homs ℤ_[p]) (hη : η ∈ T.homs ℤ_[p]) (γ0 : bar γ ≠ 0) {τ : F.G}
    (τγ : γ τ = 0) (τη : η τ = 1) (y : T.Λ →+* R) (yp : y p = 0) (yk : ∀ g, γ g = 0 → η g = 0 → y (of _ (T.toCl g)) = 1)
    {z : T.Λ} (hz : y z ≠ 0) : ∃ a₀ : ℕ, ∀ a, a₀ ≤ a → z ∉ arcIdeal T (γ + ((p : ℤ_[p]) ^ (a + 1)) • η) := by
  obtain ⟨f, hf⟩ := T.mem_homs_iff.1 hγ
  obtain ⟨f', hf'⟩ := T.mem_homs_iff.1 hη
  obtain ⟨π, hπ⟩ : ∃ π : T.LevelClassGroup →ₜ* Multiplicative (Fin 2 → ℤ_[p]), ∀ g, π (T.toCl g) = .ofAdd ![γ g, η g] := by
    let π' : T.LevelClassGroup →* Multiplicative (Fin 2 → ℤ_[p]) := MonoidHom.mk' (fun c => .ofAdd ![(f c).toAdd, (f' c).toAdd]) fun a b => by
      simp [← ofAdd_add]
    exact ⟨⟨π', IsFiniteZpModule.continuous π'⟩, fun g => by rw [hf, hf']; rfl⟩
  have ne : mapCoeff _ PadicInt.toZMod (push ℤ_[p] π z) ≠ 0 := fun h => hz <| by
    suffices H : RingHom.ker ((mapCoeff _ (PadicInt.toZMod (p := p))).comp (push ℤ_[p] π).toRingHom) ≤ RingHom.ker y from H h
    have s : Function.Surjective (push ℤ_[p] π) := push_surjective fun c =>
      let ⟨g, hg⟩ := surjective₂ hγ hη γ0 τγ τη c.toAdd; ⟨T.toCl g, by rw [hπ, hg]; rfl⟩
    rw [← RingHom.comap_ker, ker_mapCoeff _ (IsNoetherian.noetherian _)]
    have e : (Ideal.map (algebraMap ℤ_[p] _) (RingHom.ker (PadicInt.toZMod (p := p))) : Ideal (Iwasawa ℤ_[p] (Multiplicative (Fin 2 → ℤ_[p])))) =
        (Ideal.span {(p : T.Λ)}).map (push ℤ_[p] π) := by
      simp [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]
    refine le_trans (le_of_eq ((congrArg (Ideal.comap (push ℤ_[p] π)) e).trans (Ideal.comap_map_of_surjective' _ s _))) (sup_le ?_ ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact yp
    · rw [ker_push]
      refine augIdeal_le.2 fun c hc => ?_
      obtain ⟨g, rfl⟩ := toCl_surjective F.G T.set c
      have h0 := Multiplicative.ofAdd.injective ((hπ g).symm.trans hc : Multiplicative.ofAdd ![γ g, η g] = .ofAdd 0)
      rw [RingHom.mem_ker, map_sub, map_one, yk g (congrFun h0 0) (congrFun h0 1), sub_self]
  obtain ⟨a₀, ha⟩ := exists_line_ne_zero ne
  refine ⟨a₀, fun a le hm => ha a le ?_⟩
  have hb : bar (γ + ((p : ℤ_[p]) ^ (a + 1)) • η) = bar γ := funext fun g => by simp [bar, pow_succ]
  rw [push_mapCoeff, push_push]
  exact (mem_arcIdeal_iff (add_mem hγ (Submodule.smul_mem _ _ hη)) (hb ▸ γ0) ((ev a).comp π)
    (fun g => by exact (congrArg (ev a) (hπ g)).trans (by ext; rfl)) _).1 hm

end ArtinAllFields.MovingPairCrossing

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinAllFields.BaseChange₃.Probe ArtinSoluble Iwasawa Function
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

theorem lower_cl (le : S ≤ T) (g : F.G) : Fld.Lev.lower le (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (by simp))

local notation "K" => FractionRing (PowerSeries (ZMod p))

structure Good (S : F.Lev) (γ : 𝔾 p → ℤ_[p]) : Prop where
  hom : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]
  unit : ∃ g, F.ε g = 1 ∧ bar (fun g : F.G => γ g) g ≠ 0
  live : ∀ w ∈ S, w ∈ nonvanishingPlaces γ F

theorem Good.bar_ne {γ} (h : Good S γ) : bar (fun g : F.G => γ g) ≠ 0 :=
  fun e => let ⟨g, _, ne⟩ := h.unit; ne (congrFun e g)

theorem Good.onto {γ} (h : Good S γ) : ∃ g ∈ F.G, γ g = 1 :=
  let ⟨g, hg⟩ := Probe.surjective h.hom h.bar_ne 1; ⟨g, g.2, hg⟩

structure At (γ : 𝔾 p → ℤ_[p]) (x : S.Λ →+* K) : Prop where
  ker : RingHom.ker x = arcIdeal S fun g : F.G => γ g
  eq : ∀ g : F.G, x (of _ (S.toCl g)) = algebraMap _ K (pw (γ g))

theorem Good.exists_at {γ} (h : Good S γ) : ∃ x : S.Λ →+* K, At γ x := by
  obtain ⟨x, a⟩ := Probe.exists_arc h.hom h.bar_ne
  exact ⟨(algebraMap _ K).comp x, (RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)).trans a.ker,
    fun g => congrArg _ (a.eq g)⟩

theorem At.free {γ} {x : S.Λ →+* K} (a : At γ x) (h : Good S γ) {w} (hw : w ∈ nonvanishingPlaces γ F) : AuxiliaryPrimeTowers.Free (AuxiliaryPrimeTowers.chi x) w :=
  AuxiliaryPrimeTowers.free_iff.2 (by rw [AuxiliaryPrimeTowers.centre_field, a.ker]; exact (not_collides_iff h.hom h.bar_ne w).2 hw)

theorem charP_frac : CharP K p :=
  have : CharP (PowerSeries (ZMod p)) p := charP_of_injective_algebraMap' (ZMod p) p
  charP_of_injective_algebraMap (IsFractionRing.injective (PowerSeries (ZMod p)) K) p

open Module in
theorem finrank_le {k A : Type} [Field k] [CharP k p] [CommRing A] [CA.IsCNL A] [Algebra A k] {x : S.Λ →+* k} (o : AuxiliaryPrimeTowers.Over A x)
    (le : S ≤ T) (Q : AuxiliaryPrimeTowers.Square S) (Q' : AuxiliaryPrimeTowers.Square T) (fr : ∀ w ∈ T, AuxiliaryPrimeTowers.Free (AuxiliaryPrimeTowers.chi x) w) :
    finrank k (LinearMap.ker (Q'.D.map (x.comp (down le))).mulVecLin) ≤ finrank k (LinearMap.ker (Q.D.map x).mulVecLin) := by
  classical
  have e (g : F.G) : AuxiliaryPrimeTowers.chi (x.comp (down le)) g = AuxiliaryPrimeTowers.chi x g := by
    simp [AuxiliaryPrimeTowers.chi_apply, down, lower_cl le]
  let V := LinearMap.ker (Q'.D.map (x.comp (down le))).mulVecLin
  let U := LinearMap.ker (Q.D.map x).mulVecLin
  let R (v : V) (u : U) : Prop := ∃ s, ∀ g, AuxiliaryPrimeTowers.val (x.comp (down le)) Q'.M.B v.1 g = AuxiliaryPrimeTowers.val x Q.M.B u.1 g + (AuxiliaryPrimeTowers.chi x g * s - s)
  have ex (v : V) : ∃ u, R v u := by
    have f := Q'.M.fam (o.down le) (ℓ := AuxiliaryPrimeTowers.chi x) e (LinearMap.mem_ker.1 v.2)
    obtain ⟨u, s, hu, k⟩ := (Q.M.spec o).2 _ _ (f.lower le)
    exact ⟨⟨u, hu⟩, s, k⟩
  have z {n : ℕ} {S' : F.Lev} {D : Matrix (Fin n) (Fin n) S'.Λ} (M : AuxiliaryPrimeTowers.Model S' (S'.set \ E.P) id D) {x' : S'.Λ →+* k} (o' : AuxiliaryPrimeTowers.Over A x')
      (e' : ∀ g, AuxiliaryPrimeTowers.chi x' g = AuxiliaryPrimeTowers.chi x g) (fr' : ∀ w ∈ S', AuxiliaryPrimeTowers.Free (AuxiliaryPrimeTowers.chi x) w) {v} (hv : D.map x' *ᵥ v = 0) {s}
      (h : ∀ g, AuxiliaryPrimeTowers.val x' M.B v g = AuxiliaryPrimeTowers.chi x g * s - s) : v = 0 :=
    M.eq_zero o' (ℓ := AuxiliaryPrimeTowers.chi x) e' (fun w hw => fr' w hw.1) (AuxiliaryPrimeTowers.strict_ne S') hv fun g g' => by
      rw [h, AuxiliaryPrimeTowers.map_comm, one_mul, sub_self]
  choose φ hφ using ex
  have uq {v : V} {u : U} (h : R v u) : u = φ v := by
    obtain ⟨s, hs⟩ := h
    obtain ⟨s', hs'⟩ := hφ v
    refine sub_eq_zero.1 (Subtype.ext (z Q.M o (fun _ => rfl) (fun w hw => fr w (le hw)) (LinearMap.mem_ker.1 (u - φ v).2) (s := s' - s) fun g => ?_))
    rw [Submodule.coe_sub, AuxiliaryPrimeTowers.val, dotProduct_sub]
    have := (hs g).symm.trans (hs' g)
    simp only [AuxiliaryPrimeTowers.val] at this
    linear_combination this
  let L : V →ₗ[k] U :=
    { toFun := φ
      map_add' := fun v v' => (uq (by
        obtain ⟨s, hs⟩ := hφ v
        obtain ⟨s', hs'⟩ := hφ v'
        refine ⟨s + s', fun g => ?_⟩
        simp only [AuxiliaryPrimeTowers.val, Submodule.coe_add, dotProduct_add] at hs hs' ⊢
        linear_combination hs g + hs' g)).symm
      map_smul' := fun c v => (uq (by
        obtain ⟨s, hs⟩ := hφ v
        refine ⟨c * s, fun g => ?_⟩
        simp only [AuxiliaryPrimeTowers.val, Submodule.coe_smul, dotProduct_smul, RingHom.id_apply, smul_eq_mul] at hs ⊢
        linear_combination c * hs g)).symm }
  refine LinearMap.finrank_le_finrank_of_injective (f := L) (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext ?_))
  obtain ⟨s, hs⟩ := hφ v
  refine z Q'.M (o.down le) e fr (LinearMap.mem_ker.1 v.2) (s := s) fun g => ?_
  rw [hs, show φ v = 0 from hv]
  simp [AuxiliaryPrimeTowers.val]

variable {γ : 𝔾 p → ℤ_[p]}

theorem mem_live_of_decomposition_ne_zero (h : (fun g : F.G => γ g) ∈ T.homs ℤ_[p]) (H : ∀ v ∈ T.primes, ∃ g : F.G, ↑g ∈ v.place.D ∧ γ g ≠ 0) :
    ∀ w ∈ T, w ∈ nonvanishingPlaces γ F := by
  intro w m
  obtain ⟨u, hu, eu⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w))
  obtain ⟨g, hg, ne⟩ := H _ (T.prime_mem_primes.2 m)
  let a : F.G := ⟨u, hu⟩
  rw [Place.mem_D] at hg
  by_cases m' : u • w = (F.prime w).place
  · refine ⟨(a⁻¹ * g * a : F.G), ⟨?_, (a⁻¹ * g * a : F.G).2⟩, ?_⟩
    · show (↑(a⁻¹ * g * a) : 𝔾 p) ∈ w.D
      rw [Place.mem_D]
      push_cast
      rw [mul_smul, mul_smul, m', hg, ← m', inv_smul_smul]
    · have c (x y : F.G) : γ ↑(x * y) = γ x + γ y := h.1 x y
      have one := c 1 1
      have inv := c a⁻¹ a
      rw [mul_one] at one
      rw [inv_mul_cancel] at inv
      rw [c, c]
      intro z
      exact ne (by linear_combination z + inv + one)
  · exact (m' eu).elim

theorem exists_move (hS : Surjective S.art) (h : Good S γ) (Q : AuxiliaryPrimeTowers.Square S) {x : S.Λ →+* K} (a : At γ x)
    (hz : S.zeta ∈ arcIdeal S fun g : F.G => γ g) {𝒬} (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T, w ∉ S → w ∈ 𝒬) ∧ ∃ γ' : 𝔾 p → ℤ_[p], Good T γ' ∧ (∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → γ' g = γ g) ∧
      ∃ (Q' : AuxiliaryPrimeTowers.Square T) (x' : T.Λ →+* K), At γ' x' ∧
        Module.finrank K (LinearMap.ker (Q'.D.map x').mulVecLin) < Module.finrank K (LinearMap.ker (Q.D.map x).mulVecLin) := by
  classical
  have := charP_frac (p := p)
  obtain ⟨A, _, _, _, o⟩ := AuxiliaryPrimeTowers.exists_over x
  have xz : x S.zeta = 0 := by rwa [← RingHom.mem_ker, a.ker]
  have fS : ∀ w ∈ S, AuxiliaryPrimeTowers.Free (AuxiliaryPrimeTowers.chi x) w := fun w hw => a.free h (h.live w hw)
  have dx : (Q.D.map x).det = 0 := (RingHom.map_det x Q.D).symm.trans (Q.det_eq xz)
  have dxt : (Q.D.transpose.map x).det = 0 := by rwa [Matrix.transpose_map, Matrix.det_transpose]
  obtain ⟨v₀, vne, hv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.2 dx
  obtain ⟨u₀, une, hu₀⟩ := Matrix.exists_mulVec_eq_zero_iff.2 dxt
  have hb := Q.M.fam o (ℓ := AuxiliaryPrimeTowers.chi x) (fun _ => rfl) hv₀
  have hc := Q.M'.fam o (ℓ := AuxiliaryPrimeTowers.inv (AuxiliaryPrimeTowers.chi x)) (fun _ => rfl) hu₀
  obtain ⟨e, t⟩ := AuxiliaryPrimeTowers.exists_triple o hS fS hb hc
  obtain ⟨g₁, g₂, bne⟩ : ∃ g g', AuxiliaryPrimeTowers.val x Q.M.B v₀ (g * g' * g⁻¹ * g'⁻¹) ≠ 0 := by
    by_contra! H
    exact vne (Q.M.eq_zero o (ℓ := AuxiliaryPrimeTowers.chi x) (fun _ => rfl) (fun w hw => fS w hw.1) (AuxiliaryPrimeTowers.strict_ne S) hv₀ H)
  obtain ⟨g₃, g₄, cne⟩ : ∃ g g', AuxiliaryPrimeTowers.val x Q.M'.B u₀ (g * g' * g⁻¹ * g'⁻¹) ≠ 0 := by
    by_contra! H
    refine une (Q.M'.eq_zero o (ℓ := AuxiliaryPrimeTowers.inv (AuxiliaryPrimeTowers.chi x)) (fun _ => rfl) (fun w hw => ?_) E.P_nonempty hu₀ H)
    obtain ⟨g, hg, u⟩ := fS w (AuxiliaryPrimeTowers.P_le S hw)
    exact ⟨g⁻¹, by simpa using hg, by simpa [AuxiliaryPrimeTowers.inv_apply] using u⟩
  obtain ⟨k, hk, ek⟩ : ∃ k ∈ comm₂ S, e k ≠ 0 := by
    obtain ⟨k, m, k', m', r, r', H⟩ := AuxiliaryPrimeTowers.exists_prod (A := A) (fS _ (AuxiliaryPrimeTowers.strict_ne S).some_mem.1) (AuxiliaryPrimeTowers.comm_mem S g₁ g₂) (AuxiliaryPrimeTowers.comm_mem S g₃ g₄)
    by_contra! H'
    exact mul_ne_zero bne cne ((H t).trans (by simp [H' k m, H' k' m']))
  have lf : nonvanishingPlaces γ F ∈ BaseChange₃.fresh F := by
    obtain ⟨g, eg, ne⟩ := h.unit
    refine Filter.mem_of_superset (IsPlain.fresh ⟨arc_prime h.hom h.bar_ne, p_mem_arc _, g, eg, fun m => ne ?_⟩)
      fun w hw => (not_collides_iff h.hom h.bar_ne w).1 hw
    simp [bar, (mem_arc h.hom h.bar_ne g).1 m]
  obtain ⟨q, q', η, P, -, hq, hq'⟩ := exists_fresh_pair hk (Filter.inter_mem h𝒬 lf) isOpen_univ ⟨1, map_one _, trivial⟩
  let T := (S.add q.w).add q'.w
  have le : S ≤ T := (S.le_add _).trans (Fld.Lev.le_add _ _)
  have new : ∀ w ∈ T, w ∉ S → w ∈ 𝒬 ∩ nonvanishingPlaces γ F := by
    rintro w ((m | m) | m) n
    exacts [(n m).elim, hq m, hq' m]
  have lT : ∀ w ∈ T, w ∈ nonvanishingPlaces γ F := fun w m => (em (w ∈ S)).elim (h.live w) fun n => (new w m n).2
  have hT : (fun g : F.G => γ g) ∈ T.homs ℤ_[p] := S.homs_mono le h.hom
  have fT : ∀ w ∈ T, AuxiliaryPrimeTowers.Free (AuxiliaryPrimeTowers.chi x) w := fun w m => a.free h (lT w m)
  have PI : PairIn S T k η := ⟨q, q', P, .inl (S.mem_add_self _), Fld.Lev.mem_add_self _ _⟩
  have hη : η ∈ T.homs ℤ_[p] := PI.hom le
  have V := t.val_pair hS le fT PI
  have d : ∀ _ : Unit, AuxiliaryPrimeTowers.IsDir T η := fun _ => AuxiliaryPrimeTowers.dir_hom hη
  let x₁ := x.comp (down le)
  have e₁ (g : F.G) : AuxiliaryPrimeTowers.chi x₁ g = AuxiliaryPrimeTowers.chi x g := by
    simp [x₁, AuxiliaryPrimeTowers.chi_apply, down, lower_cl le]
  have o₁ : AuxiliaryPrimeTowers.Over A x₁ := o.down le
  obtain ⟨Q'⟩ := AuxiliaryPrimeTowers.nonempty_square T
  have canonical_generator_eq_of_no_root : ¬ ∀ v, Q'.D.map x₁ *ᵥ v = 0 → ∃ v', Q'.D.map x₁ *ᵥ v' + Q'.D.map (AuxiliaryPrimeTowers.derivationCombination x₁ (fun _ : Unit => η) 1) *ᵥ v = 0 := fun H => by
    have := AuxiliaryPrimeTowers.Triple.kills (y := fun _ : Unit => -e k) d (t.raise le fT) (MonoidHom.ext e₁) o₁ (AuxiliaryPrimeTowers.surj_up hS le) Q' (fun _ => V) H
    exact ek (by simpa using this)
  push Not at canonical_generator_eq_of_no_root
  obtain ⟨v, hv, nl⟩ := canonical_generator_eq_of_no_root
  obtain ⟨y, y1, y2⟩ := AuxiliaryPrimeTowers.exists_dual d (1 : Unit → K) x₁
  obtain ⟨z, yz, low⟩ := exists_border Q'.D x₁ y y1 hv fun v' => by
    simp only [y2]; exact nl v'
  obtain ⟨w₀, τ, φ, rfl⟩ := AuxiliaryPrimeTowers.exists_marks P.fst
  have τγ : γ τ = 0 := (S.mem_homs_padic.1 h.hom).2.2 w₀ P.fst.notMem τ P.fst.deep.isTau.1.1
  have yk (g : F.G) (g0 : γ g = 0) (g1 : η g = 0) : y (of _ (T.toCl g)) = 1 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [y1]
      exact (e₁ g).trans ((a.eq g).trans (by simp [g0, pw]))
    · rw [y2]
      simp [AuxiliaryPrimeTowers.derivationCombination, AuxiliaryPrimeTowers.pointDerivative_of x₁ (d ()).fn, g1]
      exact .inr (by rw [BaseChange₃.bar, g1, map_zero])
  have yp : y p = 0 := by
    have : CharP (DualNumber K) p := charP_of_injective_algebraMap (R := K) TrivSqZeroExt.inl_injective p
    rw [map_natCast, CharP.cast_eq_zero]
  obtain ⟨a₀, ha₀⟩ := exists_moved hT hη h.bar_ne τγ (P.tau τ rfl) y yp yk yz
  have wit (v : T.primes) : ∃ g : F.G, ↑g ∈ v.1.place.D ∧ γ g ≠ 0 :=
    let ⟨g, hg, ne⟩ := lT _ (T.mem_primes.1 v.2); ⟨⟨g, hg.2⟩, hg.1, ne⟩
  choose g hg gne using wit
  have bad (v : T.primes) : {a : ℕ | γ (g v) + (p : ℤ_[p]) ^ (a + 1) * η (g v) = 0}.Subsingleton := fun i hi j hj => by
    have i' : γ (g v) + (p : ℤ_[p]) ^ (i + 1) * η (g v) = 0 := hi
    have ne : η (g v) ≠ 0 := fun z => gne v (by simpa [z] using i')
    have ee : (p : ℤ_[p]) ^ (i + 1) = (p : ℤ_[p]) ^ (j + 1) := mul_right_cancel₀ ne (add_left_cancel (i'.trans hj.symm))
    have ee' : p ^ (i + 1) = p ^ (j + 1) := by exact_mod_cast ee
    simpa using Nat.pow_right_injective (Fact.out : p.Prime).two_le ee'
  obtain ⟨n, hn⟩ := ((Set.finite_iUnion fun v => (bad v).finite).union (Set.finite_Iio a₀)).exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Iio, not_or, not_exists, not_lt] at hn
  let γ' : 𝔾 p → ℤ_[p] := fun g => if m : g ∈ F.G then γ g + (p : ℤ_[p]) ^ (n + 1) * η ⟨g, m⟩ else 0
  have e' : (fun g : F.G => γ' g) = (fun g : F.G => γ g) + ((p : ℤ_[p]) ^ (n + 1)) • η := by
    funext g; simp [γ']
  have hom : (fun g : F.G => γ' g) ∈ T.homs ℤ_[p] := e' ▸ add_mem hT (Submodule.smul_mem _ _ hη)
  have hb : bar (fun g : F.G => γ' g) = bar (fun g : F.G => γ g) := funext fun g => by simp [bar, γ', pow_succ]
  obtain ⟨g₀, eg₀, ne₀⟩ := h.unit
  have lT' : ∀ w ∈ T, w ∈ nonvanishingPlaces γ' F := mem_live_of_decomposition_ne_zero hom fun v m => ⟨g ⟨v, m⟩, hg ⟨v, m⟩, by simpa [γ'] using hn.1 ⟨v, m⟩⟩
  have good : Good T γ' := ⟨hom, ⟨g₀, eg₀, by rwa [hb]⟩, lT'⟩
  obtain ⟨x', a'⟩ := good.exists_at
  refine ⟨T, le, fun w m n => (new w m n).1, γ', good, fun w hw g hg => ?_, Q', x', a', ?_⟩
  · simp [γ', P.van w hw g hg]
  have z' : x' z ≠ 0 := fun m => ha₀ n hn.2 (e' ▸ a'.ker ▸ RingHom.mem_ker.2 m)
  exact (low x' z').trans_le (finrank_le o le Q Q' fT)

end ArtinAllFields.MovingPairCrossing

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble Iwasawa Fld
open ArtinAllFields.BaseChange₃.LocalLines
open ArtinSoluble.Tate hiding cup
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {Z : F.Prime → Finset F.G}

theorem exists_killer (hF : F.F1) {v : F.Prime} (hv : Wild v) {s : Finset F.G} (card : s.card ≤ v.place.locDeg F.G)
    (hs : ∀ g ∈ s, g ∈ Dec v) :
    ∃ (f : LocalContinuousHom F v.place ℤ_[p]) (τ : _), f.1 τ = 1 ∧ ∀ x, toK x ∈ s → f.1 x = 0 := by
  classical
  obtain ⟨B⟩ := nonempty_locBasis hF hv
  let cv : Loc F.G v.place → Dec v := fun x => ⟨toK x, x.2.1⟩
  let L : (Fin (v.place.locDeg F.G + 1) → ℤ_[p]) →ₗ[ℤ_[p]] (s → ℤ_[p]) :=
    LinearMap.pi fun z => ∑ i, (B.l i ⟨z.1, hs z.1 z.2⟩).toAdd • LinearMap.proj i
  obtain ⟨c, hc, ne⟩ : ∃ c, L c = 0 ∧ c ≠ 0 := by
    by_contra! h
    have := card_le_of_injective ℤ_[p] (f := L) (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; exact h)
    simp only [Fintype.card_fin, Fintype.card_coe] at this
    omega
  let g : LocalContinuousHom F v.place ℤ_[p] := ⟨fun x => ∑ i, c i * (B.l i (cv x)).toAdd, fun x y => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show cv (x * y) = cv x * cv y from rfl, map_mul, toAdd_mul, mul_add],
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_toAdd.comp ((map_continuous (B.l i)).comp
      (continuous_toK.subtype_mk _)))⟩
  obtain ⟨f, τ, h1, h0⟩ := exists_primitive g fun z => ne (funext fun j => by
    have h : ∑ i, c i * (B.l i (cv ⟨(B.g j).1.1, (B.g j).2, (B.g j).1.2⟩)).toAdd = 0 := z ⟨(B.g j).1.1, (B.g j).2, (B.g j).1.2⟩
    rw [show cv ⟨(B.g j).1.1, (B.g j).2, (B.g j).1.2⟩ = B.g j from Subtype.ext (Subtype.ext rfl)] at h
    simpa [B.dual, apply_ite Multiplicative.toAdd] using h)
  refine ⟨f, τ, h1, fun x hx => h0 x ?_⟩
  have := congrFun hc ⟨toK x, hx⟩
  simpa [L, g, cv, mul_comm] using this

theorem exists_start (hF : F.F1) (hd : S.IsDeep) (hS : S.Full)
    (hZ : ∀ v, Wild v → (Z v).card ≤ v.place.locDeg F.G ∧ ∀ g ∈ Z v, g ∈ Dec v) {𝒬} (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T, w ∉ S → w ∈ 𝒬 ∧ w.IsDeep F.G) ∧ ∃ γ ∈ T.homs ℤ_[p],
      (∃ g, F.ε g = 1 ∧ bar γ g ≠ 0) ∧ (∀ v, Wild v → ∀ g ∈ Z v, γ g = 0) ∧ ∀ v ∈ T.primes, ∃ x : Loc F.G v.place, γ (toK x) ≠ 0 := by
  classical
  have ex (v : F.Prime) : ∃ (f : LocalContinuousHom F v.place ℤ_[p]) (τ : _), f.1 τ = 1 ∧ (v.place.IsDeep F.G → ↑τ ∈ v.place.I) ∧
      (Wild v → ∀ x, toK x ∈ Z v → f.1 x = 0) := by
    by_cases hv : Wild v
    · obtain ⟨f, τ, a, b⟩ := exists_killer hF hv (hZ v hv).1 (hZ v hv).2
      exact ⟨f, τ, a, fun d => (d.1.not_mem_pPlaces hv).elim, fun _ => b⟩
    · obtain ⟨f, τ, a, b, -⟩ := exists_line F v.place
      exact ⟨f, τ, a, b, fun e => (hv e).elim⟩
  choose f τ f1 fI fZ using ex
  have zero {η : F.G → ℤ_[p]} {T : F.Lev} (hST : S ≤ T) (H : ∀ v ∈ T.primes, ∀ x, η (toK x) = (f v).1 x) :
      ∀ v, Wild v → ∀ g ∈ Z v, η g = 0 := fun v hv g hg => by
    have m : v ∈ T.primes := T.mem_primes.2 (hST (S.isLevel.pPlaces_subset hv))
    exact (H v m ⟨g.1, (hZ v hv).2 g hg, g.2⟩).trans (fZ v hv _ hg)
  obtain ⟨T₁, le₁, n₁, H₁⟩ := exists_homs S h𝒬 (fun _ => True) fun _ _ g a b => ⟨g, a, b, trivial⟩
  obtain ⟨η₁, m₁, e₁⟩ := H₁ f
  obtain ⟨w, hw, dw⟩ := exists_deep hS
  obtain ⟨g₁, eg₁, ne₁⟩ : ∃ g, F.ε g = 1 ∧ bar η₁ g ≠ 0 := by
    refine ⟨toK (τ (F.prime w)), ?_, ?_⟩
    · obtain ⟨u, hu, eu⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w))
      let a : F.G := ⟨u, hu⟩
      have m : (↑(a⁻¹ * toK (τ (F.prime w)) * a) : 𝔾 p) ∈ w.D := by
        have k := Place.mem_D.1 (τ (F.prime w)).2.1
        rw [Place.mem_D]
        push_cast
        rw [mul_smul, mul_smul, show (a : 𝔾 p) • w = (F.prime w).place from eu, show (toK (τ (F.prime w)) : 𝔾 p) • (F.prime w).place = _ from k, ← eu, inv_smul_smul]
      have := dw.2 ⟨m, (a⁻¹ * toK (τ (F.prime w)) * a).2⟩
      have e : F.ε (a⁻¹ * toK (τ (F.prime w)) * a) = 1 := this
      simpa [mul_comm, mul_left_comm] using e
    · rw [bar, e₁ _ (S.prime_mem_primes.2 hw), f1]; simp
  obtain ⟨T₂, le₂, n₂, H₂⟩ := exists_homs T₁ h𝒬 (fun g => bar η₁ g ≠ 0) fun a ha g e ne =>
    exists_both ha (bar_mem m₁) (P := fun g => F.ε g = 1) e eg₁ (by simp [e, eg₁]) ne ne₁
  obtain ⟨η₂, m₂, e₂⟩ := H₂ f
  have le := le₁.trans le₂
  have bad (v : F.Prime) : {c : ℤ_[p] | v ∈ T₁.primes ∧ η₁ (toK (τ v)) + p * c * η₂ (toK (τ v)) = 0}.Subsingleton :=
    fun a ⟨m, ha⟩ b ⟨_, hb⟩ => by
      rw [e₂ v m, f1, mul_one] at ha hb
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (add_left_cancel (ha.trans hb.symm))
  obtain ⟨c, hc⟩ := ((Set.Finite.biUnion T₁.primes.finite_toSet fun v _ => (bad v).finite).infinite_compl).nonempty
  refine ⟨T₂, le, fun u m n => ?_, η₁ + ((p : ℤ_[p]) * c) • η₂, add_mem (T₁.homs_mono le₂ m₁) (Submodule.smul_mem _ _ m₂),
    ?_, fun v hv g hg => ?_, fun v m => ?_⟩
  · by_cases h : u ∈ T₁
    exacts [⟨(n₁ u h n).1, (n₁ u h n).2.1⟩, ⟨(n₂ u m h).1, (n₂ u m h).2.1⟩]
  · exact ⟨g₁, eg₁, by simpa [bar] using ne₁⟩
  · simp [zero le_rfl e₁ v hv g hg, zero le₁ e₂ v hv g hg]
  · by_cases h : v ∈ T₁.primes
    · refine ⟨τ v, fun e => hc ?_⟩
      simp only [Set.mem_iUnion]
      exact ⟨v, h, h, by simpa using e⟩
    · obtain ⟨-, -, g, hg, H⟩ := n₂ v.place (T₂.mem_primes.1 m) (mt T₁.mem_primes.2 h)
      have := mt (H _ (bar_mem m₁)).1 hg
      simp only [Van, not_forall] at this
      obtain ⟨y, hy, ne⟩ := this
      exact ⟨⟨y.1, hy, y.2⟩, fun e => ne (show PadicInt.toZMod (η₁ y) = 0 from (congrArg (fun z => PadicInt.toZMod (η₁ z)) (Subtype.ext rfl : y = toK ⟨y.1, hy, y.2⟩)).trans (by simpa [bar] using congrArg PadicInt.toZMod e))⟩

end ArtinAllFields.MovingPairCrossing

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinAllFields.BaseChange₃.Probe ArtinSoluble Iwasawa Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {Z : F.Prime → Finset F.G}

theorem exists_axis (hZ : ∀ v, Wild v → (Z v).card ≤ v.place.locDeg F.G ∧ ∀ g ∈ Z v, g ∈ Dec v) (hF : F.F1) (hd : S.IsDeep)
    (hS : S.Full) : HoldsAtLargerLevel S fun T _ => ∃ γ : 𝔾 p → ℤ_[p], ((fun g : F.G => γ g) ∈ T.homs ℤ_[p] ∧ (∃ g ∈ F.G, γ g = 1) ∧
      T.zeta ∉ arcIdeal T fun g : F.G => γ g) ∧ ∀ v, Wild v → ∀ g ∈ Z v, γ g = 0 := by
  classical
  intro 𝒬 h𝒬
  have s₀ : Surjective S.art := UnitsAndCharacters.surj_of_full hS
  suffices H : ∀ m T (γ : 𝔾 p → ℤ_[p]), S ≤ T → (∀ w ∈ T, w ∉ S → w ∈ 𝒬) → Good T γ → (∀ v, Wild v → ∀ g ∈ Z v, γ g = 0) →
      ∀ (Q : AuxiliaryPrimeTowers.Square T) (x : T.Λ →+* FractionRing (PowerSeries (ZMod p))), At γ x →
      Module.finrank (FractionRing (PowerSeries (ZMod p))) (LinearMap.ker (Q.D.map x).mulVecLin) ≤ m →
      ∃ T', S ≤ T' ∧ (∀ w ∈ T', w ∉ S → w ∈ 𝒬) ∧ ∃ γ : 𝔾 p → ℤ_[p], ((fun g : F.G => γ g) ∈ T'.homs ℤ_[p] ∧ (∃ g ∈ F.G, γ g = 1) ∧
        T'.zeta ∉ arcIdeal T' fun g : F.G => γ g) ∧ ∀ v, Wild v → ∀ g ∈ Z v, γ g = 0 by
    obtain ⟨T, le, new, η, hη, e0, kill, lv⟩ := exists_start hF hd hS hZ h𝒬
    let γ : 𝔾 p → ℤ_[p] := fun g => if m : g ∈ F.G then η ⟨g, m⟩ else 0
    have eγ : (fun g : F.G => γ g) = η := by funext g; simp [γ]
    have hom : (fun g : F.G => γ g) ∈ T.homs ℤ_[p] := eγ ▸ hη
    have good : Good T γ := ⟨hom, eγ ▸ e0, mem_live_of_decomposition_ne_zero hom fun v hv => by
      obtain ⟨x, ne⟩ := lv v hv
      exact ⟨Tate.toK x, x.2.1, fun z => ne ((congrFun eγ (Tate.toK x)).symm.trans z)⟩⟩
    obtain ⟨Q⟩ := AuxiliaryPrimeTowers.nonempty_square T
    obtain ⟨x, a⟩ := good.exists_at
    obtain ⟨T', le', new', r⟩ := H (Module.finrank (FractionRing (PowerSeries (ZMod p))) (LinearMap.ker (Q.D.map x).mulVecLin)) T γ le (fun u m n => (new u m n).1) good
      (fun v hv g hg => by simpa [γ] using kill v hv g hg) Q x a le_rfl
    exact ⟨T', le', new', r⟩
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro T γ le new good kill Q x a hm
  by_cases hz : T.zeta ∈ arcIdeal T fun g : F.G => γ g
  · obtain ⟨T', le', new', γ', good', agree, Q', x', a', lt⟩ := exists_move (AuxiliaryPrimeTowers.surj_up s₀ le) good Q a hz h𝒬
    refine ih _ (lt.trans_le hm) T' γ' (le.trans le') (fun w hw n => ?_) good' (fun v hv g hg => ?_) Q' x' a' le_rfl
    · by_cases h : w ∈ T
      exacts [new w h n, new' w hw h]
    · exact (agree v.place (T.isLevel.pPlaces_subset hv) g ((hZ v hv).2 g hg)).trans (kill v hv g hg)
  · exact ⟨T, le, new, γ, ⟨good.hom, good.onto, hz⟩, kill⟩

end ArtinAllFields.MovingPairCrossing

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.MovingPairCrossing
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble Iwasawa Fld.Lev BaseChange₃ ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V W : F.Lev}

theorem deepLE (le : S ≤ T) {𝒩 : Set (Place p)} (h : 𝒩 ⊆ {w | w.IsDeep F.G}) (new : ∀ w ∈ T, w ∉ S → w ∈ 𝒩) : S.DeepLE T :=
  ⟨le, fun w a b => h (new w a b)⟩

theorem zetaMul_smul {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (c : ℤ_[p]) : S.zetaMul (c • η) = padicIntHom p S.Λ c * S.zetaMul η :=
  (isFn_of_mem h).int_smul _ c

theorem new_of_pair {q q' : Marked p} {𝒩 : Set (Place p)} (a : q.w.prime F.G ⊆ 𝒩) (b : q'.w.prime F.G ⊆ 𝒩) :
    ∀ w ∈ (S.add q.w).add q'.w, w ∉ S → w ∈ 𝒩 := by
  rintro w ((h | h) | h) n
  exacts [(n h).elim, a h, b h]

theorem exists_moving_pair (hS : S.Full) {𝔭 : Ideal S.Λ} (h𝔭 : IsSimple S 𝔭) {𝒩 : Set (Place p)} (h𝒩 : 𝒩 ∈ BaseChange₃.fresh F) :
    ∃ (h : F.G) (q q' : Marked p) (η : F.G → ℤ_[p]), IsPair S h q q' η ∧ q.w.prime F.G ⊆ 𝒩 ∧ q'.w.prime F.G ⊆ 𝒩 ∧
      ∀ U (le : S ≤ U), Spares S U 𝔭 → q.w ∈ U → q'.w ∈ U → U.zetaMul η ∉ 𝔭.comap (down le) := by
  have := h𝔭.prime
  obtain ⟨Ω, _, x, rfl⟩ : ∃ (Ω : Type) (_ : Field Ω) (x : S.Λ →+* Ω), 𝔭 = RingHom.ker x :=
    ⟨𝔭.ResidueField, inferInstance, _, 𝔭.ker_algebraMap_residueField.symm⟩
  have : CharP Ω p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast x p).symm.trans h𝔭.p_mem)
  obtain ⟨ω, form⟩ := exists_form (hypU_of_full hS) x h𝔭
    (isJet_classes (S := S) (η := ![]) (fun i => i.elim0) linearIndependent_empty_type) fun i => by
      rw [Matrix.cons_val_fin_one, zetaMul, int_one, Pt.aug_taylor]; exact h𝔭.zeta_mem
  obtain ⟨h, hh, ne⟩ : ∃ h ∈ comm₂ S, ω h 0 ≠ 0 := by
    by_contra c
    push Not at c
    have le : Submodule.span Ω (ω '' comm₂ S) ≤ LinearMap.ker (LinearMap.proj (R := Ω) (φ := fun _ : Fin 1 => Ω) 0) :=
      Submodule.span_le.2 (Set.image_subset_iff.2 fun h hh => c h hh)
    rw [form.span] at le
    simpa using le (x := (fun _ => 1)) Submodule.mem_top
  obtain ⟨q, q', η, pr, -, a, b⟩ := exists_fresh_pair hh h𝒩 isOpen_univ ⟨1, map_one _, trivial⟩
  refine ⟨h, q, q', η, pr, a, b, fun U le sp m m' z => ne ?_⟩
  obtain ⟨M, -, P⟩ := form.level U le sp
  have e : M (ω h) = 0 := (P h q q' η pr m m').symm.trans (funext fun i => by
    simpa [jet] using z)
  rw [M.map_eq_zero_iff] at e
  rw [e]; rfl

theorem exists_cross (hS : S.Full) {𝔭 : Ideal S.Λ} (h𝔭 : IsSimple S 𝔭) (Z : F.Prime → Finset F.G)
    (hZ : ∀ v, Wild v → ∀ g ∈ Z v, g ∈ Dec v)
    (iff : ∀ (U : F.Lev) (γ : 𝔾 p → ℤ_[p]), Axis U γ ↔ (fun g : F.G => γ g) ∈ U.homs ℤ_[p] ∧ (∃ g ∈ F.G, γ g = 1) ∧
      U.zeta ∉ arcIdeal U fun g : F.G => γ g)
    (subset : ∀ (U : F.Lev) (γ : 𝔾 p → ℤ_[p]), U.Full → Axis U γ → U.set ⊆ nonvanishingPlaces γ F)
    (axis : HoldsAtLargerLevel S fun T _ => ∃ γ, Axis T γ ∧ ∀ v, Wild v → ∀ g ∈ Z v, γ g = 0) :
    HoldsAtLargerLevel S fun T h => ∃ γ V γ', IsCross S T γ Z V γ' ∧
      (T.zetaMul fun g => γ g) ∉ 𝔭.comap (down h) ∧ T.zetaMul γ' ∉ 𝔭.comap (down h) := by
  classical
  intro 𝒬 h𝒬
  have := h𝔭.prime
  have hN : (𝒬 ∩ {w : Place p | w.IsDeep F.G}) ∩ {w | ¬ S.Collides 𝔭 w} ∈ BaseChange₃.fresh F :=
    Filter.inter_mem (Filter.inter_mem h𝒬 (fresh_deep.mono fun w a => a.1)) (isPlain_of_isZero hS h𝔭.toIsZero).fresh
  generalize hNdef : (𝒬 ∩ {w : Place p | w.IsDeep F.G}) ∩ {w | ¬ S.Collides 𝔭 w} = 𝒩 at hN
  have subQ : 𝒩 ⊆ 𝒬 := hNdef ▸ fun w a => a.1.1
  have subD : 𝒩 ⊆ {w | w.IsDeep F.G} := hNdef ▸ fun w a => a.1.2
  have subC : 𝒩 ⊆ {w | ¬ S.Collides 𝔭 w} := hNdef ▸ fun w a => a.2
  obtain ⟨T₁, le₁, new₁, γ₁, ax₁, kill⟩ := axis 𝒩 hN
  have full₁ := full_mono hS (deepLE le₁ subD new₁)
  have sp₁ : Spares S T₁ 𝔭 := fun w a b => subC (new₁ w a b)
  have h𝔭₁ := h𝔭.up le₁ sp₁
  obtain ⟨m₁, onto₁, z₁⟩ := (iff _ _).1 ax₁
  have hN₁ : 𝒩 ∩ nonvanishingPlaces γ₁ F ∈ BaseChange₃.fresh F := Filter.inter_mem hN (fresh full₁ m₁ onto₁ z₁)
  obtain ⟨h, q, q', η, pr, a, a', move⟩ := exists_moving_pair full₁ h𝔭₁ hN₁
  obtain ⟨V, rfl⟩ : ∃ V, (T₁.add q.w).add q'.w = V := ⟨_, rfl⟩
  have le₂ : T₁ ≤ (T₁.add q.w).add q'.w := (le_add _ _).trans (le_add _ _)
  have new₂ := new_of_pair (S := T₁) a a'
  have dle : S.DeepLE ((T₁.add q.w).add q'.w) := deepLE (le₁.trans le₂) subD fun w a b =>
    if c : w ∈ T₁ then new₁ w c b else (new₂ w a c).1
  have full₂ := full_mono hS dle
  have mV₁ : (fun g : F.G => γ₁ g) ∈ ((T₁.add q.w).add q'.w).homs ℤ_[p] := homs_mono _ le₂ m₁
  have zV₁ := mt (zeta_iff m₁ onto₁ le₂ fun w a b => (new₂ w a b).2).1 z₁
  obtain ⟨τ, hτ⟩ : ∃ g : F.G, ↑g = q.τ := ⟨⟨q.τ, pr.fst.deep.isTau.1.2⟩, rfl⟩
  have η0 : bar η ≠ 0 := fun e => by simpa [bar, pr.tau τ hτ] using congrFun e τ
  obtain ⟨c, hc⟩ := exists_near pr.hom mV₁ η0 (bar_ne_zero onto₁) zV₁
  have hb : bar (η + ((p : ℤ_[p]) * c) • fun g : F.G => γ₁ g) = bar η := funext fun g => by simp [bar]
  have hm := add_mem pr.hom (Submodule.smul_mem _ ((p : ℤ_[p]) * c) mV₁)
  let γ : 𝔾 p → ℤ_[p] := fun g => if hg : g ∈ F.G then η ⟨g, hg⟩ + (p : ℤ_[p]) * c * γ₁ g else 0
  have res : (fun g : F.G => γ g) = η + ((p : ℤ_[p]) * c) • fun g : F.G => γ₁ g := funext fun g => by simp [γ]
  have ax : Axis ((T₁.add q.w).add q'.w) γ := (iff _ _).2 ⟨res ▸ hm,
    let ⟨g, hg⟩ := Probe.surjective hm (hb ▸ η0) 1; ⟨g, g.2, (congrFun res g).trans hg⟩, res ▸ hc⟩
  have live₂ := subset _ _ full₂ ax
  obtain ⟨m, onto, z⟩ := (iff _ _).1 ax
  have hN₂ : 𝒩 ∩ nonvanishingPlaces γ F ∈ BaseChange₃.fresh F := Filter.inter_mem hN (fresh full₂ m onto z)
  have sp₂ : Spares T₁ ((T₁.add q.w).add q'.w) (𝔭.comap (down le₁)) := fun w a b =>
    (collides_down le₁).not.2 (subC (new₂ w a b).1)
  have h𝔭₂ := h𝔭₁.up le₂ sp₂
  obtain ⟨h', r, r', η', pr', b, b', move'⟩ := exists_moving_pair full₂ h𝔭₂ hN₂
  obtain ⟨T, le₄, new₄, L⟩ := exists_level_large ((((T₁.add q.w).add q'.w).add r.w).add r'.w) hS.witness hS.witnessBar _ hN₂
  have le₃ : (T₁.add q.w).add q'.w ≤ T := ((le_add _ _).trans (le_add _ _)).trans le₄
  have new₃ : ∀ w ∈ T, w ∉ (T₁.add q.w).add q'.w → w ∈ 𝒩 ∩ nonvanishingPlaces γ F := fun w a c =>
    if d : w ∈ (((T₁.add q.w).add q'.w).add r.w).add r'.w then new_of_pair b b' w d c else new₄ w a d
  have new : ∀ w ∈ T, w ∉ S → w ∈ 𝒩 := fun w a c =>
    if d : w ∈ (T₁.add q.w).add q'.w then (if e : w ∈ T₁ then new₁ w e c else (new₂ w d e).1) else (new₃ w a d).1
  have le : S ≤ T := dle.le.trans le₃
  refine ⟨T, le, fun w a b => subQ (new w a b), γ, (T₁.add q.w).add q'.w, η',
    ⟨dle, deepLE le₃ subD fun w a b => (new₃ w a b).1, L, ax,
      fun w a => if d : w ∈ (T₁.add q.w).add q'.w then live₂ d else (new₃ w a d).2, fun v hv g hg => ?_, fun w hw g hg => ?_,
      homs_mono _ le₄ pr'.hom, pr'.van, fun hη => ?_⟩, ?_, ?_⟩
  · have vS : v.place ∈ T₁ := T₁.isLevel.pPlaces_subset hv
    rw [congrFun res g, Pi.add_apply, pr.van _ vS g (hZ v hv g hg), Pi.smul_apply, kill v hv g hg, smul_zero, add_zero]
  · rw [show γ g = η ⟨g, hg.2⟩ + _ from congrFun res ⟨g, hg.2⟩, pr.van w (le₁ hw) ⟨g, hg.2⟩ hg.1, zero_add]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · obtain ⟨g, hg⟩ : ∃ g : F.G, ↑g = r.τ := ⟨⟨r.τ, pr'.fst.deep.isTau.1.2⟩, rfl⟩
    have := ((T₁.add q.w).add q'.w).mem_homs_zmod.1 hη |>.2.2 r.w pr'.fst.notMem g (hg ▸ pr'.fst.deep.isTau.1.1)
    simp [bar, pr'.tau g hg] at this
  · have mq : η ∈ T.homs ℤ_[p] := homs_mono _ le₃ pr.hom
    rw [res, Sds.zetaMul_add mq (Submodule.smul_mem _ _ (homs_mono _ le₃ mV₁)), zetaMul_smul (homs_mono _ le₃ mV₁)]
    intro bad
    have hp : padicIntHom p T.Λ ((p : ℤ_[p]) * c) * T.zetaMul (fun g : F.G => γ₁ g) ∈ 𝔭.comap (down le) := by
      refine Ideal.mul_mem_right _ _ ?_
      rw [map_mul, map_natCast, Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ h𝔭.p_mem
    have q0 := (Ideal.add_mem_iff_left _ hp).1 bad
    have sp : Spares T₁ T (𝔭.comap (down le₁)) := fun w a b => (collides_down le₁).not.2 (subC (new w a fun c => b (le₁ c)))
    refine move T (le₂.trans le₃) sp (le₃ (le_add _ _ (mem_add_self _ _))) (le₃ (mem_add_self _ _)) ?_
    rwa [Ideal.comap_comap, down_down]
  · intro bad
    have sp : Spares ((T₁.add q.w).add q'.w) T ((𝔭.comap (down le₁)).comap (down le₂)) := fun w a b =>
      (collides_down le₂).not.2 ((collides_down le₁).not.2 (subC (new₃ w a b).1))
    refine move' T le₃ sp (le₄ (le_add _ _ (mem_add_self _ _))) (le₄ (mem_add_self _ _)) ?_
    rwa [Ideal.comap_comap, Ideal.comap_comap, down_down, down_down]

end ArtinAllFields.MovingPairCrossing
