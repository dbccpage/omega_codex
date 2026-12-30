import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.RingRamificationGroups
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup)
open TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup
noncomputable section
namespace TotallyRealModularity.EllipticConductor.RingRamificationGroups.NumberFieldRamificationGroup

def FieldStabilizer (N : Fld) : Subgroup G where
  carrier := {g | ∀ z : Qb, g z ∈ N ↔ z ∈ N}
  mul_mem' {a b} ha hb z := (ha (b z)).trans (hb z)
  one_mem' _ := Iff.rfl
  inv_mem' {a} ha z := by
    have := ha (a⁻¹ z)
    have e : a (a⁻¹ z) = z := by
      change (a * a⁻¹) z = z
      simp
    rw [e] at this
    exact this.symm

def res (N : Fld) (g : FieldStabilizer N) : N ≃+* N where
  toFun z := ⟨g.1 z, (g.2 z).2 z.2⟩
  invFun z := ⟨g.1⁻¹ z, ((g⁻¹).2 z).2 z.2⟩
  left_inv z := Subtype.ext (by
    change (g.1⁻¹ * g.1) (z : Qb) = z
    simp)
  right_inv z := Subtype.ext (by
    change (g.1 * g.1⁻¹) (z : Qb) = z
    simp)
  map_mul' a b := Subtype.ext (map_mul g.1 _ _)
  map_add' a b := Subtype.ext (map_add g.1 _ _)

theorem coe_inj {N : Fld} {a b : 𝓞 N} (h : ((a : N) : Qb) = ((b : N) : Qb)) : a = b :=
  RingOfIntegers.ext (Subtype.ext h)

def rho (N : Fld) : FieldStabilizer N →* RingAut (𝓞 N) where
  toFun g := RingOfIntegers.mapRingEquiv (res N g)
  map_one' := RingEquiv.ext fun _ => coe_inj rfl
  map_mul' _ _ := RingEquiv.ext fun _ => coe_inj rfl

theorem rho_coe (N : Fld) (g : FieldStabilizer N) (z : 𝓞 N) : ((rho N g z : N) : Qb) = g.1 ((z : N) : Qb) := rfl

theorem am_rho (N : Fld) (g : FieldStabilizer N) (z : 𝓞 N) :
    algebraMap (𝓞 N) Zb (rho N g z) = g.1 • algebraMap (𝓞 N) Zb z := RingOfIntegers.ext rfl

theorem mem_st {x : Pt} {N : Fld} (h : TotallyRealModularity.EllipticConductor.Lev x N) {g : G} (hg : g ∈ Gal x.k) : g ∈ FieldStabilizer N := by
  have key : ∀ g ∈ Gal x.k, ∀ z : Qb, z ∈ N → g z ∈ N := by
    intro g hg z hz
    rw [← InfiniteGalois.fixedField_fixingSubgroup N]
    rintro ⟨u, hu⟩
    have h1 : g⁻¹ * u * g⁻¹⁻¹ ∈ Gal N := h.2.2 _ (inv_mem hg) u hu
    have h2 : (g⁻¹ * u * g⁻¹⁻¹) z = z :=
      (IntermediateField.mem_fixingSubgroup_iff N _).1 h1 z hz
    have e : ∀ w, g (g⁻¹ w) = w := fun w => by
      change (g * g⁻¹) w = w
      simp
    rw [inv_inv] at h2
    have h3 : g⁻¹ (u (g z)) = z := h2
    have h4 := congrArg g h3
    rw [e] at h4
    exact h4
  intro z
  refine ⟨fun a => ?_, key g hg z⟩
  have := key _ (inv_mem hg) _ a
  have e : g⁻¹ (g z) = z := by
    change (g⁻¹ * g) z = z
    simp
  rwa [e] at this

theorem mem_inertia_iff_smul_sub_mem {k : Fld} {P : Ideal Zb} {g : G} : g ∈ LocalInertiaGroup k P ↔ (∀ u : Zb, g • u - u ∈ P) ∧ g ∈ Gal k := Iff.rfl

theorem mem_stabilizer_of_mem_inertia {x : Pt} {N : Fld} (h : TotallyRealModularity.EllipticConductor.Lev x N) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) : g ∈ FieldStabilizer N :=
  mem_st h (mem_inertia_iff_smul_sub_mem.1 hg).2

theorem inRam_iff {N : Fld} {P : Ideal Zb} {i : ℕ} {g : G} (hg : g ∈ FieldStabilizer N) :
    TotallyRealModularity.EllipticConductor.InRam N P i g ↔ InRamificationGroup (P.under (𝓞 N)) i (rho N ⟨g, hg⟩) := by
  refine ⟨fun a z => ?_, fun a z => ⟨_, a z, rfl⟩⟩
  obtain ⟨y, hy, e⟩ := a z
  have : rho N ⟨g, hg⟩ z - z = y := coe_inj e.symm
  rwa [this]

theorem inRam_mul {N : Fld} {P : Ideal Zb} {i : ℕ} {a b : G} (ha : a ∈ FieldStabilizer N) (hb : b ∈ FieldStabilizer N)
    (u : TotallyRealModularity.EllipticConductor.InRam N P i a) (v : TotallyRealModularity.EllipticConductor.InRam N P i b) : TotallyRealModularity.EllipticConductor.InRam N P i (a * b) := by
  refine (inRam_iff (mul_mem ha hb)).2 ?_
  have := ram_mul ((inRam_iff ha).1 u) ((inRam_iff hb).1 v)
  rw [← map_mul] at this
  exact this

theorem inRam_inv {N : Fld} {P : Ideal Zb} {i : ℕ} {a : G} (ha : a ∈ FieldStabilizer N)
    (u : TotallyRealModularity.EllipticConductor.InRam N P i a) : TotallyRealModularity.EllipticConductor.InRam N P i a⁻¹ := by
  refine (inRam_iff (inv_mem ha)).2 ?_
  have := ram_inv ((inRam_iff ha).1 u)
  rw [← map_inv] at this
  exact this

theorem rho_under {N : Fld} {P : Ideal Zb} {d : G} (hd : d ∈ FieldStabilizer N) (hP : d ∈ Dec P) {y : 𝓞 N}
    (hy : y ∈ P.under (𝓞 N)) : rho N ⟨d, hd⟩ y ∈ P.under (𝓞 N) := by
  change algebraMap (𝓞 N) Zb _ ∈ P
  rw [am_rho]
  have := Ideal.smul_mem_pointwise_smul d (algebraMap (𝓞 N) Zb y) P hy
  rwa [show d • P = P from hP] at this

theorem inRam_conj {N : Fld} {P : Ideal Zb} {i : ℕ} {d a : G} (hd : d ∈ FieldStabilizer N) (hP : d ∈ Dec P) (ha : a ∈ FieldStabilizer N)
    (u : TotallyRealModularity.EllipticConductor.InRam N P i a) : TotallyRealModularity.EllipticConductor.InRam N P i (d * a * d⁻¹) := by
  refine (inRam_iff (mul_mem (mul_mem hd ha) (inv_mem hd))).2 ?_
  have := ram_conj (fun y hy => rho_under hd hP hy) ((inRam_iff ha).1 u)
  rw [← map_inv, ← map_mul, ← map_mul] at this
  exact this

instance integral_over (N : Fld) : Algebra.IsIntegral (𝓞 N) Zb :=
  ⟨fun z => IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral z)⟩

theorem under_max (N : Fld) {P : Ideal Zb} (hP : P.IsMaximal) : (P.under (𝓞 N)).IsMaximal :=
  CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P

theorem finite_quot (N : Fld) [NumberField N] {P : Ideal Zb} (hP : P.IsMaximal) : Finite (𝓞 N ⧸ P.under (𝓞 N)) :=
  Ideal.finiteQuotientOfFreeOfNeBot _
    (Ring.ne_bot_of_isMaximal_of_not_isField (under_max N hP) (RingOfIntegers.not_isField N))

instance finite_aut (N : Fld) [NumberField N] : Finite (RingAut (𝓞 N)) := by
  let f : RingAut (𝓞 N) → (N →+* Qb) := fun φ =>
    (algebraMap N Qb).comp (IsFractionRing.ringEquivOfRingEquiv (K := N) (L := N) φ : N →+* N)
  refine Finite.of_injective f fun φ ψ h => RingEquiv.ext fun z => coe_inj ?_
  have := congrArg (fun e : N →+* Qb => e (algebraMap (𝓞 N) N z)) h
  simpa [f, IsFractionRing.ringEquivOfRingEquiv_algebraMap] using this

theorem mem_gal {N : Fld} [NumberField N] {g : G} (hg : g ∈ FieldStabilizer N) (h : rho N ⟨g, hg⟩ = 1) : g ∈ Gal N := by
  have fix : ∀ a : 𝓞 N, g ((a : N) : Qb) = ((a : N) : Qb) := fun a => by
    have := rho_coe N ⟨g, hg⟩ a
    rw [h] at this
    exact this.symm
  refine (IntermediateField.mem_fixingSubgroup_iff N g).2 fun z hz => ?_
  obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 N) (⟨z, hz⟩ : N)
  have e' : z = ((a : N) : Qb) / ((b : N) : Qb) := (congrArg Subtype.val e).symm
  rw [e', map_div₀, fix, fix]

theorem inRam_zero {x : Pt} {N : Fld} (h : TotallyRealModularity.EllipticConductor.Lev x N) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) : TotallyRealModularity.EllipticConductor.InRam N x.P 0 g := by
  refine (inRam_iff (mem_stabilizer_of_mem_inertia h hg)).2 fun z => ?_
  rw [zero_add, pow_one]
  change algebraMap (𝓞 N) Zb _ ∈ x.P
  rw [map_sub, am_rho]
  exact (mem_inertia_iff_smul_sub_mem.1 hg).1 _

theorem inRam_mono {N : Fld} {P : Ideal Zb} {i j : ℕ} {g : G} (hij : i ≤ j) (a : TotallyRealModularity.EllipticConductor.InRam N P j g) :
    TotallyRealModularity.EllipticConductor.InRam N P i g := fun z => by
  obtain ⟨y, hy, e⟩ := a z
  exact ⟨y, Ideal.pow_le_pow_right (by omega) hy, e⟩

theorem inRam_fin (x : Pt) (N : Fld) (h : TotallyRealModularity.EllipticConductor.Lev x N) :
    ∃ b, ∀ g ∈ LocalInertiaGroup x.k x.P, TotallyRealModularity.EllipticConductor.InRam N x.P b g → g ∈ Gal N := by
  have : NumberField N := { to_finiteDimensional := h.1 }
  obtain ⟨b, hb⟩ := ram_fin (B := 𝓞 N) (under_max N x.max).ne_top
  exact ⟨b, fun g hg a => mem_gal (mem_stabilizer_of_mem_inertia h hg) (hb _ ((inRam_iff _).1 a))⟩

theorem inRam_unif (x : Pt) (N : Fld) (i : ℕ) (π : 𝓞 N) (h : TotallyRealModularity.EllipticConductor.Lev x N) (h1 : π ∈ x.P.under (𝓞 N))
    (h2 : π ∉ (x.P.under (𝓞 N)) ^ 2) (g : G) (hg : g ∈ LocalInertiaGroup x.k x.P) :
    (TotallyRealModularity.EllipticConductor.InRam N x.P i g ↔ ∃ y ∈ (x.P.under (𝓞 N)) ^ (i + 1), ((y : N) : Qb) = g ((π : N) : Qb) - ((π : N) : Qb)) := by
  have : NumberField N := { to_finiteDimensional := h.1 }
  have := under_max N x.max
  have := finite_quot N x.max
  refine ⟨fun a => a π, fun ⟨y, hy, e⟩ => (inRam_iff (mem_stabilizer_of_mem_inertia h hg)).2 ?_⟩
  have e' : rho N ⟨g, mem_stabilizer_of_mem_inertia h hg⟩ π - π = y := coe_inj e.symm
  exact ram_unif ((inRam_iff (mem_stabilizer_of_mem_inertia h hg)).1 (inRam_zero h hg)) h1 h2 (e' ▸ hy)

theorem exists_pow_mem_gal_of_inRam_one (x : Pt) (N : Fld) (p : ℕ) (h : TotallyRealModularity.EllipticConductor.Lev x N) (hp : (p : Zb) ∈ x.P) :
    ∃ c : ℕ, ∀ g ∈ LocalInertiaGroup x.k x.P, TotallyRealModularity.EllipticConductor.InRam N x.P 1 g → g ^ p ^ c ∈ Gal N := by
  obtain ⟨b, hb⟩ := inRam_fin x N h
  refine ⟨b, fun g hg a => hb _ (pow_mem hg _) ?_⟩
  have hp' : (p : 𝓞 N) ∈ x.P.under (𝓞 N) := by
    change algebraMap (𝓞 N) Zb _ ∈ x.P
    simpa using hp
  have h1 := ram_pow_pow hp' ((inRam_iff (mem_stabilizer_of_mem_inertia h hg)).1 a) b
  rw [← map_pow] at h1
  exact (inRam_iff (pow_mem (mem_stabilizer_of_mem_inertia h hg) _)).2 (ram_le (by omega) h1)

end TotallyRealModularity.EllipticConductor.RingRamificationGroups.NumberFieldRamificationGroup
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup)
open TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup TotallyRealModularity.EllipticConductor.RingRamificationGroups.NumberFieldRamificationGroup
noncomputable section
namespace TotallyRealModularity.EllipticConductor.RingRamificationGroups.ArtinRamificationSum

theorem finite_inertiaQuotientGroup (x : Pt) (N : Fld) (h : TotallyRealModularity.EllipticConductor.Lev x N) : Finite (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N) := by
  have : NumberField N := { to_finiteDimensional := h.1 }
  obtain ⟨b, hb⟩ := ram_fin (B := 𝓞 N) (under_max N x.max).ne_top
  let f : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N → RingAut (𝓞 N) := fun g => rho N ⟨g.out.1, mem_stabilizer_of_mem_inertia h g.out.2⟩
  refine Finite.of_injective f fun a c e => ?_
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' c, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have hs := mem_stabilizer_of_mem_inertia h (a.out⁻¹ * c.out).2
  refine mem_gal hs ?_
  have e1 : rho N ⟨((a.out⁻¹ * c.out : LocalInertiaGroup x.k x.P) : G), hs⟩ =
      (rho N ⟨a.out.1, mem_stabilizer_of_mem_inertia h a.out.2⟩)⁻¹ * rho N ⟨c.out.1, mem_stabilizer_of_mem_inertia h c.out.2⟩ := by
    rw [← map_inv, ← map_mul]
    rfl
  rw [e1]
  have : rho N ⟨a.out.1, mem_stabilizer_of_mem_inertia h a.out.2⟩ = rho N ⟨c.out.1, mem_stabilizer_of_mem_inertia h c.out.2⟩ := e
  rw [this, inv_mul_cancel]

theorem term_eq (x : Pt) (N : Fld) (θ : G → ℂ) (hθ : TotallyRealModularity.EllipticConductor.Fac x N θ) (b : ℕ)
    (hb : ∀ g ∈ LocalInertiaGroup x.k x.P, TotallyRealModularity.EllipticConductor.InRam N x.P b g → g ∈ Gal N) (g : LocalInertiaGroup x.k x.P) :
    (TotallyRealModularity.EllipticConductor.iOf N x.P g : ℂ) * (θ 1 - θ g) =
      ∑ i ∈ Finset.range b, if TotallyRealModularity.EllipticConductor.InRam N x.P i g then θ 1 - θ g else 0 := by
  by_cases hg : (g : G) ∈ Gal N
  · have h0 : θ 1 - θ g = 0 := by
      have := hθ 1 (one_mem _) g ⟨g.2, hg⟩
      rw [one_mul] at this
      rw [this, sub_self]
    simp [h0]
  · have hs : {i : ℕ | TotallyRealModularity.EllipticConductor.InRam N x.P i g} = ↑((Finset.range b).filter fun i => TotallyRealModularity.EllipticConductor.InRam N x.P i g) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      refine ⟨fun a => ⟨?_, a⟩, fun a => a.2⟩
      by_contra hc
      exact hg (hb _ g.2 (inRam_mono (by omega) a))
    rw [TotallyRealModularity.EllipticConductor.iOf, hs, Nat.card_coe_set_eq, Set.ncard_coe_finset, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_ramification_groups_eq (x : Pt) (N : Fld) (θ : G → ℂ) (h : TotallyRealModularity.EllipticConductor.Lev x N) (hθ : TotallyRealModularity.EllipticConductor.Fac x N θ) :
    TotallyRealModularity.EllipticConductor.artin x N θ = ∑ᶠ i : ℕ,
      (∑ᶠ g ∈ {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | TotallyRealModularity.EllipticConductor.InRam N x.P i g.out}, (θ 1 - θ g.out)) / Nat.card (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N) := by
  have := finite_inertiaQuotientGroup x N h
  cases nonempty_fintype (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N)
  obtain ⟨b, hb⟩ := inRam_fin x N h
  have inner : ∀ i, (∑ᶠ g ∈ {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | TotallyRealModularity.EllipticConductor.InRam N x.P i g.out}, (θ 1 - θ g.out)) =
      ∑ g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N, if TotallyRealModularity.EllipticConductor.InRam N x.P i g.out then θ 1 - θ g.out else 0 := by
    intro i
    rw [finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [Set.indicator_apply]
  have hz : ∀ i, b ≤ i → ∀ g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N,
      (if TotallyRealModularity.EllipticConductor.InRam N x.P i g.out then θ 1 - θ g.out else 0) = 0 := by
    intro i hi g
    split_ifs with hc
    · have := hθ 1 (one_mem _) g.out ⟨g.out.2, hb _ g.out.2 (inRam_mono hi hc)⟩
      rw [one_mul] at this
      rw [this, sub_self]
    · rfl
  have hsup : Function.support (fun i : ℕ =>
      (∑ᶠ g ∈ {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | TotallyRealModularity.EllipticConductor.InRam N x.P i g.out}, (θ 1 - θ g.out)) / Nat.card (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N)) ⊆
      ↑(Finset.range b) := by
    intro i hi
    by_contra hc
    refine hi ?_
    have hbi : b ≤ i := by simpa using hc
    simp only [inner]
    rw [Finset.sum_eq_zero fun g _ => hz i hbi g, zero_div]
  rw [finsum_eq_sum_of_support_subset _ hsup, TotallyRealModularity.EllipticConductor.artin, finsum_eq_sum_of_fintype]
  simp only [inner]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => term_eq x N θ hθ b hb g.out

end TotallyRealModularity.EllipticConductor.RingRamificationGroups.ArtinRamificationSum

namespace TotallyRealModularity.EllipticConductor
open TotallyRealModularity.EllipticConductor.RingRamificationGroups.NumberFieldRamificationGroup TotallyRealModularity.EllipticConductor.RingRamificationGroups.ArtinRamificationSum

theorem ramF : RamificationGroupProperties where
  grp x N i h := by
    refine ⟨{ carrier := {g | g ∈ LocalInertiaGroup x.k x.P ∧ InRam N x.P i g}
              mul_mem' := fun {a c} ha hc => ⟨mul_mem ha.1 hc.1, inRam_mul (mem_stabilizer_of_mem_inertia h ha.1) (mem_stabilizer_of_mem_inertia h hc.1) ha.2 hc.2⟩
              one_mem' := ⟨one_mem _, fun z => ⟨0, zero_mem _, by simp⟩⟩
              inv_mem' := fun {a} ha => ⟨inv_mem ha.1, inRam_inv (mem_stabilizer_of_mem_inertia h ha.1) ha.2⟩ }, fun g => Iff.rfl,
      fun g hg => ⟨hg.1, fun z => ⟨0, zero_mem _, ?_⟩⟩, fun d hd g hg => ⟨?_, ?_⟩⟩
    · have : g ((z : N) : Qb) = ((z : N) : Qb) := (IntermediateField.mem_fixingSubgroup_iff N g).1 hg.2 _ z.1.2
      simp [this]
    · have hk : d * g * d⁻¹ ∈ Gal x.k := mul_mem (mul_mem hd.2 (mem_inertia_iff_smul_sub_mem.1 hg.1).2) (inv_mem hd.2)
      refine mem_inertia_iff_smul_sub_mem.2 ⟨fun u => ?_, hk⟩
      have h1 := (mem_inertia_iff_smul_sub_mem.1 hg.1).1 (d⁻¹ • u)
      have h2 := Ideal.smul_mem_pointwise_smul d _ x.P h1
      rw [show d • x.P = x.P from hd.1, smul_sub, smul_smul, smul_smul, smul_inv_smul] at h2
      exact h2
    · exact inRam_conj (mem_st h hd.2) hd.1 (mem_stabilizer_of_mem_inertia h hg.1) hg.2
  zero x N h g hg := inRam_zero h hg
  mono N P i j g hij a := inRam_mono hij a
  fin x N h := inRam_fin x N h
  unif x N i π h h1 h2 g hg := inRam_unif x N i π h h1 h2 g hg
  pGroup₂ x N p h _ hp := exists_pow_mem_gal_of_inRam_one x N p h hp
  sum x N θ h hθ := sum_ramification_groups_eq x N θ h hθ

end TotallyRealModularity.EllipticConductor
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.NumberFieldRamificationGroups.RamificationGroupTransport
section
variable {F : Type} [Field F] [NumberField F] {k : Fld} (σ : k ≃+* F) (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra F Qb] [Algebra L Qb]
  [IsScalarTower F L Qb]

def galToAlgEquiv (hF : ∀ a : k, algebraMap F Qb (σ a) = (a : Qb)) : Gal k →* (Qb ≃ₐ[F] Qb) where
  toFun g := AlgEquiv.ofRingEquiv (f := (g.1 : Qb ≃ₐ[ℚ] Qb).toRingEquiv) fun a => by
    obtain ⟨b, rfl⟩ := σ.surjective a
    rw [hF]
    exact g.2 b
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Normal F L]

def galRestrict₂ (hF : ∀ a : k, algebraMap F Qb (σ a) = (a : Qb)) : Gal k →* (L ≃ₐ[F] L) :=
  (AlgEquiv.restrictNormalHom L).comp (galToAlgEquiv σ hF)

variable {L}
theorem algebraMap_galRestrict (hF : ∀ a : k, algebraMap F Qb (σ a) = (a : Qb)) (g : Gal k) (a : L) :
    algebraMap L Qb (galRestrict₂ σ L hF g a) = g.1 (algebraMap L Qb a) :=
  AlgEquiv.restrictNormal_commutes _ L a

theorem rr_surj (hF : ∀ a : k, algebraMap F Qb (σ a) = (a : Qb)) : Function.Surjective (galRestrict₂ σ L hF) := fun γ => by
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qb := ⟨inferInstance, inferInstance⟩
  obtain ⟨χ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) (E := Qb) γ
  refine ⟨⟨χ.restrictScalars ℚ, fun a => ?_⟩, ?_⟩
  · show χ (a : Qb) = a
    obtain ⟨b, rfl⟩ := σ.symm.surjective a
    rw [← hF, RingEquiv.apply_symm_apply, AlgEquiv.commutes]
  · ext a
    apply (algebraMap L Qb).injective
    rw [algebraMap_galRestrict]
    exact (AlgEquiv.restrictNormal_commutes (F := F) χ L a).symm
end

section
variable (L : Type) [Field L] [NumberField L] [Algebra L Qb]
def imageInQbar : Fld := ((algebraMap L Qb).toRatAlgHom).fieldRange

variable {L}
theorem mem_nn {x : Qb} : x ∈ imageInQbar L ↔ ∃ a : L, algebraMap L Qb a = x := Iff.rfl

variable (L) in
def imageInQbarEquiv : L ≃+* imageInQbar L := (AlgEquiv.ofInjectiveField (algebraMap L Qb).toRatAlgHom).toRingEquiv

theorem coe_imageInQbarEquiv (a : L) : ((imageInQbarEquiv L a : imageInQbar L) : Qb) = algebraMap L Qb a := rfl

variable (L) in
def imageInQbarIntegersEquiv : 𝓞 L ≃+* 𝓞 (imageInQbar L) := RingOfIntegers.mapRingEquiv (imageInQbarEquiv L)

theorem coe_imageInQbarIntegersEquiv (a : 𝓞 L) : (((imageInQbarIntegersEquiv L a : 𝓞 (imageInQbar L)) : imageInQbar L) : Qb) = algebraMap L Qb (a : L) := rfl

theorem algebraMap_imageInQbarIntegersEquiv (a : 𝓞 L) : algebraMap (𝓞 (imageInQbar L)) Zb (imageInQbarIntegersEquiv L a) = RingOfIntegers.mapRingHom (algebraMap L Qb) a := rfl

theorem coe_inj' {N : Fld} {a b : 𝓞 N} (h : ((a : N) : Qb) = ((b : N) : Qb)) : a = b :=
  RingOfIntegers.ext (Subtype.ext h)

theorem under_eq {P : Ideal (𝓞 L)} {P₀ : Ideal Zb} (hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ P₀) :
    P₀.under (𝓞 (imageInQbar L)) = P.map (imageInQbarIntegersEquiv L : 𝓞 L →+* 𝓞 (imageInQbar L)) := by
  ext y
  obtain ⟨z, rfl⟩ := (imageInQbarIntegersEquiv L).surjective y
  rw [Ideal.under, Ideal.mem_comap, algebraMap_imageInQbarIntegersEquiv, ← hP]
  constructor
  · exact fun h => (Ideal.mem_map_of_equiv _ _).2 ⟨z, h, rfl⟩
  · intro h
    obtain ⟨w, hw, e⟩ := (Ideal.mem_map_of_equiv _ _).1 h
    rwa [← (imageInQbarIntegersEquiv L).injective e]

end

theorem card_quot' {I Γ : Type} [Group I] [Group Γ] (ρ : I →* Γ) (A : Subgroup I) (hA : ∀ g, g ∈ A ↔ ρ g = 1) (S : Set Γ)
    (hS : ∀ s ∈ S, ∃ g, ρ g = s) : Nat.card {q : I ⧸ A | ρ q.out ∈ S} = Nat.card S := by
  have key : ∀ g : I, ρ (QuotientGroup.mk (s := A) g).out = ρ g := fun g => by
    have := (hA _).1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := A) g)))
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨ρ q.1.out, q.2⟩) ⟨fun a b e => ?_, fun s => ?_⟩)
  · have e' : ρ a.1.out = ρ b.1.out := congrArg Subtype.val e
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' a.1, ← QuotientGroup.out_eq' b.1, QuotientGroup.eq, hA, map_mul, map_inv, e', inv_mul_cancel]
  · obtain ⟨g, hg⟩ := hS s.1 s.2
    exact ⟨⟨QuotientGroup.mk g, by simp only [Set.mem_ofPred_eq, key, hg]; exact s.2⟩, Subtype.ext ((key g).trans hg)⟩

section
variable {F : Type} [Field F] [NumberField F] (x : Pt) (σ : x.k ≃+* F) {L : Type} [Field L] [NumberField L] [Algebra F L]
  [Algebra F Qb] [Algebra L Qb] [IsScalarTower F L Qb] [Normal F L]

theorem k_le (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) : x.k ≤ imageInQbar L := fun a ha =>
  ⟨algebraMap F L (σ ⟨a, ha⟩), by
    show algebraMap L Qb _ = a
    rw [← IsScalarTower.algebraMap_apply, hF]⟩

theorem mem_gal_nn (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) (g : Gal x.k) :
    g.1 ∈ Gal (imageInQbar L) ↔ galRestrict₂ σ L hF g = 1 := by
  constructor
  · intro h
    ext a
    apply (algebraMap L Qb).injective
    rw [algebraMap_galRestrict]
    exact h ⟨_, ⟨a, rfl⟩⟩
  · intro h a
    obtain ⟨_, b, rfl⟩ := a
    show g.1 (algebraMap L Qb b) = algebraMap L Qb b
    rw [← algebraMap_galRestrict σ hF, h]
    rfl

theorem lev_nn (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) : TotallyRealModularity.EllipticConductor.Lev x (imageInQbar L) := by
  refine ⟨(AlgEquiv.ofInjectiveField (algebraMap L Qb).toRatAlgHom).toLinearEquiv.finiteDimensional, k_le x σ hF, fun g hg h hh => ?_⟩
  intro a
  obtain ⟨_, b, rfl⟩ := a
  show g (h (g⁻¹ (algebraMap L Qb b))) = algebraMap L Qb b
  have e : g⁻¹ (algebraMap L Qb b) = algebraMap L Qb (galRestrict₂ σ L hF ⟨g, hg⟩⁻¹ b) := by
    rw [algebraMap_galRestrict]; rfl
  rw [e, show h (algebraMap L Qb (galRestrict₂ σ L hF ⟨g, hg⟩⁻¹ b)) = algebraMap L Qb (galRestrict₂ σ L hF ⟨g, hg⟩⁻¹ b) from hh ⟨_, ⟨_, rfl⟩⟩]
  refine (algebraMap_galRestrict σ hF ⟨g, hg⟩ _).symm.trans (congrArg _ ?_)
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem am_sub (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) (g : Gal x.k) (z : 𝓞 L) :
    algebraMap L Qb ((galRestrict₂ σ L hF g • z - z : 𝓞 L) : L) = g.1 (algebraMap L Qb (z : L)) - algebraMap L Qb (z : L) := by
  rw [← algebraMap_galRestrict σ hF, ← map_sub]
  rfl

variable {P : Ideal (𝓞 L)}

theorem ram_iff (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb))
    (hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ x.P) (g : Gal x.k) (i : ℕ) :
    TotallyRealModularity.EllipticConductor.InRam (imageInQbar L) x.P i g.1 ↔ galRestrict₂ σ L hF g ∈ ramGrp F L P i := by
  show (∀ z : 𝓞 (imageInQbar L), ∃ y ∈ (x.P.under (𝓞 (imageInQbar L))) ^ (i + 1), ((y : imageInQbar L) : Qb) = g.1 ((z : imageInQbar L) : Qb) - ((z : imageInQbar L) : Qb)) ↔
    ∀ z : 𝓞 L, galRestrict₂ σ L hF g • z - z ∈ P ^ (i + 1)
  rw [under_eq hP, ← Ideal.map_pow]
  constructor
  · intro h z
    obtain ⟨y, hy, e⟩ := h (imageInQbarIntegersEquiv L z)
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_of_equiv _ _).1 hy
    have e' : w = galRestrict₂ σ L hF g • z - z := RingOfIntegers.ext ((algebraMap L Qb).injective (e.trans (am_sub x σ hF g z).symm))
    rwa [← e']
  · intro h z
    obtain ⟨z, rfl⟩ := (imageInQbarIntegersEquiv L).surjective z
    exact ⟨imageInQbarIntegersEquiv L (galRestrict₂ σ L hF g • z - z), (Ideal.mem_map_of_equiv _ _).2 ⟨_, h z, rfl⟩, am_sub x σ hF g z⟩

theorem ram_zero_of (i : ℕ) {γ : Gal(L/F)} (h : γ ∈ ramGrp F L P i) : γ ∈ ramGrp F L P 0 := fun z =>
  Ideal.pow_le_pow_right (by omega) (h z)

theorem exists_inertia_galRestrict_eq (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb))
    (hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ x.P) {γ : Gal(L/F)} (hγ : γ ∈ ramGrp F L P 0) :
    ∃ g : LocalInertiaGroup x.k x.P, galRestrict₂ σ L hF ⟨g.1, g.2.2⟩ = γ := by
  obtain ⟨g₀, rfl⟩ := rr_surj σ hF γ
  have h0 := (ram_iff x σ hF hP g₀ 0).2 hγ
  have := x.max.isPrime
  obtain ⟨h, hh, hgh⟩ := exists_mul_mem_inertia₄ (imageInQbar L) x.P g₀.1 fun a => by
    obtain ⟨y, hy, e⟩ := h0 a
    have e' : algebraMap (𝓞 (imageInQbar L)) Zb y = g₀.1 • algebraMap (𝓞 (imageInQbar L)) Zb a - algebraMap (𝓞 (imageInQbar L)) Zb a :=
      RingOfIntegers.ext e
    rw [← e']
    rw [zero_add, pow_one] at hy
    exact hy
  have hk : h ∈ Gal x.k := fun a => hh ⟨a.1, k_le x σ hF a.2⟩
  refine ⟨⟨g₀.1 * h, hgh, (g₀ * ⟨h, hk⟩).2⟩, ?_⟩
  show galRestrict₂ σ L hF (g₀ * ⟨h, hk⟩) = _
  rw [map_mul, (mem_gal_nn x σ hF ⟨h, hk⟩).1 hh, mul_one]

def inertiaRestrict₃ (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) : LocalInertiaGroup x.k x.P →* Gal(L/F) :=
  (galRestrict₂ σ L hF).comp (Subgroup.inclusion (show LocalInertiaGroup x.k x.P ≤ Gal x.k from inf_le_right))

theorem inertiaRestrict_apply (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) (g : LocalInertiaGroup x.k x.P) :
    inertiaRestrict₃ x σ hF g = galRestrict₂ σ L hF ⟨g.1, g.2.2⟩ := rfl

theorem card_i (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb))
    (hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ x.P) (i : ℕ) :
    Nat.card {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x (imageInQbar L) | TotallyRealModularity.EllipticConductor.InRam (imageInQbar L) x.P i g.out} = Nat.card (ramGrp F L P i) := by
  rw [← card_quot' (inertiaRestrict₃ x σ hF) ((Gal (imageInQbar L)).subgroupOf (LocalInertiaGroup x.k x.P))
    (fun g => by rw [Subgroup.mem_subgroupOf]; exact mem_gal_nn x σ hF ⟨g.1, g.2.2⟩) (ramGrp F L P i)
    (fun s hs => exists_inertia_galRestrict_eq x σ hF hP (ram_zero_of i hs))]
  refine Nat.card_congr (CompatibilityTheory.Equiv.setCongr (Set.ext fun q => ?_))
  exact ram_iff x σ hF hP ⟨q.out.1, q.out.2.2⟩ i

theorem card_q (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb))
    (hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ x.P) :
    Nat.card (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x (imageInQbar L)) = Nat.card (ramGrp F L P 0) := by
  rw [← card_i x σ hF hP 0]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ?_).symm
  exact TotallyRealModularity.EllipticConductor.RingRamificationGroups.NumberFieldRamificationGroup.inRam_zero (lev_nn x σ hF) q.out.2

end
end TotallyRealModularity.EllipticConductor.NumberFieldRamificationGroups.RamificationGroupTransport
end
end
