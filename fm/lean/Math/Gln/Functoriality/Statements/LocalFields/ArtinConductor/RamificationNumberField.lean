import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.Statements.LocalFields.ArtinConductor.RamificationOfAutomorphisms
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup)
open WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.AutomorphismRamificationGroups
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification

def FieldStabilizer₂ (N : Fld) : Subgroup G where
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

def res (N : Fld) (g : FieldStabilizer₂ N) : N ≃+* N where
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

def rho (N : Fld) : FieldStabilizer₂ N →* RingAut (𝓞 N) where
  toFun g := RingOfIntegers.mapRingEquiv (res N g)
  map_one' := RingEquiv.ext fun _ => coe_inj rfl
  map_mul' _ _ := RingEquiv.ext fun _ => coe_inj rfl

theorem rho_coe (N : Fld) (g : FieldStabilizer₂ N) (z : 𝓞 N) : ((rho N g z : N) : Qb) = g.1 ((z : N) : Qb) := rfl

theorem am_rho (N : Fld) (g : FieldStabilizer₂ N) (z : 𝓞 N) :
    algebraMap (𝓞 N) Zb (rho N g z) = g.1 • algebraMap (𝓞 N) Zb z := RingOfIntegers.ext rfl

theorem mem_st {x : Pt} {N : Fld} (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) {g : G} (hg : g ∈ Gal x.k) : g ∈ FieldStabilizer₂ N := by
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

theorem mem_inertia_iff₃ {k : Fld} {P : Ideal Zb} {g : G} : g ∈ LocalInertiaGroup k P ↔ (∀ u : Zb, g • u - u ∈ P) ∧ g ∈ Gal k := Iff.rfl

theorem mem_stabilizer_of_mem_inertia₂ {x : Pt} {N : Fld} (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) : g ∈ FieldStabilizer₂ N :=
  mem_st h (mem_inertia_iff₃.1 hg).2

theorem inRam_iff {N : Fld} {P : Ideal Zb} {i : ℕ} {g : G} (hg : g ∈ FieldStabilizer₂ N) :
    WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i g ↔ AutInRamificationGroup (P.under (𝓞 N)) i (rho N ⟨g, hg⟩) := by
  refine ⟨fun a z => ?_, fun a z => ⟨_, a z, rfl⟩⟩
  obtain ⟨y, hy, e⟩ := a z
  have : rho N ⟨g, hg⟩ z - z = y := coe_inj e.symm
  rwa [this]

theorem inRam_mul {N : Fld} {P : Ideal Zb} {i : ℕ} {a b : G} (ha : a ∈ FieldStabilizer₂ N) (hb : b ∈ FieldStabilizer₂ N)
    (u : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i a) (v : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i b) : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i (a * b) := by
  refine (inRam_iff (mul_mem ha hb)).2 ?_
  have := ram_mul ((inRam_iff ha).1 u) ((inRam_iff hb).1 v)
  rw [← map_mul] at this
  exact this

theorem inRam_inv {N : Fld} {P : Ideal Zb} {i : ℕ} {a : G} (ha : a ∈ FieldStabilizer₂ N)
    (u : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i a) : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i a⁻¹ := by
  refine (inRam_iff (inv_mem ha)).2 ?_
  have := ram_inv ((inRam_iff ha).1 u)
  rw [← map_inv] at this
  exact this

theorem rho_under {N : Fld} {P : Ideal Zb} {d : G} (hd : d ∈ FieldStabilizer₂ N) (hP : d ∈ Dec P) {y : 𝓞 N}
    (hy : y ∈ P.under (𝓞 N)) : rho N ⟨d, hd⟩ y ∈ P.under (𝓞 N) := by
  change algebraMap (𝓞 N) Zb _ ∈ P
  rw [am_rho]
  have := Ideal.smul_mem_pointwise_smul d (algebraMap (𝓞 N) Zb y) P hy
  rwa [show d • P = P from hP] at this

theorem inRam_conj {N : Fld} {P : Ideal Zb} {i : ℕ} {d a : G} (hd : d ∈ FieldStabilizer₂ N) (hP : d ∈ Dec P) (ha : a ∈ FieldStabilizer₂ N)
    (u : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i a) : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i (d * a * d⁻¹) := by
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

theorem mem_gal {N : Fld} [NumberField N] {g : G} (hg : g ∈ FieldStabilizer₂ N) (h : rho N ⟨g, hg⟩ = 1) : g ∈ Gal N := by
  have fix : ∀ a : 𝓞 N, g ((a : N) : Qb) = ((a : N) : Qb) := fun a => by
    have := rho_coe N ⟨g, hg⟩ a
    rw [h] at this
    exact this.symm
  refine (IntermediateField.mem_fixingSubgroup_iff N g).2 fun z hz => ?_
  obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 N) (⟨z, hz⟩ : N)
  have e' : z = ((a : N) : Qb) / ((b : N) : Qb) := (congrArg Subtype.val e).symm
  rw [e', map_div₀, fix, fix]

theorem inRam_zero {x : Pt} {N : Fld} (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) : WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P 0 g := by
  refine (inRam_iff (mem_stabilizer_of_mem_inertia₂ h hg)).2 fun z => ?_
  rw [zero_add, pow_one]
  change algebraMap (𝓞 N) Zb _ ∈ x.P
  rw [map_sub, am_rho]
  exact (mem_inertia_iff₃.1 hg).1 _

theorem inRam_mono {N : Fld} {P : Ideal Zb} {i j : ℕ} {g : G} (hij : i ≤ j) (a : WeilDeligneDictionary.EpsilonArtinConductor.InRam N P j g) :
    WeilDeligneDictionary.EpsilonArtinConductor.InRam N P i g := fun z => by
  obtain ⟨y, hy, e⟩ := a z
  exact ⟨y, Ideal.pow_le_pow_right (by omega) hy, e⟩

theorem inRam_fin (x : Pt) (N : Fld) (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) :
    ∃ b, ∀ g ∈ LocalInertiaGroup x.k x.P, WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P b g → g ∈ Gal N := by
  have : NumberField N := { to_finiteDimensional := h.1 }
  obtain ⟨b, hb⟩ := ram_fin (B := 𝓞 N) (under_max N x.max).ne_top
  exact ⟨b, fun g hg a => mem_gal (mem_stabilizer_of_mem_inertia₂ h hg) (hb _ ((inRam_iff _).1 a))⟩

theorem inRam_unif (x : Pt) (N : Fld) (i : ℕ) (π : 𝓞 N) (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) (h1 : π ∈ x.P.under (𝓞 N))
    (h2 : π ∉ (x.P.under (𝓞 N)) ^ 2) (g : G) (hg : g ∈ LocalInertiaGroup x.k x.P) :
    (WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g ↔ ∃ y ∈ (x.P.under (𝓞 N)) ^ (i + 1), ((y : N) : Qb) = g ((π : N) : Qb) - ((π : N) : Qb)) := by
  have : NumberField N := { to_finiteDimensional := h.1 }
  have := under_max N x.max
  have := finite_quot N x.max
  refine ⟨fun a => a π, fun ⟨y, hy, e⟩ => (inRam_iff (mem_stabilizer_of_mem_inertia₂ h hg)).2 ?_⟩
  have e' : rho N ⟨g, mem_stabilizer_of_mem_inertia₂ h hg⟩ π - π = y := coe_inj e.symm
  exact ram_unif ((inRam_iff (mem_stabilizer_of_mem_inertia₂ h hg)).1 (inRam_zero h hg)) h1 h2 (e' ▸ hy)

theorem exists_pow_mem_gal_of_wild_ramification (x : Pt) (N : Fld) (p : ℕ) (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) (hp : (p : Zb) ∈ x.P) :
    ∃ c : ℕ, ∀ g ∈ LocalInertiaGroup x.k x.P, WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P 1 g → g ^ p ^ c ∈ Gal N := by
  obtain ⟨b, hb⟩ := inRam_fin x N h
  refine ⟨b, fun g hg a => hb _ (pow_mem hg _) ?_⟩
  have hp' : (p : 𝓞 N) ∈ x.P.under (𝓞 N) := by
    change algebraMap (𝓞 N) Zb _ ∈ x.P
    simpa using hp
  have h1 := ram_pow_pow hp' ((inRam_iff (mem_stabilizer_of_mem_inertia₂ h hg)).1 a) b
  rw [← map_pow] at h1
  exact (inRam_iff (pow_mem (mem_stabilizer_of_mem_inertia₂ h hg) _)).2 (ram_le (by omega) h1)

end WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification
