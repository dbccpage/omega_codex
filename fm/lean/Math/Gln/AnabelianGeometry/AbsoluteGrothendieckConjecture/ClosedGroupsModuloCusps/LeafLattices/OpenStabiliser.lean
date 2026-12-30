import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.QuotientSections

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_stabilizer_of_pow_prime_pow_eq_one {n : ℕ} {z : ℂ_[p]} (hz : z ^ p ^ n = 1) :
    IsOpen (MulAction.stabilizer (padicInertiaSubgroup p) z : Set (padicInertiaSubgroup p)) := by
  classical
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hS : ({x : ℂ_[p] | x ^ p ^ n = 1} \ {z}).Finite := by
    refine ((Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).toFinset.finite_toSet.subset fun x hx => ?_).sdiff
    simpa [Polynomial.mem_nthRoots hpos] using hx
  have hc : Continuous fun σ : padicInertiaSubgroup p => (σ : padicAbsGaloisGroup p) • z := (continuous_padicAbsGalois_orbit z).comp continuous_subtype_val
  have ho := hS.isClosed.isOpen_compl.preimage hc
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (ho.mem_nhds ?_) fun σ hσ => ?_)
  · exact fun h => h.2 (one_smul (padicAbsGaloisGroup p) z)
  · by_contra hn
    refine hσ ⟨?_, hn⟩
    change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ z ^ p ^ n = 1
    rw [← map_pow, hz, map_one]

def trivialModPowSubgroup (M : Dat p) (n : ℕ) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ M.act.G ∧ ∀ a, acZ p M.act σ a - a ∈ pA p M.h n}
  one_mem' := ⟨M.act.G.one_mem, fun a l => by rw [ex_ac_one, sub_self]; exact dvd_zero _⟩
  mul_mem' := fun {σ τ} hσ hτ => ⟨M.act.G.mul_mem hσ.1 hτ.1, fun a l => by
    have := dvd_add (hσ.2 (acZ p M.act τ a) l) (hτ.2 a l)
    rw [ex_ac_mul M hσ.1 hτ.1]
    simpa using this⟩
  inv_mem' := fun {σ} hσ => ⟨M.act.G.inv_mem hσ.1, fun a l => by
    have := hσ.2 (acZ p M.act σ⁻¹ a) l
    rw [← ex_ac_mul M hσ.1 (M.act.G.inv_mem hσ.1), mul_inv_cancel, ex_ac_one] at this
    exact dvd_sub_comm.1 this⟩

theorem isOpen_trivialModPowSubgroup (M : Dat p) (n : ℕ) : IsOpen (trivialModPowSubgroup M n : Set (padicInertiaSubgroup p)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : ∀ᶠ σ : M.act.G in 𝓝 1, ∀ i, dist (acZ p M.act σ (Pi.single i 1)) (Pi.single i 1) < (p : ℝ) ^ (-(n : ℤ)) := by
    refine eventually_all.2 fun i => ?_
    have := (ex_ac_cont M le_rfl (Pi.single i 1)).tendsto 1
    rw [show acZ p M.act ((1 : M.act.G) : padicInertiaSubgroup p) (Pi.single i 1) = Pi.single i 1 from ex_ac_one M _] at this
    exact Metric.tendsto_nhds.1 this _ (zpow_pos hp _)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (mem_of_superset (M.act.G_open.isOpenMap_subtype_val.image_mem_nhds h1) ?_)
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨σ.2, fun a l => ?_⟩
  have e : (acZ p M.act σ a - a) l =
      ∑ i, a i * (acZ p M.act σ (Pi.single i 1) - (Pi.single i 1 : Fin M.h → ℤ_[p])) l := by
    simp [acZ, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  rw [e]
  refine Finset.dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _
  refine Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 ?_)
  have := hσ i
  rw [dist_eq_norm] at this
  exact (norm_le_pi_norm _ l).trans this.le

theorem exists_open_subgroup_fixing_and_trivial_mod_pow (M : Dat p) {n : ℕ} {ζ : Fin M.h → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ n = 1) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H,
      (∀ i, ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ζ i = ζ i) ∧ ∀ a, acZ p M.act σ a - a ∈ pA p M.h n := by
  refine ⟨trivialModPowSubgroup M n ⊓ ⨅ i, MulAction.stabilizer (padicInertiaSubgroup p) (ζ i), ?_, fun σ hσ =>
    ⟨fun i => Subgroup.mem_iInf.1 hσ.2 i, hσ.1.2⟩⟩
  rw [Subgroup.coe_inf, Subgroup.coe_iInf]
  exact (isOpen_trivialModPowSubgroup M n).inter (isOpen_iInter_of_finite fun i => isOpen_stabilizer_of_pow_prime_pow_eq_one (hζ i))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
