import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.MonomialCosets
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.f44
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem isCompact_integralGL₅ : IsCompact (RamanujanSelberg.KO x.v n : Set (G x n)) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem isOpen_parahoricSubgroup (i : ℕ) : IsOpen (J1g (x := x) (n := n) i : Set (G x n)) := by
  have e : (J1g (x := x) (n := n) i : Set (G x n)) =
      (RamanujanSelberg.KO x.v n : Set (G x n)) ∩
        ⋂ p : Fin n, ⋂ q : Fin n, {g : G x n | i ≤ p.val ∧ q.val < i → Valued.v (g.val p q) < 1} := by
    ext g
    rw [coe_parahoricSubgroup]
    simp [J1]
  rw [e]
  refine IsOpen.inter (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open) (isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => ?_)
  by_cases h : i ≤ p.val ∧ q.val < i
  · simp only [h, true_and, forall_const]
    have o : IsOpen {y : x.K | Valued.v y < 1} := by
      simpa [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball x.K 1
    exact o.preimage (Units.continuous_val.matrix_elem p q)
  · simp only [h, IsEmpty.forall_iff, Set.setOf_true, isOpen_univ]

theorem orbit_fin {J' J : Subgroup (G x n)} (hJ' : J' ≤ RamanujanSelberg.KO x.v n) (hJ : IsOpen (J : Set (G x n))) (t : G x n) :
    (MulAction.orbit J' (QuotientGroup.mk t : G x n ⧸ J)).Finite := by
  haveI := QuotientGroup.discreteTopology hJ
  have h := ((isCompact_integralGL₅ (x := x) (n := n)).image (f := fun k => (QuotientGroup.mk (k * t) : G x n ⧸ J))
    (continuous_quotient_mk'.comp (continuous_id.mul continuous_const))).finite_of_discrete
  refine h.subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k.1, hJ' k.2, rfl⟩

theorem parahoricSubgroup_le (i : ℕ) : J1g (x := x) (n := n) i ≤ RamanujanSelberg.KO x.v n := fun _ h => (mem_parahoricSubgroup.1 h).1

variable {B : Type} [CommRing B]

theorem orbit_dvd {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (a : G x n)
    (ha : ¬ ∃ w : G x n, Mono ϖ w ∧ w⁻¹ * a ∈ J1g (x := x) (n := n) i) :
    letI := MulAction.compHom (G x n ⧸ J1g (x := x) (n := n) i) (D (x := x) (n := n))
    (x.q - 1) ∣ (MulAction.orbit (Fin n → (O x)ˣ) (QuotientGroup.mk a : G x n ⧸ J1g (x := x) (n := n) i)).ncard := by
  letI := MulAction.compHom (G x n ⧸ J1g (x := x) (n := n) i) (D (x := x) (n := n))
  obtain ⟨c, d, hcd, hall⟩ : ∃ c d : Fin n, c ≠ d ∧ ∀ t : Fin n → (O x)ˣ,
      a⁻¹ * D t * a ∈ J1g (x := x) (n := n) i →
        IsLocalRing.residue (O x) (t c : O x) = IsLocalRing.residue (O x) (t d : O x) := by
    by_contra hc
    push Not at hc
    exact ha (mono_of_sep hϖ a hc)
  let π : (O x)ˣ →* (IsLocalRing.ResidueField (O x))ˣ := Units.map (IsLocalRing.residue (O x)).toMonoidHom
  let φ : (Fin n → (O x)ˣ) →* (IsLocalRing.ResidueField (O x))ˣ :=
    (π.comp (Pi.evalMonoidHom (fun _ => (O x)ˣ) c)) / (π.comp (Pi.evalMonoidHom (fun _ => (O x)ˣ) d))
  have hsurj : Function.Surjective φ := fun u => by
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (u : IsLocalRing.ResidueField (O x))
    have hu : IsUnit r := (IsLocalRing.residue_ne_zero_iff_isUnit r).1 (hr ▸ u.ne_zero)
    refine ⟨Pi.mulSingle c hu.unit, Units.ext ?_⟩
    simp [φ, π, Pi.mulSingle_eq_of_ne (Ne.symm hcd), hr]
  have hle : MulAction.stabilizer (Fin n → (O x)ˣ) (QuotientGroup.mk a : G x n ⧸ J1g (x := x) (n := n) i) ≤ φ.ker := by
    intro t ht
    have ht' : (QuotientGroup.mk (D t * a) : G x n ⧸ J1g (x := x) (n := n) i) = QuotientGroup.mk a := ht
    rw [eq_comm, QuotientGroup.eq, ← mul_assoc] at ht'
    exact div_eq_one.2 (Units.ext (hall t ht'))
  have h := Subgroup.index_dvd_of_le hle
  rw [MulAction.index_stabilizer, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top] at h
  haveI : Finite (IsLocalRing.ResidueField (O x)) := Nat.finite_of_card_ne_zero (by
    rw [AutomorphyLiftingStatement.card_res]; exact fun h0 => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0))
  rw [Nat.card_units, AutomorphyLiftingStatement.card_res] at h
  exact h

theorem sum_inv_zero {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (hq : (x.q : B) = 1)
    (F : G x n ⧸ J1g (x := x) (n := n) i → B) (hinv : ∀ (t : Fin n → (O x)ˣ) h, F (D t • h) = F h)
    (s : Finset (G x n ⧸ J1g (x := x) (n := n) i)) (hs : ∀ h, h ∈ s → ∀ t : Fin n → (O x)ˣ, D t • h ∈ s)
    (hnm : ∀ a : G x n, (QuotientGroup.mk a : G x n ⧸ J1g (x := x) (n := n) i) ∈ s →
      ¬ ∃ w : G x n, Mono ϖ w ∧ w⁻¹ * a ∈ J1g (x := x) (n := n) i) : ∑ h ∈ s, F h = 0 := by
  letI := MulAction.compHom (G x n ⧸ J1g (x := x) (n := n) i) (D (x := x) (n := n))
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := s.image fun h => MulAction.orbit (Fin n → (O x)ˣ) h) (fun h hh => Finset.mem_image_of_mem _ hh)]
  refine Finset.sum_eq_zero fun o ho => ?_
  obtain ⟨h0, hh0, rfl⟩ := Finset.mem_image.1 ho
  set T := s.filter fun h => MulAction.orbit (Fin n → (O x)ˣ) h = MulAction.orbit (Fin n → (O x)ˣ) h0 with hT
  have hset : (T : Set _) = MulAction.orbit (Fin n → (O x)ˣ) h0 := by
    ext h
    simp only [hT, Finset.coe_filter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨-, e⟩; exact e ▸ MulAction.mem_orbit_self h
    · intro hm
      refine ⟨?_, MulAction.orbit_eq_iff.2 hm⟩
      obtain ⟨t, rfl⟩ := hm
      exact hs h0 hh0 t
  rw [Finset.sum_eq_card_nsmul (b := F h0) fun h hh => by
    obtain ⟨t, rfl⟩ : h ∈ MulAction.orbit (Fin n → (O x)ˣ) h0 := hset ▸ Finset.mem_coe.2 hh
    exact hinv t h0]
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective h0
  obtain ⟨m, hm⟩ := orbit_dvd hϖ a (hnm a hh0)
  rw [← Set.ncard_coe_finset, hset, hm, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub, hq]
  · simp
  · exact Nat.one_le_iff_ne_zero.2 fun h0 => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)

end ArtinGaloisProofs.f44
