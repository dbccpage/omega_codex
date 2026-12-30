import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology Z
variable {p : ℕ} [hp : Fact p.Prime] {L : LimitField p}

theorem exists_pow {v : QPlace} (ne : v.char ≠ p) {M : Subgroup GQ} (le : M ≤ v.I) (χ : M →* ℂ_[p]) (c : Continuous χ) {n} (o : ∀ g, χ g ^ p ^ n = 1)
    {τ g} (h : χ τ = 1) (hg : χ g ≠ 1) (r) : ∃ σ ∈ M, PadicInt.toZModPow r (Qb.kummer p v.char τ - Qb.kummer p v.char (σ ^ p)) = 0 := by
  have : ∀ᶠ g in 𝓝 1, χ g = 1 := by
    filter_upwards [c.tendsto 1 (((Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p])).finite_toSet.diff (t := {1})).isClosed.compl_mem_nhds (by simp))] with g h
    exact by_contra fun ne => h ⟨(Polynomial.mem_nthRootsFinset (pow_pos hp.1.pos _) _).2 (o g), ne⟩
  obtain ⟨U, hU, ker⟩ := (mem_nhds_subtype _ _ _).1 this
  obtain ⟨N, _, hN⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  obtain ⟨e, he, H⟩ := FrobeniusInertiaGalois₂.wild v.isMaximal v.char_prime v.char_mem N
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (Qb.root p v.char r) (FrobeniusInertiaGalois₂.cop_pos v.char_prime he)
  have cop := he.mul_left (((Nat.coprime_primes hp.1 v.char_prime).2 ne.symm).pow_left r)
  have pos := FrobeniusInertiaGalois₂.cop_pos v.char_prime cop
  have := NeZero.of_pos pos
  have pw : z ^ (e * p ^ r) = v.char := by rw [pow_mul, hz, Qb.root_pow]
  have z0 := FrobeniusInertiaGalois₂.root_ne v.char_prime pos pw
  obtain ⟨ψ, eq⟩ : ∃ ψ : M →* rootsOfUnity (e * p ^ r) Qb, ∀ a b, ψ a = ψ b → a.1 z = b.1 z := by
    refine ⟨.mk' (fun g => rootsOfUnity.mkOfPowEq _ (FrobeniusInertiaGalois₂.ratio_pow (g := g.1) v.char_prime pw)) fun a b => rootsOfUnity.coe_injective ?_,
      fun a b h => (div_left_inj' z0).1 (congrArg (·.1.1) h)⟩
    have : a.1 (b.1 z / z) = b.1 z / z := QPlace.apply_root_of_mem_I (le a.2) cop (FrobeniusInertiaGalois₂.ratio_pow (g := b.1) v.char_prime pw)
    change a.1 (b.1 z) / z = a.1 z / z * (b.1 z / z)
    rw [← this, map_div₀, div_mul_div_cancel₀' (by simpa)]
  have fac (a b) (h : ψ a = ψ b) : χ b = χ a := by
    obtain ⟨j, k⟩ := H (z ^ p ^ r) (by rwa [← pow_mul']) (a.1⁻¹ * b) (le (a⁻¹ * b).2) (by
      rw [map_pow, AlgEquiv.mul_apply, ← eq a b h]; exact congrArg (· ^ _) (a.1.symm_apply_apply z))
    rw [← mul_inv_cancel_left a b, map_mul, (pow_eq_one_iff_of_coprime (Nat.coprime_pow_primes n j hp.1 v.char_prime ne.symm)).1
      ⟨o (a⁻¹ * b), (χ.map_pow _ _).symm.trans (ker (hN k))⟩, mul_one]
  obtain ⟨⟨_, σ, rfl⟩, gen⟩ := IsCyclic.exists_monoid_generator (α := ψ.range)
  have gen (g) : ∃ k : ℕ, ψ (σ ^ k) = ψ g := (gen ⟨_, g, rfl⟩).imp fun k h => (ψ.map_pow _ _).trans (congrArg Subtype.val h)
  choose k gen using gen
  obtain ⟨j, e⟩ : p ∣ k τ := hp.1.dvd_iff_not_coprime.2 fun c => hg (by
    rw [fac _ _ (gen _), map_pow] at h ⊢
    rw [(pow_eq_one_iff_of_coprime (c.pow_left n)).1 ⟨o _, h⟩, one_pow])
  refine ⟨σ ^ j, pow_mem σ.2 j, ?_⟩
  rw [map_sub, sub_eq_zero, ← pow_mul', ← e]
  refine ((Qb.toZModPow_kummer v.char_prime.ne_zero).2 ?_).trans (ZMod.natCast_zmod_val _)
  rw [← Qb.kummer_spec, ← hz, map_pow, map_pow, ← eq _ _ (gen τ)]; rfl

variable {v : ℕ → QPlace} (np : Place.ofSeq p v ∉ pPlaces p)
include np

theorem generates {G τ} (hG : IsFieldSeq L.toSubgroup G) (h : (Place.ofSeq p v).IsTau L (ofSeq p τ)) :
    ∀ᶠ m in NatHyperfilter, (v m).char ≠ p → τ m ∈ (v m).I ⊓ G m → ∀ (χ : GQ → ℂ_[p]) n, Z.IsChar ((v m).D ⊓ G m) .univ χ →
      (∀ g ∈ (v m).I ⊓ G m, χ g ^ p ^ n = 1) → χ (τ m) = 1 → ∀ g ∈ (v m).I ⊓ G m, χ g = 1 := by
  refine (NatHyperfilter.em _).resolve_right fun k => ?_
  obtain ⟨r, hr⟩ := not_forall.1 (mt PadicInt.ext_of_toZModPow.1 (h.tame_ne_zero np))
  push Not at k
  obtain ⟨σ, k⟩ := (k.mono (q := fun m => ∃ σ ∈ (v m).I ⊓ G m, Qb.kummer p (v m).char (τ m) - Qb.kummer p (v m).char (σ ^ p) ∈ RingHom.ker (PadicInt.toZModPow r))
    fun m ⟨ne, t, χ, n, c, o, e, g, hg, x⟩ =>
      have le := inf_le_inf_right (G m) (v m).I_le_D
      exists_pow (M := (v m).I ⊓ G m) ne inf_le_left ⟨⟨(χ ·), c.one⟩, fun a b => c.mul _ (le a.2) _ (le b.2)⟩ (c.cont.mono le).restrict
        (fun g => o _ g.2) (τ := ⟨_, t⟩) (g := ⟨g, hg⟩) e x r).choice
  have I := ofSeq_mem_I (p := p) (k.mono fun _ h => h.1.1)
  obtain ⟨a, e⟩ := h.2 _ ⟨I, (hG σ).2 (k.mono fun _ h => h.1.2)⟩
  have := (IsNoetherianRing.isClosed_ideal _).mem_of_tendsto ((tendsto_ultralimit _).sub (tendsto_ultralimit _)) (k.mono fun _ h => h.2)
  rw [← Place.tame_ofSeq, ← Place.tame_ofSeq, ← Pi.pow_def, map_pow, Cheb.tame_pow _ (Cheb.eps_I np I), e, mul_left_comm, ← mul_one_sub] at this
  exact hr (Eq.trans ((Ideal.mul_unit_mem_iff_mem _ (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left PadicInt.p_nonunit))).1 this)
    (RingHom.map_zero _).symm)

variable (L) in
theorem exists_tau : ∃ τ : ℕ → GQ, (∀ m, τ m ∈ (v m).I) ∧ (Place.ofSeq p v).IsTau L (ofSeq p τ) := by
  obtain ⟨τ, h⟩ := Cheb.exists_isTau L (Place.ofSeq p v)
  have ne := norm_ne_zero_iff.2 (h.tame_ne_zero np)
  have I : τ ∈ (Place.ofSeq p v).I := h.1.1
  rw [Place.I_ofSeq] at I
  refine by_contra fun n => limSub_subset (L.isOpen.inter ((IsUltrametricDist.isOpen_sphere 0 ne).preimage (Place.ofSeq p v).continuous_tame)).isClosed_compl
    (fun s hs m => n ⟨s, hs, ⟨ofSeq_mem_I (.of_forall hs), m.1⟩, fun σ k => .trans ?_ (h.2 σ k)⟩) I ⟨h.1.2, by simp⟩
  refine (ValuationRing.dvd_total _ _).elim id fun ⟨u, e⟩ => ?_
  have := mem_sphere_zero_iff_norm.1 m.2
  rw [e, norm_mul, mul_eq_left₀ ne, ← PadicInt.isUnit_iff] at this
  rw [e, this.mul_right_dvd]

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
