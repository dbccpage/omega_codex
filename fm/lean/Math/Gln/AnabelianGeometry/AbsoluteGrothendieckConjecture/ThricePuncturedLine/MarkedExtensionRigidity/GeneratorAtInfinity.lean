import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GaloisActionOnGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkAtInfinityStatements

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi Eps Geo Ine IsPlaceOverPoint ClosedCyclicSubgroup₂)
open AbsoluteGrothendieck.GenusZeroProLGluing

theorem conj_generatorAtInfinity_eq_cyclotomic_pow (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [NumberField k] {Ω : Type} [Field Ω] [Algebra k Ω]
    [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {ι : Kb k →+* Ω}
    {ε : ℕ+ → Kb k} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {π : (Ω ≃ₐ[RatFunc k] Ω) →* E} (hε : Eps ε) (ho : IsEmbeddingOverBase k ι)
    (hc : Continuous pr) (hP : ProP l pr.ker) (hπc : Continuous π)
    (hM : ∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) (hπ : Function.Surjective π)
    {ν : Ω ≃ₐ[RatFunc k] Ω} (hI : CanI k (fun M : ℕ+ => ι (ε M)) ν) {z : pr.ker} (hz : (z : E) = π ν) (e : E) :
    ∃ g : pr.ker, IsPadicPower₂ l z (chi l k (pr e) : ℤ_[l]) (g * MulAut.conjNormal e z * g⁻¹) := by
  have := co_cpt hc
  have := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.isAlgClosed_of_isAlgClosure_ratFunc k Ω
  have := IsAlgClosure.isAlgebraic (R := RatFunc k) (K := Ω)
  obtain ⟨τ, rfl⟩ := hπ e
  obtain ⟨O, hK, hX, hν, hr⟩ := hI
  obtain ⟨δ, d1, d2⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.decomposition_surjective_at_infinity k Ω O τ ⟨hK, hX⟩
  have hζ : ∀ M : ℕ+, IsPrimitiveRoot (ι (ε M)) (M : ℕ) := fun M => (hε.1 M).map_of_injective ι.injective
  have hδ : pr (π δ) = pr (π τ) := proj_eq_of_embedding_eq hM fun s => by rw [hM, d2 _ (co_alg ho s)]
  have hinv : ∀ w : Ω, δ (δ⁻¹ w) = w := fun w => δ.apply_symm_apply w
  have hμ : Ine k O (δ * ν * δ⁻¹) := ⟨conj_mem_geo hν.1 δ, fun w => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← d1, ← hν.2, d1 (δ⁻¹ w), hinv]⟩
  have hcy := (AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.canonical_generator_generates_inertia_at_infinity k Ω O ν _ ⟨hK, hX⟩ hν hζ hr _).1 hμ
  have hu : π δ * (π τ)⁻¹ ∈ pr.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hδ, mul_inv_cancel]
  refine ⟨⟨_, hu⟩, pw_chi_of_forall_open_normal l hP fun N hN hNo => ?_⟩
  have : Finite (E ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  let M : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions.gr_chi (pr (π τ)) M
  refine ⟨a, ha, ?_⟩
  obtain ⟨r, hrM⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc k) Ω RatFunc.X)⁻¹ M.pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow M.ne_zero] at hrM
    exact hX ((inv_eq_zero.1 hrM.symm) ▸ O.zero_mem)
  have h1 : (δ * ν * δ⁻¹) r = ι (ε M) ^ a * r := by
    have h2 : (δ⁻¹ r) ^ (M : ℕ) = (algebraMap (RatFunc k) Ω RatFunc.X)⁻¹ := by
      rw [← map_pow, hrM, map_inv₀, AlgEquiv.commutes]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr M _ h2, map_mul, hinv, ← hM, hδ, ha _ (hε.1 M).pow_eq_one,
      map_pow]
  have hopen : IsOpen {γ : Ω ≃ₐ[RatFunc k] Ω | π (δ * ν * δ⁻¹) * (π γ)⁻¹ ∈ N ∧ γ r = (δ * ν * δ⁻¹) r} :=
    (hNo.preimage (continuous_const.mul hπc.inv)).inter ((AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_ev_lc r).isOpen_fiber _)
  have hcl : δ * ν * δ⁻¹ ∈ closure (Subgroup.zpowers ν : Set (Ω ≃ₐ[RatFunc k] Ω)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hcy
  obtain ⟨γ, ⟨h3, h4⟩, hγ⟩ := mem_closure_iff.1 hcl _ hopen ⟨by rw [mul_inv_cancel]; exact N.one_mem, rfl⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
  have hζ0 : ι (ε M) ≠ 0 := (hζ M).ne_zero M.ne_zero
  rw [zpow_apply_eq_zpow_mul hζ0 (hν.1 _ (co_alg ho _)) (hr M r hrM), h1] at h4
  have h5 : ι (ε M) ^ (m - a) = 1 := by
    rw [zpow_sub₀ hζ0, mul_right_cancel₀ hr0 h4, zpow_natCast, div_self (pow_ne_zero _ hζ0)]
  obtain ⟨s, hs'⟩ := ((hζ M).zpow_eq_one_iff_dvd _).1 h5
  have h6 : π ν ^ (m - a) ∈ N := by
    rw [hs', zpow_mul, zpow_natCast]
    exact N.zpow_mem (Subgroup.pow_index_mem N _) s
  convert N.mul_mem h3 h6 using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, map_mul, map_inv, map_zpow]
  rw [hz]
  group

theorem exists_compatible_rootsOfUnity (k : Type) [Field k] [CharZero k] : ∃ ε : ℕ+ → Kb k, Eps ε := by
  have step : ∀ (n : ℕ) (a : {a : Kb k // IsPrimitiveRoot a (n + 1).factorial}),
      ∃ b : {a : Kb k // IsPrimitiveRoot a (n + 2).factorial}, b.1 ^ (n + 2) = a.1 := fun n a => by
    have : NeZero (n + 2).factorial := ⟨(Nat.factorial_pos _).ne'⟩
    have : NeZero (n + 1).factorial := ⟨(Nat.factorial_pos _).ne'⟩
    obtain ⟨c, hc⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb k) (n + 2).factorial
    have h1 : IsPrimitiveRoot (c ^ (n + 2)) (n + 1).factorial :=
      hc.pow (Nat.factorial_pos _) (Nat.factorial_succ (n + 1))
    obtain ⟨i, -, hi, e⟩ := (h1.isPrimitiveRoot_iff).1 a.2
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (n := (n + 1).factorial) (m := (n + 2).factorial)
      (Nat.factorial_dvd_factorial (by omega)) (ZMod.unitOfCoprime i hi)
    refine ⟨⟨c ^ (u : ZMod (n + 2).factorial).val, hc.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)⟩, ?_⟩
    have h2 : (((u : ZMod (n + 2).factorial).val : ℕ) : ZMod (n + 1).factorial) = (i : ℕ) := by
      have := congrArg Units.val hu
      simpa [ZMod.unitsMap_def] using this
    show (c ^ _) ^ _ = _
    rw [← e, pow_right_comm, ← pow_mod_orderOf, ← pow_mod_orderOf _ i, ← h1.eq_orderOf,
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2]
  choose nx hnx using step
  let η : ∀ n : ℕ, {a : Kb k // IsPrimitiveRoot a (n + 1).factorial} := fun n =>
    Nat.rec ⟨1, by simp⟩ (fun n a => nx n a) n
  have hη : ∀ n j : ℕ, ∀ c : ℕ, (n + j + 1).factorial = (n + 1).factorial * c → (η (n + j)).1 ^ c = (η n).1 := by
    intro n j
    induction j with
    | zero =>
      intro c hc
      have : c = 1 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n + 1)) (by rw [mul_one]; exact hc.symm)
      rw [this, pow_one]; rfl
    | succ j ih =>
      intro c hc
      obtain ⟨d, hd⟩ : (n + 1).factorial ∣ (n + j + 1).factorial := Nat.factorial_dvd_factorial (by omega)
      have : c = (n + j + 2) * d := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n + 1)) (by
        rw [← hc, ← add_assoc, Nat.factorial_succ (n + j + 1), hd]; ring)
      rw [this, pow_mul, ← ih d hd]
      exact congrArg (· ^ d) (hnx (n + j) (η (n + j)))
  have hd : ∀ M : ℕ+, (M : ℕ) ∣ ((M : ℕ) + 1).factorial := fun M => Nat.dvd_factorial M.pos (by omega)
  refine ⟨fun M => (η M).1 ^ (((M : ℕ) + 1).factorial / M), fun M => (η M).2.pow (Nat.factorial_pos _)
    (Nat.div_mul_cancel (hd M)).symm, fun M N => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ((M * N : ℕ+) : ℕ) = M + j :=
    Nat.exists_eq_add_of_le (by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_right _ N.pos)
  obtain ⟨c, hc⟩ : ((M : ℕ) + 1).factorial ∣ (M + j + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h1 := Nat.div_mul_cancel (hd (M * N))
  have h2 := Nat.div_mul_cancel (hd M)
  show ((η ((M * N : ℕ+) : ℕ)).1 ^ _) ^ _ = (η M).1 ^ _
  rw [← hη M j c hc, ← pow_mul, ← pow_mul, ← hj]
  congr 1
  refine Nat.eq_of_mul_eq_mul_right M.pos ?_
  rw [mul_assoc c, h2, mul_comm c, ← hc, ← hj, mul_assoc, mul_comm (N : ℕ), ← PNat.mul_coe, h1]

end AbsoluteGrothendieck.ThricePuncturedLine
