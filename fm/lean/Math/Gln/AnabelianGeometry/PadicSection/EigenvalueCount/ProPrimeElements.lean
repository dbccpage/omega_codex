import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Statements
import Gln.AnabelianGeometry.PadicSection.Basic.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open SectionsAndComplements.FunctionField₂ Filter Topology Curve
open scoped Pointwise IntermediateField Nat

namespace ProElements

section Group
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {l : ℕ} {δ : G}

theorem isProElement_conj (h : IsProElement l δ) (g : G) : IsProElement l (g * δ * g⁻¹) := by
  simpa [IsProElement] using (Tendsto.const_mul g h).mul_const g⁻¹

theorem exists_conj_mem (hl : l.Prime) (h : IsProElement l δ) {H : Subgroup G}
    (hH : IsOpen (H : Set G)) (hi : ¬ l ∣ H.index) : ∃ g, g⁻¹ * δ * g ∈ H := by
  have := Fact.mk hl
  have := H.fintypeOfIndexNeZero fun h => hi (h ▸ dvd_zero l)
  have fixed (σ g : G) : σ • (g : G ⧸ H) = g ↔ g⁻¹ * σ * g ∈ H := by
    rw [eq_comm, mul_assoc]
    exact QuotientGroup.eq
  have small : ∀ᶠ n : ℕ in atTop, ∀ c : G ⧸ H, δ ^ l ^ n • c = c := by
    refine eventually_all.2 fun c => QuotientGroup.induction_on c fun g => ?_
    filter_upwards [Tendsto.eventually_mem (isProElement_conj h g⁻¹) (hH.mem_nhds H.one_mem)] with n hn
    rwa [conj_pow, inv_inv, SetLike.mem_coe, ← fixed] at hn
  obtain ⟨n, hn⟩ := small.exists
  obtain ⟨⟨g⟩, hg⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := l) (n := n)
    (σ := MulAction.toPermHom G (G ⧸ H) δ) (by rwa [← Nat.card_eq_fintype_card])
    (by rw [← map_pow]; exact Equiv.ext hn)
  exact ⟨g, (fixed δ g).1 hg⟩

end Group

variable {p l : ℕ} [Fact p.Prime] {X : Curve p} {γ δ : X.Galois}

theorem eventually_apply_eq (δ : X.Galois) (x : X.Ω) : ∀ᶠ γ in 𝓝 δ, γ x = δ x := by
  filter_upwards [((stabilizer_isOpen_of_isIntegral x).preimage (continuous_const_mul δ⁻¹)).mem_nhds
    (x := δ) (by simp)] with γ h
  exact δ.symm_apply_eq.1 h

theorem finite_orbit (x : X.Ω) : (Set.range fun σ : X.Galois => σ x).Finite := by
  refine ((minpoly X.F x).rootSet_finite X.Ω).subset (Set.range_subset_iff.2 fun σ => ?_)
  exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),
    minpoly.aeval_algHom X.F σ.toAlgHom x⟩

theorem pow_apply_congr {x : X.Ω} (h : ∀ σ : X.Galois, γ (σ x) = δ (σ x)) (m : ℕ) :
    (γ ^ m) x = (δ ^ m) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, h]

theorem pow_sameOnConstants (h : SameOnConstants X γ δ) (m : ℕ) :
    SameOnConstants X (γ ^ m) (δ ^ m) :=
  fun _ ha => pow_apply_congr (fun σ => h _ ((isAlgebraic_apply_iff σ).2 ha)) m

theorem eventually_pow_apply_eq (δ : X.Galois) (x : X.Ω) :
    ∀ᶠ γ in 𝓝 δ, ∀ m : ℕ, (γ ^ m) x = (δ ^ m) x := by
  filter_upwards [(finite_orbit x).eventually_all.2 fun y _ => eventually_apply_eq δ y] with γ h
  exact pow_apply_congr fun σ => h _ ⟨σ, rfl⟩

theorem pow_apply_eq_of_dvd {x : X.Ω} {m n : ℕ} (h : (γ ^ m) x = x) (hn : m ∣ n) : (γ ^ n) x = x :=
  (MulAction.pow_smul_eq_iff_period_dvd (m := γ) (a := x)).2
    ((MulAction.pow_smul_eq_iff_period_dvd.1 h).trans hn)

theorem exists_pow_apply_eq (γ : X.Galois) (x : X.Ω) : ∃ m, 0 < m ∧ (γ ^ m) x = x := by
  obtain ⟨i, j, hij, h⟩ := (finite_orbit x).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (γ ^ n) x) fun n => by exact ⟨γ ^ n, rfl⟩
  refine ⟨j - i, by omega, (γ ^ i).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, h]

theorem isProElement_iff : IsProElement l γ ↔ ∀ x, ∃ n : ℕ, (γ ^ l ^ n) x = x := by
  refine ⟨fun h x => (Tendsto.eventually h (eventually_apply_eq 1 x)).exists, fun h U hU => ?_⟩
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff X.F X.Ω U).1 hU
  obtain ⟨T, rfl⟩ : E.FG := IntermediateField.essFiniteType_iff.1 inferInstance
  choose n hn using h
  exact mem_atTop_sets.2 ⟨T.sup n, fun m hm => hEU <| mem_fixingSubgroup_adjoin.2 fun x hx =>
    pow_apply_eq_of_dvd (hn x) (pow_dvd_pow l ((Finset.le_sup hx).trans hm))⟩

theorem exists_proPart (hl : l.Prime) (γ : X.Galois) : ∃ δ : X.Galois, IsProElement l δ ∧
    (∀ x, ∃ m : ℕ, δ x = (γ ^ m) x) ∧ ∀ x (n : ℕ), (γ ^ l ^ n) x = x → δ x = γ x := by
  have exponent (n : ℕ) : ∃ e a : ℕ, e ≡ 1 [MOD l ^ n] ∧ n ! ∣ e * l ^ a := by
    obtain ⟨a, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero l hl.ne_one
    obtain ⟨e, h₁, h₀⟩ := Nat.chineseRemainder ((hl.coprime_iff_not_dvd.2 hm).pow_left n) 1 0
    exact ⟨e, a, h₁, by rw [h, mul_comm]; exact mul_dvd_mul_right (Nat.modEq_zero_iff_dvd.1 h₀) _⟩
  choose e a he ha using exponent
  obtain ⟨δ, hδ⟩ : ∃ δ, MapClusterPt δ atTop fun n => γ ^ e n := exists_clusterPt_of_compactSpace _
  refine ⟨δ, isProElement_iff.2 fun x => ?_, fun x => ?_, fun x m hm => ?_⟩
  · obtain ⟨m, h0, hm⟩ := exists_pow_apply_eq γ x
    obtain ⟨n, hn, h⟩ := frequently_atTop.1 (hδ.frequently (eventually_pow_apply_eq δ x)) m
    refine ⟨a n, ?_⟩
    rw [← h, ← pow_mul, pow_apply_eq_of_dvd hm ((Nat.dvd_factorial h0 hn).trans (ha n))]
  · obtain ⟨n, h⟩ := (hδ.frequently (eventually_apply_eq δ x)).exists
    exact ⟨e n, h.symm⟩
  · obtain ⟨n, hn, h⟩ := frequently_atTop.1 (hδ.frequently (eventually_apply_eq δ x)) m
    have hmod : e n % MulAction.period γ x = 1 % MulAction.period γ x :=
      (he n).of_dvd ((MulAction.pow_smul_eq_iff_period_dvd.1 hm).trans (pow_dvd_pow l hn))
    rw [← h, ← AlgEquiv.smul_def, ← MulAction.pow_mod_period_smul, hmod,
      MulAction.pow_mod_period_smul, pow_one, AlgEquiv.smul_def]

theorem exists_noninertial (h : HasFrobenius X) (hl : l.Prime) (hlp : l ≠ p) :
    ∃ δ : X.Galois, IsProElement l δ ∧ ∀ n : ℕ, X.IsNoninertial (δ ^ l ^ n) := by
  obtain ⟨σ, f, hf, hσ⟩ := h
  have hp : p.Prime := Fact.out
  obtain ⟨δ, hδ, -, hδσ⟩ := exists_proPart hl (σ ^ (l - 1))
  refine ⟨δ, hδ, fun n => ?_⟩
  set q := (p ^ f) ^ ((l - 1) * l ^ n)
  have hq : 1 < q := Nat.one_lt_pow
    (Nat.mul_pos (Nat.sub_pos_of_lt hl.one_lt) (pow_pos hl.pos n)).ne' (Nat.one_lt_pow hf.ne' hp.one_lt)
  have hlt : q < l ^ (q + 1) := q.lt_succ_self.trans (Nat.lt_pow_self hl.one_lt)
  have coprime : p.Coprime (l ^ (q + 1)) := ((Nat.coprime_primes hp hl).2 hlp.symm).pow_right _
  have hdvd := hp.coprime_iff_not_dvd.1 coprime
  have power {ζ : X.Ω} (hζ : ζ ^ l ^ (q + 1) = 1) (m : ℕ) : (σ ^ m) ζ = ζ ^ (p ^ f) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hσ _ ζ hdvd hζ, map_pow, ih, ← pow_mul, pow_succ]
  have same {ζ : X.Ω} (hζ : ζ ^ l ^ (q + 1) = 1) : δ ζ = (σ ^ (l - 1)) ζ := by
    refine hδσ ζ q ?_
    rw [← pow_mul', ← Nat.totient_prime_pow_succ hl, power hζ,
      pow_eq_pow_of_modEq (Nat.ModEq.pow_totient (coprime.pow_left f)) hζ, pow_one]
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω (l ^ (q + 1))
  refine ⟨_, ζ, hdvd, hζ.pow_eq_one, fun h => hq.ne' (hζ.pow_inj hlt (hq.trans hlt) ?_)⟩
  rw [pow_apply_congr fun τ => same (by rw [← map_pow, hζ.pow_eq_one, map_one]), ← pow_mul,
    power hζ.pow_eq_one] at h
  rwa [pow_one]

end ProElements

open ProElements
variable {p : ℕ} [Fact p.Prime] (X : Curve p)

theorem liftsProElements : LiftsProElements X := by
  intro l Z v hl hv δ hδZ hδ
  obtain ⟨σ, hσZ, hσ⟩ := exists_fixing_eqOn_constants (mem_fixingSubgroup_inf_geometric.1 hδZ)
  obtain ⟨τ, hτZ, hτv, hτ⟩ := isGaloisFixed_iff.1 hv σ hσZ
  have same : SameOnConstants X τ δ := fun a ha => (hτ a ha).trans (hσ a ha)
  obtain ⟨γ, hγ, power, hγτ⟩ := exists_proPart hl τ
  choose m hm using power
  refine ⟨γ, fun x => (hm x).trans (pow_mem hτZ _ x), hγ, fun a ha => ?_,
    smul_eq_iff_forall.2 fun x => ?_⟩
  · obtain ⟨n, hn⟩ := isProElement_iff.1 hδ a
    exact (hγτ a n ((pow_sameOnConstants same _ a ha).trans hn)).trans (same a ha)
  · rw [hm]
    exact smul_eq_iff_forall.1 ((MulAction.stabilizer X.Galois v).pow_mem hτv _) x

variable {X} in
theorem ProElements.exists_fixing_place {l : ℕ} {Y : X.Cover} {δ : X.Galois} (hl : l.Prime)
    (hY : Y ⊓ X.geometric = ⊥) (hi : X.IndexPrimeTo l Y) (hδ : IsProElement l δ) :
    ∃ γ ∈ Y.fixingSubgroup, IsProElement l γ ∧ SameOnConstants X γ δ ∧
      ∃ η : ValuationSubring X.Ω, IsPlace X.k η ∧ γ • η = η := by
  obtain ⟨K, hK, hd, z, hz⟩ := hi
  have : FiniteDimensional X.F K :=
    .of_finrank_pos (Nat.pos_of_ne_zero fun h => hd (h ▸ dvd_zero l))
  obtain ⟨g, hg⟩ := exists_conj_mem hl hδ K.fixingSubgroup_isOpen
    (by rwa [← IntermediateField.finrank_eq_fixingSubgroup_index])
  obtain ⟨s, hsY, hs⟩ := exists_fixing_eqOn_constants (Z := Y) (σ := g)
    (mem_fixingSubgroup_inf_geometric.1 (by simp [hY]))
  obtain ⟨γ, hγY, hγ, same, hγz⟩ := liftsProElements X l _ z hl hz.isGaloisFixed _
    (by rwa [sup_inf_normal hK, hY, bot_sup_eq, inv_inv]) (isProElement_conj hδ g⁻¹)
  refine ⟨s * γ * s⁻¹, mul_mem (mul_mem hsY (mem_fixingSubgroup_sup.1 hγY).1) (inv_mem hsY),
    isProElement_conj hγ s, restrictConstants_eq_iff.1 ?_, s • z, (isPlace_smul_iff s).2 hz.isPlace, ?_⟩
  · simp only [map_mul, map_inv, restrictConstants_eq_iff.2 hs, restrictConstants_eq_iff.2 same]
    group
  · rw [mul_smul, inv_smul_smul, mul_smul, hγz]

theorem approximatesByPoints (h : HasFrobenius X) : ApproximatesByPoints X := by
  intro l S hl hlp hS hi
  obtain ⟨δ₀, hδ₀, noninertial⟩ := exists_noninertial h hl hlp
  let A := {γ | IsProElement l γ ∧ SameOnConstants X γ δ₀ ∧
    ∃ η : ValuationSubring X.Ω, IsPlace X.k η ∧ γ • η = η}
  obtain ⟨δ, hδA, hδS⟩ : (closure A ∩ ⋂ x : S, MulAction.stabilizer X.Galois x.1).Nonempty := by
    refine isClosed_closure.isCompact.inter_iInter_nonempty _
      (fun x => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral _)) fun T => ?_
    have hT : IntermediateField.adjoin X.F (Subtype.val '' (T : Set S)) ≤ S :=
      IntermediateField.adjoin_le_iff.2 (Subtype.coe_image_subset _ _)
    have connected := eq_bot_mono (inf_le_inf_right X.geometric hT) hS.inf
    obtain ⟨γ, hγT, hγ⟩ := exists_fixing_place hl connected (hi _ hT
      (IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x)) hδ₀
    exact ⟨γ, subset_closure hγ,
      Set.mem_iInter₂.2 fun x hx => mem_fixingSubgroup_adjoin.1 hγT x ⟨x, hx, rfl⟩⟩
  have near := mem_closure_iff_frequently.1 hδA
  have same : SameOnConstants X δ δ₀ := fun a ha => by
    obtain ⟨γ, hγ, h⟩ := (near.and_eventually (eventually_apply_eq δ a)).exists
    exact h.symm.trans (hγ.2.1 a ha)
  refine ⟨δ, Set.mem_iInter.1 hδS, isProElement_iff.2 fun x => ?_, fun n => ?_, closure_mono ?_ hδA⟩
  · obtain ⟨γ, hγ, h⟩ := (near.and_eventually (eventually_pow_apply_eq δ x)).exists
    simpa only [h] using isProElement_iff.1 hγ.1 x
  · obtain ⟨m, ζ, hm, hζ, h⟩ := noninertial n
    refine ⟨m, ζ, hm, hζ, ?_⟩
    rwa [pow_sameOnConstants same _ ζ (isAlgebraic_of_pow_eq_one (by rintro rfl; simp at hm) hζ)]
  · exact fun γ hγ => ⟨hγ.1, fun a ha => (hγ.2.1 a ha).trans (same a ha).symm, hγ.2.2⟩

end MainClauses.AnabelianReciprocity.PadicSection.Count
