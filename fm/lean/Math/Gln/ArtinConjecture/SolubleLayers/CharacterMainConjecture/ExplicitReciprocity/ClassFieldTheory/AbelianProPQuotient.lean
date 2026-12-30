import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
noncomputable section
open Filter Topology Function
open PadicHodge (Qp)
namespace ArtinSoluble.C.Rec.ClassFieldTheory₂
variable {p : ℕ} [hp : Fact p.Prime] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

variable (p H) in
theorem exists_abelian_proP_quotient [TotallyDisconnectedSpace H] : ∃ (𝒢 : Type) (_ : CommGroup 𝒢) (_ : TopologicalSpace 𝒢) (_ : IsTopologicalGroup 𝒢)
    (_ : T2Space 𝒢) (_ : CompactSpace 𝒢) (π : H →ₜ* 𝒢), Surjective π ∧
    ((∃ s : Finset 𝒢, ∀ V : OpenSubgroup 𝒢, (∀ g ∈ s, g ∈ V) → (∀ g : 𝒢, g ^ p ∈ V) → ∀ g, g ∈ V) → IsFiniteZpModule p 𝒢) ∧
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (η : H →ₜ* G), (∀ g : G, (∀ V : OpenSubgroup G, g ∈ V) → g = 1) →
      (∀ (V : OpenSubgroup G) h, ∃ n, η h ^ p ^ n ∈ V) → ∃ χ : 𝒢 →ₜ* G, χ.comp π = η := by
  let I := {V : OpenNormalSubgroup H // (∀ a b : H ⧸ V.toSubgroup, a * b = b * a) ∧ IsPGroup p (H ⧸ V.toSubgroup)}
  let _ (V : I) : CommGroup (H ⧸ V.1.toSubgroup) := { mul_comm := V.2.1 }
  let f : H →* ∀ V : I, H ⧸ V.1.toSubgroup := .mk' (fun h _ => h) fun _ _ => rfl
  obtain ⟨𝒢, _, _, _, _, _, π, s, t, k⟩ : ∃ (𝒢 : Type) (_ : CommGroup 𝒢) (_ : TopologicalSpace 𝒢) (_ : IsTopologicalGroup 𝒢)
      (_ : T2Space 𝒢) (_ : TotallyDisconnectedSpace 𝒢) (π : H →ₜ* 𝒢), Surjective π ∧
      (∀ g : 𝒢, Tendsto (fun n => g ^ p ^ n) atTop (𝓝 1)) ∧ ∀ h, π h = 1 → ∀ V : I, h ∈ V.1 := by
    refine ⟨f.range, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨f.rangeRestrict, continuous_induced_rng.2 (continuous_pi fun V => QuotientGroup.continuous_mk)⟩, f.rangeRestrict_surjective,
      fun g => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun V => ?_), fun h e V => (QuotientGroup.eq_one_iff h).1 (congrArg (·.1 V) e)⟩
    obtain ⟨n, e⟩ := V.2.2 (g.1 V)
    refine tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp [pow_add, pow_mul, e]
  have := s.compactSpace (map_continuous π)
  refine ⟨𝒢, _, _, ‹_›, ‹_›, ‹_›, π, s, fun ⟨S, hS⟩ => ⟨hp.out, ‹_›, ‹_›, ‹_›, fun V g => ((t g).eventually V.mem_nhds_one).exists, S, fun g => ?_⟩,
    fun G _ _ η sep pw => ?_⟩
  · refine mem_closure_iff.2 fun o ho m => ?_
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (ho.preimage (continuous_const_mul g)) (by simpa)
    let V := Subgroup.closure ↑S ⊔ N.toSubgroup
    have oV : IsOpen (V : Set 𝒢) := Subgroup.isOpen_mono le_sup_right N.isOpen
    have := V.quotient_finite_of_isOpen oV
    have le : V ≤ (powMonoidHom p).range.comap (QuotientGroup.mk' V) := QuotientGroup.le_comap_mk' _ _
    have inj : Injective fun x : 𝒢 ⧸ V => x ^ p := Finite.injective_iff_surjective.2 (QuotientGroup.mk_surjective.forall.2
      (hS ⟨_, Subgroup.isOpen_mono le oV⟩ (fun g h => le (Subgroup.mem_sup_left (Subgroup.subset_closure h))) fun g => ⟨g, rfl⟩))
    obtain ⟨n, hn⟩ := ((t g).eventually (oV.mem_nhds V.one_mem)).exists
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 ((QuotientGroup.eq_one_iff (N := V) g).1 (inj.iterate n (by
      simpa using (QuotientGroup.eq_one_iff (N := V) _).2 hn)))
    exact ⟨a, by simpa using hN (N.inv_mem hb), ha⟩
  let χ := π.toMonoidHom.liftOfSurjective s ⟨η.toMonoidHom, fun h e => sep _ fun V => k h e
    ⟨⟨V.comap η.toMonoidHom η.continuous, Subgroup.normal_comap (H := V.toSubgroup) _⟩, QuotientGroup.mk_surjective.forall₂.2 fun a b =>
      QuotientGroup.eq.2 (show η ((a * b)⁻¹ * (b * a)) ∈ V by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (η a), inv_mul_cancel]; exact one_mem _),
      QuotientGroup.mk_surjective.forall.2 fun a => (pw V a).imp fun n h => (QuotientGroup.eq_one_iff (N := V.toSubgroup.comap η.toMonoidHom) (a ^ p ^ n)).2 (show η _ ∈ V by rwa [map_pow])⟩⟩
  have e (h : H) : χ (π h) = η h := π.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ h
  exact ⟨⟨χ, ((map_continuous π).isClosedMap.isQuotientMap (map_continuous π) s).continuous_iff.2 ((map_continuous η).congr fun h => (e h).symm)⟩,
    ContinuousMonoidHom.ext e⟩

omit [IsTopologicalGroup H] in
theorem exists_onto (l : H → ℚ_[p]) (c : Continuous l) (mul : ∀ a b, l (a * b) = l a + l b) {h : H} (h0 : l h ≠ 0) :
    ∃ (γ : H) (π : H →ₜ* Multiplicative ℤ_[p]), π γ = .ofAdd 1 ∧ ∀ g, l g = 0 → π g = 1 := by
  obtain ⟨γ, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  have pos : 0 < ‖l γ‖ := (norm_pos_iff.2 h0).trans_le (m trivial)
  let f (g : H) : ℤ_[p] := ⟨l g / l γ, by rw [norm_div, div_le_one pos]; exact m trivial⟩
  exact ⟨γ, ⟨.mk' (fun g => .ofAdd (f g)) fun a b => Subtype.ext ((congrArg (· / l γ) (mul a b)).trans (add_div _ _ _)),
    (c.div_const _).subtype_mk _⟩, Subtype.ext (div_self (norm_pos_iff.1 pos)), fun g e => Subtype.ext (div_eq_zero_iff.2 (.inl e))⟩

theorem norm_of_near {x : Qp p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)

variable (p) in
def near (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : OpenSubgroup (Qp p)ˣ where
  carrier := {u | ‖(u : Qp p) - 1‖ < r}
  one_mem' := by simpa
  mul_mem' {a b} x y := by
    change ‖a.1 * b.1 - 1‖ < r
    rw [show a.1 * b.1 - 1 = a.1 * (b.1 - 1) + (a.1 - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, norm_of_near (lt_of_lt_of_le x h1), one_mul]) x)
  inv_mem' {a} x := by
    rwa [Set.mem_setOf_eq, ← one_mul ‖_‖, ← norm_of_near (lt_of_lt_of_le x h1), ← norm_mul, mul_sub_one, a.mul_inv, norm_sub_rev]
  isOpen' := isOpen_lt (by fun_prop) continuous_const

variable (p) in
abbrev principalUnits₃ : OpenSubgroup (Qp p)ˣ := near p 1 one_pos le_rfl

theorem norm_le_of_near {u : (Qp p)ˣ} {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (h : ∀ r (h : c < r) h1, u ∈ near p r (h0.trans_lt h) h1) : ‖u.1 - 1‖ ≤ c :=
  le_of_forall_gt fun r hr => lt_of_lt_of_le (h (min r 1) (lt_min hr h1) (min_le_right _ _)) (min_le_left _ _)

theorem sep_units (u : (Qp p)ˣ) (h : ∀ V : OpenSubgroup (Qp p)ˣ, u ∈ V) : u = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (norm_le_of_near le_rfl one_pos fun _ _ _ => h _)))

theorem exists_pow_mem {u : (Qp p)ˣ} (h : u ∈ principalUnits₃ p) (V : OpenSubgroup (Qp p)ˣ) : ∃ n, u ^ p ^ n ∈ V := by
  obtain ⟨χ, e⟩ := P.exists_chars_eq (fun _ : Unit => u.1) fun _ => h
  have : Tendsto (fun n : ℕ => p ^ n • (Pi.single () 1 : Unit → ℤ_[p])) atTop (𝓝 0) := tendsto_pi_nhds.2 fun _ => by
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)
  simpa [← Units.ext (e ()), -nsmul_eq_mul, ofAdd_nsmul] using
    (((((map_continuous χ).comp continuous_ofAdd).tendsto' 0 1 (map_one χ)).comp this).eventually_mem V.mem_nhds_one).exists

theorem exists_root {u : (Qp p)ˣ} (h : u ∈ principalUnits₃ p) {n : ℕ} (hn : n ≠ 0) : ∃ x ∈ principalUnits₃ p, x ^ n = u := by
  by_contra! H
  have := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C u.1 hn) 1
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow] at this
  refine not_le_of_gt (a := ‖u.1 - 1‖) h ?_
  rw [norm_sub_rev, this]
  refine Multiset.prod_induction (1 ≤ ‖·‖) _ (fun a b x y => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le x y) norm_one.ge
    (Multiset.forall_mem_map_iff.2 fun x hx => not_lt.1 fun l => ?_)
  have e : x ^ n = u := (Polynomial.mem_nthRoots hn.bot_lt).1 hx
  exact H (.mk0 x (ne_zero_pow hn (e ▸ u.ne_zero))) ((norm_sub_rev _ _).trans_lt l) (Units.ext e)

variable (p) in
theorem exists_retract : ∃ r : (Qp p)ˣ →ₜ* (Qp p)ˣ, (∀ u, r u ∈ principalUnits₃ p) ∧ ∀ u ∈ principalUnits₃ p, r u = u := by
  let _ : DivisibleBy (Additive (principalUnits₃ p).toSubgroup) ℕ := divisibleByOfSMulRightSurj _ _ fun hn u =>
    let ⟨x, hx, e⟩ := exists_root u.toMul.2 hn; ⟨.ofMul ⟨x, hx⟩, Subtype.ext e⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive (principalUnits₃ p).toSubgroup)
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive (principalUnits₃ p).toSubgroup)).extension_property_addMonoidHom
    (principalUnits₃ p).toSubgroup.subtype.toAdditive Subtype.val_injective (.id _)
  let r := (principalUnits₃ p).toSubgroup.subtype.comp (MonoidHom.toAdditive.symm f)
  have e : ∀ u ∈ principalUnits₃ p, r u = u := fun u hu => congrArg (fun f => (f (.ofMul ⟨u, hu⟩)).toMul.1) hf
  exact ⟨⟨r, continuous_of_continuousAt_one r (continuousAt_id.congr_of_eventuallyEq (eventually_of_mem (principalUnits₃ p).mem_nhds_one e))⟩,
    fun u => (MonoidHom.toAdditive.symm f u).2, e⟩

end ArtinSoluble.C.Rec.ClassFieldTheory₂
