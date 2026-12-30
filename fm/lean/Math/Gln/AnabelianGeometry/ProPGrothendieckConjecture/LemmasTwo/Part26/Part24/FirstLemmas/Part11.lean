import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module
variable {p : ℕ} [Fact p.Prime] {T : Type} [AddCommGroup T] [Module ℤ_[p] T]
theorem mem_of_smul_mem_of_saturated₂ {Z : Submodule ℤ_[p] T} (h : ∀ x, (p : ℤ_[p]) • x ∈ Z → x ∈ Z) {a : ℤ_[p]} (a0 : a ≠ 0) {x : T} (m : a • x ∈ Z) : x ∈ Z := by
  obtain ⟨u, n, rfl⟩ : ∃ (u : ℤ_[p]ˣ) (n : ℕ), a = u * (p : ℤ_[p]) ^ n := ⟨_, _, PadicInt.unitCoeff_spec a0⟩
  have k : ∀ (n : ℕ) x, (p : ℤ_[p]) ^ n • x ∈ Z → x ∈ Z := fun n => n.rec (fun x m => by simpa using m) fun n ih x m => ih x (h _ (by rwa [smul_smul, ← pow_succ']))
  have := Z.smul_mem (↑u⁻¹ : ℤ_[p]) m
  rw [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at this
  exact k n x this
theorem finrank_range_add_finrank_ker_padicInt {M N : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N] [Module.Finite ℤ_[p] M] (f : M →ₗ[ℤ_[p]] N) :
    finrank ℤ_[p] f.range + finrank ℤ_[p] f.ker = finrank ℤ_[p] M := by
  rw [← f.quotKerEquivRange.finrank_eq]; exact Submodule.finrank_quotient_add_finrank _
theorem exists_isProj_of_saturated [Module.Finite ℤ_[p] T] {Z : Submodule ℤ_[p] T} (h : ∀ x, (p : ℤ_[p]) • x ∈ Z → x ∈ Z) : ∃ e : End ℤ_[p] T, LinearMap.IsProj Z e := by
  have : Module.IsTorsionFree ℤ_[p] (T ⧸ Z) := .of_smul_eq_zero fun r m => by
    obtain ⟨x, rfl⟩ := Z.mkQ_surjective m
    intro e
    by_cases r0 : r = 0
    · exact .inl r0
    · exact .inr ((Submodule.Quotient.mk_eq_zero Z).2 (mem_of_smul_mem_of_saturated₂ h r0 ((Submodule.Quotient.mk_eq_zero Z).1 (by simpa using e))))
  have := Module.free_of_finite_type_torsion_free' (R := ℤ_[p]) (M := T ⧸ Z)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property Z.mkQ LinearMap.id Z.mkQ_surjective
  have hs' : ∀ q, Z.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  refine ⟨1 - s ∘ₗ Z.mkQ, ⟨fun x => ?_, fun x m => ?_⟩⟩
  · refine (Submodule.Quotient.mk_eq_zero Z).1 ?_
    show Z.mkQ (x - s (Z.mkQ x)) = 0
    rw [map_sub, hs', sub_self]
  · show x - s (Z.mkQ x) = x
    have : Z.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Z).2 m
    rw [this, map_zero, sub_zero]
theorem exists_equivariant_isProj {G : Type} [Group G] [Fintype G] (ρ : G →* End ℤ_[p] T) (hG : ¬ p ∣ Fintype.card G) {Z : Submodule ℤ_[p] T} (st : ∀ g, ∀ x ∈ Z, ρ g x ∈ Z) {e : End ℤ_[p] T} (he : LinearMap.IsProj Z e) :
    ∃ π : End ℤ_[p] T, LinearMap.IsProj Z π ∧ ∀ g, ρ g * π = π * ρ g := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], u * (Fintype.card G : ℤ_[p]) = 1 := by
    have : IsUnit (Fintype.card G : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hG))
    exact ⟨_, this.val_inv_mul⟩
  have inv : ∀ g x, ρ g (ρ g⁻¹ x) = x := fun g x => by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  obtain ⟨S, hS⟩ : ∃ S : End ℤ_[p] T, S = ∑ g, ρ g * e * ρ g⁻¹ := ⟨_, rfl⟩
  have Sa : ∀ x, S x = ∑ g, ρ g (e (ρ g⁻¹ x)) := fun x => by rw [hS, LinearMap.sum_apply]; rfl
  have cm : ∀ h, ρ h * S = S * ρ h := fun h => by
    rw [hS, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, mul_assoc]
    rw [← map_mul ρ h⁻¹ h, inv_mul_cancel, map_one, mul_one]
  refine ⟨u • S, ⟨fun x => Z.smul_mem _ (by rw [Sa]; exact sum_mem fun g _ => st g _ (he.map_mem _)), fun x m => ?_⟩, fun h => by rw [mul_smul_comm, smul_mul_assoc, cm]⟩
  show u • S x = x
  rw [Sa, Finset.sum_congr rfl fun g _ => by rw [he.map_id _ (st g⁻¹ x m), inv], Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, hu, one_smul]
theorem exists_stable_isotropic_isCompl [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T] {G : Type} [Group G] [Fintype G] (ρ : G →* End ℤ_[p] T) (ω : LinearMap.BilinForm ℤ_[p] T) (Z : Submodule ℤ_[p] T) (p2 : p ≠ 2) (hG : ¬ p ∣ Fintype.card G)
    (alt : ω.IsAlt) (bij : Function.Bijective ω) (inv : ∀ γ x y, ω (ρ γ x) (ρ γ y) = ω x y) (sat : ∀ x, (p : ℤ_[p]) • x ∈ Z → x ∈ Z) (st : ∀ g, ∀ x ∈ Z, ρ g x ∈ Z) (iso : ∀ x ∈ Z, ∀ y ∈ Z, ω x y = 0)
    (rk : finrank ℤ_[p] T ≤ 2 * finrank ℤ_[p] Z) : ∃ L, IsCompl Z L ∧ ∀ x ∈ L, (∀ γ, ρ γ x ∈ L) ∧ ∀ y ∈ L, ω x y = 0 := by
  obtain ⟨e, he⟩ := exists_isProj_of_saturated sat
  obtain ⟨π, hπ, cm⟩ := exists_equivariant_isProj ρ hG st he
  have cm' : ∀ g x, ρ g (π x) = π (ρ g x) := fun g x => LinearMap.congr_fun (cm g) x
  have kr : ∀ x, x - π x ∈ π.ker := fun x => by rw [LinearMap.mem_ker, map_sub, hπ.map_id _ (hπ.map_mem x), sub_self]
  have rZ : π.range = Z := le_antisymm (by rintro _ ⟨x, rfl⟩; exact hπ.map_mem x) fun x m => ⟨x, hπ.map_id x m⟩
  have r1 := finrank_range_add_finrank_ker_padicInt π
  rw [rZ] at r1
  let Θ : π.ker →ₗ[ℤ_[p]] (Z →ₗ[ℤ_[p]] ℤ_[p]) := (LinearMap.lcomp ℤ_[p] ℤ_[p] Z.subtype) ∘ₗ ω ∘ₗ π.ker.subtype
  have Θa : ∀ (w : π.ker) (z : Z), Θ w z = ω w z := fun _ _ => rfl
  have sur : Function.Surjective Θ := fun l => by
    obtain ⟨t, ht⟩ := bij.2 (l ∘ₗ π.codRestrict Z hπ.map_mem)
    refine ⟨⟨t - π t, kr t⟩, LinearMap.ext fun z => ?_⟩
    rw [Θa]
    show ω (t - π t) z = _
    rw [map_sub, LinearMap.sub_apply, iso _ (hπ.map_mem t) _ z.2, sub_zero, ht]
    show l ⟨π z, _⟩ = l z
    exact congrArg l (Subtype.ext (hπ.map_id _ z.2))
  have r2 := finrank_range_add_finrank_ker_padicInt Θ
  rw [LinearMap.range_eq_top.2 sur, finrank_top, finrank_linearMap ℤ_[p] ℤ_[p], finrank_self, mul_one] at r2
  have k0 : Θ.ker = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have perp : ∀ x, (∀ z ∈ Z, ω x z = 0) → x ∈ Z := fun x hx => by
    have m : (⟨x - π x, kr x⟩ : π.ker) ∈ Θ.ker := LinearMap.ext fun z => by
      show ω (x - π x) z = 0
      rw [map_sub, LinearMap.sub_apply, hx _ z.2, iso _ (hπ.map_mem x) _ z.2, sub_zero]
    rw [k0, Submodule.mem_bot] at m
    rw [sub_eq_zero.1 (congrArg Subtype.val m)]
    exact hπ.map_mem x
  obtain ⟨φ, hφ⟩ : ∃ φ : End ℤ_[p] T, ∀ x y, ω (φ x) y = ω x (y - π y) :=
    ⟨(LinearEquiv.ofBijective ω bij).symm.toLinearMap ∘ₗ (LinearMap.lcomp ℤ_[p] ℤ_[p] (1 - π)) ∘ₗ ω, fun x y =>
      LinearMap.congr_fun ((LinearEquiv.ofBijective ω bij).apply_symm_apply ((ω x) ∘ₗ (1 - π))) y⟩
  have φZ : ∀ x, φ x ∈ Z := fun x => perp _ fun z m => by rw [hφ, hπ.map_id z m, sub_self, map_zero]
  have gi : ∀ g x, ρ g⁻¹ (ρ g x) = x := fun g x => by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have φg : ∀ g x, φ (ρ g x) = ρ g (φ x) := fun g x => bij.1 (LinearMap.ext fun y => by
    have a1 : ω (ρ g x) (y - π y) = ω x (ρ g⁻¹ y - π (ρ g⁻¹ y)) := by rw [← inv g⁻¹ (ρ g x), gi, map_sub, cm']
    have a2 : ω (ρ g (φ x)) y = ω (φ x) (ρ g⁻¹ y) := by rw [← inv g⁻¹ (ρ g (φ x)), gi]
    rw [hφ, a1, a2, hφ])
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], 2 * c = 1 := by
    have : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 p2))
    obtain ⟨u, hu⟩ := this
    exact ⟨↑u⁻¹, by rw [show (2 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) by norm_num, ← hu, Units.mul_inv]⟩
  refine ⟨π.ker.map (1 - c • φ), ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun t _ => Submodule.mem_sup.2 ⟨π t + c • φ (t - π t), Z.add_mem (hπ.map_mem t) (Z.smul_mem _ (φZ _)),
    _, ⟨t - π t, kr t, rfl⟩, ?_⟩)⟩, ?_⟩
  · rintro _ hx ⟨w, hw, rfl⟩
    have wZ : w ∈ Z := by
      have := Z.add_mem hx (Z.smul_mem c (φZ w))
      simpa using this
    have w0 : w = 0 := (hπ.map_id w wZ).symm.trans hw
    rw [w0, map_zero]
  · show π t + c • φ (t - π t) + ((t - π t) - c • φ (t - π t)) = t
    abel
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun γ => ⟨ρ γ w, by rw [SetLike.mem_coe, LinearMap.mem_ker, ← cm', LinearMap.mem_ker.1 hw, map_zero], ?_⟩, ?_⟩
    · show ρ γ w - c • φ (ρ γ w) = ρ γ (w - c • φ w)
      rw [map_sub, map_smul, φg]
    · rintro _ ⟨w', hw', rfl⟩
      have b1 : ω (φ w) w' = ω w w' := by rw [hφ, LinearMap.mem_ker.1 hw', sub_zero]
      have b2 : ω w (φ w') = ω w w' := by rw [← alt.neg_eq (φ w') w, hφ, LinearMap.mem_ker.1 hw, sub_zero, alt.neg_eq]
      show ω (w - c • φ w) (w' - c • φ w') = 0
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, b1, b2, iso _ (φZ w) _ (φZ w')]
      linear_combination (-(ω w w')) * hc
theorem nodalCurveReduction_holds₆ : StableComplementExists := by
  intro p _ T Γ _ _ _ _ _ ρ ω Z p2 hi alt bij inv hZ rk
  have fi : ρ.ker.FiniteIndex := ⟨fun h => hi (h ▸ dvd_zero p)⟩
  have := Fintype.ofFinite (Γ ⧸ ρ.ker)
  obtain ⟨L, c, h⟩ := exists_stable_isotropic_isCompl (QuotientGroup.lift ρ.ker ρ le_rfl) ω Z p2 (by rwa [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]) alt bij
    (fun q => by obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q; exact inv γ) (fun x => (hZ x).1)
    (fun q x m => by obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q; exact ((hZ x).2 m).1 γ) (fun x m => ((hZ x).2 m).2) rk
  exact ⟨L, c, fun x m => ⟨fun γ => (h x m).1 γ, (h x m).2⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
