import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem eq_of_comp_eq_of_isExt0 {V : SmallScheme₂} {jV : V ⟶ X} [IsOpenImmersion jV] {K : D Λ V} {L : D Λ X} {φ : DerivedArrowOver jV 0 K L}
    (hφ : φ.IsExt0) {M' : D Λ V} {M : D Λ X} {χ : DerivedArrowOver jV 0 M' M} (hχ : χ.IsCartesianOfDegree) {n : ℤ}
    {a₁ a₂ : DerivedArrowOver (𝟙 X) n M L} (h : χ.comp a₁ jV n (by simp) (by omega) = χ.comp a₂ jV n (by simp) (by omega)) :
    a₁ = a₂ := by
  obtain ⟨b, hb⟩ := (hφ.1.bij (𝟙 V) jV (by simp) n n (by omega) M').2 (χ.comp a₁ jV n (by simp) (by omega))
  obtain ⟨a, -, hu⟩ := hφ.bij (isPullback_id_id jV) χ hχ n b
  have c : ∀ (g₀ : V ⟶ X) (_ : g₀ = jV) (a : DerivedArrowOver (𝟙 X) n M L) h1 h2 h3 h4,
      χ.comp a g₀ n h1 h3 = b.comp φ g₀ n h2 h4 ↔
      χ.comp a jV n (by simp) (by omega) = b.comp φ jV n (by simp) (by omega) := by
    intro g₀ h₀; subst h₀; intro a h1 h2 h3 h4; rfl
  rw [hu a₁ ((c _ (Category.comp_id _) a₁ _ _ _ _).2 hb.symm),
    hu a₂ ((c _ (Category.comp_id _) a₂ _ _ _ _).2 (hb.trans h).symm)]

theorem HH_subsingleton_of_isZero₂ {K : D Λ X} (hK : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) :=
  ⟨fun a b => ((shiftFunctor (D Λ X) n).map_isZero hK).eq_of_tgt a.hom b.hom⟩

theorem exists_lift_of_closedPoint_mem_range {κ' : Type} [Field κ'] {Y Z : SmallScheme₂} (i : Z ⟶ Y) [IsOpenImmersion i] (x : Sp κ' ⟶ Y)
    (hx : x (IsLocalRing.closedPoint κ') ∈ Set.range i) : ∃ y : Sp κ' ⟶ Z, y ≫ i = x :=
  ⟨IsOpenImmersion.lift i x (by rintro _ ⟨q, rfl⟩; rwa [Subsingleton.elim q (IsLocalRing.closedPoint κ')]),
    IsOpenImmersion.lift_fac _ _ _⟩

theorem nontrivial_of_coef {l k : ℕ} [hΛ : Coef Λ l k] : Nontrivial Λ := by
  obtain ⟨e⟩ := hΛ.iso
  have : Nontrivial (ZMod (l ^ k)) := ZMod.nontrivial_iff.2 (by
    have := hΛ.pr.one_lt; have := hΛ.pos
    exact (Nat.one_lt_pow (by omega) (by omega)).ne')
  exact e.surjective.nontrivial

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem five_lemma_addCommGroup {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup A₄] [AddCommGroup A₅] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [AddCommGroup B₅] (g₁ : A₁ →+ A₂) (g₂ : A₂ →+ A₃) (g₃ : A₃ →+ A₄) (g₄ : A₄ →+ A₅)
    (h₁ : B₁ →+ B₂) (h₂ : B₂ →+ B₃) (h₃ : B₃ →+ B₄) (h₄ : B₄ →+ B₅)
    (α₁ : A₁ →+ B₁) (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃) (α₄ : A₄ →+ B₄) (α₅ : A₅ →+ B₅)
    (c₁ : ∀ x, α₂ (g₁ x) = h₁ (α₁ x)) (c₂ : ∀ x, α₃ (g₂ x) = h₂ (α₂ x)) (c₃ : ∀ x, α₄ (g₃ x) = h₃ (α₃ x))
    (c₄ : ∀ x, α₅ (g₄ x) = h₄ (α₄ x))
    (eA₃ : ∀ x, g₃ x = 0 → ∃ y, g₂ y = x) (eA₄ : ∀ x, g₄ x = 0 → ∃ y, g₃ y = x) (zA : ∀ x, g₂ (g₁ x) = 0)
    (eB₂ : ∀ x, h₂ x = 0 → ∃ y, h₁ y = x) (eB₃ : ∀ x, h₃ x = 0 → ∃ y, h₂ y = x) (zB : ∀ x, h₄ (h₃ x) = 0)
    (s₁ : Function.Surjective α₁) (b₂ : Function.Bijective α₂) (b₄ : Function.Bijective α₄)
    (i₅ : Function.Injective α₅) : Function.Bijective α₃ := by
  constructor
  · refine (injective_iff_map_eq_zero α₃).2 fun x hx => ?_
    have h4 : g₃ x = 0 := b₄.1 (by rw [c₃, hx, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := eA₃ x h4
    have : h₂ (α₂ y) = 0 := by rw [← c₂, hx]
    obtain ⟨z, hz⟩ := eB₂ _ this
    obtain ⟨w, rfl⟩ := s₁ z
    have : y = g₁ w := b₂.1 (by rw [c₁, hz])
    rw [this, zA]
  · intro y
    obtain ⟨x₄, hx₄⟩ := b₄.2 (h₃ y)
    have : g₄ x₄ = 0 := i₅ (by rw [c₄, hx₄, zB, map_zero])
    obtain ⟨x₃, rfl⟩ := eA₄ x₄ this
    have : h₃ (y - α₃ x₃) = 0 := by rw [map_sub, ← c₃, hx₄, sub_self]
    obtain ⟨z, hz⟩ := eB₃ _ this
    obtain ⟨x₂, rfl⟩ := b₂.2 z
    exact ⟨x₃ + g₂ x₂, by rw [map_add, c₂, hz]; abel⟩

variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ

theorem surjective_intCastRingHom_coef : Function.Surjective (Int.castRingHom Λ) := by
  obtain ⟨e⟩ := hΛ.iso
  intro a
  obtain ⟨A, hA⟩ := ZMod.intCast_surjective (e a)
  exact ⟨A, e.injective (by simp [hA])⟩

theorem intCast_eq_zero_iff_pow_dvd₂ (A : ℤ) : (A : Λ) = 0 ↔ ((l ^ k : ℕ) : ℤ) ∣ A := by
  obtain ⟨e⟩ := hΛ.iso
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd A (l ^ k)]
  constructor
  · intro h; rw [← map_intCast e, h, map_zero]
  · intro h; apply e.injective; rw [map_intCast, h, map_zero]

theorem exists_mul_eq_of_forall_mul_eq_zero (a b : Λ) (h : ∀ r : Λ, r * a = 0 → r * b = 0) : ∃ c, c * a = b := by
  obtain ⟨A, rfl⟩ := surjective_intCastRingHom_coef (Λ := Λ) a
  obtain ⟨B, rfl⟩ := surjective_intCastRingHom_coef (Λ := Λ) b
  simp only [eq_intCast] at h ⊢
  have hn0 : ((l ^ k : ℕ) : ℤ) ≠ 0 := by
    have := hΛ.pr.ne_zero; positivity
  have hDA : ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) ∣ A := Int.gcd_dvd_left ..
  obtain ⟨q, hq⟩ : ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) ∣ ((l ^ k : ℕ) : ℤ) := Int.gcd_dvd_right ..
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hn0 hq
  have h1 : ((q : ℤ) : Λ) * (A : Λ) = 0 := by
    rw [← Int.cast_mul, intCast_eq_zero_iff_pow_dvd₂]
    obtain ⟨a', ha'⟩ := hDA
    exact ⟨a', by rw [hq]; nth_rw 1 [ha']; ring⟩
  have h2 := h _ h1
  rw [← Int.cast_mul, intCast_eq_zero_iff_pow_dvd₂, hq] at h2
  obtain ⟨c, hc⟩ := h2
  have hB : B = ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) * c := mul_left_cancel₀ hq0 (by rw [hc]; ring)
  refine ⟨((Int.gcdA A (l ^ k : ℕ) * c : ℤ) : Λ), ?_⟩
  rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_sub, intCast_eq_zero_iff_pow_dvd₂]
  refine ⟨-(Int.gcdB A (l ^ k : ℕ) * c), ?_⟩
  rw [hB, Int.gcd_eq_gcd_ab A (l ^ k : ℕ)]; ring

theorem coef_isPrincipalIdealRing : IsPrincipalIdealRing Λ := IsPrincipalIdealRing.of_surjective (Int.castRingHom Λ) surjective_intCastRingHom_coef

theorem baer_self_coef : Module.Baer Λ Λ := by
  have := coef_isPrincipalIdealRing (Λ := Λ)
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have haI : a ∈ I := by rw [ha]; exact Submodule.mem_span_singleton_self a
  obtain ⟨c, hc⟩ := exists_mul_eq_of_forall_mul_eq_zero a (g ⟨a, haI⟩) (fun r hr => by
    have : r • (⟨a, haI⟩ : I) = 0 := Subtype.ext (by simpa [smul_eq_mul] using hr)
    rw [← smul_eq_mul, ← g.map_smul, this, map_zero])
  refine ⟨LinearMap.toSpanSingleton Λ Λ c, fun x hx => ?_⟩
  have hx' := hx
  rw [ha] at hx'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have : (⟨r • a, hx⟩ : I) = r • ⟨a, haI⟩ := rfl
  rw [this, g.map_smul, ← hc]
  simp [smul_eq_mul, mul_assoc, mul_comm a c]

theorem exists_dual_comp_eq_of_exact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [Module Λ M₁]
    [Module Λ M₂] [Module Λ M₃] (f : M₁ →ₗ[Λ] M₂) (g : M₂ →ₗ[Λ] M₃) (hfg : ∀ y, g y = 0 → ∃ x, f x = y)
    (ψ : Module.Dual Λ M₂) (hψ : ∀ x, ψ (f x) = 0) : ∃ φ : Module.Dual Λ M₃, ∀ y, φ (g y) = ψ y := by
  have hk : LinearMap.ker g ≤ LinearMap.ker ψ := fun y hy => by
    obtain ⟨x, rfl⟩ := hfg y hy; exact hψ x
  have hg' : Function.Injective ((LinearMap.ker g).liftQ g le_rfl) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ le_rfl]
  obtain ⟨φ, hφ⟩ := baer_self_coef.extension_property _ hg' ((LinearMap.ker g).liftQ ψ hk)
  exact ⟨φ, fun y => by simpa using LinearMap.congr_fun hφ (Submodule.Quotient.mk y)⟩

theorem subsingleton_of_dual_eq_zero {M : Type*} [AddCommGroup M] [Module Λ M] (h : ∀ φ : Module.Dual Λ M, φ = 0) :
    Subsingleton M := by
  have := coef_isPrincipalIdealRing (Λ := Λ)
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  have hm : x - y ≠ 0 := sub_ne_zero.2 hxy
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y)))).principal
  have haT : a • (x - y) = 0 := by
    have : a ∈ LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y)) := by
      rw [ha]; exact Submodule.mem_span_singleton_self a
    simpa using this
  obtain ⟨s, hsa, hs0⟩ : ∃ s : Λ, s * a = 0 ∧ s ≠ 0 := by
    by_contra hs
    push Not at hs
    obtain ⟨c, hc⟩ := exists_mul_eq_of_forall_mul_eq_zero a 1 (fun r hr => by rw [mul_one]; exact hs r hr)
    apply hm
    calc x - y = (c * a) • (x - y) := by rw [hc, one_smul]
      _ = 0 := by rw [mul_smul, haT, smul_zero]
  have hle : LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y)) ≤
      LinearMap.ker (LinearMap.toSpanSingleton Λ Λ s) := by
    intro z hz
    rw [ha] at hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    linear_combination r * hsa
  have hT : Function.Injective ((LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y))).liftQ _ le_rfl) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ le_rfl]
  obtain ⟨φ, hφ⟩ := baer_self_coef.extension_property _ hT
    ((LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y))).liftQ _ hle)
  have := LinearMap.congr_fun hφ (Submodule.Quotient.mk 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at this
  rw [h φ] at this
  exact hs0 (by simpa using this.symm)

end EtaleCohomologyTheory
end
end
section
open Cardinal Function
noncomputable section
namespace EtaleCohomologyTheory
universe u

theorem fin_card_eq_rank {F : Type} {Q : Type u} [Field F] [Finite F] [AddCommGroup Q] [Module F Q]
    [Infinite Q] : #Q = Module.rank F Q := by
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := F) (M := Q)
  have hι : Infinite ι := by
    by_contra h
    have : Finite ι := not_infinite_iff_finite.1 h
    have : Module.Finite F Q := Module.Finite.of_basis b
    have := Module.finite_of_finite F (M := Q)
    exact not_finite Q
  rw [← b.mk_eq_rank'', b.repr.toEquiv.cardinal_eq, mk_finsupp_lift_of_infinite]
  simp only [lift_uzero]
  refine max_eq_left ?_
  exact ((lift_lt_aleph0.2 (lt_aleph0_of_finite F)).le).trans (aleph0_le_mk ι)

section
variable {M : Type u} [AddCommGroup M] {l : ℕ}

theorem fin_mkQ_surj : Surjective (ModN.mkQ l : M →+ ModN M l) :=
  Submodule.mkQ_surjective _

theorem fin_mkQ_eq {x y : M} (h : (ModN.mkQ l : M →+ ModN M l) x = ModN.mkQ l y) : ∃ m : M, x = y + l • m := by
  have h' := (Submodule.Quotient.eq _).1 h
  obtain ⟨m, hm⟩ := h'
  refine ⟨m, ?_⟩
  have : (l : ℤ) • m = x - y := hm
  rw [natCast_zsmul] at this
  rw [this]; abel

theorem fin_card_range (j : ℕ) : ∀ i : ℕ, (∀ x : M, l ^ (i + j) • x = 0) →
    #(Set.range fun x : M => l ^ i • x) ≤ #(ModN M l) ^ j := by
  induction j with
  | zero =>
    intro i h
    rw [pow_zero, mk_le_one_iff_set_subsingleton]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [add_zero] at h
    simp only [h]
  | succ j ih =>
    intro i h
    have h1 := ih (i + 1) (fun x => by rw [add_right_comm, add_assoc]; simpa [add_comm, add_left_comm, add_assoc] using h x)
    let s := surjInv (fin_mkQ_surj (M := M) (l := l))
    let g : ModN M l × (Set.range fun x : M => l ^ (i + 1) • x) → M := fun p => l ^ i • s p.1 + p.2.1
    have hsub : (Set.range fun x : M => l ^ i • x) ⊆ Set.range g := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨m, hm⟩ := fin_mkQ_eq (l := l) (x := x) (y := s (ModN.mkQ l x)) (surjInv_eq fin_mkQ_surj _).symm
      refine ⟨(ModN.mkQ l x, ⟨l ^ (i + 1) • m, m, rfl⟩), ?_⟩
      simp only [g]
      conv_rhs => rw [hm]
      rw [smul_add, smul_smul, pow_succ]
    calc _ ≤ #(Set.range g) := mk_le_mk_of_subset hsub
      _ ≤ #(ModN M l × (Set.range fun x : M => l ^ (i + 1) • x)) := mk_range_le
      _ = #(ModN M l) * #(Set.range fun x : M => l ^ (i + 1) • x) := by simp
      _ ≤ #(ModN M l) * #(ModN M l) ^ j := by gcongr
      _ = _ := by rw [pow_succ, mul_comm]

theorem fin_card_le (k : ℕ) (h : ∀ x : M, l ^ k • x = 0) : #M ≤ #(ModN M l) ^ k := by
  have := fin_card_range (M := M) (l := l) k 0 (by simpa using h)
  simpa [Set.range_id'] using this
end

section
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] {M : Type u} [AddCommGroup M] [Module Λ M]
include hΛ

theorem fin_kill (x : M) : l ^ k • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul Λ, Tor.tor (Λ := Λ)]
  simp

theorem fin_natCast (r : Λ) : ∃ n : ℕ, r = n := by
  obtain ⟨e⟩ := hΛ.iso
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
  exact ⟨(e r).val, e.injective (by rw [map_natCast, ZMod.natCast_zmod_val])⟩

variable (Λ) in
def fin_lin (g : M →+ Λ) : Module.Dual Λ M where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := by
    obtain ⟨n, rfl⟩ := fin_natCast (l := l) (k := k) r
    simp [Nat.cast_smul_eq_nsmul, map_nsmul]

theorem fin_c : ∃ c : ZMod l →+ Λ, Injective c := by
  have hp := hΛ.pr
  have hk := hΛ.pos
  have : Fact l.Prime := ⟨hp⟩
  have hl : (l : Λ) * (l : Λ) ^ (k - 1) = 0 := by
    rw [← pow_succ', Nat.sub_add_cancel hk, ← Nat.cast_pow, Tor.tor]
  let f : ℤ →+ Λ := zmultiplesHom Λ ((l : Λ) ^ (k - 1))
  have hf : f l = 0 := by simpa [f] using hl
  let c : ZMod l →+ Λ := ZMod.lift l ⟨f, hf⟩
  have hw : (l : Λ) ^ (k - 1) ≠ 0 := by
    obtain ⟨e⟩ := hΛ.iso
    intro h0
    have h1 : ((l ^ (k - 1) : ℕ) : ZMod (l ^ k)) = 0 := by
      have := congrArg e h0
      simpa using this
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
    omega
  have hc1 : c 1 = (l : Λ) ^ (k - 1) := by
    have := ZMod.lift_coe l (⟨f, hf⟩ : {f : ℤ →+ Λ // f l = 0}) 1
    simpa [f, c] using this
  refine ⟨c, (injective_iff_map_eq_zero c).2 fun a ha => ?_⟩
  by_contra hne
  have h2 : (1 : ZMod l) = (a⁻¹).val • a := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne]
  apply hw
  rw [← hc1, h2, map_nsmul, ha, smul_zero]

variable (Λ) (l k) in
def fin_T (c : ZMod l →+ Λ) (φ : Module.Dual (ZMod l) (ModN M l)) : Module.Dual Λ M :=
  fin_lin Λ (l := l) (k := k) (c.comp ((φ : ModN M l →+ ZMod l).comp (ModN.mkQ l)))

theorem fin_T_apply (c : ZMod l →+ Λ) (φ : Module.Dual (ZMod l) (ModN M l)) (x : M) :
    fin_T Λ l k c φ x = c (φ (ModN.mkQ l x)) := rfl

theorem fin_T_inj {c : ZMod l →+ Λ} (hc : Injective c) :
    Injective (fin_T Λ l k (M := M) c) := fun φ ψ h => LinearMap.ext fun t => by
  obtain ⟨x, rfl⟩ := fin_mkQ_surj (M := M) (l := l) t
  exact hc (by rw [← fin_T_apply (k := k), ← fin_T_apply (k := k), h])

theorem fin_T_ex : ∃ T : Module.Dual (ZMod l) (ModN M l) → Module.Dual Λ M, Injective T := by
  obtain ⟨c, hc⟩ := fin_c (Λ := Λ) (l := l) (k := k)
  exact ⟨_, fin_T_inj hc⟩

theorem fin_dual_faithful [Subsingleton (Module.Dual Λ M)] : Subsingleton M := by
  obtain ⟨T, hT⟩ := fin_T_ex (Λ := Λ) (M := M) (l := l) (k := k)
  have hp : Fact l.Prime := ⟨hΛ.pr⟩
  have h1 : Subsingleton (Module.Dual (ZMod l) (ModN M l)) := hT.subsingleton
  have h2 : Subsingleton (ModN M l) := ⟨fun a b => by
    have h (v : ModN M l) : v = 0 :=
      (Module.forall_dual_apply_eq_zero_iff (ZMod l) v).1 fun φ => by rw [Subsingleton.elim φ 0]; rfl
    rw [h a, h b]⟩
  rw [← le_one_iff_subsingleton]
  exact (fin_card_le k (fin_kill (Λ := Λ))).trans (pow_le_one₀ zero_le (le_one_iff_subsingleton.2 h2))

theorem fin_lt_dual [Infinite M] : #M < #(Module.Dual Λ M) := by
  obtain ⟨T, hT⟩ := fin_T_ex (Λ := Λ) (M := M) (l := l) (k := k)
  have hp : Fact l.Prime := ⟨hΛ.pr⟩
  have h0 : #M ≤ #(ModN M l) ^ k := fin_card_le k (fin_kill (Λ := Λ))
  have hQ : Infinite (ModN M l) := by
    by_contra h
    have : Finite (ModN M l) := not_infinite_iff_finite.1 h
    exact absurd ((aleph0_le_mk M).trans h0) (not_le.2 (power_lt_aleph0 (lt_aleph0_of_finite _) (natCast_lt_aleph0)))
  have h1 : #(ModN M l) ^ k = #(ModN M l) := power_nat_eq (aleph0_le_mk _) hΛ.pos
  have h2 : #(ModN M l) = Module.rank (ZMod l) (ModN M l) := fin_card_eq_rank
  have h3 := lift_rank_lt_rank_dual (K := ZMod l) (V := ModN M l) (h2 ▸ aleph0_le_mk _)
  rw [lift_uzero, ← h2] at h3
  calc #M ≤ #(ModN M l) := h1 ▸ h0
    _ < Module.rank (ZMod l) (ModN M l →ₗ[ZMod l] ZMod l) := h3
    _ ≤ #(ModN M l →ₗ[ZMod l] ZMod l) := rank_le_card _ _
    _ ≤ _ := mk_le_of_injective hT

theorem fin_of_dual {V W : Type u} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
    (e₁ : V ≃ Module.Dual Λ W) (e₂ : W ≃ Module.Dual Λ V) : Finite W := by
  by_contra h
  have hW : Infinite W := not_finite_iff_infinite.1 h
  have h1 : #W < #V := e₁.cardinal_eq ▸ fin_lt_dual (Λ := Λ) (l := l) (k := k)
  have hV : Infinite V := infinite_iff.2 ((aleph0_le_mk W).trans h1.le)
  have h2 : #V < #W := e₂.cardinal_eq ▸ fin_lt_dual (Λ := Λ) (l := l) (k := k)
  exact lt_asymm h1 h2

end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
section assoc
variable {A B C E : SmallScheme₂} {e : A ⟶ B} {f : B ⟶ C} {g : C ⟶ E} {n m k : ℤ} {J : D Λ A} {K : D Λ B} {L : D Λ C}
  {M : D Λ E}
theorem comp_assoc_right (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (fg : B ⟶ E) (b : ℤ) {ef efg} {a c : ℤ}
    {h₁ k₁ h₃ k₃} (h₂ : f ≫ g = fg := by simp) (k₂ : n + m = b := by omega) :
    (α.comp φ ef a h₁ k₁).comp ψ efg c h₃ k₃ =
      α.comp (φ.comp ψ fg b h₂ k₂) efg c (by rw [← h₂, ← h₃, ← h₁]; simp) (by omega) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ k₁ k₂ k₃
theorem comp_assoc_left (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (ef : A ⟶ C) (a : ℤ) {fg efg} {b c : ℤ}
    {h₂ k₂ h₃ k₃} (h₁ : e ≫ f = ef := by simp) (k₁ : k + n = a := by omega) :
    α.comp (φ.comp ψ fg b h₂ k₂) efg c h₃ k₃ =
      (α.comp φ ef a h₁ k₁).comp ψ efg c (by rw [← h₁, ← h₃, ← h₂]; simp) (by omega) :=
  (DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ (by rw [← h₁, ← h₃, ← h₂]; simp) k₁ k₂ (by omega)).symm
end assoc

theorem id_act_HH {K : D Λ X} {n : ℤ} (c : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act c n = c := by
  rw [DerivedArrowOver.act_id_map, DerivedArrowOver.id_comp]

theorem act_pointClass_eq_smul {n : ℕ} [Tor Λ n] {κ : Type} [Field κ] {ζ : κ} (hζ : Prim n ζ) (f : X ⟶ Sp κ)
    {W : SmallScheme₂} {j : W ⟶ X} [IsOpenImmersion j] {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ W) J} (he : e.IsCartesianOfDegree)
    {V : SmallScheme₂} {v : V ⟶ W} {d : ℕ} {h : Fin d → Γ(V, ⊤)} {x : Sp κ ⟶ V} {w : EtaleHypercohomology J (2 * d)}
    (H : IsPtCl n hζ f e v h x w) (a : DerivedArrowOver (𝟙 X) 0 J J) (s : EtaleHypercohomology (done Λ W) 0)
    (hs : s.comp e j 0 = e.comp a j 0) (r : Λ) (hr : (DerivedArrowOver.u v).act s 0 = r • DerivedArrowOver.id _) :
    a.act w (2 * d) = r • w := by
  obtain ⟨hv, -, -, -, P, ρ, hρ, P', e₀, b, c, he₀, hvan, heq, -, rfl⟩ := H
  have hx : e₀.IsExt0 := ⟨he₀, fun y hy => hvan y fun ⟨q, hq⟩ => hy ⟨x q, by simpa using hq⟩⟩
  have h1 : ((DerivedArrowOver.u v).comp e (v ≫ j) 0).comp a (v ≫ j) 0 = r • (DerivedArrowOver.u v).comp e (v ≫ j) 0 := by
    rw [comp_assoc_right (DerivedArrowOver.u v) e a j 0, ← hs, comp_assoc_left (DerivedArrowOver.u v) s e v 0, ← DerivedArrowOver.act_comp_u, hr, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp,
      DerivedArrowOver.smul_comp]
  have h2 : a.comp b (𝟙 X) (2 * d) = r • b := by
    refine eq_of_comp_eq_of_isExt0 hx ((DerivedArrowOver.cst_isCartesianOfDegree (f := v) _).comp he (fg := v ≫ j) (k := 0) rfl rfl) ?_
    rw [comp_assoc_left _ a b (v ≫ j) 0, DerivedArrowOver.comp_smul, ← DerivedArrowOver.smul_comp]
    exact congrArg (fun z : DerivedArrowOver (v ≫ j) 0 (done Λ V) J => z.comp b (v ≫ j) (2 * d)) h1
  rw [DerivedArrowOver.act_act (ef := 𝟙 X) (d := 2 * d) a b c (by simp) (by omega) (by omega) (by omega), h2, DerivedArrowOver.smul_act]

theorem exists_rational_point_mem_opens [Nontrivial Λ] {κ : Type} [Field κ] [IsAlgClosed κ] {W : SmallScheme₂} (g : W ⟶ Sp κ)
    [LocallyOfFiniteType g] (N : W.Opens) (p : W) (hp : p ∈ N) :
    ∃ x : Sp κ ⟶ W, x ≫ g = 𝟙 _ ∧ x (IsLocalRing.closedPoint κ) ∈ N := by
  by_contra hc
  have hz : IsZero (done Λ N.toScheme) := isZero_of_closed (N.ι ≫ g) _ fun x hx =>
    (hc ⟨x ≫ N.ι, by simpa using hx, by
      have : (x ≫ N.ι) (IsLocalRing.closedPoint κ) ∈ Set.range N.ι := ⟨x (IsLocalRing.closedPoint κ), rfl⟩
      rwa [Scheme.Opens.range_ι] at this⟩).elim
  have := HH_subsingleton_of_isZero₂ hz 0
  have e1 := lcEquiv_id (Λ := Λ) (X := N.toScheme) ⟨p, hp⟩
  rw [Subsingleton.elim (DerivedArrowOver.id (done Λ N.toScheme)) (0 : EtaleHypercohomology (done Λ N.toScheme) 0), map_zero] at e1
  exact zero_ne_one (α := Λ) e1

variable {l k : ℕ} [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {U : SmallScheme₂} {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ

theorem exists_isOpenImmersion_isPtCl [IsSeparated f] [SmoothOfRelativeDimension d (j ≫ f)] (he : e.IsExt0) {N : SmallScheme₂} (i : N ⟶ U)
    [IsOpenImmersion i] (y : Sp κ ⟶ N) (hy : y ≫ i ≫ j ≫ f = 𝟙 _) :
    ∃ (V : SmallScheme₂) (v : V ⟶ N) (_ : IsOpenImmersion v) (h : Fin d → Γ(V, ⊤)) (z : Sp κ ⟶ V) (w : EtaleHypercohomology J (2 * d)),
      z ≫ v = y ∧ IsPtCl (l ^ k) hζ f e (v ≫ i) h z w := by
  have : SmoothOfRelativeDimension d (i ≫ j ≫ f) := by
    have := smoothOfRelativeDimension_comp 0 d i (j ≫ f)
    rwa [zero_add] at this
  obtain ⟨V, v, _, _, h, z, hz, hch, hZ⟩ := exists_chart_at (d := d) (i ≫ j ≫ f) y hy
  obtain ⟨w, hw, -⟩ := exists_ptCl hζ (f := f) he (v ≫ i) h z (by rw [← hy, ← hz]; simp) (by simpa using hch) hZ
  exact ⟨V, v, inferInstance, h, z, w, hz, hw⟩

theorem eq_of_perfOn_of_norm [IsProper f] [SmoothOfRelativeDimension d (j ≫ f)] (he : e.IsExt0)
    {t₀ t : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ} (hP : PerfOn (Set.range j) t₀) (h₀ : Norm (l ^ k) hζ f e d t₀)
    (h : Norm (l ^ k) hζ f e d t) : t = t₀ := by
  have := nontrivial_of_coef (Λ := Λ)
  obtain ⟨_, _⟩ := isGE_and_isLE_of_isExt0 he
  obtain ⟨a, ha⟩ := (hP J 0 0 he.2 (2 * d) 0 (zero_add _)).2 t
  obtain ⟨s, hs⟩ := (he.1.bij (𝟙 U) j (by simp) 0 0 rfl (done Λ U)).2 (e.comp a j 0)
  have key : ∀ x : Sp κ ⟶ U, x ≫ j ≫ f = 𝟙 _ →
      lcEquiv U (ModuleCat.of Λ Λ) s (x (IsLocalRing.closedPoint κ)) = (1 : Λ) := by
    intro x hx
    generalize hr : lcEquiv U (ModuleCat.of Λ Λ) s (x (IsLocalRing.closedPoint κ)) = r
    let N : U.Opens := ⟨{p | lcEquiv U (ModuleCat.of Λ Λ) s p = r},
      (lcEquiv U (ModuleCat.of Λ Λ) s).isLocallyConstant.isOpen_fiber r⟩
    obtain ⟨y, hy⟩ := exists_lift_of_closedPoint_mem_range N.ι x (by rw [Scheme.Opens.range_ι]; exact hr)
    obtain ⟨V, v, _, c, z, w, -, hw⟩ := exists_isOpenImmersion_isPtCl hζ (d := d) (f := f) he N.ι y (by rw [← hx, ← hy]; simp)
    have e1 := act_pointClass_eq_smul hζ f he.1 hw a s hs (r : Λ) ((lcEquiv V (ModuleCat.of Λ Λ)).injective (by
      ext p
      rw [lcEquiv_act, map_smul]
      have : (v ≫ N.ι) p ∈ Set.range N.ι := ⟨v p, by simp⟩
      rw [Scheme.Opens.range_ι] at this
      refine Eq.trans this ?_
      rw [LocallyConstant.smul_apply, lcEquiv_id]
      exact (mul_one (r : Λ)).symm))
    have e2 : t₀ (a.act w (2 * d)) = t w := LinearMap.congr_fun ha w
    rw [e1, map_smul, h₀ _ _ _ _ hw, h _ _ _ _ hw, smul_eq_mul, mul_one] at e2
    exact e2
  have hs1 : s = DerivedArrowOver.id _ := (lcEquiv U (ModuleCat.of Λ Λ)).injective (by
    ext p
    rw [lcEquiv_id]
    by_contra hp
    obtain ⟨x, hx, hN⟩ := exists_rational_point_mem_opens (Λ := Λ) (j ≫ f) ⟨{p | lcEquiv U (ModuleCat.of Λ Λ) s p = (1 : Λ)}ᶜ,
      ((lcEquiv U (ModuleCat.of Λ Λ) s).isLocallyConstant.isClosed_fiber _).isOpen_compl⟩ p hp
    exact hN (key x hx))
  have ha1 : a = DerivedArrowOver.id J := eq_of_comp_eq_of_isExt0 he he.1 (by
    rw [DerivedArrowOver.comp_id]; refine hs.symm.trans ?_; rw [hs1]; exact DerivedArrowOver.id_comp e)
  ext c
  rw [← ha, ha1]
  exact congrArg t₀ (id_act_HH c)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem isZero_dpb_iff_of_isCartesianOfDegree {Y : SmallScheme₂} {f : Y ⟶ X} {K : D Λ Y} {L : D Λ X} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree) :
    IsZero ((derivedEtalePullback Λ f).obj L) ↔ IsZero K := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  exact (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) ≪≫ (shiftFunctorZero (D Λ Y) ℤ).app K).isZero_iff

def homToDual {J : D Λ X} {e : ℤ} (t : EtaleHypercohomology J e →ₗ[Λ] Λ) (B : D Λ X) (i m : ℤ) (h : m + i = e) :
    DerivedArrowOver (𝟙 X) m J B →+ Module.Dual Λ (EtaleHypercohomology B i) :=
  AddMonoidHom.mk' (fun v => t ∘ₗ v.actLinearMap i _ h) fun v w => by
    ext c
    exact (congrArg t (DerivedArrowOver.add_act v w c h)).trans (map_add t _ _)
def homPrecomp (J : D Λ X) {K L : D Λ X} {n : ℤ} (a : DerivedArrowOver (𝟙 X) n K L) (m m' : ℤ) (h : m + n = m') :
    DerivedArrowOver (𝟙 X) m J K →+ DerivedArrowOver (𝟙 X) m' J L :=
  AddMonoidHom.mk' (fun v => v.comp a (𝟙 X) m') fun v w => DerivedArrowOver.add_comp v w a _ _
def cohomologyDualMap {K L : D Λ X} {n : ℤ} (a : DerivedArrowOver (𝟙 X) n K L) (i i' : ℤ) (h : n + i = i') :
    Module.Dual Λ (EtaleHypercohomology K i') →+ Module.Dual Λ (EtaleHypercohomology L i) := (a.actLinearMap i i' h).dualMap.toAddMonoidHom

theorem homToDual_homPrecomp {J : D Λ X} {e : ℤ} (t : EtaleHypercohomology J e →ₗ[Λ] Λ) {K L : D Λ X} {n : ℤ} (a : DerivedArrowOver (𝟙 X) n K L)
    (i i' m m' : ℤ) (h₁ h₂ h₃ h₄) (x : DerivedArrowOver (𝟙 X) m J K) :
    homToDual t L i m' h₁ (homPrecomp J a m m' h₂ x) = cohomologyDualMap a i i' h₃ (homToDual t K i' m h₄ x) := by
  ext c
  exact congrArg t (DerivedArrowOver.act_act x a c (Category.id_comp _) h₃ h₄ h₂).symm

variable {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem cohomologyDualMap_exact {K L M : D Λ X} {n n' : ℤ} (a : DerivedArrowOver (𝟙 X) n K L) (b : DerivedArrowOver (𝟙 X) n' L M) (i i' i'' : ℤ)
    (h : n + i' = i'') (h' : n' + i = i')
    (H : ∀ x : EtaleHypercohomology L i', a.comp x (𝟙 X) i'' = 0 → ∃ y : EtaleHypercohomology M i, b.comp y (𝟙 X) i' = x)
    (x : Module.Dual Λ (EtaleHypercohomology L i')) (hx : cohomologyDualMap b i i' h' x = 0) : ∃ y, cohomologyDualMap a i' i'' h y = x := by
  obtain ⟨φ, hφ⟩ := exists_dual_comp_eq_of_exact (b.actLinearMap i i' h') (a.actLinearMap i' i'' h) (fun y hy => by
    obtain ⟨z, hz⟩ := H y ((DerivedArrowOver.act_id_map a y h).symm.trans hy)
    exact ⟨z, (DerivedArrowOver.act_id_map b z h').trans hz⟩) x (fun z => LinearMap.congr_fun hx z)
  exact ⟨φ, LinearMap.ext hφ⟩

theorem perfOn_of_isOpen_of_diff {J : D Λ X} {e : ℤ} {t : EtaleHypercohomology J e →ₗ[Λ] Λ} {O S : Set X} (hO : IsOpen O) (h₁ : PerfOn O t)
    (h₂ : PerfOn (S \ O) t) : PerfOn S t := by
  intro B a b ha hb hB i m h
  obtain ⟨J₁, P, R, hs, hr, hge, hle⟩ := exists_res_tri hO.isClosed_compl B
  obtain ⟨_, _⟩ := hge a ha
  obtain ⟨_, _⟩ := hle b hb
  have hP : VanOn P (S \ O)ᶜ := fun x hx => by
    by_cases hxO : x.pt ∈ O
    · exact hr.1 x (by simpa using hxO)
    · exact (isZero_dpb_iff_of_isCartesianOfDegree (hr.2 x hxO)).1 (hB x fun hS => hx ⟨hS, hxO⟩)
  have b₁ := fun i m h => h₁ J₁ a b hs.1 i m h
  have b₂ := fun i m h => h₂ P a b hP i m h
  refine five_lemma_addCommGroup (homPrecomp J R.c (m - 1) m (by omega)) (homPrecomp J R.b m m (by omega)) (homPrecomp J R.a m m (by omega))
    (homPrecomp J R.c m (m + 1) rfl) (cohomologyDualMap R.c i (i + 1) (by omega)) (cohomologyDualMap R.b i i (by omega))
    (cohomologyDualMap R.a i i (by omega)) (cohomologyDualMap R.c (i - 1) i (by omega)) (homToDual t J₁ (i + 1) (m - 1) (by omega))
    (homToDual t P i m h) (homToDual t B i m h) (homToDual t J₁ i m h) (homToDual t P (i - 1) (m + 1) (by omega))
    (homToDual_homPrecomp t _ _ _ _ _ _ _ _ _) (homToDual_homPrecomp t _ _ _ _ _ _ _ _ _) (homToDual_homPrecomp t _ _ _ _ _ _ _ _ _)
    (homToDual_homPrecomp t _ _ _ _ _ _ _ _ _) (fun x hx => R.hom_pullback_exact_two (𝟙 X) m J x hx)
    (fun x hx => R.hom_pullback_exact_one (𝟙 X) m (m + 1) rfl J x hx) (fun x => ?_)
    (cohomologyDualMap_exact R.c R.b i i (i + 1) _ _ fun x hx => R.ex₃ i (i + 1) (by omega) _ x hx)
    (cohomologyDualMap_exact R.b R.a i i i _ _ fun x hx => R.ex₂ i _ x hx) (fun x => ?_)
    (b₁ _ _ _).2 (b₂ _ _ _) (b₁ _ _ _) (b₂ _ _ _).1
  · show (x.comp R.c (𝟙 X) m).comp R.b (𝟙 X) m = 0
    rw [comp_assoc_right x R.c R.b (𝟙 X) 1, R.c_b, DerivedArrowOver.comp_zero]
  · ext c
    show x (R.a.act (R.c.act c i) i) = 0
    rw [DerivedArrowOver.act_act (ef := 𝟙 X) (d := 1) R.a R.c c (by simp) (by omega) (by omega) (by omega), R.a_c,
      DerivedArrowOver.act_id_map, DerivedArrowOver.zero_comp, map_zero]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem IsKap.of_comp {W₁ W₂ W₃ : SmallScheme₂} {j₁ : W₁ ⟶ X} {j₂ : W₂ ⟶ X} {j₃ : W₃ ⟶ X} {g₁ : W₁ ⟶ W₂} {g₂ : W₂ ⟶ W₃}
    {h₁ : g₁ ≫ j₂ = j₁} {h₂ : g₂ ≫ j₃ = j₂} {J₁ J₂ J₃ : D Λ X} {e₁ : DerivedArrowOver j₁ 0 (done Λ W₁) J₁}
    {e₂ : DerivedArrowOver j₂ 0 (done Λ W₂) J₂} {e₃ : DerivedArrowOver j₃ 0 (done Λ W₃) J₃} {κ₁ : DerivedArrowOver (𝟙 X) 0 J₂ J₁} {κ₂ : DerivedArrowOver (𝟙 X) 0 J₃ J₂}
    (k₂ : IsKap g₂ h₂ e₃ e₂ κ₂) {h} (k : IsKap (g₁ ≫ g₂) h e₃ e₁ (κ₂.comp κ₁ (𝟙 X) 0)) :
    IsKap g₁ h₁ e₂ e₁ κ₁ := by
  have k₁ : IsKap g₁ h₁ e₂ (((DerivedArrowOver.u g₁).comp e₂ j₁ 0 h₁).comp κ₁ j₁ 0) κ₁ := rfl
  exact Eq.trans (Eq.symm (k₁.comp k₂)) k

theorem isCartesianOfDegree_zero_of_isZero {Y : SmallScheme₂} {f : Y ⟶ X} {K : D Λ Y} {L : D Λ X} (φ : DerivedArrowOver f 0 K L) (hK : IsZero K)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : φ.IsCartesianOfDegree :=
  hL.isIso ((shiftFunctor (D Λ Y) (0 : ℤ)).map_isZero hK) _

theorem isCartesianOfDegree_comp_of_cart_comp {Y : SmallScheme₂} {x : Y ⟶ X} {K L : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 K L}
    (h : ((DerivedArrowOver.cartesianArrow x K).comp ι x 0).IsCartesianOfDegree) {M : D Λ Y} {β : DerivedArrowOver x 0 M K} (hβ : β.IsCartesianOfDegree) :
    (β.comp ι x 0).IsCartesianOfDegree := by
  obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x K).bij (𝟙 Y) x (by simp) 0 0 rfl M).2 β
  obtain rfl : α.comp (DerivedArrowOver.cartesianArrow x K) x 0 = β := hα
  rw [comp_assoc_right α _ ι x 0]
  exact (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hβ (DerivedArrowOver.cart_isCartesianOfDegree x K)).comp h _ _

variable {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem exists_linearMap_glue {JV J' P K JW : D Λ X} (T₁ : Tri JV J' P) (T₂ : Tri K JW P) {φ : DerivedArrowOver (𝟙 X) 0 JV K}
    {κ : DerivedArrowOver (𝟙 X) 0 J' JW} (A : Tri.Arr T₁ T₂ (𝟙 X) φ κ (DerivedArrowOver.id P)) {n : ℤ} (tV : EtaleHypercohomology JV n →ₗ[Λ] Λ)
    (tW : EtaleHypercohomology JW n →ₗ[Λ] Λ) (h : ∀ c : EtaleHypercohomology K n, tV (φ.act c n) = tW (T₂.a.act c n)) :
    ∃ t : EtaleHypercohomology J' n →ₗ[Λ] Λ, (∀ c : EtaleHypercohomology JW n, t (κ.act c n) = tW c) ∧ ∀ c : EtaleHypercohomology JV n, t (T₁.a.act c n) = tV c := by
  let g : EtaleHypercohomology JW n × EtaleHypercohomology JV n →ₗ[Λ] EtaleHypercohomology J' n := (κ.actLinearMap n n (zero_add n)).coprod (T₁.a.actLinearMap n n (zero_add n))
  have hb : T₁.b.comp κ (𝟙 X) 0 = T₂.b := A.b.trans (DerivedArrowOver.id_comp _)
  have hc : T₁.c = φ.comp T₂.c (𝟙 X) 1 := (DerivedArrowOver.comp_id _).symm.trans A.c
  obtain ⟨t, ht⟩ := exists_dual_comp_eq_of_exact (LinearMap.ker g).subtype g (fun y hy => ⟨⟨y, hy⟩, rfl⟩) (tW.coprod tV) (by
    rintro ⟨⟨x, y⟩, hxy⟩
    have h0 : κ.act x n + T₁.a.act y n = 0 := hxy
    show tW x + tV y = 0
    simp only [DerivedArrowOver.act_id_map] at h h0
    have h1 : T₂.b.comp x (𝟙 X) n = 0 := by
      rw [← hb, comp_assoc_right T₁.b κ x (𝟙 X) n, eq_neg_of_add_eq_zero_left h0, ← neg_one_smul Λ, DerivedArrowOver.comp_smul,
        comp_assoc_left T₁.b T₁.a y (𝟙 X) 0, T₁.b_a, DerivedArrowOver.zero_comp, smul_zero]
    obtain ⟨z, rfl⟩ := T₂.ex₂ n _ x h1
    have h2 : T₁.a.comp (φ.comp z (𝟙 X) n + y) (𝟙 X) n = 0 := by
      rw [DerivedArrowOver.comp_add, comp_assoc_left T₁.a φ z (𝟙 X) 0, A.a, comp_assoc_right κ T₂.a z (𝟙 X) n, h0]
    obtain ⟨q, hq⟩ := T₁.ex₁ (n - 1) n (by omega) _ _ h2
    rw [← h, ← map_add, ← hq, hc, comp_assoc_right φ T₂.c q (𝟙 X) n, h, comp_assoc_left T₂.a T₂.c q (𝟙 X) 1, T₂.a_c, DerivedArrowOver.zero_comp,
      map_zero])
  refine ⟨t, fun c => ?_, fun c => ?_⟩
  · have := ht (c, 0)
    simp only [g, LinearMap.coprod_apply, map_zero, add_zero] at this
    exact this
  · have := ht (0, c)
    simp only [g, LinearMap.coprod_apply, map_zero, zero_add] at this
    exact this

variable {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) {f : X ⟶ Sp κ} {d : ℕ}

omit hΛ [IsAlgClosed κ] in
theorem smoothOfRelativeDimension_of_isOpenImmersion {W W' : SmallScheme₂} {jW : W ⟶ X} {j' : W' ⟶ X} (g : W ⟶ W') [IsOpenImmersion g] (hg : g ≫ j' = jW)
    [SmoothOfRelativeDimension d (j' ≫ f)] : SmoothOfRelativeDimension d (jW ≫ f) := by
  have := smoothOfRelativeDimension_comp 0 d g (j' ≫ f)
  rwa [zero_add, ← Category.assoc, hg] at this

theorem apply_eq_one_of_isPtCl [IsSeparated f] {W W' : SmallScheme₂} {jW : W ⟶ X} {j' : W' ⟶ X} [IsOpenImmersion jW]
    [IsOpenImmersion j'] {g : W ⟶ W'} [IsOpenImmersion g] {hg : g ≫ j' = jW} [SmoothOfRelativeDimension d (j' ≫ f)]
    {J J' : D Λ X} {e' : DerivedArrowOver j' 0 (done Λ W') J'} (he' : e'.IsExt0) {e : DerivedArrowOver jW 0 (done Λ W) J} (he : e.IsExt0)
    {a : DerivedArrowOver (𝟙 X) 0 J' J} (ha : IsKap g hg e' e a) {t : EtaleHypercohomology J' (2 * d) →ₗ[Λ] Λ} {tW : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ}
    (ht : ∀ c, t (a.act c (2 * d)) = tW c) (hN : Norm (l ^ k) hζ f e d tW) {V : SmallScheme₂} {v : V ⟶ W'}
    {h : Fin d → Γ(V, ⊤)} {x : Sp κ ⟶ V} {w : EtaleHypercohomology J' (2 * d)} (H : IsPtCl (l ^ k) hζ f e' v h x w)
    (hx : (x ≫ v) (IsLocalRing.closedPoint κ) ∈ Set.range g) : t w = 1 := by
  have := smoothOfRelativeDimension_of_isOpenImmersion (f := f) (d := d) g hg
  obtain ⟨y, hy⟩ := exists_lift_of_closedPoint_mem_range g (x ≫ v) hx
  obtain ⟨V₁, v₁, _, c, z, w₀, hz, hw⟩ := exists_isOpenImmersion_isPtCl hζ (d := d) (f := f) he (𝟙 W) y (by
    rw [← H.2.1, ← hg, Category.id_comp, Category.assoc, ← Category.assoc y, hy, Category.assoc])
  rw [IsPtCl.indep hζ he' H (hasPerfectNormalisedTrace_pointClass_kap hζ f ha hw) (by rw [← hy, ← hz]; simp), ht, hN _ _ _ _ hw]

def HasPerfectNormalisedTrace {W : SmallScheme₂} (Λ : Type) [CommRing Λ] [Coef Λ l k] (hζ : Prim (l ^ k) ζ) (f : X ⟶ Sp κ) (d : ℕ) (j : W ⟶ X) :
    Prop := ∀ ⦃J : D Λ X⦄ (e : DerivedArrowOver j 0 (done Λ W) J), e.IsExt0 →
      ∃ tr : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ, PerfOn (Set.range j) tr ∧ Norm (l ^ k) hζ f e d tr

theorem hasPerfectNormalisedTrace_glue [IsProper f] {W V A W' : SmallScheme₂} {j' : W' ⟶ X} {jW : W ⟶ X} {jV : V ⟶ X} {jA : A ⟶ X}
    [IsOpenImmersion j'] [IsOpenImmersion jW] [IsOpenImmersion jV] [IsOpenImmersion jA]
    [SmoothOfRelativeDimension d (j' ≫ f)] {w : W ⟶ W'} {v : V ⟶ W'} {aW : A ⟶ W} {aV : A ⟶ V}
    [IsOpenImmersion w] [IsOpenImmersion v] [IsOpenImmersion aW] [IsOpenImmersion aV]
    (hw : w ≫ j' = jW) (hv : v ≫ j' = jV) (haW : aW ≫ jW = jA) (haV : aV ≫ jV = jA) (sq : aW ≫ w = aV ≫ v)
    (cov : ∀ y, y ∈ Set.range w ∨ y ∈ Set.range v) (hA : Set.range jW ∩ Set.range jV ⊆ Set.range jA)
    (pW : HasPerfectNormalisedTrace Λ hζ f d jW) (pV : HasPerfectNormalisedTrace Λ hζ f d jV) (pA : HasPerfectNormalisedTrace Λ hζ f d jA) : HasPerfectNormalisedTrace Λ hζ f d j' := by
  intro J' e' he'
  have cov' : ∀ p : X, p ∈ Set.range j' → p ∉ Set.range jV → p ∈ Set.range jW := by
    rintro _ ⟨y, rfl⟩ hp
    rcases cov y with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨z, by rw [← hw]; rfl⟩
    · exact (hp ⟨z, by rw [← hv]; rfl⟩).elim
  obtain ⟨JV, P, T₁, sV, rV, -, -⟩ := exists_res_tri jV.isOpenEmbedding.isOpen_range.isClosed_compl J'
  obtain ⟨JW, P₀, T₀, sW, -, -, -⟩ := exists_res_tri jW.isOpenEmbedding.isOpen_range.isClosed_compl J'
  have xV := sV.isExt0 jV ((DerivedArrowOver.cst_isCartesianOfDegree (f := v) _).comp he'.1 (fg := jV) (k := 0) hv rfl)
  have xW := sW.isExt0 jW ((DerivedArrowOver.cst_isCartesianOfDegree (f := w) _).comp he'.1 (fg := jW) (k := 0) hw rfl)
  have kV : IsKap v hv e' _ T₁.a := rfl
  have kW : IsKap w hw e' _ T₀.a := rfl
  obtain ⟨K, T₂, hT₂⟩ := Tri.exists_fiber (T₁.b.comp T₀.a (𝟙 X) 0)
  have r₂ : IsRes (Set.range jV)ᶜ T₂.b := by
    refine ⟨rV.1, fun x hx => ?_⟩
    rw [hT₂, comp_assoc_left _ T₁.b T₀.a x.x 0]
    by_cases hxW : x.pt ∈ Set.range jW
    · exact isCartesianOfDegree_comp_of_cart_comp (sW.2 x (not_not.2 hxW)) (rV.2 x hx)
    · exact isCartesianOfDegree_zero_of_isZero _ ((isZero_dpb_iff_of_isCartesianOfDegree (rV.2 x hx)).1 (he'.2 x fun h => hxW (cov' _ h hx)))
        (sW.1 x hxW)
  have s₂ := (T₂.isSub_iff_isRes).2 r₂
  have s₃ : IsSub (Set.range jA)ᶜ T₂.a := by
    refine ⟨fun x hx => ?_, fun x hx => s₂.2 x fun h => ?_⟩
    · by_cases hxV : x.pt ∈ Set.range jV
      · exact (isZero_dpb_iff_of_isCartesianOfDegree (s₂.2 x (not_not.2 hxV))).2 (sW.1 x fun h => hx (hA ⟨h, hxV⟩))
      · exact s₂.1 x hxV
    · obtain ⟨z, hz⟩ := not_not.1 hx
      exact h ⟨aV z, by rw [← hz, ← haV]; rfl⟩
  have xA := s₃.isExt0 jA ((DerivedArrowOver.cst_isCartesianOfDegree (f := aW) _).comp xW.1 (fg := jA) (k := 0) haW rfl)
  have kA : IsKap aW haW (((DerivedArrowOver.u w).comp e' jW 0 hw).comp T₀.a jW 0) _ T₂.a := rfl
  obtain ⟨φ, hφ⟩ := T₁.complete₁ T₂ T₀.a (DerivedArrowOver.id P) (by rw [DerivedArrowOver.id_comp, hT₂])
  have kφ : IsKap aV haV _ _ φ := kV.of_comp (h := by rw [Category.assoc, hv, haV]) (by
    rw [hφ.a]; exact (kA.comp kW).congr sq)
  obtain ⟨tW, fW, nW⟩ := pW _ xW
  obtain ⟨tV, fV, nV⟩ := pV _ xV
  obtain ⟨tA, fA, nA⟩ := pA _ xA
  have := smoothOfRelativeDimension_of_isOpenImmersion (f := f) (d := d) (aW ≫ w) (jW := jA) (j' := j') (by rw [Category.assoc, hw, haW])
  have e1 := eq_of_perfOn_of_norm hζ xA fA nA (norm_comp_actL hζ f kA nW)
  have e2 := eq_of_perfOn_of_norm hζ xA fA nA (norm_comp_actL hζ f kφ nV)
  obtain ⟨t, h1, h2⟩ := exists_linearMap_glue T₁ T₂ hφ tV tW fun c => LinearMap.congr_fun (e2.trans e1.symm) c
  refine ⟨t, perfOn_of_isOpen_of_diff jV.isOpenEmbedding.isOpen_range (perfOn_range_of_act_eq he'.1 xV kV h2 fV)
    ((perfOn_range_of_act_eq he'.1 xW kW h1 fW).perfOn_mono fun p hp => cov' p hp.1 hp.2), fun V₀ v₀ h x c H => ?_⟩
  rcases cov ((x ≫ v₀) (IsLocalRing.closedPoint κ)) with hx | hx
  · exact apply_eq_one_of_isPtCl hζ he' xW kW h1 nW H hx
  · exact apply_eq_one_of_isPtCl hζ he' xV kV h2 nV H hx

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}

theorem compactSpace_of_isOpenImmersion_of_isProper {κ : Type} [Field κ] (f : X ⟶ Sp κ) [IsProper f] (j : U ⟶ X) [IsOpenImmersion j] :
    CompactSpace U := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have := j.isOpenEmbedding.isInducing.noetherianSpace
  infer_instance

variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ

theorem hasPerfectNormalisedTrace_of_etale [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) {A : SmallScheme₂} {a : A ⟶ Sp κ} {t : Fin d → Γ(A, ⊤)} (hA : IsAff a t)
    (c : U ⟶ A) [Etale c] (hc : c ≫ a = j ≫ f) : HasPerfectNormalisedTrace Λ hζ f d j := fun _ _ he =>
  have := compactSpace_of_isOpenImmersion_of_isProper f j
  exists_poincareDuality_of_isChart hζ hf he (fun i => fn c (t i)) ⟨A, a, t, c, hA, inferInstance, hc, fun _ => rfl⟩

theorem exists_perfOn_norm_of_smooth [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) [SmoothOfRelativeDimension d (j ≫ f)] (he : e.IsExt0) :
    ∃ tr : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ, PerfOn (Set.range j) tr ∧ Norm (l ^ k) hζ f e d tr := by
  classical
  obtain ⟨A, a, t, hA⟩ := exists_isAff (Sp κ) (Fin d)
  choose V c hV _ hc hca using exists_chart (j ≫ f) hA
  have ch : ∀ (x : U) {T : SmallScheme₂} (g : T ⟶ U) [IsOpenImmersion g], Set.range g ⊆ V x → ∀ (jT : T ⟶ X)
      [IsOpenImmersion jT], g ≫ j = jT → HasPerfectNormalisedTrace Λ hζ f d jT := by
    intro x T g _ hg jT _ hj
    have hg' : Set.range g ⊆ Set.range (V x).ι := by rwa [Scheme.Opens.range_ι]
    have hl := IsOpenImmersion.lift_fac (V x).ι g hg'
    have : IsOpenImmersion (IsOpenImmersion.lift (V x).ι g hg' ≫ (V x).ι) := by rwa [hl]
    have : IsOpenImmersion (IsOpenImmersion.lift (V x).ι g hg') := IsOpenImmersion.of_comp _ (V x).ι
    have := hc x
    exact hasPerfectNormalisedTrace_of_etale hζ hf hA (IsOpenImmersion.lift (V x).ι g hg' ≫ c x) (by
      rw [Category.assoc, hca, ← Category.assoc, hl, ← hj, Category.assoc])
  have ind : ∀ (s : Finset U) {T : SmallScheme₂} (g : T ⟶ U) [IsOpenImmersion g], (∀ y, ∃ x ∈ s, g y ∈ V x) →
      ∀ (jT : T ⟶ X) [IsOpenImmersion jT], g ≫ j = jT → HasPerfectNormalisedTrace Λ hζ f d jT := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro T g _ hg jT _ _
      have : IsEmpty T := ⟨fun y => by simpa using hg y⟩
      obtain ⟨c₀, h₀, -⟩ := hA T (jT ≫ f) fun _ => 0
      have : IsOpenImmersion c₀ := inferInstance
      exact hasPerfectNormalisedTrace_of_etale hζ hf hA c₀ h₀.1
    | insert x s _ ih =>
      intro T g _ hg jT _ hj
      have := smoothOfRelativeDimension_of_isOpenImmersion (f := f) (d := d) g hj
      let W : T.Opens := g ⁻¹ᵁ ⨆ y : s, V y
      let W' : T.Opens := g ⁻¹ᵁ V x
      have rW : ∀ (O : T.Opens) (y : O.toScheme), O.ι y ∈ O := fun O y => by
        have : O.ι y ∈ Set.range O.ι := ⟨y, rfl⟩
        rwa [Scheme.Opens.range_ι] at this
      refine hasPerfectNormalisedTrace_glue hζ (j' := jT) (w := W.ι) (v := W'.ι) (aW := T.homOfLE (inf_le_left : W ⊓ W' ≤ W))
        (aV := T.homOfLE (inf_le_right : W ⊓ W' ≤ W')) (jA := (W ⊓ W').ι ≫ jT) rfl rfl (by simp) (by simp)
        (by simp) (fun y => ?_) ?_ (ih (W.ι ≫ g) (fun y => ?_) _ (by simp [hj]))
        (ch x (W'.ι ≫ g) ?_ _ (by simp [hj])) (ch x ((W ⊓ W').ι ≫ g) ?_ _ (by simp [hj]))
      · rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
        obtain ⟨z, hz, hy⟩ := hg y
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Or.inr hy
        · exact Or.inl (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨z, hz⟩, hy⟩)
      · rintro _ ⟨⟨y, rfl⟩, z, hz⟩
        have h1 : W'.ι z = W.ι y := jT.isOpenEmbedding.injective hz
        exact ⟨⟨W.ι y, rW W y, h1 ▸ rW W' z⟩, rfl⟩
      · obtain ⟨z, hz⟩ := TopologicalSpace.Opens.mem_iSup.1 (show g (W.ι y) ∈ ⨆ y : s, V y from rW W y)
        exact ⟨z, z.2, hz⟩
      · rintro _ ⟨y, rfl⟩
        exact rW W' y
      · rintro _ ⟨y, rfl⟩
        exact (rW _ y).2
  have := compactSpace_of_isOpenImmersion_of_isProper f j
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : U => (V x : Set U)) (fun x => (V x).2)
    fun x _ => Set.mem_iUnion.2 ⟨x, hV x⟩
  exact ind s (𝟙 U) (fun y => by simpa using hs (Set.mem_univ y)) j (by simp) e he

theorem norm_trace_unique [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) [SmoothOfRelativeDimension d (j ≫ f)] (he : e.IsExt0)
    {t t' : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ} (h : Norm (l ^ k) hζ f e d t) (h' : Norm (l ^ k) hζ f e d t') : t = t' := by
  obtain ⟨t₀, hP, h₀⟩ := exists_perfOn_norm_of_smooth hζ (d := d) hf he
  rw [eq_of_perfOn_of_norm hζ he hP h₀ h, eq_of_perfOn_of_norm hζ he hP h₀ h']
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ

theorem fin_perfect (hl : (l : κ) ≠ 0) (h : Good Λ d f) : ∃ t : EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ, Perfect t := by
  have hn : ((l ^ k : ℕ) : κ) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hl
  have : NeZero ((l ^ k : ℕ) : κ) := ⟨hn⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (l ^ k)
  have hz' : Prim (l ^ k) z := ⟨hz.pow_eq_one, fun i hi hin =>
    (sub_ne_zero.2 (hz.pow_ne_one_of_pos_of_lt hi.ne' hin)).isUnit⟩
  have := h.sm; have := h.pr
  have : SmoothOfRelativeDimension d (𝟙 X ≫ f) := by rw [Category.id_comp]; infer_instance
  have hext : (DerivedArrowOver.id (done Λ X)).IsExt0 := ⟨DerivedArrowOver.id_isCartesianOfDegree _, fun x hx => (hx ⟨x.pt, rfl⟩).elim⟩
  obtain ⟨t, ht, -⟩ := exists_perfOn_norm_of_smooth (d := d) hz' h.pbc hext
  exact ⟨t, fun B a b _ _ i j hij => ht B a b (fun x hx => (hx ⟨x.pt, rfl⟩).elim) i j hij⟩

theorem subsingleton_HH_of_two_mul_lt (hl : (l : κ) ≠ 0) (h : Good Λ d f) (F : Sh Λ X) (n : ℤ) (hn : 2 * d < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := by
  obtain ⟨t, ht⟩ := fin_perfect hl h
  have hb := ht ((singleTerm₂ Λ X).obj F) 0 0 n (2 * d - n) (by omega)
  have h0 : Subsingleton (DerivedArrowOver (𝟙 X) (2 * d - n) (done Λ X) ((singleTerm₂ Λ X).obj F)) :=
    ⟨fun a b => by rw [DerivedArrowOver.eq_zero_of_le a 0 0 (by omega), DerivedArrowOver.eq_zero_of_le b 0 0 (by omega)]⟩
  have : Subsingleton (Module.Dual Λ (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n)) := hb.surjective.subsingleton
  exact fin_dual_faithful (Λ := Λ) (l := l) (k := k)

theorem fin_finite (hl : (l : κ) ≠ 0) (h : Good Λ d f) (n : ℤ) : Finite (EtaleHypercohomology (done Λ X) n) := by
  obtain ⟨t, ht⟩ := fin_perfect hl h
  exact fin_of_dual (Λ := Λ) (l := l) (k := k) (V := EtaleHypercohomology (done Λ X) (2 * d - n)) (W := EtaleHypercohomology (done Λ X) n)
    (Equiv.ofBijective _ (ht (done Λ X) 0 0 n (2 * d - n) (by omega)))
    (Equiv.ofBijective _ (ht (done Λ X) 0 0 (2 * d - n) n (by omega)))

end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias pd_open := exists_perfOn_norm_of_smooth
alias Norm.unique := norm_trace_unique
alias Good.cd' := subsingleton_HH_of_two_mul_lt
alias Good.finite' := fin_finite
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}

theorem gal_prim {κ : Type} [Field κ] [IsAlgClosed κ] {n : ℕ} (_hn : n ≠ 0) (hl : (n : κ) ≠ 0) :
    ∃ ζ : κ, Prim n ζ := by
  have : NeZero (n : κ) := ⟨hl⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ n
  refine ⟨ζ, hζ.pow_eq_one, fun i hi hin => ?_⟩
  exact (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hi.ne' hin)).isUnit

theorem gal_isExt0_id (X : SmallScheme₂) : (DerivedArrowOver.id (done Λ X)).IsExt0 :=
  ⟨DerivedArrowOver.id_isCartesianOfDegree _, fun x hx => (hx ⟨x.pt, rfl⟩).elim⟩

theorem cn_comp_spm {κ : Type} [Field κ] (g : X ⟶ Sp κ) (σ : κ →+* κ) (a : κ) :
    cn (g ≫ specMapOfRingHom₂ σ) a = cn g (σ a) := by
  simp only [cn, fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  congr 1
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem galois_cn_pow {κ : Type} [Field κ] (g : X ⟶ Sp κ) (a : κ) (m : ℕ) : cn g (a ^ m) = cn g a ^ m := by
  simp [cn, fn, map_pow]

section t
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
include hΛ

theorem gal_ex {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (h : Good Λ d f) :
    ∃ tr : EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ, PerfOn (Set.range (𝟙 X)) tr ∧
      Norm (l ^ k) hζ f (DerivedArrowOver.id (done Λ X)) d tr := by
  have := h.sm; have := h.pr
  have : SmoothOfRelativeDimension d (𝟙 X ≫ f) := by rw [Category.id_comp]; infer_instance
  exact pd_open hζ h.pbc (gal_isExt0_id X)

open Classical in
variable (Λ) in
def gal_t (d : ℕ) : ∀ ⦃X : SmallScheme₂⦄ (_ : X ⟶ Sp κ), EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ :=
  fun X f => if h : Good Λ d f then Classical.choose (gal_ex hζ h) else 0

theorem gal_t_spec {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (h : Good Λ d f) :
    PerfOn (Set.range (𝟙 X)) (gal_t Λ hζ d f) ∧ Norm (l ^ k) hζ f (DerivedArrowOver.id (done Λ X)) d (gal_t Λ hζ d f) := by
  unfold gal_t; rw [dif_pos h]; exact Classical.choose_spec (gal_ex hζ h)

theorem gal_t_perfect {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (h : Good Λ d f) : Perfect (gal_t Λ hζ d f) :=
  fun B a b _ _ i j hij => (gal_t_spec hζ h).1 B a b (fun x hx => (hx ⟨x.pt, rfl⟩).elim) i j hij

theorem gal_t_unique {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (h : Good Λ d f) {t' : EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ}
    (h' : Norm (l ^ k) hζ f (DerivedArrowOver.id (done Λ X)) d t') : t' = gal_t Λ hζ d f := by
  have := h.sm; have := h.pr
  have : SmoothOfRelativeDimension d (𝟙 X ≫ f) := by rw [Category.id_comp]; infer_instance
  exact Norm.unique hζ h.pbc (gal_isExt0_id X) h' (gal_t_spec hζ h).2

end t
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}

theorem gal_isAff_comp_iso {A S S' : SmallScheme₂} {ι : Type} {a : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff a t)
    (g : S ⟶ S') [IsIso g] : IsAff (a ≫ g) t := by
  intro T g' s
  obtain ⟨b, ⟨hb1, hb2⟩, hu⟩ := h T (g' ≫ inv g) s
  refine ⟨b, ⟨by rw [← Category.assoc, hb1, Category.assoc, IsIso.inv_hom_id, Category.comp_id], hb2⟩, ?_⟩
  rintro b' ⟨h1, h2⟩
  exact hu b' ⟨by rw [← h1]; simp, h2⟩

theorem gal_thom_congr (n : ℕ) [Tor Λ n] {Y : SmallScheme₂} {ζ ζ' : Γ(Y, ⊤)} (e : ζ = ζ') (h : Prim n ζ) (h' : Prim n ζ')
    {d : ℕ} (t : Fin d → Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (hρ : IsRes (Zer t) ρ) :
    thom n h t hρ = thom n h' t hρ := by subst e; rfl

theorem gal_inv_apply {A B : SmallScheme₂} (g : A ⟶ B) [IsIso g] (p : A) : (inv g) (g p) = p := by
  rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl

theorem gal_range_iso {A B C : SmallScheme₂} (s : A ⟶ B) [IsIso s] (x : B ⟶ C) : Set.range (s ≫ x) = Set.range x := by
  ext p; constructor
  · rintro ⟨q, rfl⟩; exact ⟨s q, by rw [Scheme.Hom.comp_apply]⟩
  · rintro ⟨q, rfl⟩
    refine ⟨inv s q, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

theorem isIso_spm_ringEquiv {κ : Type} [Field κ] (σ : κ ≃+* κ) : IsIso (specMapOfRingHom₂ σ.toRingHom) := by
  have : IsIso (CommRingCat.ofHom σ.toRingHom) := (RingEquiv.toCommRingCatIso σ).isIso_hom
  infer_instance

theorem galois_inv_spm_ringEquiv {κ : Type} [Field κ] (σ : κ ≃+* κ) [IsIso (specMapOfRingHom₂ σ.toRingHom)] :
    inv (specMapOfRingHom₂ σ.toRingHom) = specMapOfRingHom₂ σ.symm.toRingHom := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  simp

section galois
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
include hΛ

theorem gal_ptCl {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (σ : κ ≃+* κ) (γ : X ⟶ X) [IsIso γ]
    [IsIso (specMapOfRingHom₂ σ.toRingHom)] (hγ : γ ≫ f = f ≫ specMapOfRingHom₂ σ.toRingHom) (a : ℕ)
    (ha : ∀ ζ : κ, ζ ^ (l ^ k) = 1 → σ ζ = ζ ^ a)
    {V : SmallScheme₂} (v : V ⟶ X) (h : Fin d → Γ(V, ⊤)) (x : Sp κ ⟶ V) (w : EtaleHypercohomology (done Λ X) (2 * d))
    (H : IsPtCl (l ^ k) hζ f (DerivedArrowOver.id (done Λ X)) v h x w) :
    IsPtCl (l ^ k) hζ f (DerivedArrowOver.id (done Λ X)) (v ≫ inv γ) h (specMapOfRingHom₂ σ.toRingHom ≫ x)
      ((a : Λ) ^ d • (DerivedArrowOver.u γ).act w (2 * d)) := by
  obtain ⟨hv, hx, ⟨A, a', t, c, hA, hc, hca, ht⟩, hz, P, ρ, hρ, P', e', b, c₀, he', hvan, heq, hact, hw⟩ := H
  have : IsOpenImmersion v := hv
  set s := specMapOfRingHom₂ σ.toRingHom with hs
  have hinv : inv γ ≫ f = f ≫ inv s := by
    rw [IsIso.eq_comp_inv, Category.assoc, ← hγ, IsIso.inv_hom_id_assoc]
  have key : (v ≫ inv γ) ≫ 𝟙 X ≫ f = (v ≫ 𝟙 X ≫ f) ≫ inv s := by
    simp only [Category.id_comp, Category.assoc, hinv]
  have hκ := DerivedArrowOver.cart_isCartesianOfDegree γ P'
  obtain ⟨e₂, he₂⟩ := (hκ.bij ((v ≫ inv γ) ≫ 𝟙 X) (v ≫ 𝟙 X) (by simp) 0 0 (by simp) P).2 e'
  obtain ⟨b₂, hb₂⟩ := (hκ.bij (𝟙 X) γ (by simp) (2 * d) (2 * d) (by simp) (done Λ X)).2
    ((DerivedArrowOver.u γ).comp b γ (2 * d))
  simp only at he₂ hb₂
  have hζ' : Prim (l ^ k) (σ.symm ζ) := hζ.map σ.symm.toRingHom
  have hpow : (σ.symm ζ) ^ a = ζ := by
    rw [← ha _ hζ'.1]; simp
  have hcn : cn ((v ≫ inv γ) ≫ 𝟙 X ≫ f) ζ = cn (v ≫ 𝟙 X ≫ f) (σ.symm ζ) := by
    rw [key, galois_inv_spm_ringEquiv, cn_comp_spm]; rfl
  have hth : thom (l ^ k) (hζ.cn ((v ≫ inv γ) ≫ 𝟙 X ≫ f)) h hρ =
      ((a : Λ) ^ d) • thom (l ^ k) (hζ.cn (v ≫ 𝟙 X ≫ f)) h hρ := by
    rw [gal_thom_congr (l ^ k) hcn _ (hζ'.cn (v ≫ 𝟙 X ≫ f)), ← thom_pow (hζ'.cn (v ≫ 𝟙 X ≫ f)) a
      (by rw [← galois_cn_pow, hpow]; exact hζ.cn _)]
    congr 1
    exact gal_thom_congr (l ^ k) (by rw [← galois_cn_pow, hpow]) _ _ h hρ
  refine ⟨inferInstance, ?_, ?_, ?_, P, ρ, hρ, (derivedEtalePullback Λ γ).obj P', e₂, (a : Λ) ^ d • b₂,
    (DerivedArrowOver.cartesianArrow γ P').act c₀ 0, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [he₂]; exact he') hκ, ?_, ?_, ?_, ?_⟩
  · rw [key]
    calc (s ≫ x) ≫ (v ≫ 𝟙 X ≫ f) ≫ inv s = s ≫ (x ≫ v ≫ 𝟙 X ≫ f) ≫ inv s := by
          simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hx, Category.id_comp, IsIso.hom_inv_id]
  · rw [key]
    exact ⟨A, a' ≫ inv s, t, c, gal_isAff_comp_iso hA _, hc, by rw [← Category.assoc, hca], ht⟩
  · rw [hz, gal_range_iso]
  · intro q hq
    refine VanOn.pull hκ hvan q ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    rintro ⟨r, hr⟩
    apply hq
    have e1 : (s ≫ x) ≫ (v ≫ inv γ) ≫ 𝟙 X = s ≫ ((x ≫ v ≫ 𝟙 X) ≫ inv γ) := by simp
    rw [e1, gal_range_iso]
    refine ⟨r, ?_⟩
    rw [Scheme.Hom.comp_apply, hr, gal_inv_apply]
  · apply (hκ.bij ((v ≫ inv γ) ≫ 𝟙 X) (v ≫ 𝟙 X) (by simp) (2 * d) (2 * d) (by simp) (done Λ V)).1
    beta_reduce
    have hU : ((DerivedArrowOver.u (v ≫ inv γ)).comp (DerivedArrowOver.id (done Λ X)) ((v ≫ inv γ) ≫ 𝟙 X) 0).comp (DerivedArrowOver.u γ) (v ≫ 𝟙 X) 0 =
        (DerivedArrowOver.u v).comp (DerivedArrowOver.id (done Λ X)) (v ≫ 𝟙 X) 0 := by
      rw [← DerivedArrowOver.cst_id, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
    rw [hth]
    simp only [DerivedArrowOver.comp_smul, DerivedArrowOver.smul_comp]
    refine congrArg (((a : Λ) ^ d) • ·) ?_
    rw [DerivedArrowOver.comp_assoc _ b₂ (DerivedArrowOver.cartesianArrow γ P') (fg := γ) (b := 2 * d) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), hb₂,
      ← DerivedArrowOver.comp_assoc _ (DerivedArrowOver.u γ) b (ef := v ≫ 𝟙 X) (a := 0) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp),
      hU, heq, DerivedArrowOver.comp_assoc _ e₂ (DerivedArrowOver.cartesianArrow γ P') (fg := v ≫ 𝟙 X) (b := 0) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp), he₂]
  · rw [DerivedArrowOver.act_act e₂ (DerivedArrowOver.cartesianArrow γ P') c₀ (ef := v ≫ 𝟙 X) (a := 0) (b := 0) (d := 0) (by simp) (by simp)
      (by simp) (by simp), he₂, hact]
  · rw [DerivedArrowOver.smul_act, DerivedArrowOver.act_act b₂ (DerivedArrowOver.cartesianArrow γ P') c₀ (ef := γ) (a := 0) (b := 2 * d) (d := 2 * d) (by simp)
      (by simp) (by simp) (by simp), hb₂,
      ← DerivedArrowOver.act_act (DerivedArrowOver.u γ) b c₀ (ef := γ) (a := 2 * d) (b := 2 * d) (d := 2 * d) (by simp) (by simp)
        (by simp) (by simp), ← hw]

theorem gal_galois {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (hf : Good Λ d f) (σ : κ ≃+* κ) (γ : X ⟶ X)
    (hγ : IsPullback γ f f (specMapOfRingHom₂ σ.toRingHom)) (a : ℕ) (ha : ∀ ζ : κ, ζ ^ (l ^ k) = 1 → σ ζ = ζ ^ a)
    (w : EtaleHypercohomology (done Λ X) (2 * d)) :
    (a : Λ) ^ d * gal_t Λ hζ d f ((DerivedArrowOver.u γ).act w (2 * d)) = gal_t Λ hζ d f w := by
  have := isIso_spm_ringEquiv σ
  have : IsIso γ := hγ.isIso_fst_of_isIso
  have hn : Norm (l ^ k) hζ f (DerivedArrowOver.id (done Λ X)) d
      ((a : Λ) ^ d • (gal_t Λ hζ d f ∘ₗ (DerivedArrowOver.u γ).actLinearMap (2 * d) (2 * d))) := fun V v h x w H => by
    have := (gal_t_spec hζ hf).2 _ _ _ _ (gal_ptCl hζ σ γ hγ.w a ha v h x w H)
    rw [map_smul] at this
    exact this
  have := congrArg (fun t => t w) (gal_t_unique hζ hf hn)
  exact this

end galois
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y V W : SmallScheme₂} {l k : ℕ}

theorem gal_loc {c' : V ⟶ W} {w : W ⟶ Y} {g : V ⟶ Y} (hg : c' ≫ w = g) {PX : D Λ V} {PY : D Λ W} {QY : D Λ Y}
    {eY : DerivedArrowOver w 0 PY QY} (heY : eY.IsCartesianOfDegree) (cY : EtaleHypercohomology QY 0) (ρX : EtaleHypercohomology PX 0) {n : ℤ} (bY : DerivedArrowOver (𝟙 Y) n (done Λ Y) QY)
    (θX : DerivedArrowOver (𝟙 V) n (done Λ V) PX) (θY : DerivedArrowOver (𝟙 W) n (done Λ W) PY) (hY : (DerivedArrowOver.u w).comp bY w n = θY.comp eY w n)
    (nat : ∀ ψ : DerivedArrowOver c' 0 PX PY, ψ.comp (eY.act cY 0) c' 0 = ρX.comp (DerivedArrowOver.u c') c' 0 →
      θX.comp ψ c' n = (DerivedArrowOver.u c').comp θY c' n)
    (χ : DerivedArrowOver g 0 PX QY) (hχ : χ.comp cY g 0 = ρX.comp (DerivedArrowOver.u g) g 0) : (DerivedArrowOver.u g).comp bY g n = θX.comp χ g n := by
  obtain ⟨ψ, hψ⟩ := (heY.bij c' g hg 0 0 (by simp) PX).2 χ
  beta_reduce at hψ
  have huw : (DerivedArrowOver.u (Λ := Λ) w).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  have N := nat ψ ((huw.bij c' g hg 0 0 (by simp) PX).1 (by
    beta_reduce
    rw [derivedArrow_comp_assoc_right (eY.act cY 0) (DerivedArrowOver.u w) w 0, DerivedArrowOver.act_comp_u, derivedArrow_comp_assoc_left ψ eY g 0, hψ, hχ,
      derivedArrow_comp_assoc_right (DerivedArrowOver.u c') (DerivedArrowOver.u w) g 0, gal_u_comp]))
  rw [← hψ, derivedArrow_comp_assoc_left θX ψ c' n, N, derivedArrow_comp_assoc_right θY eY w n, ← hY, derivedArrow_comp_assoc_left (DerivedArrowOver.u c') (DerivedArrowOver.u w) g 0, gal_u_comp]

theorem gal_img {A : SmallScheme₂} (x : A ⟶ V) (g : V ⟶ X) : g '' Set.range x = Set.range (x ≫ g) :=
  (Set.range_comp g x).symm

variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) {d : ℕ}
include hΛ

theorem gal_pt (f : Y ⟶ Sp κ) [IsSeparated f] [SmoothOfRelativeDimension d f] (c : X ⟶ Y) [IsFinite c] [Etale c]
    {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P} (hφ : φ.IsPush) (hτ : IsTr φ τ)
    (x : Sp κ ⟶ X) (hx : x ≫ c ≫ f = 𝟙 _) :
    ∃ (V W : SmallScheme₂) (v : V ⟶ X) (w : W ⟶ Y) (h' : Fin d → Γ(V, ⊤)) (h : Fin d → Γ(W, ⊤)) (x' : Sp κ ⟶ V)
      (y : Sp κ ⟶ W) (z : EtaleHypercohomology P (2 * d)), x' ≫ v = x ∧
      IsPtCl (l ^ k) hζ (c ≫ f) (DerivedArrowOver.id (done Λ X)) v h' x' (φ.act z (2 * d)) ∧
      IsPtCl (l ^ k) hζ f (DerivedArrowOver.id (done Λ Y)) w h y (τ.act z (2 * d)) := by
  obtain ⟨W, w, _, _, h, y, hy, ⟨A, a, t, e, hA, he, hea, ht⟩, hz⟩ :=
    exists_chart_at (d := d) f (x ≫ c) (by rw [Category.assoc]; exact hx)
  obtain ⟨V, v, _, c', x', hc', rfl, _, exists_place_above₆⟩ := gal_geom f c x hx w y hy
  have hxy : x' ≫ c' = y := by rw [← cancel_mono w, Category.assoc, hc', hy, Category.assoc]
  have hzer : Zer (fun i => fn c' (h i)) = Set.range x' := by
    rw [zer_fn_fin_eq_preimage, hz]
    ext p
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨_, (exists_place_above₆ p (by rw [← hq, gal_pt_eq q (IsLocalRing.closedPoint κ)])).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, congrArg (fun m => m q) hxy.symm⟩
  have eg : (v ≫ 𝟙 X) ≫ c = c' ≫ w := by rw [Category.comp_id, hc']
  have ey : (x' ≫ v ≫ 𝟙 X) ≫ c = y ≫ w := by rw [Category.comp_id, hy]
  have ef : v ≫ 𝟙 X ≫ c ≫ f = c' ≫ w ≫ 𝟙 Y ≫ f := by
    rw [Category.id_comp, Category.id_comp, ← Category.assoc, ← hc', Category.assoc]
  have hx₁ : (x' ≫ v ≫ 𝟙 X) ≫ c ≫ f = 𝟙 _ := by rw [Category.comp_id]; exact hx
  obtain ⟨wX, HX, -⟩ := exists_ptCl (Λ := Λ) hζ (f := c ≫ f) (gal_isExt0_id X) v (fun i => fn c' (h i)) x'
    (by simpa using hx) ⟨A, a, t, c' ≫ e, hA, inferInstance, by rw [ef, Category.assoc, hea, Category.id_comp],
      fun i => by beta_reduce; rw [← ht i]; rfl⟩ hzer
  obtain ⟨wY, HY, -⟩ := exists_ptCl (Λ := Λ) hζ (f := f) (gal_isExt0_id Y) w h y
    (by rw [Category.id_comp, ← Category.assoc, hy, Category.assoc]; exact hx)
    ⟨A, a, t, e, hA, he, by rw [hea, Category.id_comp], ht⟩ hz
  obtain ⟨-, -, -, -, PX, ρX, hρX, QX, eX, bX, cX, heX, hvX, hqX, haX, hwX⟩ := id HX
  obtain ⟨-, -, -, -, PY, ρY, hρY, QY, eY, bY, cY, heY, hvY, hqY, haY, hwY⟩ := id HY
  rw [gal_u_id] at hqX hqY
  subst haX haY
  have hfib' : ∀ p : V, ((v ≫ 𝟙 X) ≫ c) p = ((x' ≫ v ≫ 𝟙 X) ≫ c) (IsLocalRing.closedPoint κ) →
      p = x' (IsLocalRing.closedPoint κ) := by
    rw [eg, ey]
    exact fun p hp => exists_place_above₆ p (w.isOpenEmbedding.injective hp)
  have hcX : IsRes (Set.range (x' ≫ v ≫ 𝟙 X)) cX := by
    have := gal_isRes (v ≫ 𝟙 X) heX (by rw [hzer, gal_img]; exact hvX) hρX cX rfl
    rwa [hzer, gal_img] at this
  have hcY : IsRes (Set.range ((x' ≫ v ≫ 𝟙 X) ≫ c)) cY := by
    have := gal_isRes (w ≫ 𝟙 Y) heY (by rw [hz, gal_img]; exact hvY) hρY cY rfl
    rw [hz, gal_img] at this
    have e₀ : (x' ≫ v ≫ 𝟙 X) ≫ c = y ≫ w ≫ 𝟙 Y := by rw [ey, Category.comp_id]
    rw [e₀]
    exact this
  have hset : ((v ≫ 𝟙 X) ≫ c) ⁻¹' Set.range ((x' ≫ v ≫ 𝟙 X) ≫ c) = Zer (fun i => fn c' (h i)) := by
    rw [hzer]
    ext p
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨_, (hfib' p (by rw [← hq, gal_pt_eq q (IsLocalRing.closedPoint κ)])).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, rfl⟩
  obtain ⟨z, hz₁, hz₂⟩ := gal_core f c hφ hτ (x' ≫ v ≫ 𝟙 X) hx₁ (v ≫ 𝟙 X)
    (by rintro _ ⟨q, rfl⟩; exact ⟨x' q, rfl⟩)
    (gal_lift f ((v ≫ 𝟙 X) ≫ c) _ (by rw [Category.assoc]; exact hx₁) x' (by simp) hfib') hcX hcY heX
    (by rw [hset]; exact hρX) bX bY _ hqX
    (gal_loc (c' := c') (by rw [eg, Category.comp_id]) heY cY _ bY _ _ hqY fun ψ hψ => by
      have N : ∀ (p : ℤ) (hp : 0 + 2 * (d : ℤ) = p),
          (thom (l ^ k) (hζ.cn (v ≫ 𝟙 X ≫ c ≫ f)) _ hρX).comp ψ c' p =
            (DerivedArrowOver.u c').comp (thom (l ^ k) (hζ.cn (w ≫ 𝟙 Y ≫ f)) h hρY) c' p := by
        intro p hp
        subst hp
        exact thom_nat _ (DerivedArrowOver.u c') ψ hψ _ (by rw [ef]; rfl) (fun _ => rfl) hρX hρY
      exact N _ (zero_add _))
  exact ⟨V, W, v, w, _, h, x', y, z, rfl, by rw [hz₁, ← hwX]; exact HX, by rw [hz₂, ← hwY]; exact HY⟩

theorem gal_trace (f : Y ⟶ Sp κ) (c : X ⟶ Y) [IsFinite c] [Etale c] (hf : Good Λ d f) {P : D Λ Y}
    (φ : DerivedArrowOver c 0 (done Λ X) P) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P) (hφ : φ.IsPush) (hτ : IsTr φ τ) (w : EtaleHypercohomology P (2 * d)) :
    gal_t Λ hζ d f (τ.act w (2 * d)) = gal_t Λ hζ d (c ≫ f) (φ.act w (2 * d)) := by
  have := hf.sm
  have := hf.pr
  have hg : Good Λ d (c ≫ f) :=
    ⟨by simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (c ≫ f)), inferInstance,
      UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral c) hf.pbc⟩
  let E := LinearEquiv.ofBijective (φ.actLinearMap (2 * d) (2 * d)) (hφ.acyc (2 * d) (2 * d) (zero_add _))
  have hE : ∀ z, E.symm (φ.act z (2 * d)) = z := E.symm_apply_apply
  have hn : Norm (l ^ k) hζ (c ≫ f) (DerivedArrowOver.id (done Λ X)) d
      (gal_t Λ hζ d f ∘ₗ τ.actLinearMap (2 * d) (2 * d) ∘ₗ E.symm.toLinearMap) := fun V v h x w' H => by
    obtain ⟨V', W, v', w, h', h₀, x', y, z, e, HX, HY⟩ := gal_pt (d := d) hζ f c hφ hτ (x ≫ v)
      (by simpa using H.2.1)
    rw [IsPtCl.indep hζ (gal_isExt0_id X) H HX e.symm]
    show gal_t Λ hζ d f (τ.act (E.symm (φ.act z (2 * d))) (2 * d)) = 1
    rw [hE]
    exact (gal_t_spec hζ hf).2 _ _ _ _ HY
  rw [← gal_t_unique hζ hg hn]
  show _ = gal_t Λ hζ d f (τ.act (E.symm (φ.act w (2 * d))) (2 * d))
  rw [hE]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ
theorem poincare_gal (hl : (l : κ) ≠ 0) (d : ℕ) : ∃ t : ∀ ⦃X : SmallScheme₂⦄ (_ : X ⟶ Sp κ), EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ,
    (∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), Good Λ d f → Perfect (t f)) ∧
    (∀ ⦃X Y : SmallScheme₂⦄ (f : Y ⟶ Sp κ) (c : X ⟶ Y) [IsFinite c] [Etale c], Good Λ d f → ∀ ⦃P : D Λ Y⦄
      (φ : DerivedArrowOver c 0 (done Λ X) P) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P), φ.IsPush → IsTr φ τ →
      ∀ w : EtaleHypercohomology P (2 * d), t f (τ.act w _) = t (c ≫ f) (φ.act w _)) ∧
    ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), Good Λ d f → ∀ (σ : κ ≃+* κ) (γ : X ⟶ X), IsPullback γ f f (specMapOfRingHom₂ σ.toRingHom) →
      ∀ a : ℕ, (∀ ζ : κ, ζ ^ (l ^ k) = 1 → σ ζ = ζ ^ a) → ∀ w : EtaleHypercohomology (done Λ X) (2 * d),
        (a : Λ) ^ d * t f ((DerivedArrowOver.u γ).act w _) = t f w := by
  obtain ⟨ζ, hζ⟩ := gal_prim (κ := κ) (n := l ^ k) (pow_ne_zero _ hΛ.pr.ne_zero)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hl)
  exact ⟨gal_t Λ hζ d, fun _ _ h => gal_t_perfect hζ h,
    fun _ _ f c _ _ h _ φ τ hφ hτ w => gal_trace hζ f c h φ τ hφ hτ w,
    fun _ _ h σ γ hγ a ha w => gal_galois hζ h σ γ hγ a ha w⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k]
include hΛ
section field
variable {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
include hl
theorem subsingleton_cohomology_of_trdeg_le_of_two_mul_lt (f : X ⟶ Sp κ) [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) (d : ℕ)
    (hd : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
      Algebra.trdeg κ Ω ≤ d) (F : Sh Λ X) (n : ℤ) (hn : 2 * d < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) :=
  cohomologicalDimension_le_of_trdeg hl hf isClosed_univ (fun Ω _ _ x a b _ => hd Ω x a b) _ 0 0 (fun _ hx => (hx trivial).elim) n (by omega)
theorem poincare' (d : ℕ) : ∃ t : ∀ ⦃X : SmallScheme₂⦄ (_ : X ⟶ Sp κ), EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ,
    (∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), Good Λ d f → Perfect (t f)) ∧
    ∀ ⦃X Y : SmallScheme₂⦄ (f : Y ⟶ Sp κ) (c : X ⟶ Y) [IsFinite c] [Etale c], Good Λ d f → ∀ ⦃P : D Λ Y⦄
      (φ : DerivedArrowOver c 0 (done Λ X) P) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P), φ.IsPush → IsTr φ τ →
      ∀ w : EtaleHypercohomology P (2 * d), t f (τ.act w _) = t (c ≫ f) (φ.act w _) := by
  obtain ⟨t, h₁, h₂, -⟩ := poincare_gal (Λ := Λ) hl d
  exact ⟨t, h₁, h₂⟩
theorem poincare_open' {d : ℕ} {U : SmallScheme₂} (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Sp κ) [IsProper f] (hf : UniversalPushforwardBaseChange Λ f)
    [SmoothOfRelativeDimension d (j ≫ f)] {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0) :
    ∃ t : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ, ∀ (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b], VanOn B (Set.range j)ᶜ →
      ∀ (i m : ℤ) (h : m + i = 2 * d),
      Function.Bijective fun v : DerivedArrowOver (𝟙 X) m J B => (t ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology B i)) := by
  obtain ⟨ζ, hζ⟩ := gal_prim (κ := κ) (n := l ^ k) (pow_ne_zero _ hΛ.pr.ne_zero)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hl)
  obtain ⟨t, h, -⟩ := pd_open (d := d) hζ hf he
  exact ⟨t, h⟩
end field
end EtaleCohomologyTheory
end
end
