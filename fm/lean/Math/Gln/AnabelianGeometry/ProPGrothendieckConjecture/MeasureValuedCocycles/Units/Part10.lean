import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Units.Part01

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
open scoped nonZeroDivisors Pointwise

theorem ac_lift {A B : Type} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B] (φ : Ideal A → Ideal B)
    (hm : ∀ I J, φ (I * J) = φ I * φ J) (h0 : ∀ I, I ≠ 0 → φ I ≠ 0) (hp : ∀ a, ∃ b, φ (Ideal.span {a}) = Ideal.span {b}) :
    ∃ f : ClassGroup A →* ClassGroup B, ∀ I hI h, f (ClassGroup.mk0 ⟨I, hI⟩) = ClassGroup.mk0 ⟨φ I, h⟩ := by
  let ψ : (Ideal A)⁰ → ClassGroup B := fun I => ClassGroup.mk0 ⟨φ I, mem_nonZeroDivisors_of_ne_zero (h0 _ (nonZeroDivisors.ne_zero I.2))⟩
  have e : ∀ I J, ClassGroup.mk0 I = ClassGroup.mk0 J → ψ I = ψ J := by
    intro I J h
    obtain ⟨x, y, hx, hy, h⟩ := ClassGroup.mk0_eq_mk0_iff.1 h
    obtain ⟨a, ha⟩ := hp x
    obtain ⟨b, hb⟩ := hp y
    refine ClassGroup.mk0_eq_mk0_iff.2 ⟨a, b, ?_, ?_, ?_⟩
    · rintro rfl
      exact h0 (Ideal.span {x}) (by simpa using hx) (by simpa using ha)
    · rintro rfl
      exact h0 (Ideal.span {y}) (by simpa using hy) (by simpa using hb)
    · change _ * φ _ = _ * φ _
      rw [← ha, ← hb, ← hm, ← hm, h]
  have m : ∀ I J, ψ (I * J) = ψ I * ψ J := by
    intro I J
    simp only [ψ, ← map_mul]
    exact congrArg _ (Subtype.ext (hm _ _))
  choose r hr using ClassGroup.mk0_surjective (R := A)
  refine ⟨MonoidHom.mk' (fun c => ψ (r c)) fun a b => ?_, fun I hI h => e _ ⟨I, hI⟩ (hr _)⟩
  rw [← m]
  exact e _ _ (by rw [map_mul, hr, hr, hr])

theorem ac_card {G Q : Type} [Group G] [Finite G] [Finite Q] (S K : Subgroup G) (f : S → Q) (h : ∀ a b, f a = f b → a.1 / b.1 ∈ K) :
    Nat.card S ≤ Nat.card K * Nat.card Q := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun a => ((⟨_, h a (Function.invFun f (f a)) (Function.invFun_eq ⟨a, rfl⟩).symm⟩ : K), f a)) ?_
  intro a b hab
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
  rw [hab.2] at hab
  exact Subtype.ext (div_left_injective hab.1)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]

theorem ac_coe (z : 𝓞 L) : ((∏ g : L ≃ₐ[F] L, g • z : 𝓞 L) : L) = algebraMap F L (Algebra.norm F (z : L)) := by
  rw [Algebra.norm_eq_prod_automorphisms, RingOfIntegers.coe_eq_algebraMap, map_prod]
  rfl

theorem ac_int (z : 𝓞 L) : algebraMap (𝓞 F) (𝓞 L) (Algebra.intNorm (𝓞 F) (𝓞 L) z) = ∏ g : L ≃ₐ[F] L, g • z := by
  ext
  rw [ac_coe, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← Algebra.algebraMap_intNorm (A := 𝓞 F) (K := F) (L := L)]
  rfl

theorem hilbert90_ringOfIntegers (σ : L ≃ₐ[F] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (p q : 𝓞 L) (hq : q ≠ 0)
    (h : ∏ g : L ≃ₐ[F] L, g • p = ∏ g : L ≃ₐ[F] L, g • q) : ∃ w : 𝓞 L, w ≠ 0 ∧ p * σ • w = q * w := by
  have : IsCyclic (L ≃ₐ[F] L) := ⟨σ, hσ⟩
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have h1 : Algebra.norm F (p : L) = Algebra.norm F (q : L) := (algebraMap F L).injective (by rw [← ac_coe, ← ac_coe, h])
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ (x := (p : L) / q) (by
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, h1, mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.2 hq')])
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have := Algebra.IsAlgebraic.trans ℤ ℚ L
  obtain ⟨m, hm, hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (y : L)).exists_integral_multiple
  refine ⟨⟨_, hi⟩, fun h0 => ?_, ?_⟩
  · have : m • (y : L) = 0 := congrArg Subtype.val h0
    simp [hm] at this
  · ext
    change (p : L) * σ (m • (y : L)) = (q : L) * (m • (y : L))
    rw [div_eq_div_iff (by simp) hq'] at hy
    rw [map_zsmul, mul_smul_comm, ← hy, mul_smul_comm, mul_comm]

theorem ac_desc (h1 : H1) (σ : L ≃ₐ[F] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (hI : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥)
    (I : Ideal (𝓞 L)) (h0 : I ≠ 0) (h : σ • I = I) : ∃ I₀ : Ideal (𝓞 F), I₀ ≠ 0 ∧ I = I₀.map (algebraMap _ _) := by
  obtain ⟨J, hJ⟩ := h1 F L hI I fun g a ha => by
    have : g • I = I := (Subgroup.zpowers_le (H := MulAction.stabilizer _ I)).2 h (hσ g)
    exact this ▸ Ideal.smul_mem_pointwise_smul g a I ha
  refine ⟨J, ?_, hJ⟩
  rintro rfl
  exact h0 (by simpa using hJ)

omit [NumberField F] [NumberField L] [IsGalois F L] in
theorem ac_span (σ : L ≃ₐ[F] L) (a : 𝓞 L) : σ • Ideal.span {a} = Ideal.span {σ • a} := by
  rw [Ideal.smul_closure, Set.smul_set_singleton]

omit [NumberField F] [NumberField L] [IsGalois F L] in
theorem ac_fix (g : L ≃ₐ[F] L) (x : 𝓞 F) : g • algebraMap (𝓞 F) (𝓞 L) x = algebraMap _ _ x :=
  Subtype.ext (g.commutes (x : F))

theorem ac_B (σ : L ≃ₐ[F] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (hI : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥)
    (D N : (𝓞 L)ˣ →* (𝓞 L)ˣ) (hD : ∀ u, ((D u * u : (𝓞 L)ˣ) : 𝓞 L) = σ • (u : 𝓞 L)) (hN : ∀ u, (N u : 𝓞 L) = ∏ g : L ≃ₐ[F] L, g • (u : 𝓞 L))
    (j : ClassGroup (𝓞 F) →* ClassGroup (𝓞 L)) (hj : ∀ I hI h, j (ClassGroup.mk0 ⟨I, hI⟩) = ClassGroup.mk0 ⟨I.map (algebraMap _ _), h⟩) :
    D.range.relIndex N.ker ≤ Nat.card j.ker := by
  have ex : ∀ u : N.ker, ∃ (c : j.ker) (a : 𝓞 L) (I : (Ideal (𝓞 F))⁰), a ≠ 0 ∧
      Ideal.span {a} = (I : Ideal (𝓞 F)).map (algebraMap _ _) ∧ ClassGroup.mk0 I = c ∧ (u.1 : 𝓞 L) * σ • a = a := by
    intro u
    obtain ⟨a, ha0, ha⟩ := hilbert90_ringOfIntegers σ hσ (u.1 : 𝓞 L) 1 one_ne_zero (by rw [← hN, MonoidHom.mem_ker.1 u.2]; simp)
    rw [one_mul] at ha
    have s0 : Ideal.span {a} ≠ 0 := by simpa using ha0
    obtain ⟨I, hI0, hIa⟩ := ac_desc thH1 σ hσ hI (Ideal.span {a}) s0 (by
      rw [ac_span, Ideal.span_singleton_eq_span_singleton]
      exact ⟨u.1, by rw [mul_comm, ha]⟩)
    refine ⟨⟨ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩, ?_⟩, a, ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩, ha0, hIa, rfl, ha⟩
    rw [MonoidHom.mem_ker, hj _ _ (mem_nonZeroDivisors_of_ne_zero (hIa ▸ s0)), ClassGroup.mk0_eq_one_iff, ← hIa]
    exact ⟨a, rfl⟩
  choose f hf using ex
  refine Nat.card_le_card_of_injective (fun q => f q.out) fun q q' h => ?_
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq, Subgroup.mem_subgroupOf]
  obtain ⟨a, I, ha0, hIa, hc, ha⟩ := hf q.out
  obtain ⟨a', I', ha0', hIa', hc', ha'⟩ := hf q'.out
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 (hc'.trans ((congrArg Subtype.val h).symm.trans hc.symm))
  have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) hxy
  rw [Ideal.map_mul, Ideal.map_mul, ← hIa', ← hIa, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton] at this
  obtain ⟨ε, hε⟩ := this
  refine ⟨ε, ?_⟩
  have h2 := congrArg (σ • ·) hε
  simp only [smul_mul', ac_fix] at h2
  have hx' : algebraMap (𝓞 F) (𝓞 L) x ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hx
  rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_inv_mul_iff_mul_eq, ← mul_left_inj ε, mul_assoc]
  ext1
  rw [Units.val_mul, hD, Units.val_mul]
  generalize (q.out.1 : 𝓞 L) = u at *
  generalize (q'.out.1 : 𝓞 L) = u' at *
  apply mul_left_cancel₀ (mul_ne_zero hx' ha0')
  linear_combination u * u' * h2 - u' * hε + algebraMap (𝓞 F) (𝓞 L) y * u' * ha - algebraMap (𝓞 F) (𝓞 L) x * (σ • (ε : 𝓞 L)) * u * ha'

theorem ac_A (σ : L ≃ₐ[F] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (hI : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥)
    (D N : (𝓞 L)ˣ →* (𝓞 L)ˣ) (hD : ∀ u, ((D u * u : (𝓞 L)ˣ) : 𝓞 L) = σ • (u : 𝓞 L)) (hN : ∀ u, (N u : 𝓞 L) = ∏ g : L ≃ₐ[F] L, g • (u : 𝓞 L))
    (j : ClassGroup (𝓞 F) →* ClassGroup (𝓞 L)) (hj : ∀ I hI h, j (ClassGroup.mk0 ⟨I, hI⟩) = ClassGroup.mk0 ⟨I.map (algebraMap _ _), h⟩)
    (S : Subgroup (ClassGroup (𝓞 L))) (hS : ∀ I hI h, ClassGroup.mk0 ⟨I, hI⟩ ∈ S → ClassGroup.mk0 ⟨σ • I, h⟩ = ClassGroup.mk0 ⟨I, hI⟩)
    (h0 : N.range.relIndex D.ker ≠ 0) : Nat.card S ≤ Nat.card j.range * N.range.relIndex D.ker := by
  have ex : ∀ c : S, ∃ (u : D.ker) (x y : 𝓞 L) (I : (Ideal (𝓞 L))⁰), x ≠ 0 ∧ y ≠ 0 ∧ ClassGroup.mk0 I = c ∧
      Ideal.span {x} * σ • I.1 = Ideal.span {y} * I.1 ∧ (∏ g : L ≃ₐ[F] L, g • x) * u.1 = ∏ g : L ≃ₐ[F] L, g • y := by
    intro c
    obtain ⟨I, hc⟩ := ClassGroup.mk0_surjective c.1
    have I0 : I.1 ≠ 0 := nonZeroDivisors.ne_zero I.2
    obtain ⟨x, y, hx, hy, h⟩ := ClassGroup.mk0_eq_mk0_iff.1 (hS I.1 I.2 (mem_nonZeroDivisors_of_ne_zero ((smul_ne_zero_iff_ne σ).2 I0)) (hc ▸ c.2))
    have h' := congrArg (Ideal.relNorm (𝓞 F)) h
    rw [map_mul, map_mul, Ideal.relNorm_smul, mul_left_inj' (mt Ideal.relNorm_eq_bot_iff.1 I0), Ideal.relNorm_singleton,
      Ideal.relNorm_singleton, Ideal.span_singleton_eq_span_singleton] at h'
    obtain ⟨v, hv⟩ := h'
    refine ⟨⟨Units.map (algebraMap (𝓞 F) (𝓞 L)).toMonoidHom v, ?_⟩, x, y, I, hx, hy, hc, h, ?_⟩
    · rw [MonoidHom.mem_ker, ← mul_eq_right]
      ext1
      rw [hD]
      exact ac_fix σ _
    · rw [← ac_int, ← ac_int, ← hv, map_mul]
      rfl
  choose f hf using ex
  have : Finite (D.ker ⧸ N.range.subgroupOf D.ker) := Nat.finite_of_card_ne_zero h0
  refine ac_card S j.range (fun c => (QuotientGroup.mk (f c) : D.ker ⧸ N.range.subgroupOf D.ker)) fun c c' h => ?_
  obtain ⟨x, y, I, hx, hy, hc, h1, h2⟩ := hf c
  obtain ⟨x', y', I', hx', hy', hc', h1', h2'⟩ := hf c'
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  obtain ⟨v, hv⟩ := h
  rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_inv_mul_iff_mul_eq] at hv
  have hv' := congrArg Units.val hv
  rw [Units.val_mul, hN] at hv'
  obtain ⟨w, hw0, hw⟩ := hilbert90_ringOfIntegers σ hσ (x' * y * v) (y' * x) (mul_ne_zero hy' hx) (by
    simp only [smul_mul', Finset.prod_mul_distrib]
    rw [← h2, ← h2', ← hv']
    ring)
  have I0 : I.1 ≠ 0 := nonZeroDivisors.ne_zero I.2
  have I0' : I'.1 ≠ 0 := nonZeroDivisors.ne_zero I'.2
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 (Ideal.absNorm_mem I'.1)
  have a0 : ((Ideal.absNorm I'.1 : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 I0')
  have fa : σ • ((Ideal.absNorm I'.1 : ℕ) : 𝓞 L) = (Ideal.absNorm I'.1 : ℕ) := map_natCast (MulSemiringAction.toRingHom _ _ σ) _
  generalize ((Ideal.absNorm I'.1 : ℕ) : 𝓞 L) = a at *
  have sp : ∀ {z : 𝓞 L}, z ≠ 0 → Ideal.span {z} ≠ 0 := fun h => by simpa using h
  have J0 : J ≠ 0 := by rintro rfl; exact sp a0 (by simpa using hJ)
  have hJ' : Ideal.span {a} = σ • I'.1 * σ • J := by rw [← smul_mul', ← hJ, ac_span, fa]
  have e : Ideal.span {x'} * Ideal.span {y} * Ideal.span {σ • w} = Ideal.span {y'} * Ideal.span {x} * Ideal.span {w} := by
    simp only [Ideal.span_singleton_mul_span_singleton]
    rw [Ideal.span_singleton_eq_span_singleton]
    exact ⟨v, by rw [← hw]; ring⟩
  have M0 := mul_ne_zero (mul_ne_zero (sp hw0) I0) J0
  obtain ⟨T, T0, hT⟩ := ac_desc thH1 σ hσ hI _ M0 (by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sp hx) (sp hy')) I0')
    rw [smul_mul', smul_mul', ac_span]
    calc _ = (Ideal.span {x} * σ • I.1) * (Ideal.span {y'} * I'.1) * Ideal.span {σ • w} * σ • J := by ring
      _ = (Ideal.span {x'} * Ideal.span {y} * Ideal.span {σ • w}) * I.1 * (σ • I'.1 * σ • J) := by rw [h1, ← h1']; ring
      _ = _ := by rw [e, ← hJ', hJ]; ring)
  refine ⟨ClassGroup.mk0 ⟨T, mem_nonZeroDivisors_of_ne_zero T0⟩, ?_⟩
  rw [hj _ _ (mem_nonZeroDivisors_of_ne_zero (hT ▸ M0)), eq_div_iff_mul_eq', ← hc, ← hc', ← map_mul, ClassGroup.mk0_eq_mk0_iff]
  refine ⟨1, w * a, one_ne_zero, mul_ne_zero hw0 a0, ?_⟩
  change _ * (T.map _ * I'.1) = _
  rw [← hT, ← Ideal.span_singleton_mul_span_singleton, hJ, Ideal.span_singleton_one, ← Ideal.one_eq_top]
  ring

theorem ambiguous_classes_of_herbrand_quotient_units : HerbrandQuotientUnits → AmbiguousClasses := by
  intro hu F L _ _ _ _ _ _ _ _ hI
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  let ac : (L ≃ₐ[F] L) → (𝓞 L)ˣ →* (𝓞 L)ˣ := fun g => Units.map (MulDistribMulAction.toMonoidHom (𝓞 L) g)
  have hD : ∀ u, (((ac σ / MonoidHom.id _ : (𝓞 L)ˣ →* (𝓞 L)ˣ) u * u : (𝓞 L)ˣ) : 𝓞 L) = σ • (u : 𝓞 L) := fun u => by simp [ac]
  have hN : ∀ u, ((∏ g, ac g) u : 𝓞 L) = ∏ g : L ≃ₐ[F] L, g • (u : 𝓞 L) := fun u => by simp [ac]
  obtain ⟨h0, h1⟩ := hu F L σ _ _ hσ hD hN
  obtain ⟨j, hj⟩ := ac_lift (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) (Ideal.map_mul _)
    (fun I h => mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).1 h)
    (fun a => ⟨_, by rw [Ideal.map_span, Set.image_singleton]⟩)
  have n0 : ∀ I : Ideal (𝓞 L), I ≠ 0 → Ideal.relNorm (𝓞 F) I ≠ 0 := fun I h => mt Ideal.relNorm_eq_bot_iff.1 h
  obtain ⟨nm, hn⟩ := ac_lift (Ideal.relNorm (𝓞 F) (S := 𝓞 L)) (map_mul _) n0 (fun a => ⟨_, Ideal.relNorm_singleton _ a⟩)
  obtain ⟨s, hs⟩ := ac_lift (fun I : Ideal (𝓞 L) => σ • I) (smul_mul' σ) (fun I h => (smul_ne_zero_iff_ne σ).2 h) (fun a => ⟨_, ac_span σ a⟩)
  have kA := ac_A σ hσ hI _ _ hD hN j hj (s / MonoidHom.id (ClassGroup (𝓞 L))).ker (fun I hI h hm => by
    rw [← hs I hI h]
    exact div_eq_one.1 (MonoidHom.mem_ker.1 hm)) h0
  have kB := ac_B σ hσ hI _ _ hD hN j hj
  have le : (s / MonoidHom.id (ClassGroup (𝓞 L))).range ≤ nm.ker := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
    have I0 := nonZeroDivisors.ne_zero hI
    have I1 := (smul_ne_zero_iff_ne σ).2 I0
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, map_div, div_eq_one, hs _ _ (mem_nonZeroDivisors_of_ne_zero I1), MonoidHom.id_apply,
      hn _ _ (mem_nonZeroDivisors_of_ne_zero (n0 _ I0)), hn _ _ (mem_nonZeroDivisors_of_ne_zero (n0 _ I1))]
    exact congrArg _ (Subtype.ext (Ideal.relNorm_smul _ _ _))
  have k1 : Nat.card nm.range ≤ Nat.card (s / MonoidHom.id (ClassGroup (𝓞 L))).ker := by
    rw [← Subgroup.index_ker]
    refine (Subgroup.index_antitone le).trans (le_of_eq ?_)
    generalize (s / MonoidHom.id (ClassGroup (𝓞 L))) = δ
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := δ.range))
    rw [Subgroup.card_mul_index, ← Subgroup.index_ker, Subgroup.index_mul_card]
  refine ⟨nm.range, ?_, fun J h => ⟨_, hn J (mem_nonZeroDivisors_of_ne_zero ?_) h⟩⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := nm.range))
    rw [Subgroup.card_mul_index, ← j.ker.index_mul_card, Subgroup.index_ker]
    refine (Nat.mul_le_mul_right _ (k1.trans kA)).trans ?_
    rw [mul_assoc, mul_comm _ (Module.finrank F L), ← h1]
    exact Nat.mul_le_mul_left _ kB
  · rintro rfl
    exact nonZeroDivisors.ne_zero h (map_zero _)
end ProPGrothendieck.MeasureValuedCocycles
