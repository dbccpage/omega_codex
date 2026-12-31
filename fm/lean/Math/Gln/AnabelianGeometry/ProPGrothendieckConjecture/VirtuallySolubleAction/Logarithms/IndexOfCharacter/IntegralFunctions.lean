import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.HenselCorrection

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries ProPGrothendieck.IR Filter Topology Matrix
open scoped MvPowerSeries.WithPiTopology Classical
theorem sub_mem_span_pow_succ_of_mem_span_pow {R : Type} [CommRing R] (σ : R →+* R) (s : Set R) (h0 : ∀ a, σ a - a ∈ Ideal.span s) (h1 : ∀ a ∈ s, σ a - a ∈ Ideal.span s ^ 2) (d) : ∀ a ∈ Ideal.span s ^ d, σ a - a ∈ Ideal.span s ^ (d + 1) := by
  have e : ∀ a b, σ (a * b) - a * b = (σ a - a + a) * (σ b - b) + (σ a - a) * b := fun a b => by rw [map_mul]; ring
  have one : ∀ a ∈ Ideal.span s, σ a - a ∈ Ideal.span s ^ 2 := fun a m => by
    induction m using Submodule.span_induction with
    | mem a m => exact h1 a m
    | zero => simp
    | add a b _ _ u v => rw [map_add, add_sub_add_comm]; exact add_mem u v
    | smul a b m u => rw [smul_eq_mul, e]; exact add_mem (Ideal.mul_mem_left _ _ u) (pow_two (Ideal.span s) ▸ Ideal.mul_mem_mul (h0 a) m)
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    intro a m
    rw [pow_succ] at m
    refine Submodule.mul_induction_on m (fun a u b v => ?_) fun a b u v => by rw [map_add, add_sub_add_comm]; exact add_mem u v
    rw [e]
    exact add_mem (pow_add (Ideal.span s) d 2 ▸ Ideal.mul_mem_mul (add_mem (Ideal.pow_le_pow_right (Nat.le_succ d) (ih a u)) u) (one b v)) (pow_succ (Ideal.span s) (d + 1) ▸ Ideal.mul_mem_mul (ih a u) v)
theorem span_pow_card_mul_le_of_pow_mem {R : Type} [CommRing R] (T : Ideal R) (q : ℕ) (s : Finset R) : (∀ a ∈ s, a ^ q ∈ T) → Ideal.span (s : Set R) ^ (s.card * q + 1) ≤ T := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n ih =>
    intro h
    rw [Finset.coe_insert, Ideal.span_insert, Finset.card_insert_of_notMem n, show (s.card + 1) * q + 1 = q + (s.card * q + 1) by ring]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ (ih fun b m => h b (Finset.mem_insert_of_mem m)))
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact h a (Finset.mem_insert_self ..)
theorem pow_prime_pow_sub_congr_mod_subgroup {p : ℕ} (hp : p.Prime) {M : Type} [AddCommGroup M] (Ψ : Module.End ℤ M) (K : AddSubgroup M) (k : ∀ a ∈ K, Ψ a ∈ K) (h : ∀ a, ∃ b, Ψ a - a - p • b ∈ K) (j) :
    ∀ a, ∃ b, (Ψ ^ p ^ j) a - a - p ^ (j + 1) • b ∈ K := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro a
    obtain ⟨D, hD⟩ : ∃ D, Ψ ^ p ^ j = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
    have kD : ∀ a ∈ K, D a ∈ K := fun a m => by
      have : ∀ n, (Ψ ^ n) a ∈ K := fun n => by
        induction n with
        | zero => exact m
        | succ n i => rw [pow_succ']; exact k _ i
      simpa [hD] using sub_mem (this (p ^ j)) m
    simp only [hD, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left] at ih
    obtain ⟨r, e⟩ := (Commute.one_left D).exists_add_pow_prime_eq hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp.two_le
    obtain ⟨b, hb⟩ := ih ((D ^ q) a)
    obtain ⟨c, hc⟩ := ih ((2 + q) ^ j • b + r a)
    refine ⟨c, ?_⟩
    convert add_mem (kD _ hb) (nsmul_mem hc (2 + q)) using 1
    rw [pow_succ _ j, pow_mul, hD, e, one_pow, pow_add D, pow_two, mul_one, mul_assoc, mul_assoc, ← nsmul_eq_mul]
    simp only [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, LinearMap.smul_apply, map_sub, map_add, map_nsmul, pow_succ]
    module
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]
theorem exists_iterate_vecMul_sub_mem₂ (σ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℤ_[p]) (c : Continuous σ) (J : Matrix I I (MvPowerSeries I ℤ_[p])) (hX : ∀ i, σ (X i) = ∑ j, J i j * X j)
    (hJ : ∀ i j, (p : ℤ_[p]) ∣ constantCoeff ((J - 1) i j)) : ∃ c, ∀ n (K : Ideal (MvPowerSeries I ℤ_[p])), (∀ a ∈ K, σ a ∈ K) → (∀ i, (1 + X i) ^ p ^ n - 1 ∈ K) →
      ∀ j α, ∃ β : I → _, ∀ i, (fun α => (σ ∘ α) ᵥ* J)^[p ^ (n + c + j)] α i - α i - p ^ j * β i ∈ K := by
  let s : Finset (MvPowerSeries I ℤ_[p]) := insert (p : MvPowerSeries I ℤ_[p]) (Finset.univ.image X)
  let m := Ideal.span (s : Set (MvPowerSeries I ℤ_[p]))
  have mX : ∀ i, X i ∈ m := fun i => Ideal.subset_span (by simp [s])
  have mp : (p : MvPowerSeries I ℤ_[p]) ∈ m := Ideal.subset_span (by simp [s])
  have m0 : ∀ a, constantCoeff a = 0 → a ∈ m := fun a h => (SurfaceGroupOuterActions.B.ker_constantCoeff_eq_span_range_X.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 mX))) h
  have mJ : ∀ i j, (J - 1) i j ∈ m := fun i j => by
    obtain ⟨d, e⟩ := hJ i j
    exact (sub_add_cancel ((J - 1) i j) ((p : MvPowerSeries I ℤ_[p]) * C d)).subst (motive := (· ∈ m)) (add_mem (m0 _ (by rw [map_sub, e]; simp)) (m.mul_mem_right (C d) mp))
  have cc : (constantCoeff (σ := I) (R := ℤ_[p])).comp σ = constantCoeff := continuous_eval_mvPowerSeries_ext ((WithPiTopology.continuous_constantCoeff _).comp c) (WithPiTopology.continuous_constantCoeff _) fun i => by simp [hX]
  have up := sub_mem_span_pow_succ_of_mem_span_pow σ s (fun a => m0 _ (by rw [map_sub]; exact sub_eq_zero.2 (RingHom.congr_fun cc a))) (fun a h => by
    obtain rfl | ⟨i, rfl⟩ : a = p ∨ ∃ i, X i = a := by simpa [s] using h
    · simp
    · rw [show σ (X i) - X i = ∑ j, (J - 1) i j * X j by simp [hX, sub_mul, one_apply], pow_two]
      exact sum_mem fun j _ => Ideal.mul_mem_mul (mJ i j) (mX j))
  let Φ : Module.End ℤ (I → MvPowerSeries I ℤ_[p]) := (AddMonoidHom.mk' (fun α => (σ ∘ α) ᵥ* J) fun a b => by rw [← add_vecMul]; congr 1; exact funext fun i => map_add σ _ _).toIntLinearMap
  have dn : ∀ d α i, ((Φ - 1) ^ d) α i ∈ m ^ d := fun d α => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro i
      rw [pow_succ' (Φ - 1), Module.End.mul_apply]
      generalize ((Φ - 1) ^ d) α = β at ih
      rw [show (Φ - 1) β i = σ (β i) - β i + ∑ l, (σ (β l) - β l + β l) * (J - 1) l i by simp [Φ, vecMul, dotProduct, mul_sub, one_apply]]
      exact add_mem (up d _ (ih i)) (sum_mem fun l _ => pow_succ m d ▸ Ideal.mul_mem_mul (add_mem (Ideal.pow_le_pow_right (Nat.le_succ d) (up d _ (ih l))) (ih l)) (mJ l i))
  refine ⟨s.card, fun n K k x j α => ?_⟩
  have ni : m ^ p ^ (n + s.card) ≤ Ideal.span {(p : MvPowerSeries I ℤ_[p])} ⊔ K := (Ideal.pow_le_pow_right (by
    have := Nat.lt_pow_self (n := s.card) hp.out.one_lt
    have := Nat.one_le_pow n _ hp.out.pos
    rw [pow_add]; nlinarith)).trans (span_pow_card_mul_le_of_pow_mem _ (p ^ n) s fun a h => by
    obtain rfl | ⟨i, rfl⟩ : a = p ∨ ∃ i, X i = a := by simpa [s] using h
    · exact Ideal.mem_sup_left (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (pow_pos hp.out.pos n))
    · obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (1 : MvPowerSeries I ℤ_[p]) (X i) n
      exact Ideal.mem_span_singleton_sup.2 ⟨-(X i * r), _, x i, by rw [e]; ring⟩)
  have kΦ : ∀ d, ∀ a ∈ AddSubgroup.pi Set.univ fun _ : I => K.toAddSubgroup, (Φ ^ d) a ∈ AddSubgroup.pi Set.univ fun _ : I => K.toAddSubgroup := fun d a h => by
    induction d with
    | zero => exact h
    | succ d ih => rw [pow_succ']; exact fun i _ => K.sum_mem fun l _ => K.mul_mem_right _ (k _ (ih l trivial))
  obtain ⟨β, h⟩ := pow_prime_pow_sub_congr_mod_subgroup hp.out (Φ ^ p ^ (n + s.card)) _ (kΦ _) (fun a => by
    obtain ⟨r, e⟩ := (Commute.one_left (Φ - 1)).exists_add_pow_prime_pow_eq hp.out (n + s.card)
    choose u v h1 h2 using fun i => Ideal.mem_span_singleton_sup.1 (ni (dn _ a i))
    refine ⟨u + ((Φ - 1) * r) a, fun i _ => ?_⟩
    rw [add_sub_cancel, one_pow, mul_one, mul_assoc, ← nsmul_eq_mul] at e
    show (_ : MvPowerSeries I ℤ_[p]) ∈ K
    convert h1 i using 1
    rw [e]
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ← h2]
    simp only [nsmul_eq_mul]
    ring) j α
  refine ⟨p • β, fun i => ?_⟩
  convert h i trivial using 1
  rw [← pow_mul, ← pow_add, Module.End.pow_apply]
  simp [pow_succ, mul_assoc, Φ]
theorem exists_end_trace_sq_eq_commutator {K Z : Type} [Field K] [AddCommGroup Z] [Module K Z] (ι : Z →ₗ[K] I → K) (inj : Function.Injective ι) (μ : (I → K) →ₗ[K] K) (h : ∀ w, μ w = 0 ↔ w ∈ LinearMap.range ι) (M N : Matrix I I K)
    (hM : ∀ c, M *ᵥ ι c ∈ LinearMap.range ι) (hN : ∀ c, N *ᵥ ι c ∈ LinearMap.range ι) : ∃ A : Module.End K Z, (∀ c, ι (A c) = (M * N - N * M) *ᵥ ι c) ∧ LinearMap.trace _ _ (A ^ 2) = ((M * N - N * M) ^ 2).trace := by
  have k : ∀ M : Matrix I I K, (∀ c, M *ᵥ ι c ∈ LinearMap.range ι) → ∃ s, ∀ w, μ (M *ᵥ w) = s * μ w := fun M hM => by
    by_cases z : ∀ w, μ w = 0
    · exact ⟨0, by simp [z]⟩
    obtain ⟨v, n⟩ := not_forall.1 z
    refine ⟨μ (M *ᵥ v) / μ v, fun w => ?_⟩
    obtain ⟨c, e⟩ := (h (μ v • w - μ w • v)).1 (by simp [mul_comm])
    have := (h _).2 (hM c)
    rw [e] at this
    simp only [mulVec_sub, mulVec_smul, map_sub, map_smul, smul_eq_mul] at this
    field_simp
    linear_combination this
  obtain ⟨s, hs⟩ := k M hM
  obtain ⟨t, ht⟩ := k N hN
  have := Module.Finite.of_injective ι inj
  let π : (I → K) →ₗ[K] Z := (LinearEquiv.ofInjective ι inj).symm.toLinearMap ∘ₗ (toLin' (M * N - N * M)).codRestrict _ fun w => (h _).1 (by simp [-mulVec_mulVec, hs, ht]; ring)
  have e : ι ∘ₗ π = toLin' (M * N - N * M) := LinearMap.ext fun w => LinearEquiv.ofInjective_symm_apply _ (h := inj) _
  refine ⟨π ∘ₗ ι, fun c => LinearMap.congr_fun e _, ?_⟩
  rw [show (π ∘ₗ ι) ^ 2 = (π ∘ₗ ι ∘ₗ π) ∘ₗ ι from rfl, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, e, ← toLin'_mul, trace_toLin'_eq, pow_two]
variable {V : Type} [Group V] [TopologicalSpace V] (E : (V →* ℂ_[p]) → MvPowerSeries I ℤ_[p] →+* ℂ_[p])
def odM : Submonoid ((V →* ℂ_[p]) → ℂ_[p]) where
  carrier := {F | ∃ s a, ‖s‖ ≤ 1 ∧ F = fun ψ => s * E ψ a}
  one_mem' := ⟨1, 1, by simp, by ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨s, a, h, rfl⟩ ⟨t, b, k, rfl⟩
    exact ⟨s * t, a * b, by rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) k, by ext; simp; ring⟩
omit [Fintype I] in
theorem norm_sum_characters_mul_card_le_one {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ) (hE : ∀ ψ : V →* ℂ_[p], Continuous ψ → Continuous (E ψ) ∧ ∀ y, E ψ (χ y) = ψ y) {n : ℕ} {S : Finset (V →* ℂ_[p])}
    (hS : ∀ ψ, ψ ∈ S ↔ ψ ∈ FiniteOrderCharacters₂ p V ∧ ψ ^ p ^ n = 1) {F} (hF : F ∈ Subring.closure (odM E : Set ((V →* ℂ_[p]) → ℂ_[p]))) : ‖∑ ψ ∈ S, F ψ‖ * S.card ≤ 1 := by
  let H : Submonoid (V →* ℂ_[p]) :=
    { carrier := S
      one_mem' := (hS _).2 ⟨IsLocallyConstant.const 1, one_pow _⟩
      mul_mem' := fun a b => (hS _).2 ⟨IsLocallyConstant.mul ((hS _).1 a).1 ((hS _).1 b).1, by rw [mul_pow, ((hS _).1 a).2, ((hS _).1 b).2, one_mul]⟩ }
  have ex : ∀ ψ : H, ψ ^ p ^ n = 1 := fun ψ => Subtype.ext ((hS _).1 ψ.2).2
  let _ : Group H := groupOfIsUnit fun ψ => .of_pow_eq_one (ex ψ) (pow_ne_zero _ hp.out.ne_zero)
  let _ : Fintype H := inferInstanceAs (Fintype S)
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (show IsPGroup p H from fun ψ => ⟨n, ex ψ⟩)
  have cd : Fintype.card H = S.card := Fintype.card_coe S
  rw [Nat.card_eq_fintype_card, cd] at ha
  let D : AddSubgroup ((V →* ℂ_[p]) → ℂ_[p]) :=
    { carrier := {F | ‖∑ ψ ∈ S, F ψ‖ ≤ ‖(S.card : ℂ_[p])‖}
      zero_mem' := by simp
      add_mem' := fun a b => by
        simp only [Set.mem_ofPred, Pi.add_apply, Finset.sum_add_distrib]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
      neg_mem' := fun a => by simpa using a }
  have c := fun ψ (m : ψ ∈ S) => hE ψ (IsLocallyConstant.continuous ((hS _).1 m).1)
  have k : ∀ a, (RingHom.pi E) a ∈ D := fun a => by
    refine (denseRange_linearCombination_character u).induction_on (p := fun a => (RingHom.pi E) a ∈ D) a (isClosed_le (continuous_finsetSum _ fun ψ m => (c ψ m).1).norm continuous_const) fun a => ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun y _ => ?_
    rw [map_zsmul]
    refine D.zsmul_mem ?_ _
    show ‖∑ ψ ∈ S, E ψ (χ y)‖ ≤ _
    rw [Finset.sum_congr rfl fun ψ m => (c ψ m).2 y, ← Finset.sum_coe_sort S (fun ψ => ψ y)]
    have := sum_hom_units (G := H) ((MonoidHom.eval y).comp H.subtype)
    rw [cd] at this
    refine (congrArg norm this).trans_le ?_
    split_ifs <;> simp
  have : F ∈ D := by
    rw [Subring.mem_closure_iff, Submonoid.closure_eq] at hF
    refine (AddSubgroup.closure_le D).2 ?_ hF
    rintro _ ⟨s, a, h, rfl⟩
    show ‖∑ ψ ∈ S, s * E ψ a‖ ≤ _
    rw [← Finset.mul_sum, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (k a)
  refine (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)).trans_eq ?_
  rw [ha, Nat.cast_pow, Nat.cast_pow, norm_pow, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero), one_pow]
end ProPGrothendieck.VirtuallySolubleAction
