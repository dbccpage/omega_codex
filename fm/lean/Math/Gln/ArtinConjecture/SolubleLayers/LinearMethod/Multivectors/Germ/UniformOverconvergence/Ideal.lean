import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Laurent
noncomputable section
namespace ArtinSoluble.L.Multivectors.UniformOverconvergence
open Filter Topology Iwasawa IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {G Y Λ P Z : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] (E : Edge p G)
  [CommRing Λ] [CommRing P] [CommRing Z] {R : Y → Type} [∀ y, CommRing (R y)] {k : ℕ}

theorem map_mem (i : Z →+* P) (j : Z →+* Λ) (φ : P →+ Λ) {S : Set Z} (h : ∀ s ∈ S, ∀ x, φ (i s * x) = j s * φ x) (k : ℕ) :
    ∀ x ∈ (Ideal.span S ^ k).map i, φ x ∈ (Ideal.span S ^ k).map j := by
  induction k with
  | zero => simp [Ideal.map_top]
  | succ k ih =>
    simp only [pow_succ', Ideal.map_mul, Ideal.map_span]
    refine fun x m => Submodule.mul_induction_on m (fun a m => ?_) fun _ _ a b => map_add φ .. ▸ add_mem a b
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b c m => by rw [add_mul, map_add]; exact add_mem (a c m) (b c m))
      (fun a x _ h c m => by rw [smul_eq_mul, mul_comm a, mul_assoc]; exact h _ (Ideal.mul_mem_left _ _ m)) m
    rintro _ ⟨s, hs, rfl⟩ y m
    rw [h s hs]; exact Ideal.mul_mem_mul (Ideal.subset_span ⟨s, hs, rfl⟩) (ih y m)

theorem pi_mem (i : ∀ y, Z →+* R y) {J : Ideal Z} (fg : J.FG) {b : ∀ y, R y} (h : ∀ y, b y ∈ J.map (i y)) : b ∈ J.map (RingHom.pi i) := by
  obtain ⟨n, s, rfl : Ideal.span _ = _⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  simp only [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at h ⊢
  choose c h using h
  exact ⟨fun i y => c y i, funext fun y => by simpa using h y⟩

theorem exists_retract [IsDomain Λ] [CharZero Λ] (f : Λ →+* P) (n q : ℕ) (n0 : n ≠ 0) (h : ∀ a, (n * q : P) ∣ f a → (n : Λ) ∣ a) :
    ∃ r : P →+ Λ ⧸ Ideal.span {(n : Λ)}, ∀ a, r (f a) = Ideal.Quotient.mk _ (q * a) := by
  obtain ⟨V, _, _, j, inj, tor⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : DivisibleBy V ℤ) (j : Λ ⧸ Ideal.span {(n : Λ)} →+ V),
      Function.Injective j ∧ ∀ v, n • v = 0 → ∃ a, j a = v := by
    obtain ⟨F, _, _, inj⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Λ F), Function.Injective (Algebra.linearMap Λ F) :=
      ⟨FractionRing Λ, inferInstance, inferInstance, IsFractionRing.injective Λ _⟩
    have := charZero_of_injective_algebraMap (R := Λ) (A := F) inj
    let N := Submodule.map (Algebra.linearMap Λ F) (Ideal.span {(n : Λ)})
    refine ⟨F ⧸ N, inferInstance, N.mkQ_surjective.divisibleBy _ fun _ _ => rfl, (Submodule.mapQ _ N _ (Submodule.le_comap_map ..)).toAddMonoidHom,
      (injective_iff_map_eq_zero _).2 ?_, ?_⟩ <;> rintro ⟨a⟩ z <;> obtain ⟨b, m, e⟩ := (Submodule.Quotient.mk_eq_zero N).1 z
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (inj e ▸ m)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 m
      exact ⟨Ideal.Quotient.mk _ c, congrArg N.mkQ (by simpa [n0] using e)⟩
  let π := Ideal.Quotient.mk (.span {(n * q : P)})
  obtain ⟨ρ, e⟩ := (Module.Baer.of_divisible V).extension_property_addMonoidHom (π.comp f).kerLift.toAddMonoidHom (π.comp f).kerLift_injective
    (j.comp (Ideal.Quotient.factor (S := RingHom.ker (π.comp f)) fun a m => Ideal.mem_span_singleton.2 (h a ((Ideal.Quotient.eq_zero_iff_dvd ..).1 m))).toAddMonoidHom)
  choose r hr using fun s => tor (ρ (π (q * s))) (by
    rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, ← mul_assoc, (Ideal.Quotient.eq_zero_iff_dvd ..).2 (dvd_mul_right ..), map_zero])
  refine ⟨.mk' r fun a b => inj (by simp only [map_add, hr, mul_add]), fun a => inj ((hr _).trans ?_)⟩
  rw [show q * f a = f (q * a) by simp]
  exact DFunLike.congr_fun e (Ideal.Quotient.mk _ (q * a))

variable (Λ) in
def I₀ : Ideal (Iwasawa Λ G) := .span (insert ↑p ((of Λ · - 1) '' E.D₀))

theorem p_mem : ↑p ∈ I₀ Λ E := Ideal.subset_span (.inl rfl)

theorem I₀_map (f : Λ →+* P) : (I₀ Λ E ^ k).map (mapCoeff G f) = I₀ P E ^ k := by
  simp [I₀, Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, Set.image_image]

theorem I₀_le [IsLocalRing Λ] [PComplete p Λ] : I₀ Λ E ≤ E.I Λ :=
  Ideal.span_le.2 (Set.insert_subset (E.natCast_mem_I Λ) (Set.image_subset_iff.2 fun _ m => E.of_sub_one_mem_I Λ m.1 m.2))

theorem le_radical [IsDomain Λ] [IsDiscreteValuationRing Λ] [CharZero Λ] : E.I Λ ≤ (I₀ Λ E).radical := by
  refine E.I_le (fun a m => ?_) fun d a b => Ideal.le_radical (Ideal.subset_span (.inr ⟨d, ⟨a, b⟩, rfl⟩))
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible Λ
  obtain ⟨n, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (NeZero.ne (p : Λ)) h
  rw [h.maximalIdeal_eq, Ideal.mem_span_singleton] at m
  exact ⟨n, Ideal.mem_of_dvd _ (by simpa using map_dvd (algebraMap Λ (Iwasawa Λ G)) (e.dvd.trans (pow_dvd_pow_of_dvd m n))) (p_mem E)⟩

include hG in
theorem exists_pi (r : (∀ y, R y) →+ Λ) :
    ∃ φ : (∀ y, Iwasawa (R y) G) →+ Iwasawa Λ G, ∀ b U g, (proj U (φ b)).coeff g = r fun y => (proj U (b y)).coeff g := by
  have : ∀ a : ∀ y, Iwasawa (R y) G, ∃ b, ∀ y, mapCoeff G (Pi.evalRingHom R y) b = a y := fun a =>
    ⟨(Kernel.piEquiv (∀ y, R y) G).symm fun i y => Kernel.piEquiv (R y) G (a y) i, fun y => (Kernel.piEquiv (R y) G).injective (funext fun i => by
      rw [Kernel.piEquiv_mapCoeff, LinearEquiv.apply_symm_apply]; rfl)⟩
  choose up h using this
  have e (b U g) : (proj U (up b)).coeff g = fun y => (proj U (b y)).coeff g := funext fun y => by rw [← h b y, coeff_proj_mapCoeff]; rfl
  exact ⟨(mapAdd G r).comp (.mk' up fun a b => ext_coeff fun U g => by simp [e, Pi.add_def]), by simp [e]⟩

theorem exists_mix [∀ y, PComplete p (R y)] (r : (∀ y, R y) →+ Λ) {b : ∀ y, Iwasawa (R y) G} (h : ∀ y, b y ∈ I₀ _ E ^ k) :
    ∃ a ∈ I₀ Λ E ^ k, ∀ U g, (proj U a).coeff g = r fun y => (proj U (b y)).coeff g := by
  obtain ⟨s, fin, sub, den⟩ : ∃ s : Set G, s.Finite ∧ s ⊆ E.D₀ ∧ E.D₀ ≤ (Subgroup.closure s).topologicalClosure := by
    obtain ⟨s, d⟩ := IsFiniteZpModule.fg (p := p) (G := E.D₀)
    refine ⟨E.D₀.subtype '' s, Set.toFinite _, Set.image_subset_iff.2 fun x _ => x.2, fun g m => ?_⟩
    rw [← MonoidHom.map_closure]; exact mem_closure_image continuous_subtype_val.continuousAt (d ⟨g, m⟩)
  obtain ⟨φ, e⟩ := exists_pi (p := p) (G := G) r
  refine ⟨φ b, (I₀_map E (Int.castRingHom Λ)).le (Ideal.map_mono (Ideal.pow_right_mono (Ideal.span_mono (Set.insert_subset_insert (Set.image_mono sub))) k) ?_), e b⟩
  refine map_mem _ _ φ ?_ k b (pi_mem (fun y => mapCoeff G (Int.castRingHom (R y))) ((Submodule.fg_span ((fin.image _).insert _)).pow k) fun y => ?_)
  · rintro _ (rfl | ⟨d, -, rfl⟩) x
    · simp only [map_natCast, ← nsmul_eq_mul, map_nsmul]
    simp only [map_sub, map_one, sub_one_mul, sub_left_inj]
    exact ext_coeff fun U g => by simp [e]
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ k (h y)
  simp only [Ideal.map_span, Set.image_insert_eq, Set.image_image, map_natCast, map_sub, map_one, mapCoeff_of]
  rw [I₀, Ideal.span_insert, Ideal.span_insert]
  exact sup_le_sup_left ((Ideal.span_mono (Set.image_mono den)).trans (augIdeal_topologicalClosure (p := p) (A := R y) s).le) _

theorem mem_of_points [IsDomain Λ] [CharZero Λ] [∀ y, PComplete p (R y)] (f : ∀ y, Λ →+* R y) {c : ℕ}
    (sharp : ∀ a, (∀ y, (p : R y) ^ (k + c) ∣ f y a) → (p : Λ) ^ k ∣ a) {b} (h : ∀ y, mapCoeff G (f y) b ∈ I₀ _ E ^ k) : ↑(p ^ c) * b ∈ I₀ Λ E ^ k := by
  obtain ⟨r, hr⟩ := exists_retract (RingHom.pi f) (p ^ k) (p ^ c) (NeZero.ne _) fun a d => by
    rw [Nat.cast_pow]; exact sharp a fun y => by simpa [pow_add] using pi_dvd_iff.1 d y
  obtain ⟨a, m, e⟩ := exists_mix E r h
  obtain rfl : a = mapCoeff G (Ideal.Quotient.mk _) (((p ^ c : ℕ) : Iwasawa Λ G) * b) := ext_coeff fun U g => by
    simp only [e, coeff_proj_mapCoeff]
    refine (hr _).trans (congrArg _ ?_)
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]; rfl
  rw [← I₀_map E (Ideal.Quotient.mk _), ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (mapCoeff_surjective Ideal.Quotient.mk_surjective),
    ker_mapCoeff _ (by rw [Ideal.mk_ker]; exact Submodule.fg_span_singleton _), Ideal.mk_ker] at m
  refine (sup_le le_rfl ?_ : _ ≤ I₀ Λ E ^ k) m
  simpa [Ideal.map_span] using Ideal.pow_mem_pow (p_mem (Λ := Λ) E) k

theorem norm_mem {F : Type} [NormedField F] [IsUltrametricDist F] (e : P →+* F) (one : ∀ a, ‖e a‖ ≤ 1) {S : Set P} {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (h : ∀ s ∈ S, ‖e s‖ ≤ ρ) (k : ℕ) : ∀ a ∈ Ideal.span S ^ k, ‖e a‖ ≤ ρ ^ k := by
  have add {r} (x y) (a : ‖e x‖ ≤ r) (b : ‖e y‖ ≤ r) : ‖e (x + y)‖ ≤ r := map_add e .. ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine fun x m => Submodule.mul_induction_on m (fun a m b n => map_mul e .. ▸ norm_mul_le_of_le (ih a m) ?_) add
    exact Submodule.span_induction h (by simpa) (fun _ _ _ _ => add _ _) (fun a _ _ k => by simpa using norm_mul_le_of_le (one a) k) n

end ArtinSoluble.L.Multivectors.UniformOverconvergence
