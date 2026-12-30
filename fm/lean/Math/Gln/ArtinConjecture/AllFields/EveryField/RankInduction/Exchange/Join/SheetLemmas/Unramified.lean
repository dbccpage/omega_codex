import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Neighbourhood
namespace ArtinAllFields.EF.RankInduction₂.Ex.SheetLemmas
open IsLocalRing Function Smo ArtinSoluble.CA
variable {O A T R Q C B H : Type} [CommRing O] [CommRing A] [CommRing T] [CommRing R] [CommRing Q] [CommRing C] [CommRing B] [CommRing H] {ι : A →+* T} {N 𝔮 : Ideal T}

theorem noeth [IsNoetherianRing A] (f : ι.Finite) : IsNoetherianRing T := by
  algebraize [ι]; exact .of_finite A T

theorem finite_inf [IsNoetherianRing A] {σ : Type} [Finite σ] {Q : σ → Type} [∀ i, CommRing (Q i)] (f : ∀ i, T →+* Q i) (fin : ∀ i, ((f i).comp ι).Finite) :
    ∃ N : Ideal T, ((Ideal.Quotient.mk N).comp ι).Finite ∧ ∀ r, r ∈ N ↔ ∀ i, f i r = 0 := by
  let _ := ι.toAlgebra
  let _ (i) := ((f i).comp ι).toAlgebra
  have (i : σ) : Module.Finite A (Q i) := fin i
  let F : T →ₐ[A] ∀ i, Q i := ⟨Pi.ringHom f, fun _ => rfl⟩
  exact ⟨RingHom.ker F, RingHom.finite_algebraMap.2 (.of_injective (Ideal.kerLiftAlg F).toLinearMap (Ideal.kerLiftAlg_injective F)), fun _ => funext_iff⟩

theorem finite_twist (fin : ((Ideal.Quotient.mk N).comp ι).Finite) {α : A →+* A} {β : T →+* T} (s : Surjective α) (c : ∀ a, ι (α a) - β (ι a) ∈ N) :
    (((Ideal.Quotient.mk N).comp β).comp ι).Finite := by
  convert fin.comp (.of_surjective _ s) using 1
  exact RingHom.ext fun a => (Ideal.Quotient.eq.2 (c a)).symm

theorem charZero {p : ℕ} [Fact p.Prime] [IsScal p O] {τ : Type} {𝔮 : Ideal (Ser O τ)} (_ : 𝔮.IsPrime) (h : (p : Ser O τ) ∉ 𝔮) : CharZero (_ ⧸ 𝔮) :=
  VerticalConstants.charZero (O := O) (by rwa [← map_natCast (Ideal.Quotient.mk 𝔮), Ne, Ideal.Quotient.eq_zero_iff_mem])

theorem exists_kill [IsNoetherianRing A] [IsDomain Q] [CharZero Q] (fin : ι.Finite) {φ : T →+* Q} (s : Surjective φ) (z : ∀ a, φ (ι a) = 0 → ι a = 0)
    (un : ∀ d, Der φ d → (∀ a, d (ι a) = 0) → ∀ x, d x = 0) : ∃ u, φ u ≠ 0 ∧ ∀ x, φ x = 0 → u * x = 0 := by
  have := noeth fin
  let _ := φ.toAlgebra
  have : Module.Finite T Q := RingHom.Finite.of_surjective φ s
  suffices Subsingleton (RingHom.ker φ →ₗ[T] Q) by
    obtain ⟨u, a, r⟩ := IsSMulRegular.subsingleton_linearMap_iff.1 this
    exact ⟨u, fun e => one_ne_zero (r (show φ u * 1 = φ u * 0 by simp [e])), fun x m => congrArg Subtype.val (Module.mem_annihilator.1 a ⟨x, m⟩)⟩
  refine subsingleton_of_forall_eq 0 fun ν => LinearMap.ext fun x => ?_
  have ex (x) (m : x ∈ RingHom.ker φ) : ∃ y, y = ν ⟨x, m⟩ := ⟨_, rfl⟩
  choose! l hl using ex
  obtain ⟨u, hu, d, hd, c, e⟩ := VerticalConstants.ext_of_finite ι φ (.id _) surjective_id bot_le fin _ l .zero
    ⟨fun x m y k => by rw [hl x m, hl y k, hl _ (add_mem m k), ← map_add]; rfl,
      fun x y k => by rw [hl y k, hl _ (Ideal.mul_mem_left _ x k)]; exact ν.map_smul x ⟨y, k⟩, fun _ m => m⟩
    fun a m => by rw [z a m, hl _ (zero_mem _)]; exact ν.map_zero.symm
  simpa [un d hd (by simpa using c), hu, hl x x.2] using e x x.2

theorem unram [IsNoetherianRing A] (fin : ((Ideal.Quotient.mk N).comp ι).Finite) (q : 𝔮.IsPrime) (le : N ≤ 𝔮) (_ : CharZero (T ⧸ 𝔮))
    (un : ∀ d, Der (Ideal.Quotient.mk 𝔮) d → (∀ a, d (ι a) = 0) → (∀ x ∈ N, d x = 0) → ∀ x, d x = 0) : 𝔮 ≤ sat (N ⊔ (𝔮.comap ι).map ι) 𝔮 := by
  set I := N ⊔ (𝔮.comap ι).map ι
  have z {J : Ideal T} {x} := Ideal.Quotient.eq_zero_iff_mem (I := J) (a := x)
  obtain ⟨u, hu, k⟩ := exists_kill (ι := (Ideal.Quotient.mk I).comp ι) ((RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective (le_sup_left : N ≤ I))).comp fin)
    (Ideal.Quotient.factor_surjective (sup_le le Ideal.map_comap_le)) (fun a e => z.2 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (z (J := 𝔮) |>.1 e))))
    fun d hd c => Ideal.Quotient.mk_surjective.forall.2 (un _ (hd.comp (Ideal.Quotient.mk I) fun _ => rfl) c fun x m => by
      rw [z.2 (Ideal.mem_sup_left m), VerticalConstants.der_zero hd])
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact fun x m => (mem_sat q).2 ⟨u, mt z.2 hu, z.1 (k (Ideal.Quotient.mk I x) (z.2 m))⟩

theorem notMem_sq [IsLocalRing B] {ρ : A →+* B} {π : B →+* H} {g} (h : IsNbhd ι N 𝔮 ρ π g) {d} (hd : Der (.id T) d) {w} (one : d (ι w) = 1) : ρ w ∉ maximalIdeal B ^ 2 := fun m => by
  have q := h.prime
  have := h.isLocalRing
  have := IsLocalHom.of_surjective π h.surj
  have un (a) : IsUnit (ρ a) ↔ ι a ∉ 𝔮 := by rw [← h.unit, h.comm, isUnit_map_iff π]
  let L := Localization.AtPrime (𝔮.comap ι)
  obtain ⟨f, fl, e⟩ := NeighbourhoodExistence.flat_loc (𝔮.comap ι).primeCompl L h.flat fun a => (un a).2
  have mx : ((𝔮.comap ι).map (algebraMap A L)).map f = maximalIdeal B := by rw [Ideal.map_map, show f.comp _ = ρ from RingHom.ext e, h.max]
  algebraize [f]
  have : IsLocalHom (algebraMap L B) := NeighbourhoodExistence.isLocalHom (by rwa [Localization.AtPrime.map_eq_maximalIdeal] at mx)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := L) (B := B)
  have wq : ι w ∈ 𝔮 := by_contra fun k => Ideal.pow_le_self two_ne_zero m ((un w).2 k)
  rw [← mx, ← Ideal.map_pow, ← Ideal.map_pow, ← e, sq] at m
  obtain ⟨u, hu, k⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (𝔮.comap ι).primeCompl L _ _).1 ((Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) _).le m)
  have : d (ι (u * w)) ∈ 𝔮 := Submodule.mul_induction_on (C := fun x => d (ι x) ∈ 𝔮) k
    (fun a x b y => by rw [map_mul, hd.mul]; exact add_mem (𝔮.mul_mem_right _ x) (𝔮.mul_mem_right _ y)) fun a b x y => by rw [map_add, hd.add]; exact add_mem x y
  rw [map_mul, hd.mul, one, mul_one] at this
  exact hu ((𝔮.add_mem_iff_left (𝔮.mul_mem_right _ wq)).1 this)

theorem exists_form [IsDomain Q] [IsDomain C] [Algebra Q C] [FaithfulSMul Q C] {u : C} (h : u ≠ 0) : ∃ l : C →ₗ[Q] FractionRing Q, l u = 1 := by
  let _ := FractionRing.liftAlgebra Q (FractionRing C)
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one (FractionRing Q) (x := algebraMap C (FractionRing C) u) (by simpa)
  exact ⟨l.restrictScalars Q ∘ₗ (IsScalarTower.toAlgHom Q C _).toLinearMap, e⟩

variable {τ : Type} [IsCNL O] [Algebra O C] [IsCNL C] {J : Ideal (Ser O τ)} [IsNoetherianRing (_ ⧸ J)] {f : Ser O τ →ₐ[O] C} [IsLocalHom f]

theorem chain (le : J ≤ RingHom.ker f) {d} (hd : d ∈ Tan f J) : ∃ (m : ℕ) (c : Fin m → C), ∀ x, ∃ a : Fin m → Ser O τ, d x = ∑ i, f (a i) * c i := by
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top (RingHom.ker_ne_top f) le)
  obtain ⟨m, π, s, c⟩ := exists_pres (algebraMap O (_ ⧸ J)) (VerticalConstants.res_ser.map (Ideal.Quotient.mkₐ O J) Ideal.Quotient.mk_surjective)
  obtain ⟨φ, e⟩ : ∃ φ : _ ⧸ J →+* C, ∀ x, φ (Ideal.Quotient.mk J x) = f x := ⟨Ideal.Quotient.lift J f.toRingHom fun _ h => le h, fun _ => rfl⟩
  obtain ⟨δ, h, k⟩ := of_mem_tan hd φ e
  choose o ho using Ideal.Quotient.mk_surjective (I := J)
  refine ⟨m, fun i => δ (π (.X i)), fun x => ?_⟩
  obtain ⟨y, hy⟩ := s (Ideal.Quotient.mk J x)
  refine ⟨fun i => o (π (CompatibilityTheory.MvPowerSeries.pderiv O i y)), ?_⟩
  simp only [← k, ← hy, ← e, ho]
  refine Der.ext (φ := φ.comp π) (d' := fun y => ∑ i, φ (π (CompatibilityTheory.MvPowerSeries.pderiv O i y)) * δ (π (.X i))) (fun i u => Smo.X_mem s i ?_) (h.comp π fun _ => rfl)
    ⟨by simp [add_mul, Finset.sum_add_distrib], by simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩ (fun a => ?_) (fun i => ?_) y
  · rw [RingHom.comp_apply, ← ho (π _), e] at u
    simpa only [ho] using (u.of_map f _).map (Ideal.Quotient.mk J)
  · simpa [c] using (k _).trans (SerAux.tan_const hd a)
  · rw [Fintype.sum_eq_single i fun j ne => by simp [MvPowerSeries.pderiv_X_of_ne ne.symm]]; simp

theorem descend [IsDomain C] {𝔮 : Ideal (Ser O τ)} (ker : RingHom.ker f = 𝔮) (le : J ≤ 𝔮) {d} (hd : d ∈ Tan f J) {t} (ne : d t ≠ 0) :
    ∃ d' : Tan (Ideal.Quotient.mkₐ O 𝔮) J, d'.1 t ≠ 0 ∧ ∀ x, d x = 0 → d'.1 x = 0 := by
  subst ker
  suffices ∀ {Q : Type} [CommRing Q] [Algebra O Q] (g : Ser O τ →ₐ[O] Q) (j : Q →+* C), Injective j → (∀ x, f x = j (g x)) → ∃ d' : Tan g J, d'.1 t ≠ 0 ∧ ∀ x, d x = 0 → d'.1 x = 0 from
    this _ (Ideal.kerLiftAlg f).toRingHom (Ideal.kerLiftAlg_injective f) fun _ => rfl
  intro Q _ _ g j inj e
  have := inj.isDomain j
  let _ := j.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective Q C).2 inj
  have sm (x y) : f x * y = g x • y := by rw [e]; rfl
  obtain ⟨l, one⟩ := exists_form (Q := Q) ne
  obtain ⟨m, c, h⟩ := chain le hd
  obtain ⟨s, int⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Q) fun i => l (c i)
  choose b hb using int
  have (x : _) : ∃ y : Q, algebraMap _ _ y = algebraMap Q _ s * l (d x) := by
    obtain ⟨a, k⟩ := h x
    refine ⟨∑ i, g (a i) * b i, ?_⟩
    simp only [k, sm, map_sum, map_smul, map_mul, hb, Finset.mul_sum]
    simp only [Algebra.smul_def, mul_left_comm]
  choose δ k using this
  have i := IsFractionRing.injective Q (FractionRing Q)
  have z (x) (h : d x = 0) : δ x = 0 := i (by rw [k, h]; simp)
  obtain ⟨d', h', e'⟩ := Der.tan (g := g) (δ := δ) (s := J) ⟨fun x y => i (by simp only [k, map_add, mul_add]), fun x y => i (by
    simp only [k, map_add, map_mul, hd.1, sm, map_smul]; simp only [Algebra.smul_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring)⟩
    (fun a => z _ (SerAux.tan_const hd a)) fun x m => z _ (hd.2 x m)
  exact ⟨⟨d', h'⟩, fun (h : d' t = 0) => by simpa [one, ← e', h] using (k t).symm, fun x h => (e' x).trans (z x h)⟩

end ArtinAllFields.EF.RankInduction₂.Ex.SheetLemmas
