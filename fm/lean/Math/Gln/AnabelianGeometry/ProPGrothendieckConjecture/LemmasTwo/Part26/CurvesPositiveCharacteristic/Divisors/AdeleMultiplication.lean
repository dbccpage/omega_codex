import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdelicDimensionFormula

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus AA WeilFormsOfDivisor ad_codim1 ad_quot_top)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem finite_places_not_mem₃ (f : F) : {V : Place k F | f ∉ V.1}.Finite :=
  (ord_finite f).subset fun V hV => by
    simp only [Set.mem_setOf_eq, mem_iff_ord] at hV
    simp only [Function.mem_support]
    omega
def rkMul (f : F) : AA k F →ₗ[k] AA k F where
  toFun α := ⟨fun V => f * α.1 V, by
    have h2 : {V : Place k F | α.1 V ∉ V.1}.Finite := α.2
    exact ((finite_places_not_mem₃ f).union h2).subset fun V hV => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      exact hV (mul_mem h.1 h.2)⟩
  map_add' α β := Subtype.ext (funext fun V => mul_add f (α.1 V) (β.1 V))
  map_smul' c α := Subtype.ext (funext fun V => mul_smul_comm c f (α.1 V))
theorem rkMul_apply (f : F) (α : AA k F) (V : Place k F) : (rkMul f α).1 V = f * α.1 V := rfl
theorem rkMul_add (a b : F) (α : AA k F) : rkMul (a + b) α = rkMul a α + rkMul b α :=
  Subtype.ext (funext fun V => add_mul a b (α.1 V))
theorem rkMul_smul (c : k) (a : F) (α : AA k F) : rkMul (c • a) α = c • rkMul a α :=
  Subtype.ext (funext fun V => smul_mul_assoc c a (α.1 V))
theorem rkMul_zero (α : AA k F) : rkMul (0 : F) α = 0 :=
  Subtype.ext (funext fun V => zero_mul (α.1 V))
theorem rkMul_one (α : AA k F) : rkMul (1 : F) α = α :=
  Subtype.ext (funext fun V => one_mul (α.1 V))
theorem rkMul_mul (a b : F) (α : AA k F) : rkMul a (rkMul b α) = rkMul (a * b) α :=
  Subtype.ext (funext fun V => (mul_assoc a b (α.1 V)).symm)
theorem rk_comp_mem {ω : AA k F →ₗ[k] k} {D E : Dv k F} (hω : ω ∈ WeilFormsOfDivisor D) {a : F} (ha : a ∈ RiemannRochSubmodule₅ (D + E)) :
    ω.comp (rkMul a) ∈ WeilFormsOfDivisor (-E) := by
  rw [mem_riemannRochSpace] at ha
  refine ⟨fun α hα => hω.1 (rkMul a α) fun V => ?_,
    fun α g h => hω.2 (rkMul a α) (a * g) fun V => by rw [rkMul_apply, h]⟩
  rw [rkMul_apply]
  by_cases h1 : a = 0
  · left; rw [h1, zero_mul]
  by_cases h2 : α.1 V = 0
  · left; rw [h2, mul_zero]
  right
  rw [ord_mul V h1 h2]
  have h3 := ha.resolve_left h1 V
  have h4 := (hα V).resolve_left h2
  simp only [Finsupp.add_apply, Finsupp.neg_apply] at h3 h4
  omega
theorem rk_dep {γ : ℤ} (hγ : IsRiemannGenus k F γ) {D1 D2 : Dv k F} {ω1 ω2 : AA k F →ₗ[k] k}
    (h1 : ω1 ∈ WeilFormsOfDivisor D1) (h2 : ω2 ∈ WeilFormsOfDivisor D2) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ α : AA k F, ω1 (rkMul a α) + ω2 (rkMul b α) = 0 := by
  by_contra H
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨n, hn1, hn3⟩ : ∃ n : ℤ, 1 ≤ n ∧ 3 * γ - deg D1 - deg D2 < n :=
    ⟨(3 * γ - deg D1 - deg D2).toNat + 1, by omega,
      by have := Int.self_le_toNat (3 * γ - deg D1 - deg D2); omega⟩
  obtain ⟨B, hdB⟩ : ∃ B : Dv k F, deg B = n := ⟨Finsupp.single P n, deg_single P n⟩
  let Φ : (RiemannRochSubmodule₅ (D1 + B) × RiemannRochSubmodule₅ (D2 + B)) →ₗ[k] (AA k F →ₗ[k] k) :=
    { toFun := fun p => ω1.comp (rkMul p.1.1) + ω2.comp (rkMul p.2.1)
      map_add' := fun p q => LinearMap.ext fun α => by
        show ω1 (rkMul (p.1.1 + q.1.1) α) + ω2 (rkMul (p.2.1 + q.2.1) α) =
          (ω1 (rkMul p.1.1 α) + ω2 (rkMul p.2.1 α)) + (ω1 (rkMul q.1.1 α) + ω2 (rkMul q.2.1 α))
        rw [rkMul_add, rkMul_add, map_add, map_add]
        abel
      map_smul' := fun c p => LinearMap.ext fun α => by
        show ω1 (rkMul (c • p.1.1) α) + ω2 (rkMul (c • p.2.1) α) =
          c * (ω1 (rkMul p.1.1 α) + ω2 (rkMul p.2.1 α))
        rw [rkMul_smul, rkMul_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add] }
  have hmem : ∀ p, Φ p ∈ WeilFormsOfDivisor (-B) := fun p => add_mem (rk_comp_mem h1 p.1.2) (rk_comp_mem h2 p.2.2)
  have hinj : Function.Injective (Φ.codRestrict (WeilFormsOfDivisor (-B)) hmem) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    by_contra hp0
    apply H
    refine ⟨p.1.1, p.2.1, ?_, fun α => ?_⟩
    · by_contra hc
      simp only [not_or, not_not] at hc
      exact hp0 (Prod.ext (Subtype.ext hc.1) (Subtype.ext hc.2))
    · have e := congrArg (fun ω : WeilFormsOfDivisor (-B) => (ω.1 : AA k F →ₗ[k] k) α) hp
      exact e
  obtain ⟨hfd, hdim⟩ := finrank_weilDifferentials_eq hγ (-B)
  haveI := hfd
  haveI := finiteDimensional_riemannRochSpace₂ (D1 + B)
  haveI := finiteDimensional_riemannRochSpace₂ (D2 + B)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at hle
  have l1 := hγ.1 (D1 + B)
  have l2 := hγ.1 (D2 + B)
  rw [riemannRochDim_eq_finrank] at l1 l2
  have l3 : dm k (LL (-B)) = 0 := dim_riemannRochSpace_eq_zero_of_deg_neg (by rw [deg_neg, hdB]; omega)
  rw [l3, deg_neg, hdB] at hdim
  rw [deg_add, hdB] at l1 l2
  omega
structure rkR (K : Dv k F) (R : Place k F → F →ₗ[k] k) : Prop where
  h0 : ∀ V f, (f = 0 ∨ -K V ≤ ord V f) → R V f = 0
  h1 : ∀ V f, f ≠ 0 → ord V f = -K V - 1 → R V f ≠ 0
  h2 : ∀ f, ∑ᶠ V, R V f = 0
theorem rk_mul_ge (V : Place k F) {a f : F} {n m l : ℤ} (ha : a = 0 ∨ n ≤ ord V a) (hf : f = 0 ∨ m ≤ ord V f) (le : l ≤ n + m) : a * f = 0 ∨ l ≤ ord V (a * f) := by
  by_cases h0 : a = 0
  · simp [h0]
  by_cases h1 : f = 0
  · simp [h1]
  have := ha.resolve_left h0
  have := hf.resolve_left h1
  right; rw [ord_mul V h0 h1]; omega
namespace rkR
variable {K : Dv k F} {R : Place k F → F →ₗ[k] k} (h : rkR K R)
include h
theorem fin (α : AA k F) : (Function.support fun V => R V (α.1 V)).Finite := by
  have h2 : {V : Place k F | α.1 V ∉ V.1}.Finite := α.2
  refine (h2.union K.support.finite_toSet).subset fun V hV => ?_
  by_contra n
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe, Finsupp.mem_support_iff, mem_iff_ord] at n
  exact hV (h.h0 V _ (.inr (by omega)))
def w : AA k F →ₗ[k] k where
  toFun α := ∑ᶠ V, R V (α.1 V)
  map_add' α β := by
    rw [← finsum_add_distrib (h.fin α) (h.fin β)]
    exact finsum_congr fun V => map_add (R V) _ _
  map_smul' c α := by
    show _ = c * _
    rw [mul_finsum]
    exact finsum_congr fun V => map_smul (R V) _ _
theorem w_mem : h.w ∈ WeilFormsOfDivisor K := by
  refine ⟨fun α hα => ?_, fun α g e => ?_⟩
  · exact (finsum_congr fun V => h.h0 V _ (hα V)).trans finsum_zero
  · exact (finsum_congr fun V => congrArg _ (e V)).trans (h.h2 g)
def wl : F →ₗ[k] AA k F →ₗ[k] k where
  toFun f := h.w.comp (rkMul f)
  map_add' f g := LinearMap.ext fun α => by simp [rkMul_add]
  map_smul' c f := LinearMap.ext fun α => by simp [rkMul_smul]
theorem mul_mem_weilDifferentials_iff_mem_riemannRochSpace (D : Dv k F) (f : F) : h.wl f ∈ WeilFormsOfDivisor D ↔ f ∈ RiemannRochSubmodule₅ (K - D) := by
  classical
  refine ⟨fun m => (mem_riemannRochSpace _ _).2 (or_iff_not_imp_left.2 fun hf V => ?_), fun m => ?_⟩
  · by_contra lt
    rw [Finsupp.sub_apply] at lt
    obtain ⟨a, a0, ha⟩ := exists_ord_eq V (-K V - 1 - ord V f)
    let α : AA k F := ⟨Pi.single V a, (Set.finite_singleton V).subset fun U hU => by
      by_contra n
      exact hU (by rw [Pi.single_eq_of_ne n]; exact zero_mem _)⟩
    refine h.h1 V (f * a) (mul_ne_zero hf a0) (by rw [ord_mul V hf a0, ha]; ring) ?_
    have := m.1 α fun U => by
      by_cases e : U = V
      · subst e
        right
        simp only [α, Pi.single_eq_same]
        omega
      · exact .inl (Pi.single_eq_of_ne e _)
    rw [← this]
    show _ = ∑ᶠ U, R U (f * (Pi.single V a : Place k F → F) U)
    rw [finsum_eq_single _ V fun U e => by simp [Pi.single_eq_of_ne e], Pi.single_eq_same]
  · have := rk_comp_mem h.w_mem (E := -D) (by rwa [← sub_eq_add_neg])
    rwa [neg_neg] at this
theorem inj : Function.Injective h.wl := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  by_contra h0
  obtain ⟨V⟩ := exists_place (k := k) (F := F)
  have := ((mem_riemannRochSpace _ _).1 ((h.mul_mem_weilDifferentials_iff_mem_riemannRochSpace (Finsupp.single V (ord V f + K V + 1)) f).1 (hf ▸ zero_mem _))).resolve_left h0 V
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega
theorem surj {γ : ℤ} (hγ : IsRiemannGenus k F γ) {D : Dv k F} {ω : AA k F →ₗ[k] k} (hω : ω ∈ WeilFormsOfDivisor D) : ∃ g : F, h.wl g = ω := by
  obtain ⟨a, b, hab, e⟩ := rk_dep hγ hω h.w_mem
  by_cases ha : a = 0
  · refine absurd (h.inj (a₂ := 0) (LinearMap.ext fun α => ?_)) (hab.resolve_left (not_not.mpr ha))
    have e := e α
    rw [ha, rkMul_zero, map_zero, zero_add] at e
    rw [map_zero]; exact e
  · refine ⟨-(b * a⁻¹), LinearMap.ext fun α => ?_⟩
    have e := e (rkMul a⁻¹ α)
    rw [rkMul_mul, rkMul_mul, mul_inv_cancel₀ ha, rkMul_one] at e
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left e).symm
theorem rr {γ : ℤ} (hγ : IsRiemannGenus k F γ) (D : Dv k F) : (dm k (LL D) : ℤ) - dm k (LL (K - D)) = deg D + 1 - γ := by
  have e : Submodule.map h.wl (RiemannRochSubmodule₅ (K - D)) = WeilFormsOfDivisor D := by
    ext ω
    refine ⟨?_, fun hω => ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact (h.mul_mem_weilDifferentials_iff_mem_riemannRochSpace D f).2 hf
    · obtain ⟨g, rfl⟩ := h.surj hγ hω
      exact ⟨g, (h.mul_mem_weilDifferentials_iff_mem_riemannRochSpace D g).1 hω, rfl⟩
  have := (finrank_weilDifferentials_eq hγ D).2
  rw [← e, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq, ← riemannRochDim_eq_finrank] at this
  omega
end rkR
theorem exists_principalPart_approx_regular_elsewhere {γ : ℤ} (hγ : IsRiemannGenus k F γ) (V : Place k F) : ∃ N : ℕ, ∀ a, ∃ ρ : F, (ρ - a = 0 ∨ -(N : ℤ) ≤ ord V (ρ - a)) ∧ ∀ U ≠ V, ρ ∈ U.1 := by
  classical
  refine ⟨(2 * γ).toNat, fun a => ?_⟩
  set D : Dv k F := Finsupp.single V ((2 * γ).toNat : ℤ)
  obtain ⟨f1, f2⟩ := finrank_adele_quotient_eq hγ D
  rw [riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (by rw [deg_single]; omega)] at f2
  have t : adelesOfDivisorSupField D = ⊤ := Submodule.Quotient.subsingleton_iff.1 ((Module.finrank_zero_iff (R := k)).1 (by omega))
  let α : AA k F := ⟨Pi.single V a, (Set.finite_singleton V).subset fun U hU => by
    by_contra n
    exact hU (by rw [Pi.single_eq_of_ne n]; exact zero_mem _)⟩
  obtain ⟨b, hb, _, ⟨ρ, rfl⟩, e⟩ := Submodule.mem_sup.1 (t.ge (Submodule.mem_top (x := α)))
  have e : ∀ U, ρ - (Pi.single V a : Place k F → F) U = (-b).1 U := fun U => by
    have : b.1 U + ρ = (Pi.single V a : Place k F → F) U := congrFun (congrArg Subtype.val e) U
    show _ = -b.1 U
    linear_combination this
  have hb := neg_mem hb
  refine ⟨ρ, ?_, fun U n => ?_⟩
  · have := hb V
    rwa [← e, Pi.single_eq_same, Finsupp.single_eq_same] at this
  · have := hb U
    rw [← e, Pi.single_eq_of_ne n, Finsupp.single_eq_of_ne n, sub_zero] at this
    rcases this with z | z
    · exact z ▸ zero_mem _
    · exact (mem_iff_ord _ _).2 z
theorem rk_mem (V : Place k F) {a : F} (h : a = 0 ∨ 0 ≤ ord V a) : a ∈ V.1 := h.elim (fun z => z ▸ zero_mem _) (mem_iff_ord _ _).2
theorem rk_L (V : Place k F) {s : F} (u : IsUnif V s) : ∃ r : F →ₗ[k] k, CurveTowers.S.p2L V.1 s r := by
  have o := ord_unif V u
  have s0 : s⁻¹ ∉ V.1 := by rw [mem_iff_ord, ord_inv, o]; omega
  obtain ⟨r, r0, r1, r2⟩ := CurveTowers.S.p2_ex V.2.1 s0
  refine ⟨r, V.2.1, s0, fun a n => ?_, fun a m => ?_, r0, r1, r2⟩
  · have a0 : a ≠ 0 := fun e => n (e ▸ zero_mem _)
    rw [mem_iff_ord] at n ⊢
    rw [ord_inv, ord_mul V a0 u.1]; omega
  · obtain ⟨c, e⟩ := exists_value_thm V m
    exact ⟨c, rk_mem V (rk_mul_ge V ((val_lt_one_iff V _).1 e) (m := -1) (.inr (by rw [ord_inv, o])) (by omega))⟩
theorem rk_reg {d : Derivation k F F} {K : Dv k F} (h : IsDivisorOfDualForm d K) (V : Place k F) {a : F} (m : a ∈ V.1) : d a = 0 ∨ -K V ≤ ord V (d a) := by
  obtain ⟨c, e⟩ := exists_value_thm V m
  obtain ⟨s, u⟩ := exists_isUnif_thm V
  rw [val_lt_one_iff] at e
  rw [show d a = d (a - algebraMap k F c) by simp]
  generalize a - algebraMap k F c = b at e
  by_cases o : ord V b = 1
  · have := (h V b (isUnif_of_ord V o)).2
    right; omega
  have q := ord_unif V u
  have := (h V _ (isUnif_of_ord V ((ord_add_of_lt V u.1 (g := b) (e.imp_right (by omega))).2.trans q))).2
  have := (h V s u).2
  rw [show d b = d (s + b) + -d s by simp]
  exact ord_add_ge V (.inr (by omega)) (.inr (by rw [ord_neg]; omega))
theorem rk_res {γ : ℤ} (hγ : IsRiemannGenus k F γ) {d : Derivation k F F} {x : F} (dx : d x = 1) {K : Dv k F} (h : IsDivisorOfDualForm d K) : ∃ R, rkR K R := by
  classical
  choose s u using exists_isUnif_thm (k := k) (F := F)
  choose r L using fun V => rk_L V (u V)
  have o : ∀ V, ord V (d (s V))⁻¹ = K V := fun V => by rw [ord_inv, (h V _ (u V)).2]
  have p : ∀ V (n : ℕ), ord V (s V ^ n) = n := fun V n => by rw [ord_pow, ord_unif V (u V), mul_one]
  have g : ∀ V f, (f = 0 ∨ -K V ≤ ord V f) → f * (d (s V))⁻¹ ∈ V.1 := fun V f m => rk_mem V (rk_mul_ge V m (.inr (o V).ge) (by omega))
  refine ⟨fun V => r V ∘ₗ LinearMap.mulRight k (d (s V))⁻¹, fun V f m => (L V).r0 _ (g V f m), fun V f f0 e z => ?_, fun f => ?_⟩
  · have z : r V (f * (d (s V))⁻¹) = 0 := z
    have i0 := inv_ne_zero (h V _ (u V)).1
    have e' : ord V (f * (d (s V))⁻¹) = -1 := by rw [ord_mul V f0 i0, o]; omega
    have := (L V).step (b := f * (d (s V))⁻¹) (by rw [mem_iff_ord, ord_mul V (mul_ne_zero f0 i0) (u V).1, ord_unif V (u V)]; omega)
    rw [z, zero_smul, sub_zero, mem_iff_ord] at this
    omega
  · let S := ((finite_places_not_mem₃ (k := k) f).union (finite_places_not_mem₃ x)).toFinset ∪ K.support
    have hS : ∀ V ∉ S, (f ∈ V.1 ∧ x ∈ V.1) ∧ K V = 0 := fun V n => by simpa [S, -Set.Finite.toFinset_union, -mem_iff_ord] using n
    have := CurveTowers.S.p2_sum (K := ⊤) (d := d) L (fun _ => trivial) (fun V => (h V _ (u V)).1) (fun V a _ m => by rw [div_eq_mul_inv]; exact g V _ (rk_reg h V m))
      (fun V a _ => ⟨(-ord V a).toNat, rk_mem V (rk_mul_ge V (.inr le_rfl) (.inr (p V _).ge) (by omega))⟩)
      (fun a _ m => const_of_regular fun V => (mem_iff_ord _ _).1 (m V))
      (fun V => by
        obtain ⟨N, hN⟩ := exists_principalPart_approx_regular_elsewhere hγ V
        refine ⟨N, fun j => ?_⟩
        obtain ⟨ρ, a, b⟩ := hN ((s V)⁻¹ ^ (j + 1))
        exact ⟨ρ, trivial, rk_mem V (rk_mul_ge V a (.inr (p V _).ge) (by omega)), b⟩)
      S (f := f) (g := x) trivial trivial fun V n => (hS V n).1
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · simpa [dx, div_eq_mul_inv] using this
    · intro V n
      by_contra m
      obtain ⟨⟨a, -⟩, b⟩ := hS V m
      exact n ((L V).r0 _ (g V f (.inr (by rw [b]; exact (mem_iff_ord _ _).1 a))))
theorem rk_holds : RiemannRochWithForms := fun _ _ _ _ _ _ _ _ _ dx _ _ _ hg _ hK D => (rk_res hg dx hK).elim fun _ h => h.rr hg D
theorem rk_of : HS → RiemannRochWithForms := fun _ => rk_holds
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
