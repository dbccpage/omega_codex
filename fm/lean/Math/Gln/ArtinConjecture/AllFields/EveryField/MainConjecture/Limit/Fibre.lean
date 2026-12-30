import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa Filter
open scoped PowerSeries Classical

section
variable {R R' : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] {c d : ℕ → 𝕆 R} {y z : 𝕆 (UltraRing R)}

def Poles (c : ℕ → 𝕆 R) : Prop := ∀ e : ℕ, ∃ N, ∀ᶠ m in NatHyperfilter, ∀ k < N, (c m).coeff k ∈ maximalIdeal R ^ e

def IsLaurentUltralimit (c : ℕ → 𝕆 R) (y : 𝕆 (UltraRing R)) : Prop := Poles c ∧ ∀ k, y.coeff k = UltraRing.mk fun m => (c m).coeff k

theorem Poles.exists (h : Poles c) : ∃ y, IsLaurentUltralimit c y :=
  ((𝕆.exists_iff (c := fun k => UltraRing.mk fun m => (c m).coeff k)).2 fun e => (h e).elim fun N h =>
    (eventually_lt_atBot N).mono fun k l => UltraRing.mk_mem_pow.2 (h.mono fun _ h => h k l)).imp fun _ k => ⟨h, k⟩

theorem map_mem_pow (f : R →+* R') [IsLocalHom f] {a : R} {e : ℕ} (h : a ∈ maximalIdeal R ^ e) : f a ∈ maximalIdeal R' ^ e :=
  Ideal.pow_right_mono (map_maximalIdeal_le f) e (Ideal.map_pow f _ e ▸ Ideal.mem_map_of_mem f h)

theorem coeff_mem {n : ℕ} {s : R⟦X⟧} (h : s ∈ maximalIdeal _ ^ n) (k : ℕ) : s.coeff k ∈ maximalIdeal R ^ (n - k) := by
  induction n generalizing s k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun _ _ a b => by simpa using add_mem a b
    rw [PowerSeries.coeff_mul]
    refine sum_mem fun ⟨i, j⟩ m => ?_
    have : b.coeff j ∈ maximalIdeal R ^ (1 - j) := by
      cases j
      · simpa [PowerSeries.isUnit_iff_constantCoeff] using hb
      · simp
    replace := Ideal.mul_mem_mul (ih ha i) this
    rw [← pow_add] at this
    exact Ideal.pow_le_pow_right (by simp at m; omega) this

variable (R) in
theorem exists_ser : ∃ π : UltraRing R⟦X⟧ →+* (UltraRing R)⟦X⟧, ∀ s k, (π (UltraRing.mk s)).coeff k = UltraRing.mk fun m => (s m).coeff k := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (ℕ → R⟦X⟧) →+* (ℕ → R)⟦X⟧, ∀ s k, (φ s).coeff k = fun m => (s m).coeff k :=
    ⟨.mk' ⟨⟨fun s => PowerSeries.mk fun k m => (s m).coeff k, by ext k m; by_cases h : k = 0 <;> simp [h]⟩,
      fun _ _ => by ext; simp [PowerSeries.coeff_mul]⟩ fun _ _ => by ext; simp, fun s k => PowerSeries.coeff_mk k fun k m => (s m).coeff k⟩
  obtain ⟨π, h⟩ : ∃ π : UltraRing R⟦X⟧ →+* (UltraRing R)⟦X⟧, ∀ s, π (UltraRing.mk s) = (φ s).map UltraRing.mk :=
    ⟨_, UltraRing.mk.liftOfSurjective_comp_apply UltraRing.mk_surjective ⟨(PowerSeries.map UltraRing.mk).comp φ, fun s h => PowerSeries.ext fun k => by
      rw [RingHom.comp_apply, PowerSeries.coeff_map, hφ, map_zero]
      exact UltraRing.mk_eq_zero.2 fun n => (UltraRing.mk_eq_zero.1 h (n + k)).mono fun _ h => by simpa using coeff_mem h k⟩⟩
  exact ⟨π, by simp [h, hφ]⟩

def ser : UltraRing R⟦X⟧ →+* (UltraRing R)⟦X⟧ := (exists_ser R).choose

@[simp] theorem coeff_ser (s : ℕ → R⟦X⟧) (k) : (ser (UltraRing.mk s)).coeff k = UltraRing.mk fun m => (s m).coeff k := (exists_ser R).choose_spec s k

theorem ser_comp : (ser (R := R)).comp (algebraMap R⟦X⟧ _) = PowerSeries.map (algebraMap R _) := by ext; simp [UltraRing.algebraMap_eq]

namespace IsLaurentUltralimit

theorem congr (h : IsLaurentUltralimit c y) (e : ∀ᶠ m in NatHyperfilter, c m = d m) : IsLaurentUltralimit d y :=
  ⟨fun n => (h.1 n).imp fun _ h => (h.and e).mono fun _ h => h.2 ▸ h.1, fun k => (h.2 k).trans (UltraRing.mk_congr (e.mono fun _ e => by rw [e]))⟩

theorem unique (h : IsLaurentUltralimit c y) (k : IsLaurentUltralimit c z) : y = z := 𝕆.ext fun i => (h.2 i).trans (k.2 i).symm

theorem const (a : 𝕆 R) : IsLaurentUltralimit (fun _ => a) (𝕆.map (algebraMap R _) a) :=
  ⟨fun e => (eventually_atBot.1 (𝕆.exists_iff.1 ⟨a, fun _ => rfl⟩ e)).imp fun _ h => .of_forall fun _ k l => h k l.le, fun _ => 𝕆.coeff_map ..⟩

theorem zero : IsLaurentUltralimit (fun _ => (0 : 𝕆 R)) 0 := by simpa using const (0 : 𝕆 R)

theorem add (h : IsLaurentUltralimit c y) (k : IsLaurentUltralimit d z) : IsLaurentUltralimit (fun m => c m + d m) (y + z) := by
  refine ⟨fun e => ?_, fun i => by simp only [(𝕆.isLinear_coeff i).map_add, h.2, k.2, ← map_add]; rfl⟩
  obtain ⟨a, ha⟩ := h.1 e
  obtain ⟨b, hb⟩ := k.1 e
  exact ⟨min a b, (ha.and hb).mono fun m h i l => by rw [(𝕆.isLinear_coeff i).map_add]; exact add_mem (h.1 i (by omega)) (h.2 i (by omega))⟩

theorem mul (h : IsLaurentUltralimit c y) (k : IsLaurentUltralimit d z) : IsLaurentUltralimit (fun m => c m * d m) (y * z) := by
  refine ⟨fun e => ?_, fun i => sub_eq_zero.1 (UltraRing.eq_zero fun e => ?_)⟩ <;> obtain ⟨a, ha⟩ := h.1 e <;> obtain ⟨b, hb⟩ := k.1 e
  · exact ⟨a + b, (ha.and hb).mono fun m h i l => by simpa [Finset.Icc_eq_empty_of_lt (show i - b < a by omega)] using 𝕆.coeff_mul h.1 h.2 i⟩
  have h₁ := 𝕆.coeff_mul (J := maximalIdeal _ ^ e) (x := y) (y := z) (fun i l => h.2 i ▸ UltraRing.mk_mem_pow.2 (ha.mono fun _ h => h i l))
    (fun i l => k.2 i ▸ UltraRing.mk_mem_pow.2 (hb.mono fun _ h => h i l)) i
  rw [← Ideal.Quotient.eq] at h₁ ⊢
  rw [h₁, eq_comm, Ideal.Quotient.eq]
  simp only [h.2, k.2, ← map_mul, ← map_sum, ← map_sub]
  exact UltraRing.mk_mem_pow.2 ((ha.and hb).mono fun m h => by simpa using 𝕆.coeff_mul h.1 h.2 i)

theorem sum {ι : Type} (s : Finset ι) {c : ι → ℕ → 𝕆 R} {y : ι → 𝕆 (UltraRing R)} (h : ∀ i, IsLaurentUltralimit (c i) (y i)) :
    IsLaurentUltralimit (fun m => ∑ i ∈ s, c i m) (∑ i ∈ s, y i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem of (s : ℕ → R⟦X⟧) : IsLaurentUltralimit (fun m => 𝕆.of R (s m)) (𝕆.of _ (ser (UltraRing.mk s))) :=
  ⟨fun _ => ⟨0, .of_forall fun _ _ l => by simp [𝕆.coeff_of, l.not_ge]⟩, fun k => by
    simp only [𝕆.coeff_of]; split_ifs; exacts [coeff_ser _ _, rfl]⟩

theorem map (h : IsLaurentUltralimit c y) (f : R →+* R') [IsLocalHom f] : IsLaurentUltralimit (fun m => 𝕆.map f (c m)) (𝕆.map (UltraRing.map f) y) :=
  ⟨fun e => (h.1 e).imp fun _ h => h.mono fun _ h k l => by simpa using map_mem_pow f (h k l), fun k => by simp [h.2]⟩

end IsLaurentUltralimit
end

open FixedSeq
variable {p : ℕ} [Fact p.Prime] {A A' G H Q Q' : Type} [CommRing A] [CommRing A'] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
  [CommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] [CommGroup Q'] [TopologicalSpace Q'] [DiscreteTopology Q'] (f : G →ₜ* Q) (θ θ' : Iwasawa A G)

def cf (q : Q) : A := (toFin A f θ).coeff q

def openKernel : OpenSubgroup G := ⟨f.toMonoidHom.ker, (isOpen_discrete {1}).preimage (map_continuous f)⟩

theorem mem_openKernel (x) : x ∈ openKernel f ↔ f x = 1 := .rfl

omit [DiscreteTopology Q] in
theorem mk_eq {U : OpenSubgroup G} (h : ∀ x, x ∈ U ↔ f x = 1) {x y : G} : (x : G ⧸ U.toSubgroup) = y ↔ f x = f y :=
  QuotientGroup.eq.trans ((h _).trans (by simp [inv_mul_eq_one]))

theorem fibreMeasure_eq_coeff_proj {U : OpenSubgroup G} (h : ∀ x, x ∈ U ↔ f x = 1) (x : G) : cf f θ (f x) = (proj U θ).coeff (x : G ⧸ U.toSubgroup) := by
  obtain ⟨V, a, k, e, t⟩ := toFin_eq (A := A) f
  obtain rfl : V = U := SetLike.ext fun x => by rw [h, k]
  rw [cf, t, ← e]
  exact Finsupp.mapDomain_apply_of_injective (f := a) (QuotientGroup.mk_surjective.forall₂.2 fun x y => by rw [e, e]; exact (mk_eq f h).2) _ _

theorem fibreMeasure_eq_zero {q} (h : ∀ x, f x ≠ q) : cf f θ q = 0 := by
  obtain ⟨V, a, -, e, t⟩ := toFin_eq (A := A) f
  rw [cf, t]
  exact Finsupp.mapDomain_notin_range (f := a) _ _ (by rintro ⟨⟨x⟩, k⟩; exact h x ((e x).symm.trans k))

theorem fibreMeasure_mapCoeff (φ : A →+* A') (q) : cf f (mapCoeff G φ θ) q = φ (cf f θ q) := by
  by_cases! h : ∀ x, f x ≠ q
  · simp [fibreMeasure_eq_zero _ _ h]
  · obtain ⟨x, rfl⟩ := h; simp [fibreMeasure_eq_coeff_proj f _ (mem_openKernel f)]

theorem fibreMeasure_add (q) : cf f (θ + θ') q = cf f θ q + cf f θ' q := by simp [cf]

theorem fibreMeasure_mul [Fintype Q] (q) : cf f (θ * θ') q = ∑ a, cf f θ a * cf f θ' (a⁻¹ * q) := by
  simp only [cf, map_mul]
  induction toFin A f θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [add_mul, a, b, Finset.sum_add_distrib]
  | single g a => simp [Finsupp.single_apply]

theorem cf_push_eq_sum_fiber [Fintype Q] [DecidableEq Q'] (g : H →ₜ* Q') (φ : G →ₜ* H) (ψ : Q →* Q') (h : ∀ x, ψ (f x) = g (φ x)) (q) :
    cf g (push A φ θ) q = ∑ a with ψ a = q, cf f θ a := by
  rw [cf, ← toFin_push f g φ ψ h]
  change Finsupp.mapDomain ψ _ q = _
  simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter, cf]

theorem fibreMeasure_comp_eq_sum [Fintype Q] [DecidableEq Q'] (g : G →ₜ* Q') (ψ : Q →* Q') (h : ∀ x, ψ (f x) = g x) (q) : cf g θ q = ∑ a with ψ a = q, cf f θ a := by
  rw [← cf_push_eq_sum_fiber f θ g (.id _) ψ h, push_id]

theorem cf_push_eq_cf_comp [Fintype Q] (g : H →ₜ* Q) (φ : G →ₜ* H) (q) : cf g (push A φ θ) q = cf (g.comp φ) θ q := by
  simp [cf_push_eq_sum_fiber (g.comp φ) θ g φ (.id _) fun _ => rfl, Finset.sum_filter]

theorem cf_one_eq_aug_of_trivial (h : ∀ x, f x = 1) : cf f θ 1 = aug A G θ := by
  rw [← h 1, fibreMeasure_eq_coeff_proj f θ (U := ⊤) (by simp [h]), aug_eq ⊤]
  induction proj ⊤ θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, ← a, ← b]; rfl
  | single g a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    rw [(QuotientGroup.eq (s := (⊤ : OpenSubgroup G).toSubgroup) (a := 1) (b := g)).2 trivial, evalLevel_single]; simp

variable {θ} in
theorem cf_eq_zero_of_supp {s} (h : Supp s θ) {q} (k : ∀ x ∈ s, f x ≠ q) : cf f θ q = 0 := by
  by_contra n
  refine n (fibreMeasure_eq_zero f θ ?_)
  rintro x rfl
  rw [fibreMeasure_eq_coeff_proj f θ (mem_openKernel f)] at n
  obtain ⟨y, m, e⟩ := h _ _ n
  exact k y m ((mk_eq f (mem_openKernel f)).1 e)

variable [IsFiniteZpModule p G] [Fintype Q] [Fintype Q']

include p in
theorem cf_part_eq_cf_prod (g : G →ₜ* Q') (a q) : cf g (part {x | f x = a} θ) q = cf (f.prod g) θ (a, q) := by
  obtain ⟨h, k⟩ := (part_eq_iff (s := {x | f x = a}) (θ := θ) ((isClopen_discrete {a}).preimage (map_continuous f))).1 rfl
  rw [fibreMeasure_comp_eq_sum (f.prod g) _ g (.snd _ _) fun _ => rfl, Finset.sum_eq_single_of_mem (a, q) (by exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)]
  · rw [← add_zero (cf _ _ _), ← cf_eq_zero_of_supp (f.prod g) k (q := (a, q)) fun x m e => m congr(($e).1), ← fibreMeasure_add, add_sub_cancel]
  · exact fun b m n => cf_eq_zero_of_supp _ h fun x k e => n (Prod.ext (e ▸ k) (Finset.mem_filter.1 m).2)

theorem measureNorm_openKernel_eq_det (su : Function.Surjective f) : nm (openKernel f) θ = (Matrix.of fun a b : Q => part {x | f x = a / b} θ).det := by
  let _ := Fintype.ofFinite (G ⧸ (openKernel f).toSubgroup)
  obtain ⟨e, h⟩ : ∃ e : G ⧸ (openKernel f).toSubgroup ≃* Q, ∀ x : G, e x = f x := ⟨QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom su, fun _ => rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e.toEquiv, nm]
  congr 1; ext a b : 1
  simp [← e.injective.eq_iff, h, -EmbeddingLike.apply_eq_iff_eq]

theorem index_openKernel (su : Function.Surjective f) : (openKernel f).index = Nat.card Q :=
  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom su).toEquiv

end ArtinAllFields.EF.MC.DeterminantLimit
