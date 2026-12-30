import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open IsLocalRing

theorem exists_comap_pow_le {B R : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] [CommRing R] [ArtinSoluble.CA.IsCNL R] (f : B →+* R) (M : ℕ) :
    ∃ N, (maximalIdeal R ^ N).comap f ≤ RingHom.ker f ⊔ maximalIdeal B ^ M := by
  let J : ℕ → Ideal B := fun N => (maximalIdeal R ^ N).comap f
  have hd : Directed (· ≥ ·) J := fun a c =>
    ⟨max a c, Ideal.comap_mono (Ideal.pow_le_pow_right (le_max_left a c)), Ideal.comap_mono (Ideal.pow_le_pow_right (le_max_right a c))⟩
  obtain ⟨N, hN⟩ := ArtinSoluble.CA.exists_least_sup_pow J hd M
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨y, h1, h2⟩ := ArtinSoluble.CA.exists_mem_cosets J hd 0 (by simp) M x (by simpa using fun j => hN j hx)
  have h2 : ∀ i, f y ∈ maximalIdeal R ^ i := fun i => by simpa [J] using h2 i
  have hy : f y = 0 := IsHausdorff.haus (I := maximalIdeal R) inferInstance _ fun i =>
    SModEq.zero.2 (by simpa using h2 i)
  exact Submodule.mem_sup.2 ⟨y, hy, x - y, by simpa using neg_mem h1, add_sub_cancel y x⟩

theorem indep {Y A E : Type} [CommRing Y] [IsLocalRing Y] [IsNoetherianRing Y] [CommRing A] [IsLocalRing A] (φ : Y →+* A) [IsLocalHom φ]
    (hφ : φ.Flat) (int : ∀ y : Y, ∃ a : ℤ, y - a ∈ maximalIdeal Y) (w : E → A) (p : ℕ) (hp : (p : Y) ∈ maximalIdeal Y)
    (hw : ∀ (s : Finset E) (c : E → ℤ), ∑ e ∈ s, (c e : A) * w e ∈ maximalIdeal A → ∀ e ∈ s, (p : ℤ) ∣ c e)
    (J : Ideal Y) (N : ℕ) (pw : maximalIdeal Y ^ N ≤ J) (s : Finset E) (b : E → Y)
    (h : ∑ e ∈ s, w e * φ (b e) ∈ Ideal.map φ J) : ∀ e ∈ s, b e ∈ J := by
  let _ := φ.toAlgebra
  have : Module.Flat Y A := hφ
  induction J using IsNoetherian.induction generalizing b with
  | hgt J big =>
    by_cases top : J = ⊤
    · intro e _; rw [top]; trivial
    have ne0 : ¬ maximalIdeal Y ^ 0 ≤ J := by simpa using top
    obtain ⟨i, hi, hi'⟩ : ∃ i, ¬ maximalIdeal Y ^ i ≤ J ∧ maximalIdeal Y ^ (i + 1) ≤ J := by
      classical
      obtain ⟨i, hi⟩ : ∃ i, Nat.find ⟨N, pw⟩ = i + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 => ne0 (h0 ▸ Nat.find_spec (⟨N, pw⟩ : ∃ m, maximalIdeal Y ^ m ≤ J))
      exact ⟨i, Nat.find_min (⟨N, pw⟩ : ∃ m, maximalIdeal Y ^ m ≤ J) (by omega), hi ▸ Nat.find_spec (⟨N, pw⟩ : ∃ m, maximalIdeal Y ^ m ≤ J)⟩
    obtain ⟨y, y1, y2⟩ := SetLike.not_le_iff_exists.1 hi
    have my : ∀ m ∈ maximalIdeal Y, m * y ∈ J := fun m hm => hi' (by rw [pow_succ']; exact Ideal.mul_mem_mul hm y1)
    have ih := big (Ideal.span {y} ⊔ J) (right_lt_sup.2 (by simpa using y2)) (pw.trans le_sup_right) b
      (Ideal.map_mono le_sup_right h)
    have coef : ∀ e, ∃ c : ℤ, e ∈ s → b e - c * y ∈ J := fun e => by
      by_cases he : e ∈ s
      · obtain ⟨z, v, hv, ev⟩ := Ideal.mem_span_singleton_sup.1 (ih e he)
        obtain ⟨c, hc⟩ := int z
        refine ⟨c, fun _ => ?_⟩
        rw [← ev, show z * y + v - c * y = (z - c) * y + v by ring]
        exact add_mem (my _ hc) hv
      · exact ⟨0, fun h => absurd h he⟩
    choose c hc using coef
    have key : φ y * ∑ e ∈ s, (c e : A) * w e ∈ Ideal.map φ J := by
      have : φ y * ∑ e ∈ s, (c e : A) * w e = (∑ e ∈ s, w e * φ (b e)) - ∑ e ∈ s, w e * φ (b e - c e * y) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_sub, map_mul, map_intCast]; ring
      rw [this]
      exact sub_mem h (Ideal.sum_mem _ fun e he => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (hc e he)))
    have inm : ∑ e ∈ s, (c e : A) * w e ∈ maximalIdeal A := by
      have := ArtinSoluble.FlatColon.mem (C := A) (I := J) (J := maximalIdeal Y) (a := y)
        (fun x hx u => y2 ((Ideal.mul_unit_mem_iff_mem J u).1 hx)) key
      exact ((local_hom_TFAE φ).out 1 3 rfl rfl).1 ‹IsLocalHom φ› this
    intro e he
    obtain ⟨d, hd⟩ := hw s c inm e he
    have : (c e : Y) * y ∈ J := my _ (by rw [hd, Int.cast_mul, Int.cast_natCast]; exact Ideal.mul_mem_right _ _ hp)
    simpa using add_mem (hc e he) this

variable {p : ℕ} {B BO O R A Y E : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] [CommRing BO] [ArtinSoluble.CA.IsCNL BO] [CommRing O] [IsLocalRing O]
  (ι0 : B →+* BO) (j : O →+* BO) (ω : E → O)

theorem exists_approx_omega (hmB : maximalIdeal BO ≤ (maximalIdeal B).map ι0) (hι0 : (maximalIdeal B).map ι0 ≤ maximalIdeal BO) (hres : ∀ x, ∃ o, x - j o ∈ maximalIdeal BO)
    (hj : ∀ o ∈ maximalIdeal O, j o ∈ maximalIdeal BO)
    (hs : ∀ o : O, ∃ (s : Finset E) (c : E → ℤ), o - ∑ e ∈ s, (c e : O) * ω e ∈ maximalIdeal O) (M : ℕ) (x : BO) :
    ∃ (s : Finset E) (b : E → B), x - ∑ e ∈ s, j (ω e) * ι0 (b e) ∈ maximalIdeal BO ^ M := by
  let _ := ι0.toAlgebra
  suffices H : ∀ x, x ∈ (Submodule.span B (Set.range fun e => j (ω e))) ⊔ (maximalIdeal BO ^ M).restrictScalars B by
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (H x)
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hu
    refine ⟨c.support, c, ?_⟩
    rw [← e, Finsupp.sum, Finset.sum_congr rfl fun e _ => (Algebra.smul_def (c e) (j (ω e))).trans (mul_comm _ _)]
    simpa [RingHom.algebraMap_toAlgebra] using hv
  induction M with
  | zero => intro x; exact Submodule.mem_sup_right (by simp)
  | succ M ih =>
    intro x
    let T := Submodule.span B (Set.range fun e => j (ω e)) ⊔ (maximalIdeal BO ^ (M + 1)).restrictScalars B
    have mul : ∀ m ∈ maximalIdeal B, ∀ r : BO, ι0 m * r ∈ T := fun m hm r => by
      obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (ih r)
      rw [← e, mul_add]
      refine add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ m hu)) (Submodule.mem_sup_right ?_)
      show ι0 m * v ∈ maximalIdeal BO ^ (M + 1)
      rw [pow_succ']
      refine Ideal.mul_mem_mul ?_ hv
      exact hι0 (Ideal.mem_map_of_mem ι0 hm)
    obtain ⟨o, ho⟩ := hres x
    obtain ⟨s, c, hc⟩ := hs o
    have m1 : x - ∑ e ∈ s, (c e : BO) * j (ω e) ∈ maximalIdeal BO := by
      have := add_mem ho (hj _ hc)
      simpa [map_sub, map_sum] using this
    have m2 : x - ∑ e ∈ s, (c e : BO) * j (ω e) ∈ T := by
      refine Submodule.span_induction (p := fun y _ => ∀ r : BO, r * y ∈ T) ?_ (fun r => by simp) (fun a b _ _ ha hb r => by
        rw [mul_add]; exact add_mem (ha r) (hb r)) (fun a y _ hy r => by rw [smul_eq_mul, ← mul_assoc]; exact hy _) (hmB m1) 1
        |> (by simpa using ·)
      rintro _ ⟨m, hm, rfl⟩ r
      rw [mul_comm]; exact mul m hm r
    have m3 : ∑ e ∈ s, (c e : BO) * j (ω e) ∈ T := Submodule.mem_sup_left (Submodule.sum_mem _ fun e _ => by
      rw [show (c e : BO) * j (ω e) = (c e : B) • j (ω e) by rw [Algebra.smul_def, map_intCast]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))
    simpa [T] using add_mem m2 m3

end ArtinAllFieldsProofs.YSeeds
