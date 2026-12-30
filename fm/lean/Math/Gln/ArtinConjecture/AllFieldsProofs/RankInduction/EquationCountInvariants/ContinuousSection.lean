import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CandidateLiftErased
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open scoped Topology

variable {B T : Type} [CommRing B] [CommRing T] [IsCNL B] [IsCNL T] {f : B →+* T}

theorem local_of_surj (hf : Function.Surjective f) : IsLocalHom f := .of_surjective f hf

theorem map_max (hf : Function.Surjective f) : (maximalIdeal B).map f = maximalIdeal T := by
  have := local_of_surj hf
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit f x hx) fun u hu => ?_
  obtain ⟨x, rfl⟩ := hf u
  refine Ideal.mem_map_of_mem f ?_
  exact fun h => hu (h.map f)

theorem max_map_mem (hf : Function.Surjective f) {x : B} (hx : x ∈ maximalIdeal B) : f x ∈ maximalIdeal T :=
  map_max hf ▸ Ideal.mem_map_of_mem f hx

theorem pow_map (hf : Function.Surjective f) (j : ℕ) : (maximalIdeal B ^ j).map f = maximalIdeal T ^ j := by
  rw [Ideal.map_pow, map_max hf]

theorem exists_pow_disjoint (K : Ideal B) (hK : ∀ a ∈ maximalIdeal B, ∀ x ∈ K, a * x = 0) :
    ∃ N, ∀ x ∈ K, x ∈ maximalIdeal B ^ N → x = 0 := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal B) K
  refine ⟨k + 1, fun x hx hN => ?_⟩
  have h : x ∈ maximalIdeal B ^ (k + 1) • (⊤ : Submodule B B) ⊓ K := ⟨by simpa [Ideal.smul_eq_mul] using hN, hx⟩
  rw [hk (k + 1) (by omega), Nat.add_sub_cancel_left, pow_one] at h
  exact Submodule.smul_induction_on h (fun a ha y hy => hK a ha y hy.2) fun a b ha hb => by rw [ha, hb, add_zero]

theorem exists_section (hf : Function.Surjective f) (hK : ∀ a ∈ maximalIdeal B, ∀ x, f x = 0 → a * x = 0) :
    ∃ σ : T → B, σ 0 = 0 ∧ (∀ u, f (σ u) = u) ∧
      ∀ j, ∃ j', ∀ u u', u - u' ∈ maximalIdeal T ^ j' → σ u - σ u' ∈ maximalIdeal B ^ j := by
  classical
  obtain ⟨N, hN⟩ := exists_pow_disjoint (RingHom.ker f) fun a ha x hx => hK a ha x hx
  let q := Ideal.Quotient.mk (maximalIdeal T ^ N)
  have ex (d : T) : ∃ x : B, f x = d ∧ ∀ j, N ≤ j → d ∈ maximalIdeal T ^ j → x ∈ maximalIdeal B ^ j := by
    by_cases h : d ∈ maximalIdeal T ^ N
    · have up (j) (h : d ∈ maximalIdeal T ^ j) : ∃ x ∈ maximalIdeal B ^ j, f x = d :=
        (Ideal.mem_map_iff_of_surjective f hf).1 (pow_map hf j ▸ h)
      obtain ⟨x, hx, rfl⟩ := up N h
      refine ⟨x, rfl, fun j hj hd => ?_⟩
      obtain ⟨y, hy, e⟩ := up j hd
      have := hN (x - y) (by simp [RingHom.mem_ker, e]) (Ideal.sub_mem _ hx (Ideal.pow_le_pow_right hj hy))
      rwa [sub_eq_zero.1 this]
    · obtain ⟨x, hx⟩ := hf d
      exact ⟨x, hx, fun j hj hd => (h (Ideal.pow_le_pow_right hj hd)).elim⟩
  choose τ fτ mτ using ex
  let r : T ⧸ maximalIdeal T ^ N → T := Function.surjInv Ideal.Quotient.mk_surjective
  let s : T → B := fun u => Function.surjInv hf (r (q u)) + τ (u - r (q u))
  have fs (u) : f (s u) = u := by simp [s, fτ, Function.surjInv_eq hf]
  refine ⟨fun u => s u - s 0, sub_self _, fun u => by simp [fs], fun j => ⟨max j N, fun u u' h => ?_⟩⟩
  have hu : u - u' ∈ maximalIdeal T ^ N := Ideal.pow_le_pow_right (le_max_right j N) h
  have e : q u = q u' := Ideal.Quotient.eq.2 hu
  have m (w : T) : w - r (q w) ∈ maximalIdeal T ^ N :=
    Ideal.Quotient.eq.1 (Function.surjInv_eq Ideal.Quotient.mk_surjective _).symm
  have k : τ (u - r (q u)) - τ (u' - r (q u)) = τ (u - u') := by
    refine sub_eq_zero.1 (hN _ (by simp [RingHom.mem_ker, fτ]) ?_)
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (mτ _ N le_rfl (m u)) (mτ _ N le_rfl (e ▸ m u'))) (mτ _ N le_rfl hu)
  have : s u - s 0 - (s u' - s 0) = τ (u - u') := by rw [← k]; simp only [s, e]; ring
  show s u - s 0 - (s u' - s 0) ∈ _
  rw [this]
  exact Ideal.pow_le_pow_right (le_max_left j N) (mτ _ _ (le_max_right j N) h)

theorem isCont_section {σ : T → B} (hσ : ∀ j, ∃ j', ∀ u u', u - u' ∈ maximalIdeal T ^ j' → σ u - σ u' ∈ maximalIdeal B ^ j)
    {D : Type} [TopologicalSpace D] {h : D → T} (hh : IsCont T h) : IsCont B fun g => σ (h g) :=
  isCont_self_iff.2 fun j g => by
    obtain ⟨j', hj⟩ := hσ j
    exact (isCont_self_iff.1 hh j' g).mono fun g' e => hj _ _ e

theorem isCont_add_lc {D : Type} [TopologicalSpace D] {h w : D → B} (hh : IsCont B h) (hw : IsLocallyConstant w) :
    IsCont B fun g => h g + w g :=
  isCont_self_iff.2 fun j g => ((isCont_self_iff.1 hh j g).and ((IsLocallyConstant.iff_eventually_eq _).1 hw g)).mono
    fun g' e => by rw [e.2, add_sub_add_right_eq_sub]; exact e.1

theorem isCont_ringHom {C : Type} [CommRing C] [IsCNL C] (φ : B →+* C) (hφ : Function.Surjective φ) {D : Type}
    [TopologicalSpace D] {h : D → B} (hh : IsCont B h) : IsCont C fun g => φ (h g) :=
  isCont_self_iff.2 fun j g => (isCont_self_iff.1 hh j g).mono fun g' e => by
    rw [← map_sub, ← pow_map hφ j]; exact Ideal.mem_map_of_mem φ e

end ArtinAllFieldsProofs.CandidateLiftErased
