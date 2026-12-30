import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.Nakayama
noncomputable section
open Classical
namespace PadicSections.G.FrobeniusOnFiltration
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.FiniteDifferences PadicSections.G.AugmentationDecomposition PadicSections.G.IntegralLogarithm PadicSections.G.AugmentationPowerNakayama
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {si : O ≃+* O} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] {m : Γ →* Tˣ} {n : ℕ} {Φ : T →+ T}
theorem exists_frobenius_sub_smul_mem_filtration {N a k : ℕ} (h : IsSemilinearPowerMap m si N Φ) (ha : ∀ i, i ≠ 0 → i < k + 2 → a ∣ N.choose i) {x : T} (hx : x ∈ AugmentationPower O m (k + 2)) :
    ∃ y ∈ AugmentationPower O m (k + 2), Φ x - ((N : O) * a) • y ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T := by
  have := ik_induction (m := m) (O := O) (k + 2) (((AugmentationPower O m (k + 2)).map (LinearMap.lsmul O T ((N : O) * a)) ⊔ (AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T)).toAddSubgroup.comap Φ) (fun c L hL => by
    rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, h.prod]; apply Submodule.smul_mem
    match L, hL with
    | g :: b :: L, hL =>
    have hL' : (b :: L).length = k + 1 := by simpa using hL
    have h1 := main (O := O) m g (b :: L) N
    have h2 := w_mem (O := O) m g (b :: L)
    rw [hL'] at h1 h2
    rw [← sub_add_cancel (D _ _) _]
    refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left ?_)
    rw [Finset.smul_sum]
    refine sum_mem fun i hi => ?_
    by_cases h0 : i = 0
    · simp [h0, w_zero]
    obtain ⟨d, hd⟩ := ha i h0 (Finset.mem_range.1 hi)
    refine ⟨d • w m g (b :: L) i, nsmul_mem (h2 i) d, ?_⟩
    rw [hd, LinearMap.lsmul_apply]; module) x hx
  obtain ⟨_, ⟨y, hy, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 this
  exact ⟨y, hy, by rw [← e]; simpa using hb⟩
theorem iter {N : ℕ} (h : IsSemilinearPowerMap m si N Φ) (s : ℕ) : ∃ (si' : O ≃+* O) (Ψ : T →+ T), IsSemilinearPowerMap m si' (N ^ (s + 1)) Ψ ∧ ∀ x, Ψ x = Φ^[s + 1] x := by
  induction s with
  | zero => exact ⟨si, Φ, by simpa using h, fun _ => rfl⟩
  | succ s ih =>
    obtain ⟨si', Ψ, h1, h2⟩ := ih
    refine ⟨si'.trans si, Φ.comp Ψ, fun c g => ?_, fun x => by rw [Function.iterate_succ_apply', ← h2]; rfl⟩
    rw [AddMonoidHom.comp_apply, h1, ← Units.val_pow_eq_pow_val, ← map_pow, h, map_pow, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_succ]; rfl
variable [Algebra ℤ_[l] O]
theorem nil (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (h : IsSemilinearPowerMap m si l Φ) {k : ℕ} {x x' : T} (hx : x ∈ AugmentationPower O m (k + 2))
    (hx' : Φ^[k + 2] x - (l : O) ^ (k + 2) • x' ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T) : ∃ y ∈ AugmentationPower O m (k + 2), x' - (l : O) • y ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T := by
  have := hU.1
  have hp : l.Prime := Fact.out
  obtain ⟨si', Ψ, h1, h2⟩ := iter h (k + 1)
  obtain ⟨y, hy, e⟩ := exists_frobenius_sub_smul_mem_filtration h1 (fun i h0 hi => hp.dvd_choose_pow h0 (hi.trans (Nat.lt_pow_self hp.one_lt)).ne) hx
  refine ⟨y, hy, hT.2.2.2.2.1 _ _ _ (pow_ne_zero (k + 2) (natCast_ne_zero_of_unramified hU)) ?_⟩
  convert sub_mem e hx' using 1
  rw [h2]; push_cast; module
theorem onto (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (h : IsSemilinearPowerMap m si l Φ) {k : ℕ} {y : T} (hy : y ∈ AugmentationPower O m (k + 2)) :
    ∃ x ∈ AugmentationPower O m (k + 2), (l : O) • x - Φ x - (l : O) • y ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T := by
  have := hT.2.1
  let W : AddSubgroup T :=
    { carrier := {y | ∃ x ∈ AugmentationPower O m (k + 2), (l : O) • x - Φ x - (l : O) • y ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨x, hx, e⟩ ⟨x', hx', e'⟩
        exact ⟨x + x', add_mem hx hx', by convert add_mem e e' using 1; rw [map_add]; module⟩
      neg_mem' := by
        rintro a ⟨x, hx, e⟩
        exact ⟨-x, neg_mem hx, by convert neg_mem e using 1; rw [map_neg]; module⟩ }
  refine le_of_nakayama_approximation hU (AugmentationPower O m (k + 2)).toAddSubgroup W (fun a x hx => Submodule.smul_mem _ _ hx) ?_ (fun y hy => ?_) hy
  · rintro a y ⟨x, hx, e⟩
    exact ⟨_, Submodule.smul_mem _ (algebraMap _ O a) hx, by
      convert Submodule.smul_mem _ (algebraMap _ O a) e using 1; rw [h.smul hT, hU.2.2.2.2.1, smul_comm, smul_comm (l : O), smul_sub, smul_sub]⟩
  have h1 : ∀ s : ℕ, ∃ z ∈ AugmentationPower O m (k + 2), Φ^[s] y - (l : O) ^ s • z ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T ∧ y - z ∈ W := by
    intro s
    induction s with
    | zero => exact ⟨y, hy, by simp, by simp⟩
    | succ s ih =>
      obtain ⟨z, hz, e, e'⟩ := ih
      obtain ⟨z', hz', e2⟩ := exists_frobenius_sub_smul_mem_filtration (a := 1) h (by simp) hz
      refine ⟨z', hz', ?_, ?_⟩
      · convert add_mem (h.sup hT (by omega) e) (Submodule.smul_mem _ ((l : O) ^ s) e2) using 1
        rw [Function.iterate_succ_apply', map_sub, h.smul hT, map_pow, map_natCast]; push_cast; module
      · have : z - z' ∈ W := ⟨z, hz, by convert neg_mem e2 using 1; push_cast; module⟩
        simpa using add_mem e' this
  obtain ⟨z, hz, e, e'⟩ := h1 (k + 2)
  obtain ⟨w, hw, e2⟩ := nil hU hT h hy e
  have : z - (l : O) • w ∈ W := ⟨0, zero_mem _, by simpa using Submodule.smul_mem _ (l : O) e2⟩
  exact ⟨w, hw, by simpa using add_mem e' this⟩
theorem inj (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (h : IsSemilinearPowerMap m si l Φ) {k : ℕ} {x : T} (hx : x ∈ AugmentationPower O m (k + 2))
    (e : (l : O) • x - Φ x ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T) : x ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T := by
  have := hT.2.1
  let K : AddSubgroup T := (AugmentationPower O m (k + 2)).toAddSubgroup ⊓ (AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T).toAddSubgroup.comap (DistribSMul.toAddMonoidHom T (l : O) - Φ)
  have hK : ∀ x, x ∈ K ↔ x ∈ AugmentationPower O m (k + 2) ∧ (l : O) • x - Φ x ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T := fun _ => Iff.rfl
  refine le_of_nakayama_approximation hU K (AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T).toAddSubgroup ?_ (fun a x hx => (AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T).smul_mem _ hx) ?_ ((hK x).2 ⟨hx, e⟩)
  · simp only [hK]
    rintro a x ⟨hx, e⟩
    exact ⟨Submodule.smul_mem _ _ hx, by
      convert Submodule.smul_mem _ (algebraMap _ O a) e using 1; rw [h.smul hT, hU.2.2.2.2.1, smul_comm, smul_sub]⟩
  simp only [hK]
  rintro x ⟨hx, e⟩
  have h1 : ∀ s : ℕ, Φ^[s] x - (l : O) ^ s • x ∈ AugmentationPower O m (k + 3) ⊔ CommutatorSubmodule O T := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      convert sub_mem (h.sup hT (by omega) ih) (Submodule.smul_mem _ ((l : O) ^ s) e) using 1
      rw [Function.iterate_succ_apply', map_sub, h.smul hT, map_pow, map_natCast]; module
  obtain ⟨y, hy, e2⟩ := nil hU hT h hx (h1 _)
  refine ⟨y, ⟨hy, hT.2.2.2.2.1 _ _ _ (natCast_ne_zero_of_unramified hU) ?_⟩, e2⟩
  convert add_mem (sub_mem e (Submodule.smul_mem _ (l : O) e2)) (h.sup hT (by omega) e2) using 1
  rw [map_sub, h.smul hT, map_natCast]; module
end PadicSections.G.FrobeniusOnFiltration
