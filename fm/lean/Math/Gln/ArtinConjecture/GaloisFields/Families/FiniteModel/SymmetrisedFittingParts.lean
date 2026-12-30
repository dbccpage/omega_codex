import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelGalois
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainEndomorphismSymmetrisation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

def elementarySymmetricSum₂ {κ S : Type} [Fintype κ] [CommRing S] (f : κ → S) (k : ℕ) : S :=
  ∑ t ∈ Finset.univ.powersetCard k, ∏ j ∈ t, f j

theorem map_elementarySymmetric {κ S T : Type} [Fintype κ] [CommRing S] [CommRing T] (φ : S →+* T) (f : κ → S) (k : ℕ) :
    φ (elementarySymmetricSum₂ f k) = elementarySymmetricSum₂ (fun j => φ (f j)) k := by
  simp [elementarySymmetricSum₂]

theorem neg_pow_card_eq_sum_elementarySymmetric {κ S : Type} [Fintype κ] [CommRing S] (f : κ → S) (j : κ) :
    (-f j) ^ Fintype.card κ =
      -∑ k ∈ Finset.range (Fintype.card κ), elementarySymmetricSum₂ f (k + 1) * (-f j) ^ (Fintype.card κ - (k + 1)) := by
  have h0 : ∏ i, (f i + (-f j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by ring)
  rw [Finset.prod_add, Finset.sum_powerset, Finset.card_univ, Finset.sum_range_succ'] at h0
  have e : ∀ k, (∑ t ∈ Finset.univ.powersetCard k, (∏ i ∈ t, f i) * ∏ _i ∈ Finset.univ \ t, (-f j)) =
      elementarySymmetricSum₂ f k * (-f j) ^ (Fintype.card κ - k) := fun k => by
    rw [elementarySymmetricSum₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.prod_const, Finset.card_univ_diff, (Finset.mem_powersetCard.1 ht).2]
  simp only [e] at h0
  have e0 : elementarySymmetricSum₂ f 0 = 1 := by simp [elementarySymmetricSum₂]
  rw [e0, one_mul, Nat.sub_zero] at h0
  linear_combination h0

section artinian
variable {R V S : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommRing S] (σ : S →+* Module.End R V)

def radAnn (x : V) : Ideal S :=
  Ideal.radical
   ({carrier := {a | σ a x = 0}
     add_mem' := fun {a b} (ha : σ a x = 0) (hb : σ b x = 0) => by simp [ha, hb]
     zero_mem' := by simp
     smul_mem' := fun r a (ha : σ a x = 0) => by
       simp only [smul_eq_mul, Set.mem_setOf_eq, map_mul, Module.End.mul_apply, ha, map_zero] } : Ideal S)

theorem mem_fittingNilpotentPart (a : S) (x : V) : x ∈ fittingNilpotentPart (σ a) ↔ a ∈ radAnn σ x := by
  have hm : Monotone fun k : ℕ => LinearMap.ker ((σ a) ^ k) := fun i j hij y hy => by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
    simp only [LinearMap.mem_ker] at hy ⊢
    rw [add_comm, pow_add, Module.End.mul_apply, hy, map_zero]
  rw [fittingNilpotentPart, Submodule.mem_iSup_of_directed _ hm.directed_le]
  simp [radAnn, Ideal.mem_radical_iff, LinearMap.mem_ker]

theorem iInf_fittingNilpotentPart_elementarySymmetric {κ : Type} [Fintype κ] (f : κ → S) :
    (⨅ j, fittingNilpotentPart (σ (f j))) = ⨅ k : Fin (Fintype.card κ), fittingNilpotentPart (σ (elementarySymmetricSum₂ f (k.val + 1))) := by
  ext x
  simp only [Submodule.mem_iInf, mem_fittingNilpotentPart]
  constructor
  · intro h k
    refine sum_mem fun t ht => ?_
    obtain ⟨j, hj⟩ := (Finset.card_pos (s := t)).1 (by rw [(Finset.mem_powersetCard.1 ht).2]; omega)
    rw [← Finset.mul_prod_erase _ _ hj]
    exact Ideal.mul_mem_right _ _ (h j)
  · intro h j
    have h1 : (-f j) ^ Fintype.card κ ∈ radAnn σ x := by
      rw [neg_pow_card_eq_sum_elementarySymmetric]
      exact neg_mem (sum_mem fun k hk => Ideal.mul_mem_right _ _ (h ⟨k, Finset.mem_range.1 hk⟩))
    have h2 : -f j ∈ radAnn σ x := by
      have := Ideal.mem_radical_iff.2 ⟨_, h1⟩
      unfold radAnn at this ⊢
      rwa [Ideal.radical_idem] at this
    simpa using neg_mem h2

variable [IsArtinian R V] [IsNoetherian R V]

theorem fittingInvertiblePart_mul (a b : S) : fittingInvertiblePart (σ (a * b)) = fittingInvertiblePart (σ a) ⊓ fittingInvertiblePart (σ b) := by
  have hc : ∀ (p q : S) (x : V), σ p (σ q x) = σ q (σ p x) := fun p q x => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  have inv : ∀ (p q : S) (x : V), x ∈ fittingInvertiblePart (σ p) → σ q x ∈ fittingInvertiblePart (σ p) := fun p q x hx => by
    simp only [fittingInvertiblePart, Submodule.mem_iInf, LinearMap.mem_range, ← map_pow] at hx ⊢
    intro k
    obtain ⟨y, hy⟩ := hx k
    exact ⟨σ q y, by rw [hc, hy]⟩
  have inj : ∀ (p : S) (x : V), x ∈ fittingInvertiblePart (σ p) → σ p x = 0 → x = 0 := fun p x hx h0 => by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((σ p).eventually_disjoint_ker_pow_range_pow)
    have hd := hN (N + 1) (by omega)
    have h1 : x ∈ LinearMap.ker ((σ p) ^ (N + 1)) := by
      rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, h0, map_zero]
    have h2 : x ∈ LinearMap.range ((σ p) ^ (N + 1)) := (Submodule.mem_iInf _).1 hx (N + 1)
    exact Submodule.disjoint_def.1 hd x h1 h2
  refine le_antisymm (le_inf ?_ ?_) ?_
  · refine iInf_mono fun k => ?_
    rw [map_mul, ← map_mul, ← map_pow, mul_pow, map_mul, map_pow, map_pow]
    exact LinearMap.range_comp_le_range _ _
  · refine iInf_mono fun k => ?_
    rw [mul_comm, ← map_pow, mul_pow, map_mul, map_pow, map_pow]
    exact LinearMap.range_comp_le_range _ _
  · let W := fittingInvertiblePart (σ a) ⊓ fittingInvertiblePart (σ b)
    let g : W →ₗ[R] W := (σ (a * b)).restrict fun x hx => ⟨inv a _ x hx.1, inv b _ x hx.2⟩
    have hg : Function.Surjective g := by
      refine IsArtinian.surjective_of_injective_endomorphism g ((injective_iff_map_eq_zero g).2 fun x hx => ?_)
      have h : σ a (σ b x.1) = 0 := by
        rw [← Module.End.mul_apply, ← map_mul]
        exact congrArg Subtype.val hx
      exact Subtype.ext (inj b _ x.2.2 (inj a _ (inv a b _ x.2.1) h))
    intro x hx
    rw [fittingInvertiblePart, Submodule.mem_iInf]
    intro k
    have H : ∀ k : ℕ, ∀ y : W, y.1 ∈ LinearMap.range ((σ (a * b)) ^ k) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        obtain ⟨z, rfl⟩ := hg y
        obtain ⟨v, hv⟩ := ih z
        exact ⟨v, by rw [pow_succ', Module.End.mul_apply, hv]; rfl⟩
    exact H k ⟨x, hx⟩

omit [IsArtinian R V] [IsNoetherian R V] in
theorem fittingInvertiblePart_one : fittingInvertiblePart (σ 1) = ⊤ := by
  simp [fittingInvertiblePart, Module.End.one_eq_id]

theorem fittingInvertiblePart_pow (a : S) {e : ℕ} (he : 1 ≤ e) : fittingInvertiblePart (σ (a ^ e)) = fittingInvertiblePart (σ a) := by
  induction e, he using Nat.le_induction with
  | base => rw [pow_one]
  | succ e _ ih => rw [pow_succ, fittingInvertiblePart_mul, ih, inf_idem]

omit [IsArtinian R V] [IsNoetherian R V] in
theorem fittingInvertiblePart_smul (r : R) (hr : IsUnit r) (T : Module.End R V) : fittingInvertiblePart (r • T) = fittingInvertiblePart T := by
  refine iInf_congr fun k => ?_
  rw [smul_pow]
  obtain ⟨u, rfl⟩ := hr
  refine le_antisymm (LinearMap.range_le_iff_comap.2 ?_) (LinearMap.range_le_iff_comap.2 ?_)
  · ext y; simpa using Submodule.smul_mem _ _ (LinearMap.mem_range_self _ y)
  · ext y
    simp only [Submodule.mem_comap, Submodule.mem_top, iff_true, LinearMap.mem_range]
    exact ⟨(↑(u ^ k)⁻¹ : R) • y, by
      rw [LinearMap.smul_apply, map_smul, smul_smul, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_smul]⟩

theorem fittingInvertiblePart_prod {ι : Type} [Fintype ι] (u u' : ι → S) (r : ι → R) (hr : ∀ j, IsUnit (r j)) (e : ι → ℕ)
    (he : ∀ j, 1 ≤ e j) (hu : ∀ j, σ (u' j) = r j • (σ (u j)) ^ e j) :
    (⨅ j, fittingInvertiblePart (σ (u j))) = fittingInvertiblePart (σ (∏ j, u' j)) := by
  have h : ∀ s : Finset ι, fittingInvertiblePart (σ (∏ j ∈ s, u' j)) = ⨅ j ∈ s, fittingInvertiblePart (σ (u j)) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using fittingInvertiblePart_one σ
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, fittingInvertiblePart_mul, ih, Finset.iInf_insert, hu, fittingInvertiblePart_smul _ (hr j), ← map_pow,
        fittingInvertiblePart_pow σ _ (he j)]
  simp [h Finset.univ]

end artinian
end ArtinGaloisProofs.ChainEndomorphismSymmetrisation
