import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.PermutationMatrices
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44
variable {x : LocalCorrespondence.LF} {n : ℕ} {B : Type} [CommRing B]

def ind (J : Subgroup (G x n)) (B : Type) [CommRing B] (t : G x n) : G x n → B :=
  fun g => if ∃ u ∈ J, ∃ u' ∈ J, g = u * t * u' then 1 else 0

def maximalCompactIndicator₂ (x : LocalCorrespondence.LF) (n : ℕ) (B : Type) [CommRing B] : G x n → B :=
  fun g => if g ∈ RamanujanSelberg.KO x.v n then 1 else 0

theorem out_mem {G' : Type} [Group G'] (J : Subgroup G') (g : G') : g⁻¹ * (QuotientGroup.mk g : G' ⧸ J).out ∈ J := by
  refine QuotientGroup.eq.1 ?_
  exact (QuotientGroup.out_eq' _).symm

theorem out_sub {G' : Type} [Group G'] (M J : Subgroup G') (g : M) :
    (g : G')⁻¹ * (((QuotientGroup.mk g : M ⧸ J.subgroupOf M).out : M) : G') ∈ J :=
  Subgroup.mem_subgroupOf.1 (out_mem (J.subgroupOf M) g)

theorem mk_sub {G' : Type} [Group G'] (M J : Subgroup G') {g h : M} :
    (QuotientGroup.mk g : M ⧸ J.subgroupOf M) = QuotientGroup.mk h ↔ (g : G')⁻¹ * (h : G') ∈ J :=
  QuotientGroup.eq.trans Subgroup.mem_subgroupOf

theorem biInv_ind (J : Subgroup (G x n)) (t : G x n) : BiInv J J (ind J B t) := by
  intro g j hj j' hj'
  unfold ind
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨u, hu, u', hu', e⟩
    refine ⟨j'⁻¹ * u, J.mul_mem (J.inv_mem hj') hu, u' * j⁻¹, J.mul_mem hu' (J.inv_mem hj), ?_⟩
    calc g = j'⁻¹ * (j' * g * j) * j⁻¹ := by group
      _ = _ := by rw [e]; group
  · rintro ⟨u, hu, u', hu', rfl⟩
    exact ⟨j' * u, J.mul_mem hj' hu, u' * j, J.mul_mem hu' hj, by group⟩

theorem biInvariant_maximalCompactIndicator {J' J : Subgroup (G x n)} (h' : J' ≤ RamanujanSelberg.KO x.v n) (h : J ≤ RamanujanSelberg.KO x.v n) :
    BiInv J' J (maximalCompactIndicator₂ x n B) := by
  intro g j hj j' hj'
  unfold maximalCompactIndicator₂
  refine if_congr ?_ rfl rfl
  rw [Subgroup.mul_mem_cancel_right _ (h hj), Subgroup.mul_mem_cancel_left _ (h' hj')]

theorem biInv_left {J' J : Subgroup (G x n)} {f : G x n → B} (hf : BiInv J' J f) {j : G x n} (hj : j ∈ J')
    (g : G x n) : f (j * g) = f g := by
  simpa using hf g 1 J.one_mem j hj

theorem biInv_right {J' J : Subgroup (G x n)} {f : G x n → B} (hf : BiInv J' J f) {j : G x n} (hj : j ∈ J)
    (g : G x n) : f (g * j) = f g := by
  simpa using hf g j hj 1 J'.one_mem

theorem out_val {J' J : Subgroup (G x n)} {f : G x n → B} (hf : BiInv J' J f) (g : G x n) :
    f (QuotientGroup.mk g : G x n ⧸ J).out = f g := by
  have h := biInv_right hf (out_mem J g) g
  rwa [mul_inv_cancel_left] at h

theorem mul_ind_ne {J : Subgroup (G x n)} {t g : G x n} (h : ind J B t g ≠ 0) : ∃ u ∈ J, ∃ u' ∈ J, g = u * t * u' := by
  by_contra hne
  exact h (if_neg hne)

theorem finiteSupport_doubleCosetIndicator {J : Subgroup (G x n)} (hJ : J ≤ RamanujanSelberg.KO x.v n) (ho : IsOpen (J : Set (G x n))) (t : G x n) :
    HasFiniteCosetSupport J (ind J B t) := by
  refine (orbit_fin hJ ho t).subset fun h hh => ?_
  obtain ⟨u, hu, u', hu', e⟩ := mul_ind_ne hh
  refine ⟨⟨u, hu⟩, ?_⟩
  show (QuotientGroup.mk (u * t) : G x n ⧸ J) = h
  rw [← QuotientGroup.out_eq' h, QuotientGroup.eq, e, inv_mul_cancel_left]
  exact hu'

theorem finiteSupport_maximalCompactIndicator {J : Subgroup (G x n)} (ho : IsOpen (J : Set (G x n))) : HasFiniteCosetSupport J (maximalCompactIndicator₂ x n B) := by
  refine (orbit_fin le_rfl ho 1).subset fun h hh => ?_
  have hk : (Quotient.out h : G x n) ∈ RamanujanSelberg.KO x.v n := by
    by_contra hne
    exact hh (if_neg hne)
  refine ⟨⟨_, hk⟩, ?_⟩
  show (QuotientGroup.mk (Quotient.out h * 1) : G x n ⧸ J) = h
  rw [mul_one]
  exact QuotientGroup.out_eq' h

theorem biInv_sub {J' J : Subgroup (G x n)} {f g : G x n → B} (hf : BiInv J' J f) (hg : BiInv J' J g) :
    BiInv J' J (f - g) := fun y j hj j' hj' => by
  simp only [Pi.sub_apply, hf y j hj j' hj', hg y j hj j' hj']

theorem finiteSupport_sub {J : Subgroup (G x n)} {f g : G x n → B} (hf : HasFiniteCosetSupport J f) (hg : HasFiniteCosetSupport J g) : HasFiniteCosetSupport J (f - g) := by
  refine (hf.union hg).subset fun h hh => ?_
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hne
  exact hh (by simp [hne.1, hne.2])

theorem biInv_sum {ι : Type} (s : Finset ι) {J' J : Subgroup (G x n)} {f : ι → G x n → B}
    (hf : ∀ a ∈ s, BiInv J' J (f a)) : BiInv J' J (∑ a ∈ s, f a) := fun y j hj j' hj' => by
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a ha => hf a ha y j hj j' hj'

theorem finiteSupport_sum {ι : Type} (s : Finset ι) {J : Subgroup (G x n)} {f : ι → G x n → B}
    (hf : ∀ a ∈ s, HasFiniteCosetSupport J (f a)) : HasFiniteCosetSupport J (∑ a ∈ s, f a) := by
  refine (s.finite_toSet.biUnion hf).subset fun h hh => ?_
  by_contra hne
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at hne
  exact hh (by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun a ha => hne a ha)

theorem biInv_conv {J1' J2' J3' : Subgroup (G x n)} {f g : G x n → B} (hf : BiInv J1' J2' f) (hg : BiInv J2' J3' g) :
    BiInv J1' J3' (conv J2' f g) := by
  intro y j hj j' hj'
  unfold conv
  refine (finsum_eq_of_bijective (fun h : G x n ⧸ J2' => j' • h) (MulAction.bijective j') fun h => ?_).symm
  show _ = f (j' • h : G x n ⧸ J2').out * g ((j' • h : G x n ⧸ J2').out⁻¹ * (j' * y * j))
  have hh : j' • h = QuotientGroup.mk (j' * h.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' h]
    rfl
  rw [hh, out_val hf, biInv_left hf hj']
  congr 1
  have hu := out_mem J2' (j' * h.out)
  rw [← biInv_left hg (J2'.inv_mem hu) (h.out⁻¹ * y), ← biInv_right hg hj]
  congr 1
  group

theorem finiteSupport_convolution {J2' J3' : Subgroup (G x n)} {f g : G x n → B} (hf : HasFiniteCosetSupport J2' f) (hg : HasFiniteCosetSupport J3' g)
    (hg' : BiInv J2' J3' g) : HasFiniteCosetSupport J3' (conv J2' f g) := by
  refine ((hf.prod hg).image fun p : (G x n ⧸ J2') × (G x n ⧸ J3') => p.1.out • p.2).subset fun c hc => ?_
  obtain ⟨h, hh⟩ : ∃ h : G x n ⧸ J2', f h.out * g (h.out⁻¹ * c.out) ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hc (finsum_eq_zero_of_forall_eq_zero hne)
  refine ⟨(h, h.out⁻¹ • c), ⟨left_ne_zero_of_mul hh, ?_⟩, smul_inv_smul _ _⟩
  show g (h.out⁻¹ • c : G x n ⧸ J3').out ≠ 0
  have he : h.out⁻¹ • c = QuotientGroup.mk (h.out⁻¹ * c.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [he, out_val hg']
  exact right_ne_zero_of_mul hh

def Res (i : ℕ) (ϖ : x.Kˣ) (f : G x n → B) (S : Finset (Fin n → ℤ)) : Prop :=
  BiInv (J1g i) (J1g i) f ∧ HasFiniteCosetSupport (J1g i) f ∧
    ∀ e σ, f (te ϖ e * pm σ) = if PreservesBlocks₂ i σ ∧ e ∈ S then 1 else 0

variable {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (hi : i ≤ n) (hq : (x.q : B) = 1) (hF : ParahoricHeckeRestrictionBijective)

include hϖ hi hq hF in
theorem eq_of_mono {f g : G x n → B} (hf : BiInv (J1g i) (J1g i) f) (hf' : HasFiniteCosetSupport (J1g i) f)
    (hg : BiInv (J1g i) (J1g i) g) (hg' : HasFiniteCosetSupport (J1g i) g)
    (h : ∀ e σ, f (te ϖ e * pm σ) = g (te ϖ e * pm σ)) : f = g := by
  refine sub_eq_zero.1 ((((hF x n i ϖ hϖ hi B hq).1 _ (Or.inr rfl) _ (Or.inr rfl)).1 (f - g)
    (biInv_sub hf hg) (finiteSupport_sub hf' hg') fun y hy => ?_))
  obtain ⟨e, σ, rfl⟩ := mono_cases hy
  rw [Pi.sub_apply, h, sub_self]

def cls (i : ℕ) (ϖ : x.Kˣ) (a : Fin n → ℤ) :
    ↥(MonomialSubgroup (x := x) (n := n) ϖ) ⧸ (J1g (x := x) (n := n) i).subgroupOf (MonomialSubgroup ϖ) :=
  QuotientGroup.mk ⟨te ϖ a, mem_monomialGroup.2 (monomial_torusElement₂ ϖ a)⟩

theorem out_cls (a : Fin n → ℤ) :
    (te ϖ a)⁻¹ * (((cls i ϖ a).out : MonomialSubgroup (x := x) (n := n) ϖ) : G x n) ∈ J1g (x := x) (n := n) i :=
  by
  have h := out_sub (MonomialSubgroup (x := x) (n := n) ϖ) (J1g (x := x) (n := n) i) ⟨te ϖ a, mem_monomialGroup.2 (monomial_torusElement₂ ϖ a)⟩
  unfold cls
  exact h

theorem cls_eq {a b : Fin n → ℤ} (h : cls i ϖ a = cls i ϖ b) :
    (te ϖ a)⁻¹ * te ϖ b ∈ J1g (x := x) (n := n) i :=
  by
  have h' := (mk_sub (MonomialSubgroup (x := x) (n := n) ϖ) (J1g (x := x) (n := n) i)
    (g := ⟨te ϖ a, mem_monomialGroup.2 (monomial_torusElement₂ ϖ a)⟩) (h := ⟨te ϖ b, mem_monomialGroup.2 (monomial_torusElement₂ ϖ b)⟩)).1
  unfold cls at h
  exact h' h

theorem cls_out {a : Fin n → ℤ}
    {h : ↥(MonomialSubgroup (x := x) (n := n) ϖ) ⧸ (J1g (x := x) (n := n) i).subgroupOf (MonomialSubgroup ϖ)}
    (hh : (te ϖ a)⁻¹ * ((h.out : MonomialSubgroup (x := x) (n := n) ϖ) : G x n) ∈ J1g (x := x) (n := n) i) :
    cls i ϖ a = h :=
  by
  have h' := (mk_sub (MonomialSubgroup (x := x) (n := n) ϖ) (J1g (x := x) (n := n) i)
    (g := ⟨te ϖ a, mem_monomialGroup.2 (monomial_torusElement₂ ϖ a)⟩) (h := h.out)).2 hh
  unfold cls
  exact h'.trans (QuotientGroup.out_eq' h)

include hϖ hi hq hF in
theorem conv_res {f g : G x n → B} {S : Finset (Fin n → ℤ)} (hf : Res i ϖ f S) {J3' : Subgroup (G x n)}
    (h3 : J3' = RamanujanSelberg.KO x.v n ∨ J3' = J1g i) (hg : BiInv (J1g i) J3' g) (hg' : HasFiniteCosetSupport J3' g) {y : G x n}
    (hy : Mono ϖ y) : conv (J1g i) f g y = ∑ a ∈ S, g (te ϖ (-a) * y) := by
  rw [(hF x n i ϖ hϖ hi B hq).2 _ (Or.inr rfl) _ (Or.inr rfl) J3'
    (by rcases h3 with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]) f g hf.1 hg hf.2.1 hg' y hy]
  unfold monomialConvolution
  let M := MonomialSubgroup (x := x) (n := n) ϖ
  let J := J1g (x := x) (n := n) i
  let m : (Fin n → ℤ) → M ⧸ J.subgroupOf M := fun a => cls i ϖ a
  have hm : ∀ a, ∃ j ∈ J, ((Quotient.out (m a) : M) : G x n) = te ϖ a * j := fun a => by
    refine ⟨(te ϖ a)⁻¹ * ((Quotient.out (m a) : M) : G x n), ?_, (mul_inv_cancel_left _ _).symm⟩
    exact out_cls a
  rw [finsum_eq_sum_of_support_subset _ (s := S.image m) ?_, Finset.sum_image ?_]
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨j, hj, e⟩ := hm a
    rw [e, biInv_right hf.1 hj, _root_.mul_inv_rev, te_inv_eq_te_neg, mul_assoc, biInv_left hg (J.inv_mem hj)]
    have := hf.2.2 a 1
    rw [pm_one, mul_one, if_pos ⟨preservesBlocks_one i, ha⟩] at this
    rw [this, one_mul]
  · intro a _ b _ hab
    have h1 : (te ϖ a)⁻¹ * te ϖ b ∈ J := cls_eq hab
    rw [te_inv_eq_te_neg, ← te_add_eq_mul, ← mul_one (te ϖ (-a + b)), ← pm_one] at h1
    exact neg_add_eq_zero.1 ((torusElement_mul_permMatrix_mem_parahoric_iff hϖ).1 h1).1
  · intro h hh
    obtain ⟨e, σ, he⟩ := mono_cases (mem_monomialGroup.1 (Quotient.out h : M).2)
    have h1 := left_ne_zero_of_mul hh
    rw [he, hf.2.2] at h1
    by_cases hs : PreservesBlocks₂ i σ ∧ e ∈ S
    · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, hs.2, ?_⟩)
      refine cls_out ?_
      show (te ϖ e)⁻¹ * ((Quotient.out h : M) : G x n) ∈ J
      rw [he, inv_mul_cancel_left]
      exact (permMatrix_level_criterion hϖ).2 hs.1
    · exact absurd (if_neg hs) h1

end ArtinGaloisProofs.TraceMapHeckeCommute
