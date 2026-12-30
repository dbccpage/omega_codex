import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.ContinuousTrace
noncomputable section
open scoped Classical
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)
variable {K A : Type} {p a b n : ℕ} [hp : Fact p.Prime] [Field K] [NumberField K] [CommRing A] {T : Set (Pl K)} {x : Rad K a b} {V : Set (Rad K a b)}

theorem image_ad (g) : ad g '' V = ad g⁻¹ ⁻¹' V := congrFun (Set.image_eq_preimage_of_inverse (fun _ => by simp [← ad_mul]) fun _ => by simp [← ad_mul]) V
theorem smul_mem_lat {r} (h : r ∈ integralFiniteAdeles₈ K) (m : x ∈ lat K a b) : r • x ∈ lat K a b := fun i j => (integralFiniteAdeles₈ K).mul_mem h (m i j)

theorem exists_div (n0 : n ≠ 0) (h : ∀ v ∈ T, v ∉ wild n K) : ∃ r ∈ integralFiniteAdeles₈ K, n • r = idem T := by
  refine ⟨algebraMap K _ (n : K)⁻¹ * idem T, fun v => ?_, by rw [← smul_mul_assoc, ← map_nsmul]; simp [n0]⟩
  rw [map_mul, ArtinSoluble.Z.K.Ad.val_alg, ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem]
  split_ifs with m; exacts [by simp [Lc.valuation_tame (h v m)], by simp]

theorem eventually_big (h : V ∈ 𝓝 0) : ∀ᶠ n in big p, ¬ p ∣ n ∧ ∀ w ∈ lat K a b, idem (wild p K)ᶜ • n • w ∈ V := by
  obtain ⟨m, hm⟩ := (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually (test_lat.1.eventually_forall_of_forall_eventually (P := fun (r : Af K) (w : Rad K a b) => r • w ∈ V)
    fun w _ => continuous_smul.tendsto' (0, w) 0 (zero_smul _ _) h)).exists
  obtain ⟨i, q, np, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.factorial_ne_zero p hp.out.ne_one
  obtain ⟨r, hr, k⟩ := exists_div (T := (wild p K)ᶜ) (NeZero.ne (p ^ i)) fun v m => by simp [Lc.mem_wild, Lc.valuation_tame m]
  refine Filter.mem_iInf_of_mem q (Filter.mem_iInf_of_mem np (Filter.mem_principal.2 ?_))
  rintro _ ⟨⟨c, rfl⟩, n⟩
  refine ⟨n, fun w hw => ?_⟩
  convert hm _ (nsmul_mem (smul_mem_lat hr hw) c) using 1
  rw [← k, e]; module

variable (a b T n) in
def divisibleAtPlaces : AddSubgroup (Rad K a b) := ((lat K a b).map (DistribSMul.toAddMonoidHom _ n)).comap (DistribSMul.toAddMonoidHom _ (idem T))

theorem mem_divisibleAtPlaces : x ∈ divisibleAtPlaces a b n T ↔ ∃ w ∈ lat K a b, n • w = idem T • x := .rfl
theorem divOn_eq : divOn a b T n = divisibleAtPlaces a b n T := Set.ext fun x => by
  refine .trans ⟨fun h => ?_, fun ⟨w, m, e⟩ i j => ⟨_, m i j, by simpa using (congrFun₂ e i j).symm⟩⟩ mem_divisibleAtPlaces.symm
  choose w m e using h
  exact ⟨.of w, m, by ext1; simp [e]⟩

theorem smul_lat (np : ¬ p ∣ n) : (∃ w ∈ lat K a b, n • w = x) ↔ x ∈ divOn a b (wild p K) 1 ∧ x ∈ divOn a b (wild p K)ᶜ n := by
  simp only [divOn_eq, SetLike.mem_coe, mem_divisibleAtPlaces, one_smul, exists_eq_right]
  refine ⟨by rintro ⟨w, m, rfl⟩; exact ⟨smul_mem_lat (idem_mem _) (nsmul_mem m n), _, smul_mem_lat (idem_mem _) m, smul_comm ..⟩, fun ⟨h, w, m, e⟩ => ?_⟩
  obtain ⟨u, u', c⟩ := (hp.out.coprime_iff_not_dvd.2 np).cast (R := NumberField.RingOfIntegers K)
  obtain ⟨r, hr, k⟩ := exists_div (T := wild p K) (n := n) (fun e => np (e ▸ dvd_zero p)) fun v a b =>
    v.isPrime.one_notMem (c ▸ add_mem (v.asIdeal.mul_mem_left u a) (v.asIdeal.mul_mem_left u' b))
  exact ⟨_, add_mem (smul_mem_lat hr h) m, by rw [smul_add, e, ← smul_assoc, k, smul_smul, Lc.idem_sq]; exact splice_self ..⟩

theorem count_eq (np : ¬ p ∣ n) {μ : Set (Rad K a b) → A} {c : A} (d : IsDist .univ μ) (t : IsTest .univ V) (inv : ∀ x ∈ V, ∀ w ∈ lat K a b, x + n • w ∈ V)
    (h : ∀ x, μ ((x + n • ·) '' lat K a b) = c) :
    μ V = c * cosetSum (divOn a b (wild p K) 1) fun m => ((cosetSum (divOn a b (wild p K)ᶜ n) fun w => V.indicator 1 (sp (wild p K) m w) : ℤ) : A) := by
  have key (x) := smul_lat (K := K) (a := a) (b := b) (x := x) np
  have out (T : Set (Pl K)) (n) {x y : Rad K a b} (e : idem T • x = idem T • y) : (x : Rad K a b ⧸ divisibleAtPlaces a b n T) = y :=
    QuotientAddGroup.eq.2 (mem_divisibleAtPlaces.2 ⟨0, zero_mem _, by simp [e]⟩)
  simp only [divOn_eq] at key ⊢
  unfold cosetSum
  rw [AddSubgroup.closure_eq, AddSubgroup.closure_eq]
  let q (x : Rad K a b) : (_ ⧸ divisibleAtPlaces a b 1 (wild p K)) × _ ⧸ divisibleAtPlaces a b n (wild p K)ᶜ := (x, x)
  have sec (z : (_ ⧸ divisibleAtPlaces a b 1 (wild p K)) × _ ⧸ divisibleAtPlaces a b n (wild p K)ᶜ) :
    q (sp (wild p K) z.1.out z.2.out) = z := Prod.ext ((out _ _ (idem_smul_splice ..)).trans z.1.out_eq) ((out _ _ (idem_sp' ..)).trans z.2.out_eq)
  have fib (x) : q ⁻¹' {q x} = (x + n • ·) '' lat K a b := Set.ext fun y => by
    simp only [Set.mem_image, ← eq_sub_iff_add_eq', SetLike.mem_coe, key]; simp [q, QuotientAddGroup.eq_iff_sub_mem]
  have te (z) : IsTest .univ (q ⁻¹' {z}) ∧ μ (q ⁻¹' {z}) = c := by
    obtain ⟨u, e⟩ := (IsUnit.mk0 (n : K) (Nat.cast_ne_zero.2 fun e => np (e ▸ dvd_zero p))).map (algebraMap K (Af K))
    rw [← sec z, fib]
    refine ⟨?_, h _⟩
    simp only [← Nat.cast_smul_eq_nsmul (Af K), ← e.trans (map_natCast ..)]
    exact test_lat.image ((Homeomorph.smul u).trans (.addLeft _)) (Set.mapsTo_univ _ _)
  have fin : (q '' V).Finite := by
    obtain ⟨s, le⟩ := t.1.elim_finite_subcover _ (fun z => (te z).1.2) fun x _ => Set.mem_iUnion.2 ⟨_, rfl⟩
    exact s.finite_toSet.subset (Set.image_subset_iff.2 (by rwa [Finset.set_biUnion_preimage_singleton] at le))
  obtain ⟨s, rfl⟩ : ∃ s : Finset (_ × _), V = q ⁻¹' SetLike.coe s := by
    refine ⟨fin.toFinset, fin.coe_toFinset.symm ▸ (Set.subset_preimage_image q V).antisymm fun y ⟨x, m, e⟩ => ?_⟩
    obtain ⟨w, k, rfl⟩ := (fib x).le (show y ∈ _ from e.symm); exact inv x m w k
  conv_lhs => rw [← Finset.set_biUnion_preimage_singleton, d.biUnion (fun z _ => (te z).1) (Set.pairwiseDisjoint_fiber q _)]
  simp only [te, Set.indicator_apply, Set.mem_preimage, fun x y => sec (x, y), Finset.mem_coe, Pi.one_apply]
  have i (x) : ∑ᶠ y, (if (x, y) ∈ s then 1 else 0 : ℤ) = ∑ y ∈ s.image Prod.snd, if (x, y) ∈ s then 1 else 0 :=
    finsum_eq_sum_of_support_subset _ fun y m => Finset.mem_image.2 ⟨(x, y), by simpa using m, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ (s := s.image Prod.fst) (support_subset_iff'.2 fun x m => by simp at m; simp [m])]
  simp only [i, ← Int.cast_sum, ← Finset.sum_product', Prod.mk.eta, Finset.sum_ite_mem, Finset.inter_eq_right.2 s.subset_product]
  simp [mul_comm]

end ArtinAllFields.EF.Op.KernelFaces
