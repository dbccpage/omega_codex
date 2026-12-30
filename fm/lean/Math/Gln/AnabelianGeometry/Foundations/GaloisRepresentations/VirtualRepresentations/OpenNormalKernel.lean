import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.Basic
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.OpenNormalKernel
open ProductFormulaTraceTheory hiding pp
open ProductFormulaTraceTheory.InductionInGroup VirtualRepresentationBasic
theorem npow {Γ : Type} [Group Γ] [Finite Γ] (h : Group.IsNilpotent Γ) {e k r m : ℕ} (he : e.Prime) (hr : e.Coprime r) (hc : Nat.card Γ ∣ e ^ k * r)
    (h1 : e ^ k ∣ m) (h2 : m ≡ 1 [MOD r]) (a b : Γ) : (a * b) ^ m = a ^ m * b ^ m := by
  obtain ⟨φ⟩ := ((Group.isNilpotent_of_finite_tfae (G := Γ)).out 1 5).mp h
  obtain ⟨a, rfl⟩ := φ.surjective a
  obtain ⟨b, rfl⟩ := φ.surjective b
  simp only [← map_mul, ← map_pow]
  congr 1
  funext q P
  have hq := Nat.prime_of_mem_primeFactors q.2
  have := Fact.mk hq
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 P.isPGroup'
  have hd := (P : Subgroup Γ).card_subgroup_dvd_card.trans hc
  simp only [Pi.pow_apply, Pi.mul_apply]
  by_cases e1 : q.1 = e
  · have : ∀ x : P, x ^ m = 1 := fun x => orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard x).trans
      ((Nat.Coprime.dvd_of_dvd_mul_right (by rw [hj]; exact Nat.Coprime.pow_left _ (e1 ▸ hr)) hd).trans h1))
    simp [this]
  · have : ∀ x : (P : Subgroup Γ), x ^ m = x ^ 1 := fun x => pow_eq_pow_iff_modEq.2 (h2.of_dvd ((orderOf_dvd_natCard x).trans
      (Nat.Coprime.dvd_of_dvd_mul_left (by rw [hj]; exact Nat.coprime_pow_primes _ _ hq he e1) hd)))
    simp [this]
variable {G R O : Type} [Group G] [CommRing R] [CommRing O]
def th (ρ : O →+* R) (A : Multiset R) : O[X] →* R[X] where
  toFun q := (A.map fun a => eval₂RingHom (C.comp ρ) (C a * X) q).prod
  map_one' := by simp
  map_mul' := by simp [Multiset.prod_map_mul]
theorem th_ap (ρ : O →+* R) (A : Multiset R) (μ : O) (m : ℕ) : th ρ A (expand O m (1 - C μ * X)) = expand R m (aeval (C (ρ μ) * X) (pp (A.map (· ^ m)))) := by
  simp [th, pp, map_multiset_prod, mul_pow, mul_left_comm]
theorem brauer {p : ℕ} [Fact p.Prime] (hB : B1) (ρ : PadicAlgClosureIntegers₅ p →+* R) {E N : Subgroup G} [N.Normal] [N.FiniteIndex] (hN : N ≤ E) {e M : ℕ} (he : e.Prime) (hM : e.Coprime M)
    (hE : ∀ g, g ^ e ∈ E) {Y : G → Multiset R → Prop} (y1 : ∀ g A, Y g A → ∀ x, Y (x⁻¹ * g * x) A) (y2 : ∀ g A, Y g A → ∀ k, k ≠ 0 → Y (g ^ k) (A.map (· ^ k)))
    (y3 : ∀ g A, Y g A → ∀ a ∈ A, a ^ M = 1) (h : IsVirtualRepTrivialOn E N fun g P => ∃ A, Y g A ∧ P = pp A) : IsVirtualRepTrivialOn ⊤ N fun g P => ∃ A, Y g A ∧ P = pp A := by
  obtain ⟨n, H, μ, T, h1, h2⟩ := hB p (G ⧸ N)
  obtain ⟨k, r, hr, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G ⧸ N)).ne' e he.ne_one
  have hr := (Nat.Prime.coprime_iff_not_dvd he).2 hr
  have M0 : M ≠ 0 := by rintro rfl; exact he.ne_one (by simpa using hM)
  have r0 : r ≠ 0 := by rintro rfl; exact he.ne_one (by simpa using hr)
  let m := (e ^ (k + 1)) ^ (r * M).totient
  have m1 : m ≡ 1 [MOD r * M] := Nat.ModEq.pow_totient (Nat.Coprime.pow_left _ (hr.mul_right hM))
  have m2 : e ^ (k + 1) ∣ m := dvd_pow_self _ (Nat.totient_pos.2 (by positivity)).ne'
  have m0 : m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ he.ne_zero)
  let π := QuotientGroup.mk' N
  have hπ : ∀ g ∈ N, π g = 1 := fun g => (QuotientGroup.eq_one_iff g).2
  obtain ⟨s, hs⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
  have hs : ∀ x, π (s x) = x := hs
  have h3 : ∀ i, IsVirtualRepTrivialOn ⊤ N fun g P => ∃ A, Y g A ∧ P = th ρ A (ik (H i) ⊤ (k1 (o1 (μ i))) ⟨π g, trivial⟩) := fun i => by
    have hle : N ≤ (H i).comap π := fun g hg => by rw [Subgroup.mem_comap, hπ g hg]; exact one_mem _
    have := Subgroup.finiteIndex_of_le hle
    refine (((h.pull hN (H' := (H i).comap π) (N' := N) (· ^ m) (fun a _ => ?_) (fun a ha => N.pow_mem ha m) fun a ha b hb => ?_).tw (fun g => ρ (μ i (π g)))
      (fun a ha b hb => ?_) fun g hg => ?_).ind hle).mono le_rfl ?_
    · obtain ⟨t, ht⟩ := (dvd_pow_self e (by omega)).trans m2
      rw [ht, pow_mul]; exact E.pow_mem (hE a) t
    · rw [← QuotientGroup.eq]
      simpa [π] using congrArg Subtype.val (npow (h1 i).1 he hr (hk ▸ (H i).card_subgroup_dvd_card) ((pow_dvd_pow e (by omega)).trans m2) (m1.of_mul_right M) ⟨_, ha⟩ ⟨_, hb⟩).symm
    · have := congrFun (congrFun ((h1 i).2.2 _ ha _ hb) 0) 0
      rw [map_mul, ← map_mul ρ]; congr 1; simpa [o1] using this
    · have := congrFun (congrFun (h1 i).2.1 0) 0
      rw [hπ g hg, ← ρ.map_one]; congr 1
    · rintro g - _ ⟨A, hA, rfl⟩
      obtain ⟨ι, fi, y, o, a, b, c⟩ := InducedMatrices.exists_ik_eq_prod_expand (H i) ⟨π g, trivial⟩
      refine ⟨ι, fi, fun j => s (y j), o, _, ⟨fun x => ?_, fun j j' t ht => a.2.1 j j' t (by simpa [hs] using ht), fun j t => ?_⟩, b,
        fun j => ⟨pp (A.map (· ^ o j)), ⟨_, ?_, rfl⟩, rfl⟩, ?_⟩
      · simpa [hs] using a.1 (π x)
      · simpa [hs] using a.2.2 j t
      · have h4 := y1 _ _ (y2 g A hA _ (b j)) (s (y j))
        have h5 := y2 _ _ h4 m m0
        rwa [Multiset.map_congr rfl (g := id) fun a ha => by
          rw [pow_eq_pow_mod m (y3 _ _ h4 a ha), m1.of_mul_left r, ← pow_eq_pow_mod 1 (y3 _ _ h4 a ha)]; simp, Multiset.map_id] at h5
      · rw [c, map_prod]
        simp only [k1_o1, th_ap, map_mul π, map_inv, map_pow π, hs]
  refine ((IsVirtualRepTrivialOn.prod T fun i _ => h3 i).div (IsVirtualRepTrivialOn.prod Tᶜ fun i _ => h3 i)).mono le_rfl ?_
  rintro g - _ ⟨A, hA, rfl⟩
  refine ⟨_, ⟨_, fun i _ => ⟨A, hA, rfl⟩, ?_⟩, _, fun i _ => ⟨A, hA, rfl⟩, rfl⟩
  rw [← map_prod, ← map_prod, h2, map_mul]
  simp [th, pp]
variable [TopologicalSpace G] [IsTopologicalGroup G] {J : Set G} {H : Subgroup G} {Y Z : G → R[X] → Prop}
def IsVirtualRepWithOpenKernel (J : Set G) (H : Subgroup G) (Y : G → R[X] → Prop) : Prop := ∃ N ≤ H, IsOpen (N : Set G) ∧ J ⊆ N ∧ IsVirtualRepTrivialOn H N Y
omit [IsTopologicalGroup G] in
theorem IsVirtualRepWithOpenKernel.mono (h : IsVirtualRepWithOpenKernel J H Y) {J' : Set G} (hJ : J' ⊆ J) (hZ : ∀ g ∈ H, ∀ P, Z g P → Y g P) : IsVirtualRepWithOpenKernel J' H Z :=
  h.imp fun _ a => ⟨a.1, a.2.1, hJ.trans a.2.2.1, a.2.2.2.mono le_rfl hZ⟩
omit [IsTopologicalGroup G] in
theorem IsVirtualRepWithOpenKernel.div (h : IsVirtualRepWithOpenKernel J H Y) (h' : IsVirtualRepWithOpenKernel J H Z) : IsVirtualRepWithOpenKernel J H fun g P => ∃ b, Y g (P * b) ∧ Z g b := by
  obtain ⟨N, a, b, c, d⟩ := h
  obtain ⟨N', a', b', c', d'⟩ := h'
  exact ⟨N ⊓ N', inf_le_left.trans a, b.inter b', Set.subset_inter c c', (d.mono inf_le_left fun _ _ _ => id).div (d'.mono inf_le_right fun _ _ _ => id)⟩
omit [IsTopologicalGroup G] in
theorem IsVirtualRepWithOpenKernel.prod (ho : IsOpen (H : Set G)) (hJ : J ⊆ H) {ι : Type} (s : Finset ι) {Y : ι → G → R[X] → Prop} (h : ∀ i ∈ s, IsVirtualRepWithOpenKernel J H (Y i)) :
    IsVirtualRepWithOpenKernel J H fun g P => ∃ a : ι → R[X], (∀ i ∈ s, Y i g (a i)) ∧ P = ∏ i ∈ s, a i := by
  choose! N a b c d using h
  refine ⟨H ⊓ ⨅ i ∈ s, N i, inf_le_left, ho.inter ?_, Set.subset_inter hJ (by simpa using c),
    IsVirtualRepTrivialOn.prod s fun i hi => (d i hi).mono (inf_le_right.trans (iInf₂_le i hi)) fun _ _ _ => id⟩
  simpa using isOpen_biInter_finset b
theorem IsVirtualRepWithOpenKernel.nrm [CompactSpace G] (h : IsVirtualRepWithOpenKernel J H Y) (hJ : ∀ g ∈ J, ∀ x, x * g * x⁻¹ ∈ J) :
    ∃ N ≤ H, N.Normal ∧ N.FiniteIndex ∧ IsOpen (N : Set G) ∧ J ⊆ N ∧ IsVirtualRepTrivialOn H N Y := by
  obtain ⟨N, a, b, c, d⟩ := h
  have := N.quotient_finite_of_isOpen b
  have := N.finiteIndex_of_finite_quotient
  exact ⟨N.normalCore, N.normalCore_le.trans a, inferInstance, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.normalCore_isClosed (N.isClosed_of_isOpen b)),
    fun g hg x => c (hJ g hg x), d.mono N.normalCore_le fun _ _ _ => id⟩
end PadicSections.G.FunctionFieldLanglands.OpenNormalKernel
