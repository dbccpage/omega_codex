import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.DimensionShift
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
namespace FiniteLevelNormalSubgroup
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh Function Topology

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {T : Set (Pl K)}

theorem lvl_co (T : Set (Pl K)) {m : ℕ} (hm : m ≠ 0) : IsCompactOpenSubgroupAt T (lvl (M := M) T m) := by
  have : NeZero m := ⟨hm⟩
  have hJ (g : GA K M) : part T g ∈ lvl (M := M) T m ↔ part T g ∈ cong m K M :=
    ⟨fun ⟨_, h, e⟩ => e ▸ part_mem_cong _ h, fun h => ⟨_, h, by simp [part_part]⟩⟩
  refine ⟨isCompact_cong.image (continuous_part _), ?_, by rintro _ ⟨g, -, rfl⟩; simp [part_part]⟩
  convert (isOpen_cong (p := m) (K := K) (N := M)).preimage (continuous_part T) using 1
  exact Set.ext hJ

theorem lvl_normal₂ (T : Set (Pl K)) {m : ℕ} :
    ((lvl (M := M) T m).subgroupOf (lvl T 1)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := Subgroup.mem_subgroupOf.1 hn
  obtain ⟨_, ⟨x, _, rfl⟩, ex⟩ := g.2
  refine Subgroup.mem_subgroupOf.2 ⟨_, ⟨x * y * x⁻¹, (MonoidHom.normal_ker _).conj_mem y hy x, rfl⟩, ?_⟩
  simp only [map_mul, map_inv, ey, ex, Subgroup.coe_mul, Subgroup.coe_inv]

omit [Fact p.Prime] in
theorem exists_core {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) (h₀ : IsCompactOpenSubgroupAt T J₀) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ J₂ : Subgroup (GA K M), IsCompactOpenSubgroupAt T J₂ ∧ J₂ ≤ J ∧ J₂ ≤ J₀ ∧ J₂ ≤ lvl T 1 ∧ (J₂.subgroupOf J).Normal ∧
      lvl T m.factorial ≤ J₂ := by
  set H := (J₀ ⊓ lvl T 1).subgroupOf J with hH
  have oH : IsOpen (H : Set J) := by
    have e : (H : Set J) = Subtype.val ⁻¹' ((part T ⁻¹' (J₀ : Set (GA K M))) ∩ (part T ⁻¹' ((lvl (M := M) T 1 : Subgroup (GA K M)) : Set (GA K M)))) :=
      Set.ext fun g => by simp [hH, Subgroup.mem_subgroupOf, hJ.at_ g.1 g.2]
    rw [e]
    exact (h₀.isOpen.inter (lvl_co T one_ne_zero).isOpen).preimage continuous_subtype_val
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ.compact
  have := Subgroup.quotient_finite_of_isOpen H oH
  have oC : IsOpen (H.normalCore : Set J) := by
    have e : (H.normalCore : Set J) = ⋂ q : J ⧸ H, (fun a => q.out⁻¹ * a * q.out) ⁻¹' (H : Set J) := by
      refine Set.ext fun a => ⟨fun h => Set.mem_iInter.2 fun q => ?_, fun h b => ?_⟩
      · simpa using h q.out⁻¹
      · obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul H b⁻¹
        have := Set.mem_iInter.1 h (b⁻¹ : J)
        simp only [Set.mem_preimage, SetLike.mem_coe, hc] at this
        have := mul_mem (mul_mem c.2 this) (inv_mem c.2)
        simpa [mul_assoc] using this
    rw [e]
    exact isOpen_iInter_of_finite fun q => oH.preimage (by fun_prop)
  have co : IsCompactOpenSubgroupAt T (H.normalCore.map J.subtype) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Subgroup.coe_map]
      exact ((H.normalCore.isClosed_of_isOpen oC).isCompact).image continuous_subtype_val
    · have c : Continuous fun x : (part T ⁻¹' (J : Set (GA K M)) : Set (GA K M)) => (⟨part T x.1, x.2⟩ : J) :=
        ((continuous_part T).comp continuous_subtype_val).subtype_mk _
      convert hJ.isOpen.isOpenMap_subtype_val _ (oC.preimage c) using 1
      ext x
      simp only [Set.mem_preimage, Subgroup.coe_map, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨y, hy, e⟩
        exact ⟨⟨x, by rw [Set.mem_preimage, ← e]; exact y.2⟩, by convert hy; exact e.symm, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩
    · rintro _ ⟨g, -, rfl⟩
      exact hJ.at_ g.1 g.2
  have nhd : (part T ⁻¹' (H.normalCore.map J.subtype : Set (GA K M))) ∈ 𝓝 (1 : GA K M) :=
    co.isOpen.mem_nhds (by simp [one_mem])
  obtain ⟨m, hm, le⟩ := hasBasis_cong.mem_iff.1 nhd
  refine ⟨m, hm, _, co, Subgroup.map_subtype_le _, fun g m => ?_, fun g m => ?_, ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := m
    exact (Subgroup.mem_subgroupOf.1 (Subgroup.normalCore_le H hg)).1
  · obtain ⟨g, hg, rfl⟩ := m
    exact (Subgroup.mem_subgroupOf.1 (Subgroup.normalCore_le H hg)).2
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective J.subtype_injective]
    exact Subgroup.normalCore_normal H
  · rintro _ ⟨g, hg, rfl⟩
    exact le (cong_anti (Nat.dvd_factorial (Nat.pos_of_ne_zero hm) le_rfl) hg)

omit [Fact p.Prime] in
theorem perm_triv' {R : Type} [CommRing R] {L Q Q' : Subgroup (GA K M)} (le : Q' ≤ Q) (nm : (Q'.subgroupOf L).Normal)
    (W₀ : Type) [AddCommGroup W₀] [Module R W₀] (g : L) (h : g.1 ∈ Q') : (perm (R := R) L Q W₀).ρ g = 1 := by
  refine LinearMap.ext fun φ => funext fun x => congrArg φ ?_
  induction x using QuotientGroup.induction_on with
  | H y =>
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (le ?_))
    have := Subgroup.mem_subgroupOf.1 (nm.conj_mem _ (show g ∈ Q'.subgroupOf L from h) y⁻¹)
    simpa [mul_assoc] using this

end FiniteLevelNormalSubgroup

open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
open FiniteLevelNormalSubgroup

theorem unipotentOnCycles_dimension_shift {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] {X : Side p K} {B : Blk N M K}
    {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {A₁ A : Set (Pos K)} {I₀ : Pos K} {k : ℕ} {u : Kˣ}
    (hS : IsChar p S δ) (hd : UnipotentRadicalHypotheses X B S A₁ A I₀ k) {J J' : Subgroup (GA K M)} (le : J' ≤ J) (hJ : IsCompactOpenSubgroupAt B.V J)
    (hJ' : IsCompactOpenSubgroupAt B.V J') (nm : (J'.subgroupOf J).Normal) {L n e : ℕ} {z : par (EndAndLeviPositions.stp N K k)}
    (hL : ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J' → W.ρ g = 1) →
      HBound (Psi X (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj W)) A₁ A k) L)
    (h₀ : ∀ (W₀ : Type) [AddCommGroup W₀] [Module R W₀], (∀ w : W₀, p • w = 0) →
      UnipotentOnCycles X B S δ A₁ A I₀ k u n e z ((compactInductionFunctor R B.V J').obj (Rep.trivial R J' W₀))) :
    ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J' → W.ρ g = 1) →
      UnipotentOnCycles X B S δ A₁ A I₀ k u n (e * (L + 2)) z ((compactInductionFunctor R B.V J).obj W) := by
  exact fun W hp ht => shift hS le hJ hJ' nm hL h₀ W hp ht

theorem unipotentOnCycles_reduce_to_trivial (B : Blk N M K) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (h₀ : IsCompactOpenSubgroupAt B.V J₀) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ J₂ : Subgroup (GA K M), IsCompactOpenSubgroupAt B.V J₂ ∧
    ∀ {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
      (δ : Fin N → (Af K)ˣ →* Rˣ) (A₁ A : Set (Pos K)) (I₀ : Pos K) (k : ℕ) (u : Kˣ),
      IsChar p S δ → UnipotentRadicalHypotheses X B S A₁ A I₀ k → ∀ {L n e : ℕ} (z : par (EndAndLeviPositions.stp N K k)),
      (∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₂ → W.ρ g = 1) →
        HBound (Psi X (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj W)) A₁ A k) L) →
      (∀ W : Rep.{0} R (lvl B.V 1), (∀ w : W, p • w = 0) → (∀ g : lvl B.V 1, g.1 ∈ lvl B.V m.factorial → W.ρ g = 1) →
        HBound (Psi X (blockCoefficients X S δ B ((compactInductionFunctor R B.V (lvl B.V 1)).obj W)) A₁ A k) L) →
      (∀ (W₀ : Type) [AddCommGroup W₀] [Module R W₀], (∀ w : W₀, p • w = 0) →
        UnipotentOnCycles X B S δ A₁ A I₀ k u n e z ((compactInductionFunctor R B.V (lvl B.V m.factorial)).obj (Rep.trivial R _ W₀))) →
      ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₀ → W.ρ g = 1) →
        UnipotentOnCycles X B S δ A₁ A I₀ k u n (e * (L + 2) ^ 2) z ((compactInductionFunctor R B.V J).obj W) := by
  obtain ⟨m, hm, J₂, c₂, le, le₀, le₁, nm, leL⟩ := exists_core hJ h₀
  refine ⟨m, hm, J₂, c₂, fun {R} _ _ _ X S δ A₁ A I₀ k u hS hd {L n e} z hL hL₁ base W hp ht => ?_⟩
  have nL := lvl_normal₂ (M := M) (K := K) B.V (m := m.factorial)
  have cL := lvl_co (M := M) (K := K) B.V m.factorial_ne_zero
  have c₁ := lvl_co (M := M) (K := K) B.V one_ne_zero
  rw [show e * (L + 2) ^ 2 = e * (L + 2) * (L + 2) by ring]
  refine shift hS le hJ c₂ nm hL (fun W₀ _ _ h => ?_) W hp fun g g₂ => ht g (le₀ g₂)
  obtain ⟨E⟩ := compactInd_in_stages (R := R) le₁ c₁ c₂ W₀
  exact unipotentOnCycles_congr_iso E (shift hS (leL.trans le₁) c₁ cL nL hL₁ base (perm (lvl B.V 1) J₂ W₀) (fun w => funext fun x => h _)
    (perm_triv' leL nL W₀))

end ArtinAllFieldsProofs.StrataBlockAnnihilation
