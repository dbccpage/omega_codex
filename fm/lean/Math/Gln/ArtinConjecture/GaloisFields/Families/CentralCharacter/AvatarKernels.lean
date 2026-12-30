import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.RootsOfUnity
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8c_lim
open DworkFamily.St (Ql AbsGaloisRat)

variable {p : ℕ} [hp : Fact p.Prime]

structure Good (G N : Subgroup AbsGaloisRat) (M b : ℕ) (c : AbsGaloisRat → Ql p) : Prop where
  mul : ∀ x ∈ G, ∀ y ∈ G, c (x * y) = c x * c y
  cont : ContinuousOn c G
  fin : ∀ g ∈ G, c g ^ M = 1
  cong : ∀ g ∈ N, ‖c g - 1‖ < 1
  ram : ∃ T : Finset ℕ, T.card ≤ b ∧ ∀ v : ArtinSoluble.QPlace, v.char ∉ T → ∀ g ∈ v.I, g ∈ G ∧ c g = 1

section
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : AbsGaloisRat → Ql p} (hM : 0 < M) (h : Good G N M b c)
include hM h

theorem Good.map_one : c 1 = 1 := by
  have e := h.mul 1 G.one_mem 1 G.one_mem
  rw [mul_one] at e
  have h0 : c 1 ≠ 0 := fun h0 => by
    have := h.fin 1 G.one_mem; rw [h0, zero_pow hM.ne'] at this; exact zero_ne_one this
  exact (mul_right_eq_self₀.1 e.symm).resolve_right h0

theorem Good.map_inv {g : AbsGaloisRat} (hg : g ∈ G) : c g⁻¹ * c g = 1 := by
  rw [← h.mul _ (G.inv_mem hg) _ hg, inv_mul_cancel, h.map_one hM]

theorem Good.map_pow {g : AbsGaloisRat} (hg : g ∈ G) (k : ℕ) : c (g ^ k) = c g ^ k := by
  induction k with
  | zero => simp [h.map_one hM]
  | succ k ih => rw [pow_succ, h.mul _ (G.pow_mem hg k) _ hg, ih, pow_succ]

def Good.ker : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ G ∧ c g = 1}
  mul_mem' := fun {x y} hx hy => ⟨G.mul_mem hx.1 hy.1, by rw [h.mul _ hx.1 _ hy.1, hx.2, hy.2, one_mul]⟩
  one_mem' := ⟨G.one_mem, h.map_one hM⟩
  inv_mem' := fun {x} hx => ⟨G.inv_mem hx.1, by have := h.map_inv hM hx.1; rwa [hx.2, mul_one] at this⟩

theorem Good.mem_ker {g : AbsGaloisRat} : g ∈ h.ker hM ↔ g ∈ G ∧ c g = 1 := Iff.rfl

end


section
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : AbsGaloisRat → Ql p} (hM : 0 < M) (h : Good G N M b c)
include hM h

theorem Good.ker_le : h.ker hM ≤ G := fun _ hg => hg.1

theorem Good.ker_open (hG : IsOpen (G : Set AbsGaloisRat)) : IsOpen (h.ker hM : Set AbsGaloisRat) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  set F : Finset (Ql p) := (Polynomial.nthRoots M (1 : Ql p)).toFinset.erase 1
  have hV : ((F : Set (Ql p))ᶜ) ∈ 𝓝 (c 1) := by
    rw [h.map_one hM]
    exact F.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [F])
  have hc : ContinuousAt c 1 := h.cont.continuousAt (hG.mem_nhds G.one_mem)
  filter_upwards [hc.preimage_mem_nhds hV, hG.mem_nhds G.one_mem] with g h1 h2
  refine ⟨h2, by_contra fun hne => h1 ?_⟩
  simp only [F, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_singleton_iff]
  exact ⟨(Polynomial.mem_nthRoots hM).2 (h.fin g h2), hne⟩

def Good.hom : G →* rootsOfUnity M (Ql p) where
  toFun g := ⟨Units.ofPowEqOne (c g) M (h.fin g g.2) hM.ne', by
    rw [mem_rootsOfUnity]; ext; simp⟩
  map_one' := by ext; simp [h.map_one hM]
  map_mul' x y := by ext; simp [h.mul _ x.2 _ y.2]

theorem Good.relIndex_le : (h.ker hM).relIndex G ≤ M := by
  have e : (h.hom hM).ker = (h.ker hM).subgroupOf G := by
    ext g; simp [Good.hom, Subgroup.mem_subgroupOf, Good.mem_ker, g.2, Units.ext_iff]
  have : NeZero M := ⟨hM.ne'⟩
  rw [Subgroup.relIndex, ← e, Subgroup.index_ker]
  exact (Subgroup.card_le_card_group _).trans (card_rootsOfUnity (Ql p) M)

end

theorem core_index_dvd (H : Subgroup AbsGaloisRat) [H.FiniteIndex] : H.normalCore.index ∣ Nat.factorial H.index := by
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _


theorem core_open {H : Subgroup AbsGaloisRat} (hH : IsOpen (H : Set AbsGaloisRat)) : IsOpen (H.normalCore : Set AbsGaloisRat) := by
  have := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hH))

section seq
variable (G N : Subgroup AbsGaloisRat) (M b : ℕ) (c : ℕ → AbsGaloisRat → Ql p) (hM : 0 < M)

def KernelCoreSeq (n : ℕ) : Subgroup AbsGaloisRat := if h : Good G N M b (c n) then (h.ker hM).normalCore else ⊤

instance (n : ℕ) : (KernelCoreSeq G N M b c hM n).Normal := by
  unfold KernelCoreSeq; split <;> infer_instance

variable {G N M b c hM}

theorem kernelCoreSeq_good {n : ℕ} (h : Good G N M b (c n)) : KernelCoreSeq G N M b c hM n = (h.ker hM).normalCore := dif_pos h

theorem mem_kernelCoreSeq {n : ℕ} (h : Good G N M b (c n)) {g : AbsGaloisRat} (hg : g ∈ KernelCoreSeq G N M b c hM n) : g ∈ G ∧ c n g = 1 := by
  rw [kernelCoreSeq_good h] at hg
  exact Subgroup.normalCore_le _ hg

variable (hG : IsOpen (G : Set AbsGaloisRat)) (hN : N.Normal) (hNo : IsOpen (N : Set AbsGaloisRat)) (hNG : N ≤ G)
include hG hN hNo hNG

variable (G N M b c hM) in
def kernelGaloisSeq : ArtinSoluble.GaloisSeq p where
  U := KernelCoreSeq G N M b c hM
  normal := inferInstance
  isOpen n := by
    by_cases h : Good G N M b (c n)
    · rw [kernelCoreSeq_good h]; exact core_open (h.ker_open hM hG)
    · unfold KernelCoreSeq; rw [dif_neg h]; exact isOpen_univ
  bdd_index := by
    have := Subgroup.quotient_finite_of_isOpen G hG
    have : G.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨Nat.factorial (M * G.index), fun n => ?_⟩
    by_cases h : Good G N M b (c n)
    · rw [kernelCoreSeq_good h]
      have ho := h.ker_open hM hG
      have := Subgroup.quotient_finite_of_isOpen _ ho
      have : (h.ker hM).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have h1 : (h.ker hM).index ≤ M * G.index := by
        rw [← Subgroup.relIndex_mul_index (h.ker_le hM)]
        exact Nat.mul_le_mul_right _ (h.relIndex_le hM)
      exact (Nat.le_of_dvd (Nat.factorial_pos _) (core_index_dvd _)).trans (Nat.factorial_le h1)
    · unfold KernelCoreSeq; rw [dif_neg h, Subgroup.index_top]; exact Nat.factorial_pos _
  bdd_ram := by
    refine ⟨b, fun n => ?_⟩
    by_cases h : Good G N M b (c n)
    · obtain ⟨T, hT, hv⟩ := h.ram
      refine ⟨T, hT, fun v hvT g hg => ?_⟩
      rw [kernelCoreSeq_good h]
      intro x
      have hx : x * g * x⁻¹ ∈ (x • v).I := by
        rw [ArtinSoluble.QPlace.mem_I_smul]; simpa [mul_assoc] using hg
      have hc : (x • v).char = v.char := ArtinSoluble.QPlace.char_smul _ _
      exact hv (x • v) (hc ▸ hvT) _ hx
    · exact ⟨∅, by simp, fun v _ g _ => by unfold KernelCoreSeq; rw [dif_neg h]; exact Subgroup.mem_top _⟩
  pro_p := by
    refine ⟨N, hNo, fun n g hg => ⟨M.factorization p, ?_⟩⟩
    by_cases h : Good G N M b (c n)
    · rw [kernelCoreSeq_good h]
      intro x
      have hy : x * g * x⁻¹ ∈ N := hN.conj_mem g hg x
      rw [← conj_pow]
      refine ⟨G.pow_mem (hNG hy) _, ?_⟩
      rw [h.map_pow hM (hNG hy)]
      exact pow_p_eq_one hM (h.fin _ (hNG hy)) (h.cong _ hy)
    · unfold KernelCoreSeq; rw [dif_neg h]; exact Subgroup.mem_top _

end seq

end ArtinGaloisProofs.F8c_lim
