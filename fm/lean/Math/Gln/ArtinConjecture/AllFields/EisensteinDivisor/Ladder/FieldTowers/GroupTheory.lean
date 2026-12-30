import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.MaximalProPKernel
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FieldTowers₂
open ArtinSoluble
variable {p : ℕ} [hp : Fact p.Prime] {G A : Type} [Group G] [AddCommGroup A]

def IsAdd (f : G → A) : Prop := ∀ g h, f (g * h) = f g + f h

namespace IsAdd
variable {f : G → A}
def hom (h : IsAdd f) : G →* Multiplicative A := .mk' (fun g => .ofAdd (f g)) h
theorem one (h : IsAdd f) : f 1 = 0 := h.hom.map_one
theorem inv (h : IsAdd f) (g : G) : f g⁻¹ = -f g := h.hom.map_inv g
theorem pow (h : IsAdd f) (g : G) (n : ℕ) : f (g ^ n) = n • f g := h.hom.map_pow g n
theorem zpow (h : IsAdd f) (g : G) (n : ℤ) : f (g ^ n) = n • f g := h.hom.map_zpow g n
theorem conj (h : IsAdd f) (g x : G) : f (g * x * g⁻¹) = f x := by rw [h, h, h.inv]; abel
theorem pow_val {f : G → ZMod p} (h : IsAdd f) (g : G) (x : ZMod p) : f (g ^ x.val) = x * f g := by simp [h.pow]

theorem exists_smul [TopologicalSpace G] [CompactSpace G] [TopologicalSpace A] [T2Space A] [Module ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    (h : IsAdd f) (c : Continuous f) (x : ℤ_[p]) (g : G) : ∃ y, f y = x • f g :=
  PadicInt.denseRange_natCast.induction_on (p := fun x : ℤ_[p] => x • f g ∈ Set.range f) x
    ((isCompact_range c).isClosed.preimage (continuous_id.smul continuous_const)) fun n => ⟨g ^ n, by rw [h.pow, Nat.cast_smul_eq_nsmul]⟩

theorem relIndex_lt {D D' H : Subgroup G} [H.FiniteIndex] {f : D → A} (h : IsAdd f) (hH : ∀ g : D, ↑g ∈ H → f g = 0) (ne : ∃ g, f g ≠ 0)
    (le : D' ≤ D) (van : ∀ g : D, ↑g ∈ D' → f g = 0) : H.relIndex D' < H.relIndex D := by
  by_contra! ge
  obtain ⟨g, hg⟩ := ne
  obtain ⟨x, hx⟩ := ((Subgroup.quotientSubgroupOfEmbeddingOfLE H le).injective.bijective_of_nat_card_le ge).2.comp QuotientGroup.mk_surjective g
  have := hH ((Subgroup.inclusion le x)⁻¹ * g) ((QuotientGroup.eq (s := H.subgroupOf D)).1 hx)
  rw [h, h.inv, van (Subgroup.inclusion le x) x.2] at this
  exact hg (by simpa using this)
end IsAdd

theorem exists_char [Finite G] (h : IsPGroup p G) {M : Subgroup G} (hM : M ≠ ⊤) :
    ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f ∧ ∀ g ∈ M, f g = 1 := by
  obtain ⟨n, hn⟩ := h.exists_card_eq
  obtain ⟨m, hm⟩ := (h.to_subgroup M).exists_card_eq
  have lt : m < n := not_le.1 fun l => hM (M.eq_top_of_le_card (by rw [hn, hm]; exact Nat.pow_le_pow_right hp.out.pos l))
  obtain _ | n := n
  · omega
  obtain ⟨N, hN, le⟩ := Sylow.exists_subgroup_card_pow_prime_le (G := G) p (m := n) (hn ▸ pow_dvd_pow _ n.le_succ) M hm (by omega)
  have ix : N.index = p := by
    have := N.card_mul_index
    rw [hN, hn, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) this
  have : N.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [ix, hn, hp.out.pow_minFac n.succ_ne_zero])
  have i : G ⧸ N ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq (p := p) ix (by simp)
  exact ⟨i.toMonoidHom.comp (QuotientGroup.mk' N), i.surjective.comp (QuotientGroup.mk'_surjective N), fun g hg => by simpa using le hg⟩

theorem exists_class [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {K N D H : Subgroup G} (h : IsGalPExt p K N) (hD : D ≤ K) (hH : N ≤ H)
    (ne : ¬ D ≤ H) : ∃ f : D → ZMod p, IsAdd f ∧ Continuous f ∧ (∀ g : D, ↑g ∈ H → f g = 0) ∧ ∃ g, f g ≠ 0 := by
  have : (N.subgroupOf D).Normal := ⟨fun n hn g => h.conj_mem g (hD g.2) n hn⟩
  have op : IsOpen (N.subgroupOf D : Set D) := h.isOpen.preimage continuous_subtype_val
  have := N.quotient_finite_of_isOpen h.isOpen
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := QuotientGroup.discreteTopology op
  obtain ⟨f, hf, k⟩ := exists_char (p := p) (M := (H.subgroupOf D).map (QuotientGroup.mk' (N.subgroupOf D)))
    (fun g => QuotientGroup.induction_on g fun g => h.pow_mem.imp fun n e => (QuotientGroup.eq_one_iff (g ^ p ^ n)).2 (e g (hD g.2)))
    fun e => ne fun g hg => by
      obtain ⟨x, hx, e⟩ := e.ge (Subgroup.mem_top (QuotientGroup.mk ⟨g, hg⟩))
      simpa using H.mul_mem hx (hH ((QuotientGroup.eq (s := N.subgroupOf D)).1 e))
  obtain ⟨g, hg⟩ := hf.comp QuotientGroup.mk_surjective (.ofAdd 1)
  exact ⟨fun g => (f g).toAdd, fun a b => f.map_mul a b, (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk,
    fun g hg => k _ ⟨g, hg, rfl⟩, g, fun e => one_ne_zero (α := ZMod p) (hg.symm.trans e)⟩

theorem exists_extend {D : Subgroup G} (f : D → A) : ∃ f' : G → A, f = fun g : D => f' g :=
  (Subtype.val_injective.surjective_comp_right f).imp fun _ h => h.symm
end ArtinAllFields.EisensteinLadder.FieldTowers₂
