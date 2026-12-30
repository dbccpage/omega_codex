import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LocalCochainCalculus
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.LerayHirsch
open Cx
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {R S κ : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [Fintype κ]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ} {φ c : AlexanderSpanierDeRhamCochain p R} {n : κ → ℕ} {e : κ → AlexanderSpanierDeRhamCochain p S} {ψ : κ → AlexanderSpanierDeRhamCochain p R}

theorem isSpace (h : IsProper f Z' Z) (s : IsSpace Z) : IsSpace Z' := fun x m =>
  let ⟨K, le, c, n⟩ := s _ (h.maps m)
  ⟨_, Set.inter_subset_left, h.compact K le c, inter_mem self_mem_nhdsWithin ((Pt.continuous_comap f).continuousWithinAt.tendsto_nhdsWithin h.maps n)⟩

theorem chain_mul (h : deRhamComplex.Chain Z k φ) (z : deRhamComplex.Cocycle Z l c) : deRhamComplex.Chain Z (k + l) (φ * c) :=
  ⟨AlexanderSpanierDeRhamCochain.deg_mul h.1 z.1, fun x m => AlexanderSpanierDeRhamCochain.reg_mul (h.2 x m) (z.2 x m), h.3.imp fun _ k => ⟨k.1, k.2.1, fun x m => AlexanderSpanierDeRhamCochain.null_mul (k.2.2 x m) _⟩⟩

theorem d_mul (h : φ ∈ deRhamComplex.deg k) (z : deRhamComplex.Cocycle Z l c) {x} (m : x ∈ Z) : deRhamComplex.d (φ * c) - deRhamComplex.d φ * c ∈ deRhamComplex.null x := by
  change AlexanderSpanierDeRhamCochain.D (φ * c) - AlexanderSpanierDeRhamCochain.D φ * c ∈ _
  rw [AlexanderSpanierDeRhamCochain.D_mul h, add_sub_cancel_left, ← smul_mul_assoc]; exact AlexanderSpanierDeRhamCochain.mul_null _ (z.3 x m)

theorem closed_mul (h : deRhamComplex.Closed Z k φ) (z : deRhamComplex.Cocycle Z l c) : deRhamComplex.Closed Z (k + l) (φ * c) :=
  ⟨chain_mul h.1 z, fun x m => by simpa only [sub_add_cancel] using add_mem (d_mul h.deg z m) (AlexanderSpanierDeRhamCochain.null_mul (h.closed x m) c)⟩

theorem exact_mul (h : deRhamComplex.Exact Z k φ) (z : deRhamComplex.Cocycle Z l c) : deRhamComplex.Exact Z (k + l) (φ * c) :=
  let ⟨b, ch, e⟩ := h.2
  ⟨AlexanderSpanierDeRhamCochain.deg_mul h.1 z.1, b * c, sub_add_eq_add_sub k 1 l ▸ chain_mul ch z, fun x m => by
    simpa only [sub_mul, sub_sub_sub_cancel_right] using sub_mem (AlexanderSpanierDeRhamCochain.null_mul (e x m) c) (d_mul ch.deg z m)⟩

variable (f e) in
def sum : (κ → AlexanderSpanierDeRhamCochain p R) →+ AlexanderSpanierDeRhamCochain p S := .mk' (fun ψ => ∑ j, AlexanderSpanierDeRhamCochain.map f (ψ j) * e j) fun _ _ => by
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
theorem sum_apply : sum f e ψ = ∑ j, AlexanderSpanierDeRhamCochain.map f (ψ j) * e j := rfl

theorem closed_sum (h : IsProper f Z' Z) (z : ∀ j, deRhamComplex.Cocycle Z' (n j) (e j)) (c : ∀ j, deRhamComplex.Closed Z (k - n j) (ψ j)) : deRhamComplex.Closed Z' k (sum f e ψ) :=
  Finset.sum_induction _ (deRhamComplex.Closed Z' k) (fun _ _ => .add) .zero fun j _ => sub_add_cancel k (n j) ▸ closed_mul ((c j).map h) (z j)
theorem exact_sum (h : IsProper f Z' Z) (z : ∀ j, deRhamComplex.Cocycle Z' (n j) (e j)) (c : ∀ j, deRhamComplex.Exact Z (k - n j) (ψ j)) : deRhamComplex.Exact Z' k (sum f e ψ) :=
  Finset.sum_induction _ (deRhamComplex.Exact Z' k) (fun _ _ => .add) .zero fun j _ => sub_add_cancel k (n j) ▸ exact_mul ((c j).map h) (z j)

variable (f Z Z' n e) in
structure Free : Prop where
  surj : ∀ k ω, deRhamComplex.Closed Z' k ω → ∃ ψ : κ → AlexanderSpanierDeRhamCochain p R, (∀ j, deRhamComplex.Closed Z (k - n j) (ψ j)) ∧ deRhamComplex.Exact Z' k (ω - sum f e ψ)
  inj : ∀ (k : ℤ) (ψ : κ → AlexanderSpanierDeRhamCochain p R), (∀ j, deRhamComplex.Closed Z (k - n j) (ψ j)) → deRhamComplex.Exact Z' k (sum f e ψ) → ∀ j, deRhamComplex.Exact Z (k - n j) (ψ j)

section
variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {𝒞 : Cx X A} {V : Set X} {a : κ → A}

def box (H : κ → AddSubgroup A) : AddSubgroup (κ → A) :=
  ⟨⟨⟨{a | ∀ j, a j ∈ H j}, fun a b j => add_mem (a j) (b j)⟩, fun _ => zero_mem _⟩, fun a j => neg_mem (a j)⟩

variable (𝒞 n) in
def shifts : Cx X (κ → A) :=
  ⟨𝒞.d.compLeft κ, fun k => box fun j => 𝒞.deg (k - n j), fun x => box fun _ => 𝒞.reg x, fun x => box fun _ => 𝒞.null x, fun s => (𝒞.cut s).compLeft κ⟩

theorem soft (h : 𝒞.IsSoft) : (shifts n 𝒞).IsSoft where
  d_d _ := funext fun _ => h.d_d _
  deg_neg k l := eq_bot_iff.2 fun a m => funext fun j => (h.deg_neg (k - n j) (by omega)).le (m j)
  d_deg k a m j := show _ ∈ 𝒞.deg (k + 1 - n j) from sub_add_eq_add_sub k (n j) 1 ▸ h.d_deg _ _ (m j)
  d_reg _ _ m j := h.d_reg _ _ (m j)
  d_null _ _ m j := h.d_null _ _ (m j)
  le _ _ m j := h.le _ (m j)
  isOpen_reg _ _ m := (congrArg IsOpen (Set.setOf_forall _)).mpr (isOpen_iInter_of_finite fun j => h.isOpen_reg _ _ (m j))
  isOpen_null _ _ m := (congrArg IsOpen (Set.setOf_forall _)).mpr (isOpen_iInter_of_finite fun j => h.isOpen_null _ _ (m j))
  cut_deg _ _ _ m j := h.cut_deg _ _ _ (m j)
  cut_reg _ _ _ m j := h.cut_reg _ _ _ (m j)
  cut_null _ _ _ m j := h.cut_null _ _ _ (m j)
  cut_out _ _ _ m _ := h.cut_out _ _ _ m
  cut_compl _ _ := funext fun _ => h.cut_compl _ _

theorem chain_iff : (shifts n 𝒞).Chain V k a ↔ ∀ j, 𝒞.Chain V (k - n j) (a j) := by
  refine ⟨fun ⟨d, r, K, l, c, z⟩ j => ⟨d j, fun x m => r x m j, K, l, c, fun x m => z x m j⟩, fun h => ?_⟩
  choose K l c z using fun j => (h j).3
  exact ⟨fun j => (h j).1, fun x m j => (h j).2 x m, _, Set.iUnion_subset l, isCompact_iUnion c,
    fun x m j => z j x ⟨m.1, fun k => m.2 (Set.mem_iUnion_of_mem j k)⟩⟩

theorem closed_iff : (shifts n 𝒞).Closed V k a ↔ ∀ j, 𝒞.Closed V (k - n j) (a j) :=
  ⟨fun h j => ⟨chain_iff.1 h.1 j, fun x m => h.2 x m j⟩, fun h => ⟨chain_iff.2 fun j => (h j).1, fun x m j => (h j).2 x m⟩⟩

theorem exact_iff : (shifts n 𝒞).Exact V k a ↔ ∀ j, 𝒞.Exact V (k - n j) (a j) := by
  refine ⟨fun ⟨d, b, c, z⟩ j => ⟨d j, b j, sub_right_comm k 1 (n j) ▸ chain_iff.1 c j, fun x m => z x m j⟩, fun h => ?_⟩
  choose b c z using fun j => (h j).2
  exact ⟨fun j => (h j).1, b, chain_iff.2 fun j => sub_right_comm k 1 (n j) ▸ c j, fun x m j => z j x m⟩
end

theorem free_of_fibres (h : IsProper f Z' Z) (s : IsSpace Z) (z : ∀ j, deRhamComplex.Cocycle Z' (n j) (e j)) (fib : ∀ x ∈ Z, Free f {x} (above f Z' {x}) n e) :
    Free f Z Z' n e := by
  have hom : (shifts n deRhamComplex).IsHom deRhamComplex (Pt.comap f) Z' 0 (sum f e) := by
    refine ⟨Pt.continuous_comap f, fun k a d => ?_, fun k a d y m r => ?_, fun k a d y m r => ?_, fun k a d y m _ => ?_⟩ <;>
      simp only [sum_apply, map_sum, ← Finset.sum_sub_distrib] <;> refine sum_mem fun j _ => ?_
    · simpa only [sub_add_cancel, add_zero] using AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_map (f := f) (d j)) (z j).1
    · exact AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_map (r j)) ((z j).2 y m)
    · exact AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_map (r j)) _
    · have q : AlexanderSpanierDeRhamCochain.map f ((shifts n deRhamComplex).d a j) = deRhamComplex.d (AlexanderSpanierDeRhamCochain.map f (a j)) := (AlexanderSpanierDeRhamCochain.D_map f (a j)).symm
      rw [q]; exact d_mul (AlexanderSpanierDeRhamCochain.deg_map (f := f) (d j)) (z j) m
  have b := (soft (n := n) isSoft_deRham).bij_of_fibres s isSoft_deRham (isSpace h s) hom h.maps
    (fun V l c => ⟨_, Set.inter_subset_left, h.compact V l c, fun y m k => (m.2 ⟨m.1, k⟩).elim⟩) fun x m k => by
      have pr : IsProper f (above f Z' {x}) {x} := ⟨fun _ k => k.2, fun V _ c =>
        (h.compact _ (Set.singleton_subset_iff.2 m) isCompact_singleton).inter_right (c.isClosed.preimage (Pt.continuous_comap f))⟩
      have z : ∀ j, deRhamComplex.Cocycle (above f Z' {x}) (n j) (e j) := fun j => ⟨(z j).1, fun y m => (z j).2 y m.1, fun y m => (z j).3 y m.1⟩
      rw [add_zero]
      exact ⟨fun a c => closed_sum pr z (closed_iff.1 c), fun a c => .trans ⟨(fib x m).inj k a (closed_iff.1 c), exact_sum pr z⟩ exact_iff.symm,
        fun b c => ((fib x m).surj k b c).imp fun _ => And.imp_left closed_iff.2⟩
  simp only [add_zero] at b
  exact ⟨fun k ω c => ((b k).surj ω c).imp fun _ => And.imp_left closed_iff.1, fun k ψ c x => exact_iff.1 (((b k).exact ψ (closed_iff.2 c)).1 x)⟩

end ArtinSoluble.L.BerkovichSpaces.LerayHirsch
