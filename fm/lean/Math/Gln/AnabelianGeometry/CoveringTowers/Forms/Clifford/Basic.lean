import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Character
import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Orthogonality
import Gln.AnabelianGeometry.CoveringTowers.Forms.Types
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix Clifford

namespace Clifford

variable {E M K : Type} [Group E] [Monoid M] [Field K] {P : Subgroup E} [P.Normal]

def conjRep (r : P →* M) (h : E) : P →* M := r.comp (MulAut.conjNormal h).symm.toMonoidHom

theorem conjRep_apply (r : P →* M) (h : E) (x : P) :
    conjRep r h x = r ⟨h⁻¹ * x * h, Subgroup.Normal.conj_mem' ‹_› _ x.2 h⟩ :=
  congrArg r (Subtype.ext (MulAut.conjNormal_symm_apply h x))

theorem IsIrreducibleRep.conj [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    {r : P →* Matrix (Fin n) (Fin n) K} (hr : IsIrreducibleRep r) (h : E) :
    IsIrreducibleRep (conjRep r h) :=
  hr.comp (continuous_induced_rng.2 <| (by fun_prop : Continuous fun x : P => h⁻¹ * x * h).congr
    fun x => (MulAut.conjNormal_symm_apply h x).symm) (MulEquiv.surjective _)

end Clifford

variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ] [TopologicalSpace Δ] {G : ProfiniteGrp.{0}}
  {X : Extension Δ G} {N : Subgroup X.group}

theorem Clifford.compactSpace_of_isOpenIn (hN : IsOpenIn N X.kernel) : CompactSpace N :=
  isCompact_iff_compactSpace.1 (hN.isClosed X.isClosed_kernel).isCompact

namespace ArtinType

variable (θ : ArtinType p X) {x h : X.group}

theorem kernel_le_domain : X.kernel ≤ θ.domain := Subgroup.ker_le_comap _ _

theorem isOpen_domain : IsOpen (θ.domain : Set X.group) := θ.base.isOpen.preimage X.proj.continuous

instance fintypeQuotient : Fintype (X.group ⧸ θ.domain) :=
  @Fintype.ofFinite _ (θ.domain.quotient_finite_of_isOpen θ.isOpen_domain)

theorem character_eq_trace (e : X.group) : θ.character e = (extendRep θ.rep e).trace :=
  extend_trace θ.rep e

@[simp]
theorem character_one : θ.character 1 = θ.dim := by
  rw [character_eq_trace, extendRep_one, trace_one, Fintype.card_fin]

theorem character_of_notMem (hx : x ∉ θ.domain) : θ.character x = 0 := Function.extend_val_apply' hx

theorem character_conj (hh : h ∈ θ.domain) (e : X.group) :
    θ.character (h⁻¹ * e * h) = θ.character e := by
  simp only [character_eq_trace, trace_extendRep_conj _ hh]

theorem isLocallyConstant_extendRep : IsLocallyConstant (extendRep θ.rep) := by
  let _ : TopologicalSpace (Matrix (Fin θ.dim) (Fin θ.dim) (PadicAlgCl p)) := ⊥
  exact fun s => (continuous_extendRep θ.rep θ.isOpen_domain
    (isLocallyConstant_of_isOpen_ker θ.isOpen_ker).continuous).isOpen_preimage s trivial

theorem isLocallyConstant_character {T : Type} [TopologicalSpace T] {f : T → X.group}
    (hf : Continuous f) : IsLocallyConstant fun t => θ.character (f t) := by
  simp only [character_eq_trace]
  exact (θ.isLocallyConstant_extendRep.comp_continuous hf).comp trace

theorem extendRep_kernel_mul (hx : x ∈ X.kernel) (e : X.group) :
    extendRep θ.rep (x * e) = extendRep θ.rep x * extendRep θ.rep e :=
  extendRep_mul _ (.inl (θ.kernel_le_domain hx))

theorem extendRep_conj_mul (hx : x ∈ X.kernel) (h e : X.group) : extendRep θ.rep (h⁻¹ * (x * e) * h) =
    extendRep θ.rep (h⁻¹ * x * h) * extendRep θ.rep (h⁻¹ * e * h) := by
  rw [← θ.extendRep_kernel_mul (Subgroup.Normal.conj_mem' inferInstance x hx h)]
  simp [mul_assoc]

@[simps]
def kernelRep : X.kernel →* Matrix (Fin θ.dim) (Fin θ.dim) (PadicAlgCl p) where
  toFun x := extendRep θ.rep x
  map_one' := extendRep_one _
  map_mul' x y := θ.extendRep_kernel_mul x.2 y

theorem isLocallyConstant_kernelRep : IsLocallyConstant θ.kernelRep :=
  θ.isLocallyConstant_extendRep.comp_continuous continuous_subtype_val

theorem character_mul_inv (x : X.kernel) (e : X.group) :
    θ.character (x * e)⁻¹ = (extendRep θ.rep e⁻¹ * θ.kernelRep x⁻¹).trace := by
  rw [character_eq_trace, _root_.mul_inv_rev, extendRep_mul _ (.inr (θ.kernel_le_domain (inv_mem x.2)))]
  rfl

theorem exists_isTrivialOn :
    ∃ N : Subgroup X.group, N.Normal ∧ IsOpenIn N X.kernel ∧ θ.IsTrivialOn N := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (θ.isLocallyConstant_extendRep.isOpen_fiber 1) (extendRep_one _)
  exact ⟨W.toSubgroup ⊓ X.kernel, inferInstance, .of_isOpen W.isOpen _,
    fun e he => (extendRep_of_mem _ e.2).symm.trans (hW he.1)⟩

variable {θ}

theorem IsTrivialOn.of_le (hθ : θ.IsTrivialOn N) {N' : Subgroup X.group} (hle : N' ≤ N) :
    θ.IsTrivialOn N' := fun e he => hθ e (hle he)

theorem IsTrivialOn.extendRep_eq (hθ : θ.IsTrivialOn N) (hx : x ∈ N) (hd : x ∈ θ.domain) :
    extendRep θ.rep x = 1 :=
  (extendRep_of_mem _ hd).trans (hθ _ hx)

theorem IsTrivialOn.isCharacter (hθ : θ.IsTrivialOn N) : IsCharacter θ.domain N θ.character :=
  isCharacter_extend θ.isOpen_domain _ (isLocallyConstant_of_isOpen_ker θ.isOpen_ker).continuous hθ

theorem IsTrivialOn.le_periods (hθ : θ.IsTrivialOn N) (hN : N ≤ X.kernel) : N ≤ periods θ.character :=
  fun n hn e => by
    have := θ.kernel_le_domain (hN hn)
    simp only [character_eq_trace, extendRep_mul _ (.inr this), hθ.extendRep_eq hn this, mul_one]

end ArtinType

namespace ArtinSystem

variable (Θ : ArtinSystem p X) {i j : Θ.index}

theorem dim_ne_zero (i : Θ.index) : ((Θ.type i).dim : PadicAlgCl p) ≠ 0 :=
  Nat.cast_ne_zero.2 (Θ.dim_pos i).ne'

theorem isIrreducibleRep (i : Θ.index) : IsIrreducibleRep (Θ.type i).kernelRep := by
  obtain ⟨r, hr, ht⟩ := Θ.irreducible i
  exact ⟨Θ.dim_pos i, (Θ.type i).isLocallyConstant_kernelRep, Burnside.span_eq_top_of_trace_eq
    r.toMonoidHom _ hr fun x => ((Θ.type i).character_eq_trace x).symm.trans (ht x)⟩

theorem existsUnique_conj {n : ℕ} {r : X.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
    (hr : IsIrreducibleRep r) : ∃! i, ∃ e, ∀ x, (r x).trace = (Θ.type i).character (e⁻¹ * x * e) :=
  Θ.complete n r hr.pos (hr.isLocallyConstant.isOpen_fiber 1) hr.span

theorem eq_and_mem_of_trace_eq {h : X.group}
    (ht : ∀ x, (conjRep (Θ.type i).kernelRep h x).trace = ((Θ.type j).kernelRep x).trace) :
    i = j ∧ h ∈ (Θ.type i).domain := by
  simp only [conjRep_apply, ArtinType.kernelRep_apply, ← ArtinType.character_eq_trace] at ht
  obtain rfl : i = j := (Θ.existsUnique_conj (Θ.isIrreducibleRep j)).unique
    ⟨h, fun x => by rw [ht, ArtinType.character_eq_trace]; rfl⟩
    ⟨1, fun x => by simp [ArtinType.character_eq_trace]⟩
  exact ⟨rfl, Θ.stabilizer i h fun x hx => ht ⟨x, hx⟩⟩

variable [N.Normal]

theorem isTrivialOn_of_mulVec (hN : N ≤ X.kernel) (h : X.group) {v : Fin (Θ.type i).dim → PadicAlgCl p}
    (hv : v ≠ 0) (hfix : ∀ n ∈ N, extendRep (Θ.type i).rep (h⁻¹ * n * h) *ᵥ v = v) :
    (Θ.type i).IsTrivialOn N := by
  let W := ⨅ n ∈ N, LinearMap.eqLocus (toLin' (extendRep (Θ.type i).rep n)) .id
  have hW (w) : w ∈ W ↔ ∀ n ∈ N, extendRep (Θ.type i).rep n *ᵥ w = w := by simp [W]
  have : W = ⊤ := by
    refine (Burnside.eq_bot_or_eq_top (Θ.isIrreducibleRep i).span fun x w hw => ?_).resolve_left
      (W.ne_bot_iff.2 ⟨v, (hW v).2 fun n hn => ?_, hv⟩)
    · refine (hW _).2 fun n hn => ?_
      conv_rhs => rw [← (hW w).1 hw _ (Subgroup.Normal.conj_mem' ‹_› n hn x)]
      rw [mulVec_mulVec, mulVec_mulVec, ArtinType.kernelRep_apply,
        ← ArtinType.extendRep_kernel_mul _ x.2, ← ArtinType.extendRep_kernel_mul _ (hN hn), mul_assoc,
        mul_inv_cancel_left]
    · simpa [mul_assoc] using hfix _ (Subgroup.Normal.conj_mem ‹_› n hn h)
  refine fun e he => (extendRep_of_mem _ e.2).symm.trans (ext_iff_mulVec.2 fun w => ?_)
  rw [(hW w).1 (this ▸ trivial) e he, one_mulVec]

theorem isTrivialOn_of_mul (hN : N ≤ X.kernel) (h : X.group)
    {M : Matrix (Fin (Θ.type i).dim) (Fin (Θ.type i).dim) (PadicAlgCl p)} (hM : M ≠ 0)
    (hfix : ∀ n ∈ N, extendRep (Θ.type i).rep (h⁻¹ * n * h) * M = M) : (Θ.type i).IsTrivialOn N := by
  obtain ⟨v, hv⟩ := not_forall.1 (mt ext_iff_mulVec.2 hM)
  exact Θ.isTrivialOn_of_mulVec hN h (v := M *ᵥ v) (by simpa using hv) fun n hn => by
    rw [mulVec_mulVec, hfix n hn]

theorem mean_character_eq_zero [CompactSpace N] (hN : N ≤ X.kernel) (hi : ¬ (Θ.type i).IsTrivialOn N)
    (h e : X.group) : mean (fun u : N => (Θ.type i).character (h⁻¹ * (u * e) * h)) = 0 := by
  have hl : IsLocallyConstant fun u : N => extendRep (Θ.type i).rep (h⁻¹ * (u * e) * h) :=
    (Θ.type i).isLocallyConstant_extendRep.comp_continuous (by fun_prop)
  simp only [ArtinType.character_eq_trace, ← trace_mean hl]
  refine (congrArg trace (by_contra fun hM => hi ?_)).trans (trace_zero _ _)
  refine Θ.isTrivialOn_of_mul hN h hM fun n hn => ?_
  rw [mul_mean hl, eq_comm, ← mean_comp_mul_left _ (⟨n, hn⟩ : N)]
  exact mean_congr fun u => by rw [← ArtinType.extendRep_conj_mul _ (hN hn), ← mul_assoc n]; rfl

theorem finite_isTrivialOn (hN : IsOpenIn N X.kernel) : {i | (Θ.type i).IsTrivialOn N}.Finite := by
  obtain ⟨m, d, r, hr, hc⟩ := exists_complete_family (PadicAlgCl p) hN.isOpen
  choose σ _ hσ using fun j => Θ.existsUnique_conj (hr j)
  refine (Set.finite_range σ).subset fun i hi => by_contra fun hne => Θ.dim_ne_zero i ?_
  rw [← ArtinType.character_one]
  refine hc (fun x => (Θ.type i).character x)
    (fun n hn x => ArtinType.IsTrivialOn.le_periods hi hN.le hn x) fun j y => ?_
  have := (hr j).orthogonal (Θ.isIrreducibleRep i) (fun ht => hne ⟨j, (hσ j i ⟨1, fun x => by
    simp [← ht, ArtinType.character_eq_trace]⟩).symm⟩) 1 ((Θ.type i).kernelRep y)
  simp only [one_mul, ← map_mul] at this
  simpa only [ArtinType.character_eq_trace, ArtinType.kernelRep_apply] using this

end ArtinSystem

end MainClauses.AnabelianReciprocity.Tower
