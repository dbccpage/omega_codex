import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix Clifford

variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ] [TopologicalSpace Δ] {G : ProfiniteGrp.{0}}
  {X : Extension Δ G} {H N U : Subgroup X.group} {f f' : X.group → PadicAlgCl p} {x e : X.group}

variable (H N f) in
structure Clifford.IsClassFunction : Prop where
  conj : ∀ h ∈ H, ∀ e, f (h⁻¹ * e * h) = f e
  mul : ∀ n ∈ N, ∀ e, f (n * e) = f e

namespace Clifford.IsClassFunction

variable [N.Normal] (hf : IsClassFunction H N f)

include hf

theorem mul_mul (hx : x ∈ N) (a b : X.group) : f (a * x * b) = f (a * b) := by
  simpa [mul_assoc] using hf.mul _ (Subgroup.Normal.conj_mem ‹_› x hx a) (a * b)

theorem isLocallyConstant (hN : IsOpenIn N U) (e : X.group) :
    IsLocallyConstant fun u : U => f (u * e) :=
  isLocallyConstant_of_le_periods hN.isOpen fun _ hn _ => hf.mul_mul hn _ _

theorem eigenspaceTrace_eq [CompactSpace U] (hN : IsOpenIn N U) {χ : U →* PadicAlgCl p}
    (hχ : ∀ u : U, u.1 ∈ N → χ u = 1) (e : X.group) :
    eigenspaceTrace f N χ e = mean fun u : U => χ u⁻¹ * f (u * e) := by
  have := @Fintype.ofFinite _ (Subgroup.quotient_finite_of_isOpen _ hN.isOpen)
  rw [mean_eq (N := N.subgroupOf U) fun n (hn : n.1 ∈ N) u => by simp [hχ n hn, hf.mul_mul hn],
    eigenspaceTrace, finsum_eq_sum_of_fintype, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  rfl

end Clifford.IsClassFunction

namespace ArtinType

variable (θ : ArtinType p X) {a : X.group → PadicAlgCl p}

def coefficient (f : X.group → PadicAlgCl p) (e : X.group) : PadicAlgCl p :=
  mean fun x : X.kernel => θ.character (x * e)⁻¹ * f (x * e)

def induced (a : X.group → PadicAlgCl p) : X.group → PadicAlgCl p :=
  induce θ.domain fun e => θ.character e * a e

theorem induced_mul (ha : IsClassFunction θ.domain X.kernel a) (hx : x ∈ X.kernel) (e : X.group) :
    θ.induced a (x * e) =
      ∑ h : X.group ⧸ θ.domain, θ.character (h.out⁻¹ * (x * e) * h.out) * a (h.out⁻¹ * e * h.out) := by
  rw [induced, induce, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun h _ => congrArg _ <| by
    simpa only [mul_assoc] using ha.mul_mul hx h.out⁻¹ (e * h.out)

theorem isClassFunction_induced [N.Normal] (ha : IsClassFunction θ.domain X.kernel a)
    (hN : N ≤ X.kernel) (hθ : θ.IsTrivialOn N) : IsClassFunction ⊤ N (θ.induced a) where
  conj h _ := induce_conj (fun h hh e => by rw [θ.character_conj hh, ha.conj h hh]) h
  mul n hn e := by
    rw [θ.induced_mul ha (hN hn), induced, induce, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun h _ => ?_
    have := Subgroup.Normal.conj_mem' ‹_› n hn h.out
    simp only [character_eq_trace, θ.extendRep_conj_mul (hN hn),
      hθ.extendRep_eq this (θ.kernel_le_domain (hN this)), one_mul]

theorem mean_mul_induced (ha : IsClassFunction θ.domain X.kernel a) [CompactSpace U]
    (hU : U ≤ X.kernel) {φ : U → PadicAlgCl p} (hφ : IsLocallyConstant φ) (e : X.group) :
    mean (fun u => φ u * θ.induced a (u * e)) = ∑ h : X.group ⧸ θ.domain,
      mean (fun u => φ u * θ.character (h.out⁻¹ * (u * e) * h.out)) * a (h.out⁻¹ * e * h.out) := by
  simp only [← mean_mul_const]
  rw [← mean_sum fun h _ => by exact (hφ.mul (θ.isLocallyConstant_character (by fun_prop))).mul (.const _)]
  exact mean_congr fun u => by simp only [θ.induced_mul ha (hU u.2), Finset.mul_sum, mul_assoc]

end ArtinType

namespace ArtinSystem

variable (Θ : ArtinSystem p X) {i j : Θ.index}

theorem mean_character_mul_character {h : X.group} (hne : ¬ (i = j ∧ h ∈ (Θ.type i).domain))
    (e : X.group) : mean (fun x : X.kernel =>
      (Θ.type j).character (x * e)⁻¹ * (Θ.type i).character (h⁻¹ * (x * e) * h)) = 0 := by
  rw [← (Θ.isIrreducibleRep j).orthogonal ((Θ.isIrreducibleRep i).conj h)
    (mt Θ.eq_and_mem_of_trace_eq hne) (extendRep (Θ.type j).rep e⁻¹)
    (extendRep (Θ.type i).rep (h⁻¹ * e * h))]
  refine mean_congr fun x => ?_
  rw [ArtinType.character_mul_inv, ArtinType.character_eq_trace, ArtinType.extendRep_conj_mul _ x.2,
    conjRep_apply]
  rfl

theorem coefficient_character (he : e ∈ (Θ.type i).domain) :
    (Θ.type i).coefficient (Θ.type i).character e = 1 := by
  have := (Θ.isIrreducibleRep i).mean_trace_mul_trace (extendRep (Θ.type i).rep e⁻¹)
    (extendRep (Θ.type i).rep e)
  rw [← extendRep_mul _ (.inl he), mul_inv_cancel, extendRep_one, trace_one, Fintype.card_fin,
    inv_mul_cancel₀ (Θ.dim_ne_zero i)] at this
  refine (mean_congr fun x => ?_).trans this
  rw [ArtinType.character_mul_inv, ArtinType.character_eq_trace, ArtinType.extendRep_kernel_mul _ x.2]
  rfl

def expansion (N : Subgroup X.group) (a : Θ.index → X.group → PadicAlgCl p) (e : X.group) :
    PadicAlgCl p :=
  ∑ᶠ (i) (_ : (Θ.type i).IsTrivialOn N), (Θ.type i).induced (a i) e

variable [N.Normal] (hN : IsOpenIn N X.kernel)

include hN

theorem expansion_eq_sum (a : Θ.index → X.group → PadicAlgCl p) (e : X.group) :
    Θ.expansion N a e = ∑ i ∈ (Θ.finite_isTrivialOn hN).toFinset, (Θ.type i).induced (a i) e :=
  finsum_mem_eq_finite_toFinset_sum _ (Θ.finite_isTrivialOn hN)

section

variable {a : Θ.index → X.group → PadicAlgCl p}
  (ha : ∀ i, IsClassFunction (Θ.type i).domain X.kernel (a i))

include ha

theorem isClassFunction_expansion : IsClassFunction ⊤ N (Θ.expansion N a) :=
  have h i := (Θ.type i).isClassFunction_induced (ha i) hN.le
  ⟨fun x hx e => finsum_congr fun i => finsum_congr fun hi => (h i hi).conj x hx e,
    fun x hx e => finsum_congr fun i => finsum_congr fun hi => (h i hi).mul x hx e⟩

theorem mean_mul_expansion [CompactSpace U] (hU : IsOpenIn N U) {φ : U → PadicAlgCl p}
    (hφ : IsLocallyConstant φ) (e : X.group) : mean (fun u => φ u * Θ.expansion N a (u * e)) =
      ∑ i ∈ (Θ.finite_isTrivialOn hN).toFinset, mean fun u => φ u * (Θ.type i).induced (a i) (u * e) := by
  simp only [Θ.expansion_eq_sum hN, Finset.mul_sum]
  exact mean_sum fun i hi => hφ.mul
    (((Θ.type i).isClassFunction_induced (ha i) hN.le (by simpa using hi)).isLocallyConstant hU e)

theorem coefficient_expansion (hj : (Θ.type j).IsTrivialOn N) (he : e ∈ (Θ.type j).domain) :
    (Θ.type j).coefficient (Θ.expansion N a) e = a j e := by
  have hφ : IsLocallyConstant fun x : X.kernel => (Θ.type j).character (x * e)⁻¹ :=
    (Θ.type j).isLocallyConstant_character (by fun_prop)
  have key (h : X.group ⧸ (Θ.type j).domain) : h.out ∈ (Θ.type j).domain ↔ ↑(1 : X.group) = h := by
    conv_rhs => rw [← h.out_eq', QuotientGroup.eq, inv_one, one_mul]
  rw [ArtinType.coefficient, Θ.mean_mul_expansion hN ha hN hφ,
    Finset.sum_congr rfl fun i _ => (Θ.type i).mean_mul_induced (ha i) le_rfl hφ e,
    Finset.sum_eq_single_of_mem j (by simpa using hj) fun i _ hi => Finset.sum_eq_zero fun h _ => by
      rw [Θ.mean_character_mul_character (mt And.left hi), zero_mul],
    Fintype.sum_eq_single ((1 : X.group) : X.group ⧸ (Θ.type j).domain) fun h hh => by
      rw [Θ.mean_character_mul_character fun H => hh ((key h).1 H.2).symm, zero_mul]]
  simp only [(Θ.type j).character_conj ((key _).2 rfl), (ha j).conj _ ((key _).2 rfl)]
  rw [← ArtinType.coefficient, Θ.coefficient_character he, one_mul]

theorem mean_expansion [U.Normal] (hle : N ≤ U) (hU : U ≤ X.kernel) (e : X.group) :
    mean (fun u : U => Θ.expansion N a (u * e)) = Θ.expansion U a e := by
  classical
  have hU' := hN.mono hle hU
  have := compactSpace_of_isOpenIn hU'
  have := Θ.mean_mul_expansion hN ha (hN.of_le hle hU) .one e
  simp only [Pi.one_apply, one_mul] at this
  rw [this, Θ.expansion_eq_sum hU', eq_comm]
  refine Finset.sum_subset_zero_on_sdiff (h := ?_) (hg := fun i hi => ?_) (hfg := fun i hi => ?_)
  · exact Set.Finite.toFinset_subset_toFinset.2 fun i hi => ArtinType.IsTrivialOn.of_le hi hle
  · simpa only [Pi.one_apply, one_mul, zero_mul, Finset.sum_const_zero,
      Θ.mean_character_eq_zero (i := i) hU (by simpa using (Finset.mem_sdiff.1 hi).2)] using
      (Θ.type i).mean_mul_induced (ha i) hU .one e
  · simp only [((Θ.type i).isClassFunction_induced (ha i) hU (by simpa using hi)).mul _ (SetLike.coe_mem _),
      mean_const]

end

theorem mean_character_mul_eq_zero (hf : IsClassFunction ⊤ N f)
    (h0 : (Θ.type i).IsTrivialOn N → e ∈ (Θ.type i).domain → (Θ.type i).coefficient f e = 0) :
    mean (fun x : X.kernel => f (x * e) * (Θ.type i).character (x⁻¹ : X.kernel)) = 0 := by
  have hr := Θ.isIrreducibleRep i
  have hl : IsLocallyConstant fun x : X.kernel => f (x * e) • (Θ.type i).kernelRep x⁻¹ :=
    (hf.isLocallyConstant hN e).comp₂ (hr.isLocallyConstant.comp_continuous continuous_inv) (· • ·)
  obtain ⟨M, hM⟩ : ∃ M, M = mean fun x : X.kernel => f (x * e) • (Θ.type i).kernelRep x⁻¹ := ⟨_, rfl⟩
  suffices M = 0 by
    have := congrArg trace this
    rw [hM, trace_mean hl] at this
    simpa only [ArtinType.character_eq_trace, ArtinType.kernelRep_apply, trace_smul, smul_eq_mul,
      trace_zero] using this
  by_contra hne
  have left (z : X.kernel) : (Θ.type i).kernelRep z * M =
      mean fun x : X.kernel => f (x * z * e) • (Θ.type i).kernelRep x⁻¹ := by
    rw [hM, mul_mean hl, ← mean_comp_mul_right _ z]
    exact mean_congr fun x => by
      rw [Matrix.mul_smul, ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, Subgroup.coe_mul]
  have right (z : X.kernel) : M * (Θ.type i).kernelRep z =
      mean fun x : X.kernel => f (x * e * z) • (Θ.type i).kernelRep x⁻¹ := by
    rw [hM, mean_mul hl, ← mean_comp_mul_left _ z]
    exact mean_congr fun x => by
      rw [Matrix.smul_mul, ← map_mul, ← hf.conj z trivial]
      simp only [_root_.mul_inv_rev, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
        mul_one]
  have comm (z) : (Θ.type i).kernelRep z * M = M * conjRep (Θ.type i).kernelRep e z := by
    simp only [conjRep_apply, left, right, mul_assoc, mul_inv_cancel_left]
  have he := (Θ.eq_and_mem_of_trace_eq fun x => ((hr.conj e).trace_eq_of_intertwines hr hne comm x).symm).2
  have hi := Θ.isTrivialOn_of_mul hN.le 1 hne fun n hn => by
    rw [inv_one, one_mul, mul_one]
    exact (left ⟨n, hN.le hn⟩).trans (by simp only [hf.mul_mul hn, hM])
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_of_intertwines (hr.conj e).span
    (u := extendRep (Θ.type i).rep e) (extendRep_of_mem (Θ.type i).rep he ▸ (Group.isUnit _).map _)
    (fun z => by
      simp only [conjRep_apply, ArtinType.kernelRep_apply, ← extendRep_mul _ (.inl he),
        ← extendRep_mul _ (.inr he), mul_assoc, mul_inv_cancel_left])
    fun z => (comm z).symm
  have : (extendRep (Θ.type i).rep e⁻¹ * M).trace = 0 := by
    rw [← h0 hi he, hM, trace_mul_mean hl]
    exact mean_congr fun x => by
      rw [ArtinType.character_mul_inv, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_comm]
  rw [hc, Matrix.mul_smul, ← extendRep_mul _ (.inr he), inv_mul_cancel, extendRep_one] at this
  obtain rfl : c = 0 := by simpa [(Θ.dim_pos i).ne'] using this
  exact hne (by rw [hc, zero_smul])

theorem eq_of_coefficient_eq [H.Normal] (hH : X.kernel ≤ H) (hf : IsClassFunction ⊤ N f)
    (hf' : IsClassFunction ⊤ N f') (h : ∀ i, ∀ e ∈ H, (Θ.type i).IsTrivialOn N → e ∈ (Θ.type i).domain →
      (Θ.type i).coefficient f e = (Θ.type i).coefficient f' e) (he : e ∈ H) : f e = f' e := by
  have hd : IsClassFunction ⊤ N (f - f') :=
    ⟨fun h hh e => by simp [hf.conj h hh, hf'.conj h hh], fun n hn e => by simp [hf.mul n hn, hf'.mul n hn]⟩
  obtain ⟨m, d, r, hr, hc⟩ := exists_complete_family (PadicAlgCl p) hN.isOpen
  rw [← sub_eq_zero, ← one_mul e]
  refine hc (fun x => (f - f') (x * e)) (fun n hn x => hd.mul_mul hn _ _) fun j y => ?_
  obtain ⟨i, ⟨a, ha⟩, -⟩ := Θ.existsUnique_conj (hr j)
  rw [← mean_comp_mulEquiv _ (MulAut.conjNormal a)]
  refine (mean_congr fun x => ?_).trans
    (Θ.mean_character_mul_eq_zero hN (i := i) (e := a⁻¹ * (y.1 * e) * a) hd fun hi hmem => ?_)
  · rw [ha, ← hd.conj a trivial, mul_comm]
    simp [mul_assoc]
  · simp only [ArtinType.coefficient, Pi.sub_apply, mul_sub]
    refine (mean_sub ?_ ?_).trans
      (sub_eq_zero.2 (h i _ (Subgroup.Normal.conj_mem' ‹_› _ (mul_mem (hH y.2) he) a) hi hmem)) <;>
      exact ((Θ.type i).isLocallyConstant_character (by fun_prop)).mul
        (IsClassFunction.isLocallyConstant (H := ⊤) ‹_› hN _)

end ArtinSystem

end MainClauses.AnabelianReciprocity.Tower
