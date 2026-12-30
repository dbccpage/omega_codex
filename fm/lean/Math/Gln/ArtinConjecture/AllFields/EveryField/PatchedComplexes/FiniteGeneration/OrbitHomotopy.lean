import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ArithmeticGroups.NeatOrbitDeformation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.DegreeShift
noncomputable section
open scoped Classical Pointwise
open Filter Function
namespace ArtinAllFields.EF.Sh.HomologyFiniteGeneration
open ArtinAllFields.Ch ArtinAllFields.Ch.PD MulAction
open ArtinSoluble.L.Op.FiniteDomination (ht Dominated)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Δ : Subgroup (GeneralLinearOver K N)} (nt : IsNeat Δ)
include nt

theorem dominated : Nonempty (Dominated (GeneralLinearOver K N) (GeneralLinearOver K N ⧸ Δ)) := by
  obtain ⟨Λ, L⟩ := exists_isLat nt
  obtain ⟨F, hF⟩ : ∃ F : GeneralLinearOver K N ⧸ Δ → _, ∀ g : GeneralLinearOver K N, F g = g • Λ := ⟨(·.out • Λ), fun g => by
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul Δ g
    simp only [e, mul_smul, mem_stabilizer_iff.1 (PD.ArithmeticLattices.le_stab.2 L.stable δ.2)]⟩
  have lat : ∀ a, ArtinSoluble.L.Op.FiniteDomination.Lat (F a) := QuotientGroup.forall_mk.2 fun g => hF g ▸ PD.ArithmeticLattices.lat (PD.ArithmeticLattices.fg_smul L.fg g) (PD.ArithmeticLattices.Full.smul L.full g)
    fun a v m => PD.ArithmeticLattices.mem_smul.2 (by rw [smul_comm]; exact L.smul a _ (PD.ArithmeticLattices.mem_smul.1 m))
  refine ArtinSoluble.L.Op.FiniteDomination.of_lattices (fun γ => QuotientGroup.forall_mk.2 fun g e o => ?_) F lat (fun γ => QuotientGroup.forall_mk.2 fun g v m => ?_) fun D f => ?_
  · have m : MulAut.conj g⁻¹ γ ∈ Δ := by simpa [mul_assoc] using QuotientGroup.eq.1 e.symm
    exact (MulAut.conj g⁻¹).map_eq_one_iff.1 (congrArg Subtype.val ((HermitianFamily.isProper nt).tf ⟨_, m⟩
      (Δ.subtype_injective.isOfFinOrder_iff.1 ((MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder o))))
  · simpa [hF, PD.ArithmeticLattices.mem_smul, mul_smul] using m
  refine (Set.Finite.preimage' (f := F) (PD.ArithmeticLattices.full_std.between (Submodule.fg_span f)) fun M _ => ?_).subset fun a h => ⟨fun v m => ?_, h.2⟩
  · have : (Δ.subgroupOf (stabilizer (GeneralLinearOver K N) Λ)).FiniteIndex := ⟨(nt.arith.trans (PD.ArithmeticLattices.arith L.fg L.full).symm).1.relIndex_ne_zero⟩
    obtain ⟨c, hc⟩ : ∃ c : GeneralLinearOver K N, ∀ g : GeneralLinearOver K N, g • Λ = M → c • Λ = M := ⟨_, fun g e => invFun_eq (f := fun g : GeneralLinearOver K N => g • Λ) ⟨g, e⟩⟩
    refine (Set.finite_range fun q : _ ⧸ Δ.subgroupOf (stabilizer (GeneralLinearOver K N) Λ) => (↑(c * q.out.1) : GeneralLinearOver K N ⧸ Δ)).subset (QuotientGroup.forall_mk.2 fun g e => ?_)
    have e := (hF g).symm.trans e
    have st : c⁻¹ * g ∈ stabilizer (GeneralLinearOver K N) Λ := by rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hc g e, e]
    obtain ⟨δ, o⟩ := QuotientGroup.mk_out_eq_mul (Δ.subgroupOf (stabilizer (GeneralLinearOver K N) Λ)) ⟨_, st⟩
    refine ⟨QuotientGroup.mk ⟨_, st⟩, ?_⟩
    simp only [o, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]; exact QuotientGroup.mk_mul_of_mem _ δ.2
  · rw [pi_eq_sum_univ' v]; exact sum_mem fun i _ => (lat a).smul ⟨_, PD.ArithmeticLattices.mem_std.1 m i⟩ _ (h.1 i)

theorem exists_htpy [BoundaryQuotientChoice] [NumberField.IsTotallyComplex K] (n : ℕ) : ∃ (H : ℕ → List (SubspaceFlagVertex K N) → List (SubspaceFlagVertex K N) →₀ ℤ) (U : Finset (List (SubspaceFlagVertex K N))),
    (∀ t, Eqv Δ (H t) ∧ H t [] = 0) ∧ (∀ s, boundary₂ s → ∀ᶠ t in atTop, ∀ u, H t s u ≠ 0 → boundary₂ u) ∧
    ∀ t s u, s.length = n + 1 → (dl s - bd (H t s) - cob (H t) s) u ≠ 0 → ¬ boundary₂ u → ∃ γ ∈ Δ, u.map (γ • ·) ∈ U := by
  by_cases h : ∃ s : List (SubspaceFlagVertex K N), boundary₂ s
  · obtain ⟨-, o, F, ne, -⟩ := h
    have : NeZero N := ⟨by rintro rfl; exact ne (Subsingleton.elim ..)⟩
    simp only [boundary₂, o, true_and]; exact Sh.NeatOrbitDeformation.exists_htpy nt n
  obtain ⟨D⟩ := dominated nt
  let o : GeneralLinearOver K N ⧸ Δ := ↑(1 : GeneralLinearOver K N)
  have st {γ : GeneralLinearOver K N} : γ • o = o ↔ γ ∈ Δ := SetLike.ext_iff.1 (stabilizer_quotient Δ) γ
  have oP : IsOp Δ (D.P o) := ⟨fun γ s => by have := D.eqv γ.1 o s; rwa [st.2 γ.2] at this, D.nil o, D.bd_eq o, fun s _ k => (D.mem o s (Finsupp.mem_support_iff.2 k)).2⟩
  have pl (γ g : GeneralLinearOver K N) : (.plain (γ * g) : SubspaceFlagVertex K N) = γ • Vx.plain g := Vx.ext rfl (Set.image_empty _).symm
  have op := (isOp_map (Γ := Δ) (f := (Vx.plain : _ → SubspaceFlagVertex K N)) (pl ·.1)).comp (oP.comp (isOp_map (f := fun v : SubspaceFlagVertex K N => v.g) fun _ _ => rfl))
  refine ⟨fun _ => ht _, (D.fin.image fun q => q.1.map fun g => Vx.plain (q.2.out⁻¹ * g)).toFinset, fun _ => ⟨op.eqv.ht, Finsupp.ext fun u => by_contra fun k => ?_⟩,
    fun s b => (h ⟨s, b⟩).elim, fun _ s u _ k _ => ?_⟩
  · obtain ⟨m, l⟩ := ht_ne op.len k
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
    simp at m
  rw [op.bd_ht, sub_sub, sub_add_cancel, sub_sub_cancel, ex_apply] at k
  obtain ⟨r, a, b⟩ := ex_ne k
  obtain rfl := (Finsupp.single_apply_ne_zero.1 b).1
  rw [ArtinSoluble.L.Op.FiniteDomination.extend_delta] at a
  obtain ⟨γ, m⟩ := (D.mem o _ (Finsupp.mem_support_iff.2 a)).1
  exact ⟨(γ • o).out⁻¹ * γ, QuotientGroup.eq.1 (by simp [o]), (Set.Finite.mem_toFinset _).2 ⟨_, m, by simp only [List.map_map, comp_def, pl, mul_smul]⟩⟩

end ArtinAllFields.EF.Sh.HomologyFiniteGeneration
