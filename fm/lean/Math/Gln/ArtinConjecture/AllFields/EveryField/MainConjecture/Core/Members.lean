import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.CoreDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.MemberSystems
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.MemberTuples
noncomputable section
namespace ArtinAllFields.EF.MC.CoreGluing
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O O' A : Type} [CommRing O] [IsCNL O] [PComplete p O] [Ints p O]
  [CommRing O'] [IsCNL O'] [PComplete p O'] [Ints p O'] [CommRing A] [IsCNL A] [Algebra ℤ_[p] A]

theorem exists_members [Module.Finite ℤ_[p] A] [IsReduced A] (flat : (p : A) ∈ nonZeroDivisors A) (res : ∀ r : A, ∃ a : ℤ, r - a ∈ maximalIdeal A)
    (z : A →+* O) [IsLocalHom z] : ∃ (O₁ R I : Type) (_ : CommRing O₁) (_ : IsCNL O₁) (_ : PComplete p O₁) (_ : Ints p O₁) (_ : CommRing R) (_ : IsCNL R)
    (_ : PComplete p R) (i : O →+* O₁) (j : Blk.Unr p →+* R) (φ : A →+* R) (mem : I → R →+* O₁) (_ : IsLocalHom i) (_ : IsLocalHom φ)
    (_ : ∀ a, IsLocalHom (mem a)), (Ints.e (p := p)).comp i = Ints.e ∧ Members j mem ∧ (∀ 𝔞 𝔟 : Ideal A, 𝔞.map φ ⊓ 𝔟.map φ ≤ (𝔞 ⊓ 𝔟).map φ) ∧
      ∃ a, (mem a).comp φ = i.comp z := by
  obtain ⟨Q, m, sep⟩ := MemberSystems.exists_poly ℤ_[p] A ℚ_[p]
  obtain ⟨O₁, _, c, pc, I, i, li, he, sp⟩ := Ints.exists_splits (p := p) (m.map (z.comp (algebraMap _ A)))
  rw [Polynomial.map_map] at sp
  let := (i.comp (z.comp (algebraMap ℤ_[p] A))).toAlgebra
  have := Ints.isDomain p O₁; have := Ints.charZero p O₁
  have reg {C : Type} [CommRing C] (f : ℤ_[p] →+* C) (h : (p : C) ∈ nonZeroDivisors C) {a} (n : a ≠ 0) : f a ∈ nonZeroDivisors C := by
    rw [PadicInt.unitCoeff_spec n, map_mul, map_pow, map_natCast]
    exact mul_mem ((Units.isUnit _).map f).mem_nonZeroDivisors (pow_mem h _)
  have : Module.IsTorsionFree ℤ_[p] A := ⟨fun a r x y e => (mul_cancel_left_mem_nonZeroDivisors (reg (algebraMap _ A) flat r.ne_zero)).1 (by
    simpa only [Algebra.smul_def] using e)⟩
  have inj := (injective_iff_map_eq_zero (algebraMap ℤ_[p] O₁)).2 fun a => not_imp_not.1 fun n => nonZeroDivisors.ne_zero (reg _ (by simp [NeZero.ne p]) n)
  have := (faithfulSMul_iff_algebraMap_injective ..).2 inj
  have sep := sep O₁ inj sp
  let R := TensorProduct ℤ_[p] O₁ A
  let φ : A →ₐ[ℤ_[p]] R := Algebra.TensorProduct.includeRight
  obtain ⟨μ, e⟩ : ∃ μ : R →ₐ[O₁] O₁, μ.toRingHom.comp φ.toRingHom = i.comp z :=
    ⟨Algebra.TensorProduct.lift (.id _ _) ⟨i.comp z, fun _ => rfl⟩ fun _ _ => .all _ _, RingHom.ext fun a => one_mul (i (z a))⟩
  have := μ.toRingHom.domain_nontrivial
  have : IsLocalRing R := MemberSystems.isLocal (by rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]; exact Ints.p_mem p O₁) res
  have cR : IsCNL R := isCNL_of_finite_of_isLocalRing (algebraMap O₁ R) (RingHom.finite_algebraMap.2 inferInstance)
  exact ⟨O₁, R, R →ₐ[O₁] O₁, _, c, pc, I, _, cR, .of_mem (maximalIdeal R) fun u => Ints.p_mem p O₁ (map_natCast μ p ▸ u.map μ), i, (algebraMap O₁ R).comp Ints.unr,
    φ.toRingHom, AlgHom.toRingHom, li, ⟨fun a u => .of_map (i.comp z) a (e ▸ u.map μ)⟩, fun μ => .of_surjective _ fun c => ⟨_, μ.commutes c⟩, he,
    ⟨inferInstance, fun r h => by_contra fun n => (sep r n).elim fun μ n => n (h μ), fun μ => RingHom.ext fun _ => μ.commutes _⟩, MemberSystems.inf_le, μ, e⟩

variable (i : O →+* O') [IsLocalHom i] (he : (Ints.e (p := p)).comp i = Ints.e)
include he

theorem exists_retract : ∃ s : O' →+ O, s 1 = 1 ∧ ∀ a x, s (i a * x) = a * s x := by
  let := i.toAlgebra
  have := Ints.free he
  let b := Module.Free.chooseBasis O O'
  obtain ⟨k, u⟩ : ∃ k, IsUnit (b.repr 1 k) := by
    by_contra! h
    refine (maximalIdeal O').one_notMem ?_
    rw [← b.linearCombination_repr 1, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right (b k) _ (map_nonunit i _ (h k))
  obtain ⟨c, e⟩ := u.exists_left_inv
  exact ⟨(c • b.coord k).toAddMonoidHom, e, (c • b.coord k).map_smul⟩

theorem isEigen_map {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {𝔤 : Ground B K} {ι : Type} [Fintype ι] [DecidableEq ι] {S₀ : K.Lev}
    {x : MatRep K.G ι O} {θ} (hx : Small S₀ x) (l : 𝔤.X ≤ S₀) (h : 𝔤.IsEigen S₀ x θ) : 𝔤.IsEigen S₀ (x.map i) fun S => measureRingMap i (θ S) := by
  refine ⟨h.pole.imp fun N h S m => MemberSystems.pole_map i (h S m), MemberSystems.norms_map i h.norms, ?_, ?_⟩
  · rw [show 𝔤.chr O' le_rfl = (Units.map i.toMonoidHom).comp (𝔤.chr O le_rfl) by ext; simp [Ground.chr, ← Ints.comp_unr he]]
    exact MemberSystems.values_map i he (Ints.injective he) h.values
  · rw [← Ints.comp_unr he]; exact MemberSystems.selmerMod_map i hx l (Ints.residue_onto he) h.res

end ArtinAllFields.EF.MC.CoreGluing
