import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.Main

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem exists_ringAut_hom_restrict_of_stable {R M L G : Type} [CommRing R] [Field M] [Field L] [Algebra R M] [Algebra R L] [Group G]
    (s : G →* RingAut L) (i : M →ₐ[R] L) (h : ∀ (σ : G) (z : M), ∃ z' : M, s σ (i z) = i z') :
    ∃ a : G →* RingAut M, ∀ (σ : G) (z : M), s σ (i z) = i (a σ z) := by
  choose f hf using h
  have inj : Function.Injective i := (i : M →+* L).injective
  have hinv : ∀ (σ : G) (z : M), f σ⁻¹ (f σ z) = z := fun σ z => inj (by
    rw [← hf, ← hf]
    change (s σ⁻¹ * s σ) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl)
  let e : G → RingAut M := fun σ =>
    { toFun := f σ
      invFun := f σ⁻¹
      left_inv := hinv σ
      right_inv := fun z => by
        have := hinv σ⁻¹ z
        rwa [inv_inv] at this
      map_mul' := fun u v => inj (by rw [← hf]; simp only [map_mul, hf])
      map_add' := fun u v => inj (by rw [← hf]; simp only [map_add, hf]) }
  refine ⟨{ toFun := e, map_one' := RingEquiv.ext fun z => inj ?_, map_mul' := fun σ τ => RingEquiv.ext fun z => inj ?_ },
    fun σ z => hf σ z⟩
  · show i (f 1 z) = i z
    rw [← hf, map_one]
    rfl
  · show i (f (σ * τ) z) = i (f σ (f τ z))
    rw [← hf, ← hf, ← hf, map_mul]
    rfl

variable {p : ℕ} [Fact p.Prime]

theorem exists_quotient_action_on_fixedField {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] {π : E →* Γ} (hs : Function.Surjective π)
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {ac : E →* RingAut KK} {M : Type} [Field M] [Algebra (Qb p) M]
    {j : M →ₐ[Qb p] KK} (hFix : Fix (ac.comp π.ker.subtype) j) :
    ∃ a : Γ →* RingAut M, ∀ (e : E) (m : M), ac e (j m) = j (a (π e) m) := by
  have hh : ∀ (e : E) (m : M), ∃ m' : M, ac e (j m) = j m' := fun e m => by
    obtain ⟨m', h⟩ := (hFix (ac e (j m))).1 fun f => by
      show ac (f : E) (ac e (j m)) = ac e (j m)
      have hf : e⁻¹ * (f : E) * e ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 f.2, map_inv]
        group
      have h1 : ac (e⁻¹ * (f : E) * e) (j m) = j m := (hFix (j m)).2 ⟨m, rfl⟩ ⟨_, hf⟩
      have k : ac (f : E) * ac e = ac e * ac (e⁻¹ * (f : E) * e) := by
        rw [← map_mul, ← map_mul]
        congr 1
        group
      change (ac (f : E) * ac e) (j m) = ac e (j m)
      rw [k]
      change ac e (ac (e⁻¹ * (f : E) * e) (j m)) = _
      rw [h1]
    exact ⟨m', h.symm⟩
  obtain ⟨a', ha'⟩ := exists_ringAut_hom_restrict_of_stable ac j hh
  have hk : π.ker ≤ a'.ker := fun f hf => by
    rw [MonoidHom.mem_ker]
    refine RingEquiv.ext fun m => (j : M →+* KK).injective ?_
    show j (a' f m) = j m
    rw [← ha']
    exact (hFix (j m)).2 ⟨m, rfl⟩ ⟨f, hf⟩
  refine ⟨(QuotientGroup.lift π.ker a' hk).comp (QuotientGroup.quotientKerEquivOfSurjective π hs).symm.toMonoidHom,
    fun e m => ?_⟩
  have h2 : (QuotientGroup.quotientKerEquivOfSurjective π hs).symm (π e) = (e : E ⧸ π.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  show ac e (j m) = j (QuotientGroup.lift π.ker a' hk ((QuotientGroup.quotientKerEquivOfSurjective π hs).symm (π e)) m)
  rw [h2, QuotientGroup.lift_mk, ha']

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
