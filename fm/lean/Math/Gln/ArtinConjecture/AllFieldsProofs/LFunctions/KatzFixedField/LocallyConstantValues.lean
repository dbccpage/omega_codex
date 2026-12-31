import Mathlib.Topology.Category.Profinite.Nobeling.Induction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.ConstantSequences
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.FixedFieldMeasureExistence

open ArtinSoluble ArtinSoluble.Z Filter Ultra Topology Iwasawa
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {W G : Type} [CommRing W] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {B : Base p} {L : LimitField p} {π : ℕ → Form} {S : Set (Place p)} {star : Bool}

def coset (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup) : LocallyConstant G ℤ :=
  ⟨fun g => if (g : G ⧸ U.toSubgroup) = c then 1 else 0,
    (isLocallyConstant_mk U).comp fun d => if d = c then (1 : ℤ) else 0⟩

theorem isLimFn_mul {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} (hη : UnrOut S η) {γ : L.toSubgroup →ₜ* G} (hγ : UnrOut S γ)
    (ψ : LocallyConstant G ℤ) : IsLimFn S fun g => ofZp p ((η g : ℤ_[p]) * (ψ (γ g) : ℤ)) := by
  have := hη.isLimFn_padicInt_char.mul (hγ.isLimFn.comp
    (continuous_of_discreteTopology (f := fun z : ℤ => (z : Ultra ℂ_[p]))|>.comp ψ.continuous))
  simpa using this

theorem exists_isMeas_of_range {x : W →+* Ultra ℂ_[p]} (s : ArtinAllFieldsLemmas.TrivialRankOneSequence.RankOneKatzSequence B L π S)
    {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} (hη : UnrOut S η) {γ : L.toSubgroup →ₜ* G} (hγ : UnrOut S γ)
    (k : ∀ ψ : LocallyConstant G ℤ, ∃ a, x a = B.lim star π S fun g => ofZp p ((η g : ℤ_[p]) * (ψ (γ g) : ℤ))) :
    ∃ θ : Iwasawa W G, B.IsMeas star π S x (fun g => ofZp p (η g)) γ θ := by
  have : Module.Free ℤ (LocallyConstant G ℤ) := LocallyConstant.freeOfProfinite (Profinite.of G)
  let lim : LocallyConstant G ℤ →+ Ultra ℂ_[p] :=
    AddMonoidHom.mk' (fun ψ => B.lim star π S fun g => ofZp p ((η g : ℤ_[p]) * (ψ (γ g) : ℤ))) fun a b => by
      show _ = _
      rw [← s.add (isLimFn_mul hη hγ a) (isLimFn_mul hη hγ b)]
      exact congrArg _ (funext fun g => by simp [mul_add])
  let b := Module.Free.chooseBasis ℤ (LocallyConstant G ℤ)
  choose w hw using fun i => k (b i)
  let l : LocallyConstant G ℤ →ₗ[ℤ] W := b.constr ℤ w
  have hl : ∀ ψ, x (l ψ) = lim ψ := by
    have : x.toAddMonoidHom.toIntLinearMap.comp l = lim.toIntLinearMap :=
      b.ext fun i => by simp [l, hw, lim]
    exact fun ψ => LinearMap.congr_fun this ψ
  let _ (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := .ofFinite _
  refine ⟨mk (fun U => ∑ c, MonoidAlgebra.single c (l (coset U c))) fun U V le => ?_,
    (s.isMeas_iff_coeff hη.isLimFn_padicInt_char hγ).2 fun U c => ?_⟩
  · let t := QuotientGroup.map U.toSubgroup V.toSubgroup (.id G) le
    have e : ∀ c r, transition W le (MonoidAlgebra.single c r) = MonoidAlgebra.single (t c) r := by
      rintro ⟨g⟩ r; exact transition_single W le g r
    ext d
    suffices ∑ c, (if t c = d then l (coset U c) else 0) = l (coset V d) by
      simpa [e, Finsupp.single_apply] using this
    rw [← Finset.sum_filter, ← map_sum]
    refine congrArg l (LocallyConstant.ext fun g => ?_)
    show ((LocallyConstant.coeFnₗ ℤ) _) g = _
    rw [map_sum]
    simp [coset, show ∀ g : G, t g = g from fun _ => rfl]
  · simp only [proj_mk, MonoidAlgebra.coeff_sum]
    refine Eq.trans ?_ ((hl (coset U c)).trans ?_)
    · simp [Finsupp.single_apply]
    · show B.lim star π S _ = _
      refine congrArg _ (funext fun g => ?_)
      by_cases h : (γ g : G ⧸ U.toSubgroup) = c <;> simp [coset, h]

end ArtinAllFieldsLemmas.FixedFieldMeasureExistence
