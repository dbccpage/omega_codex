import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Corollary
import Gln.GaussianModel.LanglandsGroup.Group.Morphisms
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

open Filter Function Matrix
open GaussianFoundations.Motives (GalQ)
open GaussianFoundations.Lie (IsLie)

noncomputable section
namespace GeneralLinearForms.Unique

def ph (Z : GaussianFoundations.Flow) : Z →ₜ* Z.ker := ⟨Z.phase.codRestrict Z.ker Z.pos_phase, Z.continuous_phase.subtype_mk _⟩
theorem proj_apply_of_mem_ker (Z : GaussianFoundations.Flow) (x : Z.ker) : ph Z x = x := Subtype.ext (by
  show Z.phase x = x
  rw [Z.phase_apply, show Z.pos x = 0 from x.2]; simp)

theorem lifts_ker (Z : GaussianFoundations.Flow) (h : Lifts Z) : Lifts Z.ker := fun H d f o => by
  let r : pre (ph Z) H →ₜ* H := ⟨((ph Z).toMonoidHom.comp (Subgroup.subtype _)).codRestrict H fun x => x.2, ((ph Z).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let i : H →ₜ* pre (ph Z) H := ⟨(Z.ker.subtype.comp H.subtype).codRestrict _ fun x => show ph Z x.1 ∈ H from (proj_apply_of_mem_ker Z x.1).symm ▸ x.2,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ρ, e⟩ := h (pre (ph Z) H) d (f.comp r) (o.preimage (ph Z).continuous)
  exact ⟨ρ.comp i, fun x => (e (i x)).trans (congrArg f (Subtype.ext (proj_apply_of_mem_ker Z x.1)))⟩

theorem same_of (M M' : Model) (N : Subgroup M.Z.ker) (N' : Subgroup M'.Z.ker) [N.Normal] [N'.Normal] (b : N = ⊥) (b' : N' = ⊥) (e : M.Z.ker ⧸ N ≃ₜ* M'.Z.ker ⧸ N')
    (k : Keeps (down M.Fr N) (down M'.Fr N') (e · = ·)) : LanglandsGroupTheory.SameGroup M.Θ M'.Θ := by
  let s : M'.Z.ker ⧸ N' →ₜ* M'.Z := desc N' (incl _) (b' ▸ bot_le)
  have s0 (x) : M'.Z.pos (s x) = 0 := by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x; exact x.2
  let a : M.Z →ₜ* M'.Z := s.comp ((e : _ →ₜ* _).comp ((proj N).comp (ph M.Z)))
  have ha (z) : a z = s (e (QuotientGroup.mk (ph M.Z z))) := rfl
  let f : M.Z →ₜ* M'.Z := ⟨.mk' (fun z => M'.Z.real (M.Z.pos z) * a z) fun z z' => by
    rw [M.Z.pos_mul, M'.Z.real_add, map_mul, mul_assoc, mul_assoc, ← mul_assoc (a z), ← M'.Z.real_comm _ (a z), mul_assoc], by
      show Continuous fun z => M'.Z.real (M.Z.pos z) * a z
      fun_prop⟩
  have hf (z) : f z = M'.Z.real (M.Z.pos z) * a z := rfl
  have p (z) : M'.Z.pos (f z) = M.Z.pos z := by rw [hf, M'.Z.pos_mul, ha, s0]; simp
  refine LanglandsGroupTheory.SameGroup.of_bijective (f := f) M.absolute M'.absolute ⟨p, fun {H} _ _ _ π n => ?_⟩ ⟨(injective_iff_map_eq_one f).2 fun z h => ?_, fun z => ?_⟩
  · have : IsLie H := ⟨n⟩
    filter_upwards [k H (π.comp s)] with v h z' z u' u
    obtain ⟨y, hy⟩ := h (QuotientGroup.mk (ph _ z)) (QuotientGroup.mk (ph _ z')) _ ⟨_, ⟨z, u, rfl⟩, rfl⟩ ⟨_, ⟨z', u', rfl⟩, rfl⟩ rfl
    refine ⟨s y, ?_⟩
    have : π (a z) = π (s y * M'.Z.phase z' * (s y)⁻¹) := hy.trans (congrArg π (by rw [map_mul, map_mul, map_inv]; rfl))
    rw [hf, map_mul, this, ← map_mul, u.pos, ← u'.pos, ← mul_assoc, ← mul_assoc, M'.Z.real_comm, mul_assoc (s y), M'.Z.real_mul_phase]
  · have z0 : M.Z.pos z = 0 := by rw [← p, h, M'.Z.pos_one]
    rw [hf, z0, M'.Z.real_zero, one_mul, ha] at h
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e (QuotientGroup.mk (ph M.Z z)))
    rw [← hx] at h
    rw [show x = 1 from Subtype.ext h, QuotientGroup.mk_one, eq_comm, map_eq_one_iff _ e.injective, QuotientGroup.eq_one_iff, b, Subgroup.mem_bot] at hx
    exact congrArg Subtype.val ((proj_apply_of_mem_ker M.Z ⟨z, z0⟩).symm.trans hx)
  · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e.symm (QuotientGroup.mk (ph _ z)))
    have r (t) : ph M.Z (M.Z.real t) = 1 := Subtype.ext (by show M.Z.phase _ = 1; simp [M.Z.phase_apply, M.Z.real_neg])
    refine ⟨M.Z.real (M'.Z.pos z) * x, ?_⟩
    rw [hf, ha, map_mul, r, one_mul, proj_apply_of_mem_ker, hx, e.apply_symm_apply, M.Z.pos_mul, show M.Z.pos x = 0 from x.2, M.Z.pos_real, add_zero]
    exact M'.Z.real_mul_phase z

theorem isogeny_of (j : JoinUnique) (h8 : St_kummer) (h9 : St_generic) (h43 : ModelComparisonOverRationals) (h62 : St_lifts) (h63 : St_isog) (h70 : St_feed) : JoinIsogeny := fun c M M' => by
  have one γ γ' (g : M.IsGal γ) (g' : M'.IsGal γ') : Isogenous M.Fr M'.Fr γ γ' :=
    h63 _ ⟨M.Z.ker⟩ ⟨M'.Z.ker⟩ ⟨GalQ⟩ _ _ γ γ' (h9 ⟨GalQ⟩ h8) ⟨(h43 M M').2.1 (c ℚ), (h43 M' M).2.1 (c ℚ)⟩ ((j M M').2.2 (c ℚ) γ γ' g g') (h70 c M).1 (h70 c M).2
  refine ⟨one, fun l => h62 ⟨M.Z.ker⟩ (lifts_ker _ l), fun b => ?_⟩
  obtain ⟨γ, g⟩ := (j M M).1
  obtain ⟨γ', g'⟩ := (j M' M').1
  obtain ⟨i, _, _, e, a, -⟩ := one γ γ' g g'
  exact same_of M M' _ _ b (i.1 b) e a.2

end GeneralLinearForms.Unique
