import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.DerivationExtension

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} {D D' : X.Q → Matrix n n (PS p σ)}
variable (X) in
def continuousFunSubmodule : Submodule ℂ_[p] X.F where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := Continuous.add
  smul_mem' c _ h := h.const_smul c
variable (ρ) in
def derivationsAlongRep₂ : Submodule (PS p σ) (X.Q → Matrix n n (PS p σ)) where
  carrier := {D | IsFamilyDerivation ρ D}
  zero_mem' := ⟨(evM X σ n (continuousFunSubmodule X)).zero_mem, by simp⟩
  add_mem' a b := ⟨(evM X σ n (continuousFunSubmodule X)).add_mem a.1 b.1, fun x y => by simp only [Pi.add_apply, a.2, b.2]; noncomm_ring⟩
  smul_mem' c _ a := ⟨(evM X σ n (continuousFunSubmodule X)).smul_mem c a.1, fun x y => by simp [a.2]⟩
theorem isFamilyDerivation_commutator (f : IsIntegralFamily₂ ρ) (Z) : IsFamilyDerivation ρ fun q => Z * ρ q - ρ q * Z := by
  have m : ⇑ρ ∈ evM X σ n (continuousFunSubmodule X) := fun k l I => (f k l I).1
  have := (evM X σ n (continuousFunSubmodule X)).sub_mem (ev_m_mul m Z 1) (ev_m_mul m 1 Z)
  simp only [mul_one, one_mul] at this
  exact ⟨this, fun x y => by simp only [map_mul]; noncomm_ring⟩
theorem rep_mul_rep_inv_eq_one (q) : ρ q * ρ q⁻¹ = 1 ∧ ρ q⁻¹ * ρ q = 1 := by simp [← map_mul]
theorem familyDerivation_eq_zero_iff_of_mul_eq_one (d : IsFamilyDerivation ρ D) {x y} (e : x * y = 1) : D x = 0 ↔ D y = 0 := by
  have := d.2 x y
  rw [e, derivation_map_one d] at this
  exact ⟨fun h => ((Group.isUnit x).map ρ).mul_right_eq_zero.1 (by simpa [h] using this.symm), fun h => ((Group.isUnit y).map ρ).mul_left_eq_zero.1 (by simpa [h] using this.symm)⟩
theorem Ry_of_Ry_conj {g y} (h : HasIndependentPowers (ρ (g⁻¹ * y * g))) : HasIndependentPowers (ρ y) := .of_comp (LinearMap.mulLeftRight _ (ρ g⁻¹, ρ g)) (by
  refine (congrArg (LinearIndependent (PS p σ) ·) (funext fun m => ?_)).mpr h
  simp only [Function.comp, LinearMap.mulLeftRight_apply, ← map_pow, ← map_mul]
  exact congrArg ρ (by simpa using (conj_pow (a := g⁻¹) (b := y)).symm))
variable (M : MarkedLineFrame X)
theorem Fa_comp_frameMap (f : IsIntegralFamily₂ ρ) : IsIntegralFamily₂ (ρ.comp M.f) := fun k l I => ⟨(f k l I).1.comp M.con.2.1, fun _ => (f k l I).2 _⟩
theorem De_comp_frameMap (d : IsFamilyDerivation ρ D) : IsFamilyDerivation (ρ.comp M.f) (D ∘ M.f) := ⟨fun k l I => (d.1 k l I).comp M.con.2.1, fun x y => by simp [d.2]⟩
theorem frame_map_base_generator (c) : M.f (M.B.z (M.e' c)) = M.z (.inl c) := (M.gen.1 c).1
theorem x_some_eq_conj_z (c) : M.x (some c) = (M.z (.inr c))⁻¹ * M.z (.inl c) * M.z (.inr c) := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← frame_map_base_generator, ← (M.gen.1 c).2.1]; exact (M.gen.1 c).2.2 _
theorem loop_none_eq_frame_map : M.x none = M.f (M.v none (.ofAdd 1)) := DFunLike.congr_fun M.gen.2.2 _
theorem x_none_mul_prod_z_eq_one : M.x none * (List.ofFn fun c => M.z (.inl c)).prod = 1 := by
  have := congrArg M.f M.gen.2.1
  rwa [map_mul, map_one M.f, map_list_prod, List.map_ofFn, ← loop_none_eq_frame_map, show M.f ∘ M.B.z ∘ M.e' = _ from funext (frame_map_base_generator M)] at this
theorem familyDerivation_loop_eq_zero_iff_lie (d : IsFamilyDerivation ρ D) {c ζ} (h : D (M.z (.inr c)) = ζ * ρ (M.z (.inr c))) : D (M.x (some c)) = 0 ↔ D (M.z (.inl c)) = ⁅ζ, ρ (M.z (.inl c))⁆ := by
  have e : M.z (.inr c) * M.x (some c) = M.z (.inl c) * M.z (.inr c) := by rw [x_some_eq_conj_z]; group
  have := congrArg D e
  have u := (Group.isUnit (M.z (.inr c))).map ρ
  rw [d.2, d.2, h, mul_assoc, ← map_mul, e, map_mul, ← eq_sub_iff_add_eq'] at this
  rw [← u.mul_right_eq_zero, this, ← sub_eq_zero (b := ⁅_, _⁆), ← u.mul_left_eq_zero (a := _ - ⁅_, _⁆), Ring.lie_def]
  exact Eq.congr_left (by noncomm_ring)
theorem Dz_of_De_of_x_some_eq_zero (d : IsFamilyDerivation ρ D) (h : ∀ c, D (M.x (some c)) = 0) : M.MovesFramesBy ρ (fun c => D (M.z (.inr c)) * ρ (M.z (.inr c))⁻¹) D := ⟨d, fun c =>
  have e := by rw [mul_assoc, (rep_mul_rep_inv_eq_one _).2, mul_one]
  ⟨e, (familyDerivation_loop_eq_zero_iff_lie M d e).1 (h c)⟩⟩
theorem x_some_eq_zero_of_Dz {ζ} (d : M.MovesFramesBy ρ ζ D) (c) : D (M.x (some c)) = 0 := (familyDerivation_loop_eq_zero_iff_lie M d.1 (d.2 c).1).2 (d.2 c).2
variable (ρ) in
def frameMotionDerivationPairs : Submodule (PS p σ) ((Fin M.k → Matrix n n (PS p σ)) × (X.Q → Matrix n n (PS p σ))) where
  carrier := {x | M.MovesFramesBy ρ x.1 x.2}
  zero_mem' := ⟨(derivationsAlongRep₂ ρ).zero_mem, by simp⟩
  add_mem' a b := ⟨(derivationsAlongRep₂ ρ).add_mem a.1 b.1, fun c => by simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, a.2, b.2, add_mul, add_lie, and_self]⟩
  smul_mem' r _ a := ⟨(derivationsAlongRep₂ ρ).smul_mem r a.1, fun c => by simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, a.2, smul_mul_assoc, Ring.lie_def, mul_smul_comm, smul_sub, and_self]⟩
variable [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ)
include f
theorem De_ext_of_eq_on_generators (d : IsFamilyDerivation ρ D) (d' : IsFamilyDerivation ρ D') (h : ∀ i, D (X.z i) = D' (X.z i)) : D = D' := (derivation_with_given_values p X σ n ρ f _).unique ⟨d, funext h⟩ ⟨d', rfl⟩
theorem existsUnique_familyDerivation (ζ) : ∃! D, M.MovesFramesBy ρ ζ D := by
  refine (existsUnique_congr fun D => and_congr_right fun _ => ?_).1 (derivation_with_given_values p X σ n ρ f (Sum.elim (fun c => ⁅ζ c, ρ (M.z (.inl c))⁆) (fun c => ζ c * ρ (M.z (.inr c))) ∘ M.e.symm))
  rw [Equiv.eq_comp_symm, funext_iff, Sum.forall, forall_and, and_comm]; rfl
theorem De_apply_f_eq_of_eq_on_inl (d : IsFamilyDerivation ρ D) (d' : IsFamilyDerivation ρ D') (h : ∀ c, D (M.z (.inl c)) = D' (M.z (.inl c))) (y) : D (M.f y) = D' (M.f y) :=
  congrFun (De_ext_of_eq_on_generators (Fa_comp_frameMap M f) (De_comp_frameMap M d) (De_comp_frameMap M d') (M.e'.surjective.forall.2 fun c => by simpa only [Function.comp, frame_map_base_generator] using h c)) y
theorem derivation_inner_iff_commute {ζ} (d : M.MovesFramesBy ρ ζ D) (Z) : (∀ y, D (M.f y) = Z * ρ (M.f y) - ρ (M.f y) * Z) ↔ ∀ c, Commute (ζ c - Z) (ρ (M.z (.inl c))) := by
  refine .trans ⟨fun h c => frame_map_base_generator M c ▸ h _, De_apply_f_eq_of_eq_on_inl M f d.1 (isFamilyDerivation_commutator f Z)⟩ (forall_congr' fun c => ?_)
  rw [(d.2 c).2, Ring.lie_def, Commute, SemiconjBy, sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]
theorem eq_scalar_of_commute_generators (s : HasScalarCommutant₃ (ρ.comp M.f)) (Z) (h : ∀ c, Z * ρ (M.z (.inl c)) = ρ (M.z (.inl c)) * Z) : ∃ s, Z = scalar n s :=
  s Z fun y => sub_eq_zero.1 (De_apply_f_eq_of_eq_on_inl M f (isFamilyDerivation_commutator f Z) (derivationsAlongRep₂ ρ).zero_mem (fun c => sub_eq_zero.2 (h c)) y)
end ProPGrothendieck.SurfaceGroupOuterActions.K
