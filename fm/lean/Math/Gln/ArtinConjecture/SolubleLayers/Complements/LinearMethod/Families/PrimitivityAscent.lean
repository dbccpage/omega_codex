import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.PrimitivityAscent
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Comparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ArtinAtP
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [IsIso D.B] {V : Values D.B .one} {T Z 𝓛 : Set (Place p)} [Fact (IsLevel D.K.toSubgroup T)]

namespace PrimUp
section
variable {B : Base p} {K L L₁ : LimitField p} [B.Over K.toSubgroup] [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] [Fact (IsLevel K.toSubgroup T)]
  [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup T)] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]

variable [IsIso B]

theorem spec_Θ₁ {V : Values B .one} (hV : V.Laws) {C C' : Coef p} (le : C ≤ C') {ν : Ch L} (f : IsFix ν) (m : ∀ g, (ν g : ℂ_[p]) ∈ C.Br) (t) :
    (edge B L T).spec (Coef.inclusionUltralimitRing le) (V.Θ₁ L C ν T t) = V.Θ₁ L C' ν T t :=
  Values.IsΘ.spec_eq (hV.hasΘ_lim _ f m) hV (hV.hasΘ_lim _ f fun g => Coef.Br_le_Br_of_le le (m g)) _ ((isLim_triv B L C').forms.dense.mono <| by
    rintro _ rfl
    exact ⟨rfl, AtAux.sub_incl le, ((isLim_triv B L C).field.unique (isLim_triv B L C').field).mono fun m k => ⟨by simp [k], .of_forall fun _ =>
      (ArtinSoluble.C.trivial_euler (isPadicAvatar_triv B L C m) _).2.trans (ArtinSoluble.C.trivial_euler (isPadicAvatar_triv B L C' m) _).2.symm⟩⟩) t

end

variable {L L₁ : LimitField p} [D.B.Over L.toSubgroup] [D.B.Over L₁.toSubgroup] [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup T)]

theorem quad (hV : V.Laws) (C) (h : L ≤ D.K) (le : L₁ ≤ L) (s : D.σ ∈ L) (e : ∀ g ∈ L.toSubgroup, g ∈ L₁.toSubgroup ↔ D.ω g = 1)
    (prim : (∀ b t, (V.Θ₁ L C (Ch.res (br D b) h) T t).Primitive) ∨ ∀ t, (down D.B le (subset_refl T) (.id _) (V.Θ₁ L₁ C 1 T t)).Primitive) (t) :
    Associated (∏ b, V.Θ₁ L C (Ch.res (br D b) h) T t) (down D.B le (subset_refl T) (.id _) (V.Θ₁ L₁ C 1 T t)) := by
  have a (b) : V.IsΘ (isLim_triv D.B L C).forms (1 * Ch.res (br D b) h) T (V.Θ₁ L C (Ch.res (br D b) h) T) := by
    rw [one_mul]; exact hV.hasΘ_lim _ ((isFix_branchCharacter D b).res h) fun _ => Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b _)
  have b := hV.hasΘ_lim (S := T) (isLim_triv D.B L₁ C) .one fun _ => one_mem _
  refine (hV.isU.artin (.id _) subset_rfl le (bc le C) (Bool.injective_iff.2 fun q => ?_) (Eq.symm ?_)
    (fun b => ⟨ContinuousMonoidHom.ext fun g => br_eq_one_of_mem D b (D.mem_Kω.2 ⟨h (le g.2), (e g (le g.2)).1 g.2⟩), fun w n _ k => br_unramifiedOutside D b T w n _ k⟩)
    a b a b prim).associated t
  · have : (1 : ℂ_[p]) = (D.ω D.σ : ℤ) := congrArg (fun χ : Ch L => (χ ⟨_, s⟩).1) q
    norm_num [D.ω_σ] at this
  · refine Subgroup.relIndex_eq_two_iff.2 ⟨_, s, fun g m => ?_⟩
    rw [e g m, e _ (mul_mem m s), map_mul, D.ω_σ]
    rcases Int.units_eq_one_or (D.ω g) with e | e <;> rw [e] <;> decide

theorem of_mu (hV : V.Laws) {C : Coef p} (mu : ∃ ζ : C.WW, IsPrimitiveRoot ζ p) (h : ∀ b t, Through D Z 𝓛 (V.Θ₁ D.K C (Ch.res (br D b) le_rfl) T t)) (b t) :
    Through D Z 𝓛 (down D.B (rotationKernelField_le D) (subset_refl T) (.id _) (V.Θ₁ (RotationKernelField D) C (Ch.res (br D b) (rotationKernelField_le D)) T t)) := by
  have : D.B.Over D.Kω.toSubgroup := D.isOver (D.Kω_le_K.trans D.K_le_kF)
  have := level_up D.Kω_le_K T
  have := level_up D.K1_le_K T
  have hω (t) : Through D Z 𝓛 (down D.B D.Kω_le_K (subset_refl T) (.id _) (V.Θ₁ D.Kω C 1 T t)) := by
    have := quad (T := T) hV C le_rfl D.Kω_le_K D.σK.2 (fun g m => D.mem_Kω.trans (and_iff_right m)) (.inl fun b t => (h b t).primitive) t
    rw [Fintype.prod_bool] at this
    exact ((h true t).mul (h false t)).of_dvd_pow (dvd_pow this.symm.dvd one_ne_zero)
  obtain ⟨η, hη, ker⟩ := LevelDescent₂.exists_char (L := D.Kω) (L₁ := D.K1) (S := T) mu ⟨D.K1_le_Kω, fun g a x b => D.mem_K1.2
    ⟨mul_mem (mul_mem a (D.K1_le_Kω b)) (inv_mem a), by rw [D.rot_conj (D.K_le_F (D.Kω_le_K a)) (D.K1_le_Kω b), (D.mem_K1.1 b).2, mul_zero]⟩⟩
    deg_K1 fun w _ _ m => D.K1_unram w ⟨m.1, D.K_le_F (D.Kω_le_K m.2)⟩
  have x := hV.hasΘ_lim (S := T) (isLim_triv D.B D.Kω C) .one fun _ => one_mem _
  have y := hV.hasΘ_lim (S := T) (isLim_triv D.B D.K1 C) .one fun _ => one_mem _
  have s := LevelDescent₂.artin_p hV.isU subset_rfl D.K1_le_Kω (bc D.K1_le_Kω C) deg_K1 η hη ker x y x y fun t => Edge.primitive_of_map _ _ (hω t).primitive
  have le : D.K1 ≤ RotationKernelField D := fun _ m => ⟨D.K1_le_K m, (D.mem_K1.1 m).2⟩
  have h₁ (t) : Through D Z 𝓛 (down D.B (rotationKernelField_le D) (subset_refl T) (.id _) (down D.B le (subset_refl T) (.id _) (V.Θ₁ D.K1 C 1 T t))) := by
    have := through_prod D.Kω_le_K (hω t) (fun i => Edge.twist_sub_mem _ (η ^ i) (hη i) _) (s.associated t)
    rwa [down_down] at this ⊢
  have q := quad (T := T) hV C (rotationKernelField_le D) le ⟨D.σK.2, D.rot_σ⟩ (fun g m => D.mem_K1.trans ((and_iff_left m.2).trans (D.mem_Kω.trans (and_iff_right m.1))))
    (.inr fun t => Edge.primitive_of_map _ _ (h₁ t).primitive) t
  exact (h₁ t).of_dvd_pow (dvd_pow (map_dvd _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ b)).trans q.dvd)) one_ne_zero)

end PrimUp

theorem through_down_theta_rotationKernelField (hV : V.Laws) (h : ∀ b t, Through D Z 𝓛 (V.Θ₁ D.K ⊥ (br D b) T t)) (C b t) :
    Through D Z 𝓛 (down D.B (rotationKernelField_le D) (subset_refl T) (.id _) (V.Θ₁ (RotationKernelField D) C (Ch.res (br D b) (rotationKernelField_le D)) T t)) := by
  obtain ⟨C', le, mu⟩ := PrimUp.exists_mu C
  rw [← through_spec (Coef.inclusionUltralimitRing le), Edge.spec_map, PrimUp.spec_Θ₁ hV le ((isFix_branchCharacter D b).res (rotationKernelField_le D)) fun _ => Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b _)]
  refine PrimUp.of_mu hV mu (fun b t => ?_) b t
  rw [show Ch.res (br D b) le_rfl = br D b from rfl, ← PrimUp.spec_Θ₁ hV bot_le (isFix_branchCharacter D b) fun _ => Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b _), through_spec]
  exact h b t

end ArtinSoluble.L.Fam
