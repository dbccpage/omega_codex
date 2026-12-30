import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Galois
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Completion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} (S : LocalData K)
  {σ τ : ℂ_[p] ≃+* ℂ_[p]} (hσ : FixesResidues K σ)

def galTilt : S.tilt →* S.tilt where
  toFun x := ⟨fun n => σ (x.1 n), fun n => ⟨(hσ.1 _).trans_le (x.2 n).1, by rw [← map_pow, (x.2 n).2]⟩⟩
  map_one' := Subtype.ext (funext fun _ => map_one σ)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul σ _ _)

@[simp] theorem galTilt_apply (x : S.tilt) (n : ℕ) : (S.galTilt hσ x).1 n = σ (x.1 n) := rfl

def galAlg : S.Alg →ₐ[K] S.Alg := S.lift (S.teich.comp (S.galTilt hσ))

@[simp] theorem galAlg_teich (x : S.tilt) : S.galAlg hσ (S.teich x) = S.teich (S.galTilt hσ x) :=
  S.lift_teich _ x

@[elab_as_elim] theorem span_induction {P : S.B → Prop} (b : S.B) (closed : IsClosed {b | P b})
    (teich : ∀ x, P (S.of (S.teich x))) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : K) a, P a → P (c • a)) : P b :=
  S.denseRange_of.induction_on b closed fun d => S.alg_induction (P := fun d => P (S.of d)) d teich
    (fun a b => by rw [map_add]; exact add _ _) fun c a => by rw [map_smul]; exact smul _ _

variable {S} {d : S.Alg}

theorem Integral.galAlg (hd : S.Integral d) : S.Integral (S.galAlg hσ d) := hd.map _

variable [Normal ℚ_[p] K]

theorem Integral.ghost_galAlg (hd : S.Integral d) (n : ℕ) :
    ‖S.ghost n (S.galAlg hσ d) - σ (S.ghost n d)‖ ≤ ‖S.π‖ := by
  induction hd with
  | teich x => simp [ghost_teich]
  | @const c hc =>
    rw [AlgHom.commutes, AlgHom.commutes, norm_sub_rev]
    exact S.norm_le ⟨σ c - c, sub_mem (Galois.map_mem hσ.1 c.2) c.2⟩ (hσ.2 c ⟨c.2, hc⟩)
  | add _ _ ha hb => simpa only [map_add, add_sub_add_comm] using norm_add_le_of ha hb
  | mul ha hb iha ihb =>
    refine (congrArg norm ?_).trans_le (norm_add_le_of
      (norm_mul_le_of iha ((hb.galAlg hσ).norm_ghost_le n))
      (norm_mul_le_of ihb ((hσ.1 _).trans_le (ha.norm_ghost_le n))))
    simp only [map_mul]
    ring

theorem galAlg_mem (hd : d ∈ S.inf) : S.galAlg hσ d ∈ S.inf := by
  refine (Subring.closure_le (t := S.inf.comap (S.galAlg hσ).toRingHom)).2 (fun a ha => ?_) hd
  have : S.Vanishes (S.galAlg hσ (S.π • a)) :=
    ⟨ha.1.galAlg hσ, fun n => norm_le_of_sub (ha.1.ghost_galAlg hσ n) ((hσ.1 _).trans_le (ha.2 n))⟩
  rw [map_smul] at this
  exact show S.galAlg hσ a ∈ S.inf from Subring.subset_closure this

theorem norm_galAlg_le (d : S.Alg) : ‖S.galAlg hσ d‖ ≤ ‖d‖ := le_gauss fun r h => by
  induction h with
  | add _ _ ha hb => rw [map_add]; exact norm_add_le_of ha hb
  | term c x ha h =>
    rw [map_smul, map_mul, galAlg_teich]
    exact (Bounded.term c _ (galAlg_mem hσ ha) (by rwa [galTilt_apply, hσ.1])).norm_le

variable (S)

theorem exists_gal (σ : ℂ_[p] ≃+* ℂ_[p]) : ∃ G : S.B →ₐ[K] S.B,
    (∀ (hσ : FixesResidues K σ) d, G (S.of d) = S.of (S.galAlg hσ d)) ∧ Continuous G ∧
      ∀ b, ‖G b‖ ≤ ‖b‖ := by
  by_cases hσ : FixesResidues K σ
  · exact (S.exists_extension (S.of.comp (S.galAlg hσ)) fun d =>
      (S.norm_of _).trans_le (norm_galAlg_le hσ d)).imp fun G h => ⟨fun _ => h.1, h.2⟩
  · exact ⟨.id _ _, fun h => (hσ h).elim, continuous_id, fun _ => le_rfl⟩

def gal (σ : ℂ_[p] ≃+* ℂ_[p]) : S.B →ₐ[K] S.B := (S.exists_gal σ).choose

theorem gal_of (d : S.Alg) : S.gal σ (S.of d) = S.of (S.galAlg hσ d) :=
  (S.exists_gal σ).choose_spec.1 hσ d

theorem continuous_gal (σ : ℂ_[p] ≃+* ℂ_[p]) : Continuous (S.gal σ) := (S.exists_gal σ).choose_spec.2.1

theorem norm_gal (b : S.B) : ‖S.gal σ b‖ ≤ ‖b‖ := (S.exists_gal σ).choose_spec.2.2 b

theorem gal_one (b : S.B) : S.gal 1 b = b := by
  induction b using S.span_induction with
  | closed => exact isClosed_eq (S.continuous_gal 1) continuous_id
  | teich x => rw [S.gal_of .one, galAlg_teich]; rfl
  | add a b ha hb => rw [map_add, ha, hb]
  | smul c a ha => rw [map_smul, ha]

include hσ in
theorem gal_mul (hτ : FixesResidues K τ) (b : S.B) : S.gal (σ * τ) b = S.gal σ (S.gal τ b) := by
  induction b using S.span_induction with
  | closed => exact isClosed_eq (S.continuous_gal _) ((S.continuous_gal σ).comp (S.continuous_gal τ))
  | teich x => simp only [S.gal_of (hσ.mul hτ), S.gal_of hσ, S.gal_of hτ, galAlg_teich]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]

theorem θ_gal (hσ : Fixes K σ) (b : S.B) : S.θ (S.gal σ b) = σ (S.θ b) := by
  induction b using S.span_induction with
  | closed =>
    exact isClosed_eq (S.continuous_θ.comp (S.continuous_gal σ))
      ((Galois.continuous hσ.1).comp S.continuous_θ)
  | teich x => simp [S.gal_of hσ.fixesResidues]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha =>
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes, ha, IntermediateField.algebraMap_apply,
      hσ.2 c c.2]

include hσ in
theorem gal_mem {a : S.B} (ha : a ∈ S.A) :
    S.gal σ a ∈ S.A ∧ ‖S.θ (S.gal σ a) - σ (S.θ a)‖ ≤ ‖S.π‖ := by
  refine closure_induction ha ((S.isClosed_A.preimage (S.continuous_gal σ)).inter (isClosed_le
    ((S.continuous_θ.comp (S.continuous_gal σ)).sub ((Galois.continuous hσ.1).comp S.continuous_θ)).norm
    continuous_const)) fun d hd => ?_
  rw [S.gal_of hσ, θ_of, θ_of]
  exact ⟨(hd.galAlg hσ).mem, hd.ghost_galAlg hσ 1⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData
