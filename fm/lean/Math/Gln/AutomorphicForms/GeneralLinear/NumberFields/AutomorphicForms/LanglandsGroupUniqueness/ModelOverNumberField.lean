import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.FrobeniusCycles
import Gln.GaussianModel.LanglandsGroup.Group.Chebotarev
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.UnitarySpectra

open Filter Topology Matrix Function NumberField IsDedekindDomain
open GaussianFoundations.Motives (GalQ Qbar)
open ModelCorollaries.Statement (Rep)
open GaussianFoundations LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Unique.UniquenessHypothesesOverField

theorem irr {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} (ρ : Rep G d) (h : IrrOn Set.univ ρ) : ModelCorollaries.Statement.IsIrreducible fun g => (ρ g).1 := by
  refine ⟨h.1, fun V hV => ?_⟩
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := V.comap (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
  let T := toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let P := W.starProjection
  have a (g : G) : P * T (ρ g).1 * P = T (ρ g).1 * P := by
    ext1 x
    exact Submodule.starProjection_eq_self_iff.2 (hV g _ (W.starProjection_apply_mem x))
  have s : star P = P := (isSelfAdjoint_starProjection W).star_eq
  obtain ⟨c, hc⟩ := h.2 (T.symm P) fun g _ => EquivLike.injective T (by
    have := congrArg star (a g⁻¹)
    rw [val_inv, ← star_eq_conjTranspose, map_star] at this
    simp only [star_mul, star_star, s, ← mul_assoc] at this
    simp only [map_mul, StarAlgEquiv.apply_symm_apply]
    rw [← this, a])
  have e : P = c • 1 := by rw [← T.apply_symm_apply P, hc]; simp
  by_cases z : c = 0
  · refine .inl (eq_bot_iff.2 fun x hx => ?_)
    have : P (WithLp.toLp 2 x) = WithLp.toLp 2 x := Submodule.starProjection_eq_self_iff.2 hx
    rw [e, z] at this
    simpa using this.symm
  · refine .inr (eq_top_iff.2 fun x _ => ?_)
    have : P (WithLp.toLp 2 x) ∈ W := W.starProjection_apply_mem _
    rw [e] at this
    exact (V.smul_mem_iff z).1 this

theorem real_mem {Z : Flow} {T : Subgroup Z} (o : IsOpen (T : Set Z)) (t : ℝ) : Z.real t ∈ T := by
  have : IsClopen (Z.real ⁻¹' (T : Set Z)) := IsClopen.preimage ⟨T.isClosed_of_isOpen o, o⟩ Z.continuous_real
  have := this.eq_univ ⟨0, by simp⟩
  exact (Set.eq_univ_iff_forall.1 this) t

theorem phase_real (Z : Flow) (t : ℝ) : Z.phase (Z.real t) = 1 := by simp [Flow.phase_apply, Flow.real_neg]
theorem phase_ker {Z : Flow} {z : Z} (h : z ∈ Z.ker) : Z.phase z = z := by simp [Flow.phase_apply, (Z.mem_ker).1 h]

def ph {Z : Flow} {T : Subgroup Z} (o : IsOpen (T : Set Z)) : T →ₜ* ↥(T ⊓ Z.ker) where
  toMonoidHom := (Z.phase.comp T.subtype).codRestrict _ fun u => ⟨T.mul_mem (real_mem o _) u.2, Z.pos_phase _⟩
  continuous_toFun := (Z.continuous_phase.comp continuous_subtype_val).subtype_mk _
theorem restrictPhase_val {Z : Flow} {T : Subgroup Z} (o : IsOpen (T : Set Z)) (u : T) : (ph o u).1 = Z.phase u := rfl
def inc {Z : Flow} (T : Subgroup Z) : ↥(T ⊓ Z.ker) →ₜ* T := ⟨Subgroup.inclusion inf_le_left, continuous_inclusion inf_le_left⟩

theorem FTwin.add {ι G G' : Type} [Group G] [Group G'] {F : ι → G → Prop} {F' : ι → G' → Prop} {f g : G → ℂ} {f' g' : G' → ℂ}
    (a : SameFrobeniusEigenvalues F F' f f') (b : SameFrobeniusEigenvalues F F' g g') : SameFrobeniusEigenvalues F F' (f + g) (f' + g') := by
  filter_upwards [a, b] with v a b u u' h h' k
  simp only [Pi.add_apply, a u u' h h' k, b u u' h h' k]

variable (M M' : Model) {E : Type} [Field E] [NumberField E] (Λ : Labels M.N E) (Λ' : Labels M'.N E)

theorem cheb : Cheb (M.IsFrobeniusPhase Λ) := by
  refine ⟨Λ.eventually_exists.mono fun v ⟨u, h⟩ => ⟨ph Λ.isOpen u, u, h, rfl⟩, fun O o ⟨x, hx⟩ n => ?_⟩
  obtain ⟨O', o', rfl⟩ := isOpen_induced_iff.1 o
  have s := (Maass.Legs.eventually_primesAbove.2 n).and Λ.eventually_prime
  have u : (Λ.group : Set M.Z) ∩ M.Z.phase ⁻¹' O' ∈ 𝓝 x.1 :=
    (Λ.isOpen.inter (o'.preimage M.Z.continuous_phase)).mem_nhds ⟨x.2.1, by rw [Set.mem_preimage, phase_ker x.2.2]; exact hx⟩
  obtain ⟨t, p, ⟨h1, h2⟩, θ, hθ, m, m'⟩ := (dense_frobenius M.N s u).exists
  obtain ⟨𝔭, a, b, w, e, f⟩ := h2 θ hθ
  have : θ ∈ Λ.group := (Λ.group.mul_mem_cancel_right (real_mem Λ.isOpen _)).1 m
  rw [Nat.dvd_one.1 ((b 1).1 (by rwa [pow_one])), pow_one] at e
  refine h1 𝔭 a ⟨ph Λ.isOpen w, ?_, w, f, rfl⟩
  rw [Set.mem_preimage, map_mul, phase_real, mul_one] at m'
  rwa [Set.mem_preimage, restrictPhase_val, e]

theorem twin (c : ModelCorollaries.Statement.Claims E) {d : ℕ} (ρ : Rep ↥(Λ.group ⊓ M.Z.ker) d) (h : IrrOn Set.univ ρ) :
    ∃ f', IsUnitaryRepCharacter f' ∧ SameFrobeniusEigenvalues (M.IsFrobeniusPhase Λ) (M'.IsFrobeniusPhase Λ') (tr ρ) f' := by
  obtain ⟨B, L, -⟩ := (c.group M.L M.Θ M.Z M.N M.equipped M.absolute).2 Λ
  obtain ⟨B', L', -⟩ := (c.group M'.L M'.Θ M'.Z M'.N M'.equipped M'.absolute).2 Λ'
  obtain ⟨e, he⟩ := B d h.1
  obtain ⟨e', he'⟩ := B' d h.1
  let σ : Rep Λ.group d := ρ.comp (ph Λ.isOpen)
  have i : ModelCorollaries.Statement.IsIrreducible fun g => (σ g).1 := ⟨h.1, fun V hV => (irr ρ h).2 V fun g => by
    have : ph Λ.isOpen (inc _ g) = g := Subtype.ext (phase_ker g.2.2)
    rw [← this]; exact hV (inc _ g)⟩
  obtain ⟨q, hq⟩ := e.surjective (Quot.mk _ ⟨σ, i⟩)
  obtain ⟨f, rfl⟩ := q.exists_rep
  obtain ⟨⟨σ', i'⟩, hq'⟩ := (e' (Quot.mk _ f)).exists_rep
  have k := (he f _).1 hq
  have k' := (he' f _).1 hq'.symm
  have n := (L' ⟨d, h.1, f⟩ σ' k' i').1 ((L ⟨d, h.1, f⟩ σ k i).2 fun u t e => by
    have : ph Λ.isOpen u = 1 := Subtype.ext (by rw [restrictPhase_val, e, phase_real]; rfl)
    show ρ (ph Λ.isOpen u) = 1
    rw [this, map_one])
  refine ⟨tr (σ'.comp (inc _)), isCh_tr_rep _, ?_⟩
  filter_upwards [k, k'] with v k k' x x' ⟨u, a, b⟩ ⟨u', a', b'⟩ j
  have e1 : mats ρ x = (σ u).1 := by rw [show x = ph Λ.isOpen u from Subtype.ext b.symm]; rfl
  have e2 : mats (σ'.comp (inc _)) x' = (σ' u').1 := by
    have : u' = ⟨_, real_mem Λ'.isOpen (M'.Z.pos u')⟩ * inc _ x' := Subtype.ext (by
      show _ = _ * x'.1
      rw [← b', Flow.real_mul_phase])
    rw [this, map_mul, n _ _ rfl, one_mul]; rfl
  exact (Forms.trace_pow (mats ρ) x j).trans (Eq.trans (by rw [e1, e2, k.2 u a, k'.2 u' a']) (Forms.trace_pow (mats (σ'.comp (inc _))) x' j).symm)

end GeneralLinearForms.Unique.UniquenessHypothesesOverField

open GeneralLinearForms.Unique UniquenessHypothesesOverField in
theorem GeneralLinearForms.Unique.modelComparisonOverNumberField_of_characters (h1 : St_char) : ModelComparisonOverNumberField := by
  intro M M' E _ _ c Λ Λ'
  refine ⟨cheb M Λ, fun f hf => ?_⟩
  have : CompactSpace ↥(Λ.group ⊓ M.Z.ker) :=
    isCompact_iff_compactSpace.1 (M.Z.isCompact_ker.inter_left (Λ.group.isClosed_of_isOpen Λ.isOpen))
  have := ((h1 ⟨↥(Λ.group ⊓ M.Z.ker)⟩).1 f).1 hf
  clear hf
  induction this using AddSubmonoid.closure_induction with
  | mem f h => obtain ⟨d, ρ, h, rfl⟩ := h; exact twin M M' Λ Λ' c ρ h
  | zero => exact ⟨0, isUnitaryCharacter_zero, .of_forall fun _ _ _ _ _ _ => rfl⟩
  | add f g _ _ a b => obtain ⟨f', a, a'⟩ := a; obtain ⟨g', b, b'⟩ := b; exact ⟨_, a.add b, FTwin.add a' b'⟩
