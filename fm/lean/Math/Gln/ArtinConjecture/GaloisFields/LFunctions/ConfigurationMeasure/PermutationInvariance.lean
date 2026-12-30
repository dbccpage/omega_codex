import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BlockLabelling
import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.ChangeOfVariables
import Gln.ArtinConjecture.GaloisFields.LFunctions.RegularSingularParts.FourProducts
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Perm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {M : Set B.Form} {r n m : ℕ}
  {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ} {s : Finset (Fin r)}
  {g : Fin m → Option (Fin r)}

theorem groupShift_comp_perm (σ : Equiv.Perm (Fin m)) (θ : s → ℝ) :
    alv W i s (g ∘ σ) θ = fun a => alv W i s g θ (σ a) := rfl

theorem groupShift_re_nonneg (hι : 0 ≤ W.ι i) (θ : s → ℝ) (a : Fin m) : 0 ≤ (alv W i s g θ a).re := by
  unfold alv
  split
  · simp
  · split
    · simp; linarith
    · simp

theorem rng_meas (κ : Kind B) : MeasurableSet (rng W c i κ) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact measurableSet_Icc
  · exact (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet

theorem psi_perm (σ : Equiv.Perm (Fin m)) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ)
    (hs : ∀ a b, pfG W (if g a = g b then 0 else α a + α b) (ξ a) (ξ b) =
      pfG W (if g b = g a then 0 else α b + α a) (ξ b) (ξ a)) :
    Psi W c i a₀ med lg s (g ∘ σ) (fun a => ξ (σ a)) (fun a => α (σ a)) =
      Psi W c i a₀ med lg s g ξ α := by
  unfold Psi
  simp only [Function.comp_apply]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_
  rotate_left
  · exact Equiv.prod_comp σ (fun a => src W a₀ (α a) (ξ a))
  · exact Finset.prod_congr rfl fun l _ => Equiv.sum_comp σ (fun a => if l ∈ s then
      (if g a = some l then pr (lg l) (chG W (ξ a)) else 0) else pr (lg l) (sh (chG W (ξ a)) (α a)))
  · exact Finset.prod_congr rfl fun k _ => Equiv.sum_comp σ (fun a => pr (med k) (sh (chG W (ξ a)) (α a)))
  · exact Equiv.prod_comp σ (fun a => wt W c i (ξ a))
  · exact congrArg (fun x => W.placewiseMean i 1 (a₀ + x)) (Equiv.sum_comp σ (fun a => sh (chG W (ξ a)) (α a)))
  · exact congrArg (fun f => ∫ o, f o ∂W.μΩ i) (funext fun o =>
      Equiv.prod_comp σ (fun a => W.Γs i (α a) (kindPointMembers (ξ a)) o))
  rw [← ArtinGaloisProofs.MatchingCount.prod_lt σ.symm σ.symm.injective
    (fun a b => pfG W (if g a = g b then 0 else α a + α b) (ξ a) (ξ b)) hs]
  refine (Finset.prod_congr rfl fun a _ => ?_).trans (Equiv.prod_comp σ
    (fun a => ∏ b, if σ.symm a < σ.symm b then pfG W (if g a = g b then 0 else α a + α b) (ξ a) (ξ b) else 1))
  refine (Finset.prod_congr rfl fun b _ => ?_).trans (Equiv.prod_comp σ
    (fun b => if σ.symm (σ a) < σ.symm b then pfG W (if g (σ a) = g b then 0 else α (σ a) + α b) (ξ (σ a)) (ξ b) else 1))
  simp only [Equiv.symm_apply_apply]

theorem generalPairFactor_ite_comm (hS : ArtinGalois.A6.Symm) (hx : W.Ax c) (h2 : 2 ≤ W.𝓛 i) (hι : 5 * W.ι i ≤ c.ϑ) {ξ ξ₁ : KindPoint B}
    (h : OnC W c i M ξ) (h' : OnC W c i M ξ₁) (θ : s → ℝ) (a b : Fin m) :
    pfG W (if g a = g b then 0 else alv W i s g θ a + alv W i s g θ b) ξ ξ₁ =
      pfG W (if g b = g a then 0 else alv W i s g θ b + alv W i s g θ a) ξ₁ ξ := by
  have hι0 : 0 ≤ W.ι i := by unfold TowerWithFamilies.ι; positivity
  rw [show (if g b = g a then 0 else alv W i s g θ b + alv W i s g θ a) =
    (if g a = g b then 0 else alv W i s g θ a + alv W i s g θ b) from
      if_congr eq_comm rfl (add_comm _ _)]
  refine (ArtinGaloisProofs.RegularSingularParts.generalPairFactor_comm_of_onContour hS hx h2 hι h h' ?_).symm
  split
  · simp
  · exact (add_nonneg (groupShift_re_nonneg hι0 θ a) (groupShift_re_nonneg hι0 θ b)).trans_eq (Complex.add_re _ _).symm

theorem onC (κ : Kind B) (t : ℝ) (hκ : IsAdmissibleKind W c i M κ) (ht : t ∈ rng W c i κ) :
    OnC W c i M (pt W i M κ t) := ⟨hκ, t, ht, rfl⟩

theorem int_perm (hS : ArtinGalois.A6.Symm) (hx : W.Ax c) (h2 : 2 ≤ W.𝓛 i) (hι : 5 * W.ι i ≤ c.ϑ)
    (σ : Equiv.Perm (Fin m)) (θ : s → ℝ) (κ : Fin m → Kind B) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a)) :
    (∫ t in Set.univ.pi fun a => rng W c i (κ (σ a)), Psi W c i a₀ med lg s (g ∘ σ)
        (fun a => pt W i M (κ (σ a)) (t a)) (alv W i s (g ∘ σ) θ)) =
      ∫ t in Set.univ.pi fun a => rng W c i (κ a), Psi W c i a₀ med lg s g
        (fun a => pt W i M (κ a) (t a)) (alv W i s g θ) := by
  conv_rhs => rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ).setIntegral_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ).measurableEmbedding]
  have happ : ∀ (t : Fin m → ℝ) a, MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ t (σ a) = t a :=
    fun t a => MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => ℝ) σ t a
  have hset : MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ ⁻¹' (Set.univ.pi fun a => rng W c i (κ a)) =
      Set.univ.pi fun a => rng W c i (κ (σ a)) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h a => by simpa [happ] using h (σ a),
      fun h j => by obtain ⟨a, rfl⟩ := σ.surjective j; simpa [happ] using h a⟩
  rw [hset]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun a => rng_meas _) fun t ht => ?_
  have hon : ∀ a, OnC W c i M (pt W i M (κ a) (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ t a)) := by
    intro j
    obtain ⟨a, rfl⟩ := σ.surjective j
    rw [happ]
    exact onC _ _ (hκ _) (ht a (Set.mem_univ a))
  refine Eq.trans ?_ (psi_perm σ _ _ fun a b => generalPairFactor_ite_comm hS hx h2 hι (hon a) (hon b) θ a b)
  simp only [happ, groupShift_comp_perm]

end ArtinGaloisProofs.A6Perm

open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGaloisProofs.A6Perm in
theorem ArtinGalois.GroupPermutationAssembly.perm_holds : ArtinGalois.GroupPermutationAssembly.Perm := by
  unfold ArtinGalois.GroupPermutationAssembly.Perm
  intro hT _ _ c
  refine ⟨0, fun e₁ _ => ⟨0, fun e₂ _ => ⟨0, fun B W _ hx nB => ?_⟩⟩⟩
  refine ⟨1, max (Real.exp 2) (Real.exp (5 / c.ϑ)), one_pos, fun i hi M _ a₀ n r med lg _ s m g σ _ => ?_⟩
  simp only [max_le_iff] at hi
  have hS : ArtinGalois.A6.Symm := hT.2.2.2.2.1
  have hTi : 0 < W.T i := lt_of_lt_of_le two_pos (hx.T1 i)
  have h2 : 2 ≤ W.𝓛 i := (Real.le_log_iff_exp_le hTi).2 hi.1
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hι : 5 * W.ι i ≤ c.ϑ := by
    have h5 : 5 / c.ϑ ≤ W.𝓛 i := (Real.le_log_iff_exp_le hTi).2 hi.2
    have := (div_le_iff₀ hϑ).1 h5
    unfold TowerWithFamilies.ι
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  unfold ArtinGalois.ExpansionCollapseAssembly.U
  refine congrArg (fun x : ℂ => _ * x) (integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_))
  refine congrArg (fun x : ℂ => _ * x) ?_
  conv_lhs => rw [← finsum_comp_equiv (σ.symm.arrowCongr (Equiv.refl (Kind B)))]
  refine finsum_congr fun κ => ?_
  have hrk : ∑ a, kindRank (κ (σ a)) = ∑ a, kindRank (κ a) := Equiv.sum_comp σ (fun a => kindRank (κ a))
  refine finsum_congr_Prop ?_ fun h => ?_
  · simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_def, Equiv.symm_symm, id, hrk]
    exact propext (and_congr_left' (Equiv.forall_congr_right (q := fun a => IsAdmissibleKind W c i M (κ a)) σ))
  · exact int_perm hS hx h2 hι σ θ κ h.1
