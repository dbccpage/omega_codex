import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ContinuousAction.PureTensors
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Filter Topology
open scoped TensorProduct
namespace ArtinGaloisProofs.ContinuousActionOnCompletion
noncomputable section

theorem dense_gen {S : Type} [CommRing S] (x : S) (k : ℕ) (y : AdicCompletion (Ideal.span {x}) S) :
    ∃ s : S, y - algebraMap S _ s ∈ Ideal.span {algebraMap S (AdicCompletion (Ideal.span {x}) S) x} ^ k := by
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {x}) S k y)
  have h1 : y - AdicCompletion.of _ _ s ∈
      (Ideal.span {x} ^ k • ⊤ : Submodule S (AdicCompletion (Ideal.span {x}) S)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, ← hs, Submodule.mkQ_apply, sub_self]
  have hle : Ideal.span {x} ≤
      (Ideal.span {algebraMap S (AdicCompletion (Ideal.span {x}) S) x}).comap (algebraMap S _) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span rfl
  refine ⟨s, ?_⟩
  change y - AdicCompletion.of _ _ s ∈ _
  refine Submodule.smul_induction_on
    (p := fun d => d ∈ Ideal.span {algebraMap S (AdicCompletion (Ideal.span {x}) S) x} ^ k) h1
    (fun a ha n _ => ?_) (fun u v hu hv => add_mem hu hv)
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (((Ideal.pow_right_mono hle k).trans (Ideal.le_comap_pow _ k)) ha)

variable {p : ℕ} [Fact p.Prime] (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

theorem ofRH_XQ_eq_XQR : toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) (AnnulusTensorVariable p R) = AnnulusBaseChangeX p R := by
  rw [AnnulusBaseChangeX, ιQ_eq, AnnulusTensorVariable, baseChangeInclusion_apply_eq_tmul_one]

theorem of_mem (k : ℕ) {x : AnnulusTensor p R} (hx : x ∈ Ideal.span {AnnulusTensorVariable p R} ^ k) :
    toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) x ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k := by
  have h : Ideal.span {AnnulusTensorVariable p R} ≤ (Ideal.span {AnnulusBaseChangeX p R}).comap (toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R})) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ofRH_XQ_eq_XQR]
    exact Ideal.subset_span rfl
  exact ((Ideal.pow_right_mono h k).trans (Ideal.le_comap_pow _ k)) hx

theorem act_mem (g : Γ p) (k : ℕ) {d : AnnulusBaseChange p R} (hd : d ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k) :
    annulusBaseChangeAction p R g d ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k := by
  have h : Ideal.span {AnnulusBaseChangeX p R} ≤ (Ideal.span {AnnulusBaseChangeX p R}).comap (annulusBaseChangeAction p R g) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, annulusBaseChangeAction_annulusBaseChangeX]
    exact Ideal.subset_span rfl
  exact ((Ideal.pow_right_mono h k).trans (Ideal.le_comap_pow _ k)) hd

variable {R} in
theorem tens_good (hX : PolynomialVariableImage p R ∣ (p : R)) (k : ℕ) (x : AnnulusTensor p R) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ U,
      annulusTensorAction p R h x - x ∈ Ideal.span {AnnulusTensorVariable p R} ^ k := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun h _ => by simp⟩
  | tmul r q =>
    obtain ⟨U, hU, h1⟩ := good_all hX k q
    refine ⟨U, hU, fun h hh => ?_⟩
    have e : annulusTensorAction p R h (r ⊗ₜ q) - r ⊗ₜ q = (r ⊗ₜ (1 : Q p)) * jq R (annulusGaloisAction p h q - q) := by
      rw [annulusTensorAction_tmul, jq_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.tmul_sub]
    rw [e]
    exact Ideal.mul_mem_left _ _ (h1 h hh)
  | add a b ha hb =>
    obtain ⟨U, hU, h1⟩ := ha
    obtain ⟨V, hV, h2⟩ := hb
    refine ⟨U ⊓ V, by rw [Subgroup.coe_inf]; exact hU.inter hV, fun h hh => ?_⟩
    have e : annulusTensorAction p R h (a + b) - (a + b) = (annulusTensorAction p R h a - a) + (annulusTensorAction p R h b - b) := by
      rw [map_add]; abel
    rw [e]
    exact add_mem (h1 h (Subgroup.mem_inf.1 hh).1) (h2 h (Subgroup.mem_inf.1 hh).2)

variable {R} in
theorem qr_good (hX : PolynomialVariableImage p R ∣ (p : R)) (k : ℕ) (y : AnnulusBaseChange p R) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ U,
      annulusBaseChangeAction p R h y - y ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k := by
  obtain ⟨x, hd0⟩ := dense_gen (AnnulusTensorVariable p R) k y
  have hd : y - toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) x ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k := by
    rw [← ofRH_XQ_eq_XQR]; exact hd0
  obtain ⟨U, hU, h2⟩ := tens_good hX k x
  refine ⟨U, hU, fun h hh => ?_⟩
  have e : annulusBaseChangeAction p R h y - y = toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) (annulusTensorAction p R h x - x) +
      (annulusBaseChangeAction p R h (y - toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) x) - (y - toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) x)) := by
    rw [map_sub, map_sub, annulusBaseChangeAction_of]; ring
  rw [e]
  exact add_mem (of_mem R k (h2 h hh)) (sub_mem (act_mem R h k hd) hd)

variable {R} in
theorem act_cont (hX : PolynomialVariableImage p R ∣ (p : R)) (y : AnnulusBaseChange p R) (k : ℕ) (g₀ : Γ p) :
    ∀ᶠ g in 𝓝 g₀, annulusBaseChangeAction p R g y - annulusBaseChangeAction p R g₀ y ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k := by
  obtain ⟨U, hU, h1⟩ := qr_good hX k y
  have hT : Tendsto (fun g => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have := (continuous_const_mul g₀⁻¹).tendsto g₀
    rwa [inv_mul_cancel] at this
  filter_upwards [hT (hU.mem_nhds U.one_mem)] with g hg
  have e : annulusBaseChangeAction p R g y - annulusBaseChangeAction p R g₀ y = annulusBaseChangeAction p R g₀ (annulusBaseChangeAction p R (g₀⁻¹ * g) y - y) := by
    rw [map_sub, ← annulusBaseChangeAction_mul, mul_inv_cancel_left]
  rw [e]
  exact act_mem R g₀ k (h1 _ hg)

end
end ArtinGaloisProofs.ContinuousActionOnCompletion
