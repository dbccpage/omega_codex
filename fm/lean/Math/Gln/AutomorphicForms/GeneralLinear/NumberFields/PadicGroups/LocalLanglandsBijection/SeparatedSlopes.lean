import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopesAndTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopeDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants)

namespace SeparatedSlopesInduction
open JacquetInducedEmbedding LanglandsClassification ParameterBijection
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {n m m' i j r : ℕ}
  {h : m + m' = n} {h₁ : i + j = m} {h₂ : j + m' = r} {h₃ : i + r = n}
theorem slopes_summand (H : St_slopes t) {φ ψ : CompletionLanglandsSubgroup t → ℂ} {S S' T} (a : Slopes φ S) (b : Slopes ψ S') (c : Slopes (φ + ψ) T) : Slopes ψ T := by
  obtain ⟨a, -, e, rfl⟩ := a
  obtain ⟨b, -, e', rfl⟩ := b
  obtain ⟨c, s, e'', k⟩ := c
  obtain rfl : a + b = c := H.2 (fun x => (e x).add (e' x)) e'' ((total_add a b).trans k)
  refine ⟨b, fun x m => s (Finsupp.mem_support_iff.2 fun u => Finsupp.mem_support_iff.1 m (ParameterAdditivity.eq_zero (e' x) ?_)), e', rfl⟩
  obtain ⟨⟨d, hd⟩, d', hd'⟩ := And.intro (e x) (e' x)
  have : d + d' = 0 := Nat.cast_eq_zero.1 ((hd.add hd').map_one.symm.trans (congrFun u 1))
  rw [hd'.map_one, Nat.cast_eq_zero]; omega
theorem sqrtDelta_stage {d : GLv v m} {c : GLv v r} {a a' b} (A : Blocks h₁ d a a') (B : Blocks h₂ c a' b) : sqrtDelta d b * sqrtDelta a a' = sqrtDelta a c * sqrtDelta a' b := by
  subst h₁ h₂
  simp only [sqrtDelta_eq, A.det', B.det', LocalBijection.absPow_mul, Nat.cast_add, neg_add, add_div, LocalBijection.absPow_add]
  ring
variable {π : Irr v n} {π₁ : Irr v m} {π₂ : Irr v m'} {τ : Irr v i} {τ' : Irr v j}
variable (h₂ h₃) in
theorem composite (a : π.Embeds h π₁ π₂) (b : π₁.Embeds h₁ τ τ') : ∃ C : π.V →ₗ[ℂ] τ.V ⊗[ℂ] (τ'.V ⊗[ℂ] π₂.V), C ≠ 0 ∧
    ∀ g a c a' b x, Blocks h₃ g a c → Blocks h₂ c a' b → C (π.ρ g x) = sqrtDelta a c • TensorProduct.map (τ.ρ a) (levi τ' π₂ a' b) (C x) := by
  obtain ⟨⟨ℓ, z, J⟩, ℓ₁, z₁, J₁⟩ := And.intro a b
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 z₁
  obtain ⟨y', hy'⟩ := exists_ne (0 : π₂.V)
  obtain ⟨x, hx⟩ := J.surjective z (y ⊗ₜ y')
  refine ⟨(TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ ℓ₁.rTensor _ ∘ₗ ℓ, DFunLike.ne_iff.2 ⟨x, by simpa [hx] using tmul_ne_zero hy hy'⟩, fun g a c a' b x A B => ?_⟩
  obtain ⟨d, D, D'⟩ := A.stage_right h₁ h B
  simp only [LinearMap.comp_apply, J _ _ _ _ D]
  induction ℓ x with
  | add _ _ u u' => simp only [map_add, u, u', smul_add]
  | tmul w w' =>
    simp only [levi_tmul, map_smul, LinearMap.rTensor_tmul, J₁ _ _ _ _ D']
    induction ℓ₁ w with
    | add _ _ u u' => simp only [map_add, u, u', smul_add, TensorProduct.add_tmul]
    | tmul u u' => simp [levi_tmul, ← TensorProduct.smul_tmul', smul_smul, sqrtDelta_stage D' B]
variable (h₂ h₃) in
theorem stage [AdeleTopologyProperties K] {x : ℝ} (a : π.Embeds h π₁ π₂) (b : π₁.HasDatum L h₁ x τ τ') (c : π₂.Above L x) : ∃ σ' : Irr v r, π.HasDatum L h₃ x τ σ' ∧ σ'.Embeds h₂ τ' π₂ := by
  obtain ⟨σ, σ', d⟩ := datum_of_exponent h₃ τ.pos (h₂ ▸ Nat.add_pos_left τ'.pos _)
    ((s_stages L _ _ _ h _ _ _ a).1 _ _ ((s_stages L _ _ _ h₁ _ _ _ b.2.2).1 _ _ ((JacquetExponents.exponent_top τ).2 rfl))) (order_central b.1)
    (slope a (fun k c => (s_langlands L).slope _ _ _ _ _ _ _ _ k c b) c)
  obtain ⟨ℓ, z, J⟩ := d.2.2
  obtain ⟨C, z', hC⟩ := composite h₂ h₃ a b.2.2
  obtain ⟨f, hf⟩ := exists_factor ℓ C (top J (fun _ => π.exists_apply_ne z) d.1 d.2.1 ⟨τ.central_ne_zero _, fun y => ⟨fun u hu => by
    rw [hC _ _ _ _ _ _ (blocks_one_one.2 hu) (blocks_one _), sqrtDelta_unit (by simp) (by simp), levi_one, map_one, TensorProduct.map_one, one_smul]; rfl, by
    rw [dia_eq_blockDiagonal_left h₃ le_rfl, hC _ _ _ _ _ _ (blocks_bd ..) (blocks_one _), smul_smul, half_mul_sqrtDelta L h₃, one_smul, levi_one,
      show τ.ρ (blockScalarDiagonal i L.ϖ) = τ.central L.ϖ • 1 from LinearMap.ext (τ.scalarMatrix_action_eq_central_smul _), TensorProduct.map_smul_left, TensorProduct.map_one]; rfl⟩⟩ (order_central b.1))
  have k a c a' b (B : Blocks h₂ c a' b) y y' : f (σ.ρ a y ⊗ₜ σ'.ρ c y') = TensorProduct.map (τ.ρ a) (levi τ' π₂ a' b) (f (y ⊗ₜ y')) := by
    obtain ⟨w, hw⟩ := J.surjective z (y ⊗ₜ y')
    refine smul_right_injective _ (sqrtDelta_ne_zero a c) ?_
    simp only
    rw [← map_smul, ← levi_tmul, ← hw, ← J _ _ _ _ (blocks_bd ..), hf, hf, hC _ _ _ _ _ _ (blocks_bd ..) B]
  obtain ⟨y, y', hy⟩ := exists_tmul_ne (f := f) fun i => z' (LinearMap.ext fun y => by simp [← hf, i])
  obtain ⟨l, hl⟩ := exists_contractLeft hy
  obtain ⟨l', hl'⟩ := exists_contractRight hy
  refine ⟨σ', d.congr (.refl _) (Irr.iso_of_ne_zero (f := contractRight l' ∘ₗ f ∘ₗ (TensorProduct.mk ℂ _ _).flip y') (fun a w => ?_) (DFunLike.ne_iff.2 ⟨y, hl'⟩)) (.refl _),
    contractLeft l ∘ₗ f ∘ₗ TensorProduct.mk ℂ _ _ y, DFunLike.ne_iff.2 ⟨y', hl⟩, fun c a' b w B => ?_⟩
  · have := congrArg (contractRight l') (k a 1 1 1 (blocks_one _) w y')
    rwa [contractRight_map, map_one, levi_one] at this
  · have := congrArg (contractLeft l) (k 1 c a' b B y w)
    rwa [contractLeft_map, map_one, map_one] at this
end SeparatedSlopesInduction
open SeparatedSlopesInduction ParameterBijection

theorem s_separated {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : Built L R par) : St_separated par := by
  intro n m
  beta_reduce
  have S := s_slopes H.place
  have add {n m m' h x} {π : Irr v n} {τ : Irr v m} {τ' : Irr v m'} (d : π.HasDatum L h x τ τ') : par π = par τ + par τ' :=
    (hpar.bijection.langlands h π τ τ' x ((hpar.slopes _ τ x).1.1 d.1) ((hpar.slopes _ τ' x).2.1 d.2.1)).1 d.2.2
  have above {m m' x y} {τ : Irr v m} {τ' : Irr v m'} (a : τ.Pure L y) (b : Slopes (par τ) (Set.Iic x)) (c : Slopes (par τ') (Set.Ioi x)) : τ'.Above L y :=
    (hpar.slopes _ τ' y).2.2 (slopes_mono c (Set.Ioi_subset_Ioi ((slopes_mem S ((hpar.slopes _ τ y).1.1 a) fun z =>
      Nat.cast_ne_zero.2 τ.pos.ne' ((ParameterSlopeDecomposition.param_one (hpar.bijection.parameter τ)).symm.trans (congrFun z 1))).1 b)))
  induction m using Nat.strong_induction_on generalizing n with | _ m ih =>
  intro m' h π π₁ π₂ x e a b
  obtain ⟨y, c | ⟨i, j, h₁, τ, τ', d⟩⟩ := (s_langlands L).datum m π₁
  · exact add ⟨c, above c a b, e⟩
  · have u := (hpar.slopes _ τ y).1.1 d.1
    have u' := (hpar.slopes _ τ' y).2.1 d.2.1
    rw [add d] at a ⊢
    obtain ⟨σ', f, g⟩ := stage (r := j + m') rfl (by omega) e d (above d.1 (slopes_summand S u' u (add_comm (par τ) _ ▸ a)) b)
    rw [add f, ih j (h₁ ▸ Nat.lt_add_of_pos_left τ.pos) _ _ _ _ _ _ x g (slopes_summand S u u' a) b, add_assoc]

end GeneralLinearForms.LocalBijection
