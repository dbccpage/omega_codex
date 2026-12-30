import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Existence
import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Induction

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Clifford

open Matrix Forms

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {N N' : Subgroup X.group} {V : Family p X.group} {θ : ArtinType p X}

theorem exists_coefficient_eq_inflation {f : X.group → PadicAlgCl p} (hf : IsCharacter θ.domain N f)
    (hN : IsOpenIn N X.kernel) (hθ : θ.IsTrivialOn N) :
    ∃ A : OpenRep p θ.base, ∀ e ∈ θ.domain, θ.coefficient f e = inflation A e := by
  have := compactSpace_over X θ.base
  obtain ⟨n, r, h1, hr⟩ := ((hθ.isCharacter.dual.mul hf).eigenspace θ.kernel_le_domain le_rfl hN.isOpen
    (χ := 1) (.const 1) fun e _ u => ⟨(MulAut.conjNormal e).symm u, by simp [mul_assoc], rfl⟩).exists_rep
  refine ⟨⟨n, Profinite.descend (projOver X θ.base) (projOver_surjective _ _) r fun x hx =>
    h1 x ⟨⟨x, congrArg Subtype.val hx⟩, rfl, rfl⟩⟩, fun e he => ?_⟩
  simp only [MonoidHom.one_apply, one_mul] at hr
  rw [inflation_of_mem _ he]
  exact (hr ⟨e, he⟩).trans (congrArg trace (Profinite.descend_apply (projOver X θ.base) _ r _ _).symm)

variable [N.Normal] [N'.Normal] (hV : IsIntegralFamily ρ X V)

include hV

theorem isClassFunction_family (hN : IsOpenIn N X.kernel) : IsClassFunction ⊤ N (V N) := by
  obtain ⟨n, r, h1, hr⟩ := hV.character N hN
  refine ⟨fun h _ e => ?_, fun x hx e => by simp [hr, h1 x hx]⟩
  rw [hr, hr, map_mul, trace_mul_comm, ← map_mul, mul_inv_cancel_left]

theorem coefficient_family_of_le (hN' : IsOpenIn N' X.kernel) (hle : N' ≤ N) (hN : N ≤ X.kernel)
    (hθ : θ.IsTrivialOn N) (e : X.group) : θ.coefficient (V N) e = θ.coefficient (V N') e := by
  have := compactSpace_of_isOpenIn (hN'.mono hle hN)
  have := @Fintype.ofFinite _ (Subgroup.quotient_finite_of_isOpen _ (hN'.of_le hle hN).isOpen)
  let F (x : X.kernel) := θ.character (x * e)⁻¹ * V N' (x * e)
  have hF : IsLocallyConstant F := (θ.isLocallyConstant_character (by fun_prop)).mul
    ((isClassFunction_family hV hN').isLocallyConstant hN' e)
  have key (u : N) (x : X.kernel) :
      θ.character (x * e)⁻¹ * V N' (u * (x * e)) = F (Subgroup.inclusion hN u * x) := by
    rw [← hθ.le_periods hN (inv_mem u.2)]
    simp [F, mul_assoc]
  rw [hV.invariants N' N hN' hle hN, ArtinType.coefficient]
  simp only [eigenspaceTrace, mul_left_comm (θ.character _), mean_const_mul]
  simp only [finsum_eq_sum_of_fintype, MonoidHom.one_apply, one_mul, Finset.mul_sum, key]
  rw [mean_sum fun u _ => by exact hF.comp_continuous (continuous_const_mul _)]
  simp only [mean_comp_mul_left F, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') _

theorem exists_component (θ : ArtinType p X) : ∃ A : OpenRep p θ.base,
    ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → θ.IsTrivialOn N →
      ∀ e ∈ θ.domain, θ.coefficient (V N) e = inflation A e := by
  obtain ⟨M, _, hM, hθ⟩ := θ.exists_isTrivialOn
  obtain ⟨n, r, h1, hr⟩ := hV.character M hM
  obtain ⟨A, hA⟩ := exists_coefficient_eq_inflation (f := V M) ⟨_, _, r, r.continuous,
    fun a _ b _ => map_mul r a b, fun x _ hx => by rw [h1 x hx, map_one], fun e _ => hr e⟩ hM hθ
  refine ⟨A, fun N _ hN hθ' e he => ?_⟩
  rw [← hA e he, coefficient_family_of_le hV (hN.inf hM) inf_le_left hN.le hθ',
    coefficient_family_of_le hV (hN.inf hM) inf_le_right hM.le hθ]

theorem exists_components (hg : 1 ≤ g) (Θ : ArtinSystem p X) :
    ∃ R, HasDimensions Θ R ∧ Agree X V (inducedFamily Θ R) := by
  choose R hR using fun i => exists_component hV (Θ.type i)
  refine ⟨R, fun i hi => ?_, fun N _ hN => funext fun e => ?_⟩
  · obtain ⟨N, _, hN, hθ⟩ := (Θ.type i).exists_isTrivialOn
    rw [← Nat.cast_inj (R := PadicAlgCl p), ← inflation_one, ← hR i N hN hθ 1 (one_mem _),
      ← coefficient_deckCharacter_of_nontrivial Θ hg hN hθ hi (one_mem _)]
    exact mean_congr fun x => by rw [mul_one, eq_deckCharacter_iff.2 (hV.deck N hN x x.2)]
  · refine Θ.eq_of_coefficient_eq hN le_top (isClassFunction_family hV hN)
      (isClassFunction_inducedFamily Θ R hN) (fun i e _ hi he => ?_) trivial
    rw [hR i N hN hi e he, coefficient_inducedFamily Θ R hN hi he]

end MainClauses.AnabelianReciprocity.Tower.Clifford
