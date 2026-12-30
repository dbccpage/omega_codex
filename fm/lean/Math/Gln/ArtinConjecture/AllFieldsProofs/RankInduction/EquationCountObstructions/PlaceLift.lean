import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.AllowedMatrices
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.LocalSecondCohomology

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinAllFieldsProofs.ErasingSubstitution
open scoped ArtinAllFields.Gal.Pres

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {n : ℕ} {R R₀ : Type} [CommRing R] [CommRing R₀]
  {s : Bool} {C : Set ℕ} {T : Prop} {Z : Set ℕ}

omit [Fact p.Prime] in
theorem gmul_central_congr_of_triangular {t : Fin n → R} {g h g' h' : El n R} (a : g.y ∈ tri n R s) (b : h.y ∈ tri n R s) (a' : g'.y ∈ tri n R s)
    (b' : h'.y ∈ tri n R s) (dg : ∀ i, g.y i i = g'.y i i) (dh : ∀ i, h.y i i = h'.y i i) (eg : g.e = g'.e) (eh : h.e = h'.e) :
    (groupLaw₂ t g h).e = (groupLaw₂ t g' h').e := by
  funext j
  simp only [groupLaw₂, defect_tri t a b, defect_tri t a' b', minor_tri t a, minor_tri t b, minor_tri t a', minor_tri t b', dg, dh, eg, eh]

variable (s C T Z) in
def nil (J : Ideal R) : AddSubgroup (El n R) where
  carrier := {z | z ∈ Pres.el J ∧ z.e = 0 ∧ IsAllowedMatrix s C T z.y ∧ er Z z.y = 0}
  zero_mem' := ⟨zero_mem _, rfl, .zero, erase_zero₂⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by simp [a.2.1, b.2.1], a.2.2.1.add b.2.2.1, by simp [erase_add₂, a.2.2.2, b.2.2.2]⟩
  neg_mem' a := ⟨neg_mem a.1, by simp [a.2.1], a.2.2.1.neg, by simp [erase_neg₂, a.2.2.2]⟩

theorem lift_place (L : LocBasis v) (G : Good n C T Z) {π : R →+* R₀} {𝔪 : Ideal R₀} (sm : Pres.Small p π 𝔪) {t : Fin n → R}
    {q : Dec v → El n R} (Hq : Pres.IsHom t (𝔪.comap π) q) (qp : ∀ g, IsAllowedMatrix s C T (q g).y) (qe : ∀ g, er Z (q g).y = (q g).y)
    {x : Dec v → El n R₀} (Hx : Pres.IsHom (π ∘ t) 𝔪 x) (xp : ∀ g, IsAllowedMatrix s C T (x g).y)
    (xe : ∀ g, er Z (x g).y = (q g).y.map π) (xc : ∀ g, (x g).e = π ∘ (q g).e)
    (γ : Dec v → Mat n R) (hγ : ∀ g, (g = L.s ∨ ∃ j, g = L.g j) → ∀ i k, Free s C T Z i k → π (γ g i k) = (x g).y i k) :
    ∃ o : Mat n R, (∀ i k, π (o i k) = 0) ∧ ∀ I : Ideal R, (∀ i k, Free s C T Z i k → o i k ∈ I) →
      ∃ X : Dec v → El n R, IsLocallyConstant X ∧
        (∀ g, IsAllowedMatrix s C T (X g).y ∧ er Z (X g).y = (q g).y ∧ (X g).e = (q g).e ∧ X g - 1 ∈ Pres.el (𝔪.comap π)) ∧
        (∀ g, (g = L.s ∨ ∃ j, g = L.g j) → ∀ i k, Free s C T Z i k → (X g).y i k = γ g i k) ∧
        X 1 - 1 ∈ Pres.el I ∧ ∀ g h, groupLaw₂ t (X g) (X h) - X (g * h) ∈ Pres.el I := by
  classical
  obtain ⟨σ, hσ, σ0⟩ := Pres.exists_sec sm.surj (map_zero π)
  let ℓ (g) : El n R := q g + ⟨xt s C T Z ((x g).y.map σ), 0⟩
  have ℓp (g) : IsAllowedMatrix s C T (ℓ g).y := (qp g).add (pat_xt G)
  have ℓe (g) : er Z (ℓ g).y = (q g).y := by simp [ℓ, erase_add₂, erase_xt_eq_zero G, qe]
  have ℓc (g) : (ℓ g).e = (q g).e := by simp [ℓ]
  have ℓd (g i) : (ℓ g).y i i = (q g).y i i := by rw [← ℓe, erase_apply_diag]
  have q0 (g i k) (h : Free s C T Z i k) : (q g).y i k = 0 := by rw [← qe, erase_apply₂, if_pos h.2.1]
  have ℓx (g) : (ℓ g).map π = x g := by
    refine El.ext ?_ (by rw [xc, ← ℓc]; rfl)
    have e : xt s C T Z ((x g).y - (q g).y.map π) = (x g).y - (q g).y.map π :=
      xt_eq_self_of_erase_eq_zero G ((xp g).sub ((qp g).map π)) (by rw [erase_sub₂, xe, erase_map₂, qe, sub_self])
    have e' : (xt s C T Z ((x g).y.map σ)).map π = xt s C T Z ((x g).y - (q g).y.map π) := by
      rw [xt_map_ringHom]; exact xt_congr_of_free fun i k h => by simp [hσ, q0 g i k h]
    simp only [ℓ, El.map_y, Pres.add_y, Matrix.map_add _ (map_add π), e', e, add_sub_cancel]
  have lc : IsLocallyConstant ℓ := Hq.lc.add (Hx.lc.comp fun z : El n R₀ => (⟨xt s C T Z (z.y.map σ), 0⟩ : El n R))
  have ℓ1 : ℓ 1 = 1 := by
    have : xt s C T Z ((x 1).y.map σ) = 0 := by
      ext i k
      exact Ideal.mem_bot.1 (xt_mem (I := ⊥) (fun i k h => by simp [Hx.one, Matrix.one_apply_ne h.1, σ0]) i k)
    simp only [ℓ, this, Hq.one]; exact add_zero _
  have res (g) : ℓ g - 1 ∈ Pres.el (𝔪.comap π) := (Pres.res_comap π).2 (ℓx g ▸ Hx.res g)
  let M := nil (n := n) s C T Z (RingHom.ker π)
  have : Module (ZMod p) M := AddCommGroup.zmodModule fun z => Subtype.ext (Pres.p_smul sm.mul sm.comap.p_mem z.2.1)
  have dm (g h) : groupLaw₂ t (ℓ g) (ℓ h) - ℓ (g * h) ∈ M := by
    refine ⟨(Pres.sub_ker π).2 (by simp only [map_groupMul, ℓx]; exact (Hx.mul g h).symm), ?_, ((ℓp g).allowed_mul_closed G.odd t (ℓp h)).sub (ℓp _), ?_⟩
    · rw [Pres.sub_e, ℓc, Hq.mul, sub_eq_zero]
      exact gmul_central_congr_of_triangular (ℓp g).tri (ℓp h).tri (qp g).tri (qp h).tri (ℓd g) (ℓd h) (ℓc g) (ℓc h)
    · rw [Pres.sub_y, erase_sub₂, groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular t (ℓp g).tri (ℓp h).tri, erase_mul_of_mem_triangular (ℓp g).tri (ℓp h).tri, ℓe, ℓe, ℓe, Hq.mul, groupMul_y_eq_algebraMul,
        triangularAlgebraMul_eq_mul_of_triangular t (qp g).tri (qp h).tri, sub_self]
  obtain ⟨c, hc⟩ : ∃ c : Dec v → Dec v → M, ∀ g h, ↑(c g h) = groupLaw₂ t (ℓ g) (ℓ h) - ℓ (g * h) := ⟨fun g h => ⟨_, dm g h⟩, fun _ _ => rfl⟩
  have key (g h) (z w : M) : groupLaw₂ t (ℓ g + z) (ℓ h + w) = ℓ (g * h) + ↑(c g h + z + w) := by
    rw [Pres.groupMul_add_add sm.mul (Ideal.ker_le_comap π) (res g) (res h) z.2.1 w.2.1]
    simp only [AddSubgroup.coe_add, hc]; abel
  have clc : IsLocallyConstant (Function.uncurry c) := by
    refine .desc _ Subtype.val ?_ Subtype.val_injective
    simp only [Function.comp_def, Function.uncurry, hc]
    exact ((lc.comp_continuous continuous_fst).comp₂ (lc.comp_continuous continuous_snd) (groupLaw₂ t)).sub (lc.comp_continuous continuous_mul)
  have rel (g h l) : c g h + c (g * h) l = c h l + c g (h * l) := by
    have := groupMul_assoc t (ℓ g + (0 : M)) (ℓ h + (0 : M)) (ℓ l + (0 : M))
    simp only [key, add_zero, mul_assoc, add_right_inj, Subtype.val_inj] at this
    rw [add_comm, this, add_comm]
  obtain ⟨o, ho⟩ := exists_cochain_coboundary_mem_subgroup L clc rel
  refine ⟨o.1.y, o.2.1.1, fun I hI => ?_⟩
  let m (g) : M := if h : g = L.s ∨ ∃ j, g = L.g j then
    ⟨⟨xt s C T Z (γ g - (ℓ g).y), 0⟩, ⟨xt_mem fun i k f => by
      rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, hγ g h i k f, ← ℓx]; simp, fun _ => zero_mem _⟩, rfl, pat_xt G, erase_xt_eq_zero G⟩ else 0
  obtain ⟨u, lu, us, ug, hu⟩ := ho ((Pres.el I).comap M.subtype)
    ⟨by show ∀ i k, o.1.y i k ∈ I; rw [← xt_eq_self_of_erase_eq_zero G o.2.2.2.1 o.2.2.2.2]; exact xt_mem hI,
      fun j => by show o.1.e j ∈ I; rw [o.2.2.1]; exact zero_mem _⟩ m
  refine ⟨fun g => ℓ g + u g, lc.add (lu.comp Subtype.val), fun g => ⟨(ℓp g).add (u g).2.2.2.1, ?_, ?_, ?_⟩, fun g hg i k f => ?_, ?_,
    fun g h => ?_⟩
  · rw [Pres.add_y, erase_add₂, ℓe, (u g).2.2.2.2, add_zero]
  · rw [Pres.add_e, ℓc, (u g).2.2.1, add_zero]
  · rw [add_sub_right_comm]; exact add_mem (res g) (Pres.idealElements_mono (Ideal.ker_le_comap π) (u g).2.1)
  · have : u g = m g := by
      rcases hg with rfl | ⟨j, rfl⟩
      exacts [us, ug j]
    simp only [this, m, dif_pos hg, Pres.add_y, Matrix.add_apply, xt_apply_of_free f, Matrix.sub_apply, add_sub_cancel]
  · have c1 : c 1 1 = 0 := Subtype.ext (by rw [hc, mul_one, ℓ1, groupMul_one, sub_self]; rfl)
    have := hu 1 1
    rw [c1, mul_one, zero_add, add_sub_cancel_right] at this
    simp only [ℓ1, add_sub_cancel_left]; exact this
  · rw [key, add_sub_add_left_eq_sub]; exact hu g h

end ArtinAllFieldsProofs.LocalCocycleObstruction
