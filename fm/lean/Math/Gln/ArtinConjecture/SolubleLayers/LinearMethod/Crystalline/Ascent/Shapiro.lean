import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.RegularConditions
open Matrix Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R V : Type} [NormedCommRing R] [AddCommGroup V] [Module C V] {S' : Site p C A ν} {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X}

def inc : X'.K.toSubgroup →* X.K.toSubgroup := Subgroup.inclusion E.le
def sg : X.K.toSubgroup := X.dec S.v E.σ

theorem inc_inj : Injective (inc E) := Subgroup.inclusion_injective _
@[simp] theorem ω_inc (g) : E.ω (inc E g) = 1 := (E.ker _).2 g.2
theorem exists_inc {g} (h : E.ω g = 1) : ∃ g', inc E g' = g := ⟨⟨g, (E.ker g).1 h⟩, rfl⟩

def cj (a : X.K.toSubgroup) : X'.K.toSubgroup →* X'.K.toSubgroup :=
  (X.K.toSubgroup.subtype.comp ((MulAut.conj a).toMonoidHom.comp (inc E))).codRestrict _ fun g => (E.ker _).1 (by simp)

theorem inc_cj_eq_mul_mul_inv (a g) : inc E (cj E a g) = a * inc E g * a⁻¹ := rfl

theorem twr_comp_eq_pull : twr X' X'.ι (χ.comp E.φ) = (twr X X.ι χ).pull (inc E) := MonoidHom.ext fun g =>
  congrArg₂ (fun a M => (χ a : C) • M) (E.φ_tor g) (E.ρ_eq g)

theorem twistedRep_comp_eq_pull : twr X' X'.ι₀ (χ.comp E.φ) = (twr X X.ι₀ χ).pull (inc E) := MonoidHom.ext fun g => by
  rw [← twistedRep_map_reduction, twr_comp_eq_pull]; exact twistedRep_map_reduction X _

theorem ω_pow (k : ℕ) (g) : (E.ω ^ k) g ^ p = 1 := by rw [ContinuousMonoidHom.pow_apply, pow_right_comm, E.pow, one_pow]

theorem reducedRepTwist_pow_apply (k : ℕ) (g) : reducedRepTwist X χ (E.ω ^ k) g = (E.ω g : C) ^ k • twr X X.ι₀ χ g := by simp

theorem primitive : IsPrimitiveRoot (E.ω (sg E) : C) p := IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (E.pow _) E.ω_σ))

theorem exists_fourier : ∃ N : Fin p → Fin p → C, ∀ v : Fin p → V, (∀ k, ∑ j : Fin p, N k j • ∑ i : Fin p, (E.ω (sg E ^ j.1) : C) ^ i.1 • v i = v k) ∧
    ∀ j : Fin p, ∑ k : Fin p, (E.ω (sg E ^ j.1) : C) ^ k.1 • ∑ i, N k i • v i = v j := by
  let M := vandermonde fun j : Fin p => (E.ω (sg E ^ j.1) : C)
  have u : IsUnit M.det := (det_vandermonde_ne_zero_iff.2 fun i j e => Fin.ext ((primitive E).pow_inj i.2 j.2 (by simpa using e))).isUnit
  exact ⟨(M⁻¹ :), fun v => ⟨congrFun ((matVec_mul M⁻¹ M v).symm.trans (by rw [nonsing_inv_mul _ u, matVec_one])),
    congrFun ((matVec_mul M M⁻¹ v).symm.trans (by rw [mul_nonsing_inv _ u, matVec_one]))⟩⟩

theorem fourier (P : Submodule C V) (v : Fin p → V) (h : ∀ j : Fin p, ∑ i : Fin p, (E.ω (sg E ^ j.1) : C) ^ i.1 • v i ∈ P) (k) : v k ∈ P := by
  obtain ⟨N, e⟩ := exists_fourier (V := V) E
  rw [← (e v).1]; exact sum_mem fun j _ => P.smul_mem _ (h j)

def tr (W : MatRep X.K.toSubgroup ν R) (a : X.K.toSubgroup) : Module.End R (X'.K.toSubgroup → ν → R) :=
  .pi fun g => (W a⁻¹).mulVecLin ∘ₗ .proj (cj E a g)

theorem tr_apply (W : MatRep X.K.toSubgroup ν R) (a k g) : tr E W a k g = W a⁻¹ *ᵥ k (cj E a g) := rfl

theorem tr_sum {h : Fin p → _} (c : ∀ i, h i ∈ Coc (reducedRepTwist X χ (E.ω ^ i.1))) (a) :
    tr E (twr X X.ι₀ χ) a (∑ i, h i ∘ inc E) - ∑ i : Fin p, (E.ω a : C) ^ i.1 • h i ∘ inc E ∈ Cob ((twr X X.ι₀ χ).pull (inc E)) := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ⟨-(twr X X.ι₀ χ a⁻¹ *ᵥ h i a), fun g => ?_⟩
  simp only [Pi.sub_apply, tr_apply, Function.comp, inc_cj_eq_mul_mul_inv, cocycle_apply_conj₃ (c i), reducedRepTwist_pow_apply]
  simp [mulVec_sub, mulVec_neg, smul_mulVec, mulVec_smul, ← mul_assoc]; abel

theorem exists_sum {k} (c : k ∈ Blk.cocycles ((twr X X.ι₀ χ).pull (inc E))) :
    ∃ h : Fin p → _, (∀ i, h i ∈ Blk.cocycles (reducedRepTwist X χ (E.ω ^ i.1))) ∧ k = ∑ i, h i ∘ inc E := by
  have cw : Continuous (twr X X.ι₀ χ) := ((continuous_twistedRep X χ).matrix_map (S.continuous_linear (IsJet.r (C := C)).toLinearMap)).congr (twistedRep_map_reduction X)
  unfold reducedRepTwist
  generalize twr X X.ι₀ χ = W at c cw ⊢
  obtain ⟨F, cF, F1, mul⟩ : ∃ F : X.K.toSubgroup → ν → C, Continuous F ∧ F 1 = 0 ∧ ∀ x g, F (x * inc E g) = F x + W x *ᵥ k g := by
    let s := invFun E.ω ∘ E.ω
    have cs : Continuous s := ((locallyConstant E.pow).comp _).continuous
    let r (x) : X'.K.toSubgroup := ⟨_, (E.ker ((s x)⁻¹ * x)).1 (by simp [s, apply_invFun_apply])⟩
    refine ⟨fun x => W (s x) *ᵥ k (r x) - W (s 1) *ᵥ k (r 1), ((cw.comp cs).matrix_mulVec
      (c.1.comp ((cs.inv.mul continuous_id).subtype_val.subtype_mk _))).sub continuous_const, sub_self _, fun x g => ?_⟩
    have e : s (x * inc E g) = s x := by simp [s]
    have i (x : _) : inc E (r x) = (s x)⁻¹ * x := rfl
    have : r (x * inc E g) = r x * g := inc_inj E (by rw [map_mul, i, i, e, mul_assoc])
    simp [e, this, c.2, i, mulVec_add, ← mul_assoc]; abel
  obtain ⟨N, hN⟩ := exists_fourier (V := ν → C) E
  obtain ⟨h, ch, eq⟩ : ∃ h : Fin p → X.K.toSubgroup → ν → C, (∀ i, Continuous (h i)) ∧
      ∀ x g, ∑ i : Fin p, (E.ω x : C) ^ i.1 • h i g = F x⁻¹ - W g *ᵥ F (x * g)⁻¹ := by
    refine ⟨fun i g => ∑ j : Fin p, N i j • (F (sg E ^ j.1)⁻¹ - W g *ᵥ F (sg E ^ j.1 * g)⁻¹), fun i => by fun_prop, fun x g => ?_⟩
    obtain ⟨j, lt, e⟩ := (primitive E).eq_pow_of_pow_eq_one (ξ := (E.ω x : C)) (congrArg Units.val (E.pow x))
    have e : E.ω (sg E ^ j) = E.ω x := Units.ext (by simpa using e)
    obtain ⟨y, hy⟩ := exists_inc E (g := x * (sg E ^ j)⁻¹) (by simp [← e])
    rw [← e]
    refine ((hN _).2 ⟨j, lt⟩).trans ?_
    simp only [_root_.mul_inv_rev, ← inv_mul_eq_of_eq_mul hy, ← mul_assoc, mul]
    simp [mulVec_add, ← mul_assoc]
  refine ⟨h, fun i => ⟨ch i, fun a b => sub_eq_zero.1 (fourier E ⊥ (fun i => h i (a * b) - (h i a + W.twist (E.ω ^ i.1 :) a *ᵥ h i b))
    (fun j => ?_) i)⟩, funext fun g => ?_⟩
  · generalize sg E ^ j.1 = x
    have (i : Fin p) : (E.ω x : C) ^ i.1 • (W.twist (E.ω ^ i.1 :) a *ᵥ h i b) = W a *ᵥ ((E.ω (x * a) : C) ^ i.1 • h i b) := by
      simp [mulVec_smul, smul_mulVec, mul_pow, smul_smul]
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, this, ← mulVec_sum, eq]
    simp [mulVec_sub, mul_assoc]
  have := mul (inc E g)⁻¹ g
  rw [inv_mul_cancel, F1] at this
  simpa [F1, eq_neg_of_add_eq_zero_left this.symm, mulVec_neg] using (eq 1 (inc E g)).symm

theorem cls_of_res (cl : χ ∈ S.clean) {i : ℕ} {h z} (c : h ∈ Coc (reducedRepTwist X χ (E.ω ^ i))) (m : z ∈ normalisedSemilocalCocycles X (reducedRepTwist X χ (E.ω ^ i)))
    (e : ∀ u, (fun g : {g // E.ω (X.dec u g) = 1} => h (X.dec u g) - cpt u z g) ∈ Cob fun g : {g // E.ω (X.dec u g) = 1} => twr X X.ι₀ χ (X.dec u g)) :
    (h, z) ∈ Cls X (reducedRepTwist X χ (E.ω ^ i)) := fun u => (e u).imp fun t e g => by
  let W := (reducedRepTwist X χ (E.ω ^ i)).pull (X.dec u).toMonoidHom
  let d := h ∘ X.dec u - (cpt u z + fun g => W g *ᵥ t - t)
  have cd : d ∈ Coc W := sub_mem (fun a b => (congrArg h (map_mul _ a b)).trans (c _ _)) (add_mem (m u).1.2 (cob_le ⟨t, fun _ => rfl⟩))
  have o (g) (o : E.ω (X.dec u g) = 1) : d g = 0 := by simpa [d, W, o, sub_eq_iff_eq_add'] using e ⟨g, o⟩
  refine sub_eq_zero.1 (base_fix X cl (ω_pow E i) (u := u) (t := d g) ?_)
  have := cd g (g⁻¹ * (S.base u ^ p * g))
  rwa [mul_inv_cancel_left, cd, o (_ ^ p) (by simp [E.pow]), o (_ * _) (by simp [E.pow]), mulVec_zero, add_zero, zero_add] at this

variable {E} {x : Fin p → S.Pos A} {x' : S'.Pos A} (sp : E.IsSplit χ x x')
include sp

theorem span_le_normalisedSemilocalCocycles_pow (i) : Submodule.span C (.range (S.vec₀ (x i))) ≤ normalisedSemilocalCocycles X (reducedRepTwist X χ (E.ω ^ i.1)) :=
  span_le_normalisedSemilocalCocycles fun l => by simpa using sp.mem i l

theorem cls_sum (cl : χ ∈ S.clean) {y : Fin p → S.Slot → S'.V C} (r : ∀ i l, E.Res X.ι₀ χ i.1 (S.vec₀ (x i) l) (y i l)) (c : Fin p × S.Slot → C)
    {h : Fin p → _} (ch : ∀ i, h i ∈ Coc (reducedRepTwist X χ (E.ω ^ i.1))) (m : (∑ i, h i ∘ inc E, ∑ i, c i • y i.1 i.2) ∈ Cls X' ((twr X X.ι₀ χ).pull (inc E))) (i) :
    (h i, ∑ l, c (i, l) • S.vec₀ (x i) l) ∈ Cls X (reducedRepTwist X χ (E.ω ^ i.1)) := by
  refine cls_of_res E cl (ch i) (span_le_normalisedSemilocalCocycles_pow sp i ((Submodule.mem_span_range_iff_exists_fun C).2 ⟨_, rfl⟩)) fun u => ?_
  revert i
  refine fourier E _ _ fun j => ?_
  obtain ⟨u', a, pl, e⟩ : ∃ (u' : _) (a : X.K.toSubgroup), a.1 • X.place u = X'.place u' ∧ E.ω (sg E ^ j.1) = E.ω a := by
    obtain ⟨u', g, m, e⟩ := X'.reps.surj ((sg E ^ j.1).1 • X.place u) (Place.smul_mem_pPlaces.2 (X.reps.mem u))
    exact ⟨u', (inc E ⟨g, m⟩)⁻¹ * sg E ^ j.1, (mul_smul _ _ _).trans (inv_smul_eq_iff.2 e.symm), by simp⟩
  rw [e]
  choose t r using fun i l => r i l u u' a pl
  obtain ⟨t₁, e₁⟩ := m u'
  obtain ⟨t₂, e₂⟩ := tr_sum E ch a
  refine ⟨twr X X.ι₀ χ a⁻¹ *ᵥ (∑ i, c i • t i.1 i.2 + t₁) - t₂, fun ⟨g, o⟩ => ?_⟩
  obtain ⟨s, hs⟩ := exists_inc E o
  obtain ⟨g', hg⟩ := (X'.dec_range u' (cj E a s)).1 (pl ▸ Place.conj_mem_D_smul.2 ((X.dec_range u (inc E s)).2 ⟨g, hs.symm⟩))
  have r (i l) : cpt u' (y i l) g' = (E.ω a : C) ^ i.1 • twr X X.ι₀ χ a *ᵥ cpt u (S.vec₀ (x i) l) g +
    (twr X X.ι₀ χ (a * X.dec u g * a⁻¹) *ᵥ t i l - t i l) := r i l g g' (by rw [hg, ← hs]; rfl)
  have e₁ := e₁ g'
  have e₂ := e₂ s
  dsimp only at e₁ ⊢
  rw [Pi.sub_apply, tr_apply, ← hg, e₁] at e₂
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, r, hg, MatRep.pull_apply, inc_cj_eq_mul_mul_inv, Function.comp, hs, map_mul, mulVec_add, mulVec_sub,
    mulVec_sum, mulVec_smul, mulVec_mulVec, ← mul_assoc, inv_mul, one_mul, one_mulVec, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.smul_sum, smul_comm ((E.ω a : C) ^ _) (c _)] at e₂ ⊢
  linear_combination -e₂

theorem shapiro (cl : χ ∈ S.clean) {T T'} (st : IsStable X.K T) (le : E.T₁ ⊆ T) (le' : T' ⊆ T) {k}
    (m : k ∈ sel X' (twr X' X'.ι₀ (χ.comp E.φ)) T' (S'.vec₀ x')) : ∃ h : Fin p → _, k = ∑ i, h i ∘ inc E ∧
    (∀ P, Cob ((twr X X.ι₀ χ).pull (inc E)) ≤ P → (∀ j : Fin p, tr E (twr X X.ι₀ χ) (sg E ^ j.1) k ∈ P) → ∀ i, h i ∘ inc E ∈ P) ∧
    ∀ i, h i ∈ sel X (reducedRepTwist X χ (E.ω ^ i.1)) T (S.vec₀ (x i)) := by
  rw [twistedRep_comp_eq_pull] at m
  obtain ⟨h, ch, rfl⟩ := exists_sum E m.1.1
  have key (P) (le : Cob ((twr X X.ι₀ χ).pull (inc E)) ≤ P) (H : ∀ j : Fin p, tr E (twr X X.ι₀ χ) (sg E ^ j.1) (∑ i, h i ∘ inc E) ∈ P) :=
    fourier E P (h · ∘ inc E) fun j => (P.sub_mem_iff_right (H j)).1 (le (tr_sum E (fun i => (ch i).2) _))
  refine ⟨h, rfl, key, fun i => ⟨⟨ch i, fun g ⟨w, n, hg⟩ => ?_⟩, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := exists_inc E ((E.ker g).2 (E.unr w (n <| le ·) ⟨hg, g.2⟩))
    refine key (LinearMap.ker (.proj g)) (fun k ⟨t, e⟩ => (e g).trans ?_) (fun j => (congrArg _ (m.1.2 (cj E _ g) ?_)).trans (mulVec_zero _)) i
    · simp [twistedRep_inertia_eq_one X ⟨w, fun h => n (le (E.sub₁ (E.sub h))), hg⟩]
    · exact ⟨(sg E ^ j.1).1 • w, fun h => n ((st.smul_mem_iff (Subtype.prop _)).1 (le' h)), Place.conj_mem_I_smul.2 hg⟩
  choose y my r using sp.res
  have sm (i) (c : S.Slot → C) := (Submodule.mem_span_range_iff_exists_fun C (v := S.vec₀ (x i))).2 ⟨c, rfl⟩
  have ind : LinearIndependent C fun i : _ × _ => y i.1 i.2 := Fintype.linearIndependent_iff.2 fun c e ⟨i, l⟩ => by
    have := cls_sum sp cl r c (h := 0) (fun _ => zero_mem _) (by rw [e]; simp [Prod.mk_zero_zero]) i
    refine Fintype.linearIndependent_iff.1 (sp.indep i) (fun l => c (i, l)) (eq_zero_of_mem_normalisedSemilocalCocycles cl (ω_pow E i) (span_le_normalisedSemilocalCocycles_pow sp i (sm _ _)) fun u => ?_) l
    exact neg_mem_iff.1 ((this u).imp fun t e g => neg_eq_of_add_eq_zero_right (e g).symm)
  have deg : X'.K.toSubgroup.relIndex X.K ≤ p := by
    rw [Subgroup.relIndex, show X'.K.toSubgroup.subgroupOf X.K = E.ω.toMonoidHom.ker from Subgroup.ext fun g => (E.ker g).symm, Subgroup.index_ker]
    exact (Subgroup.card_le_of_le (K := rootsOfUnity p C) (by rintro _ ⟨g, rfl⟩; exact E.pow g)).trans (card_rootsOfUnity C p)
  have := FiniteDimensional.span_of_finite C (Set.finite_range (S'.vec₀ x'))
  have eq := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i : _ × _ => my i.1 i.2)) (by
    have := Nat.mul_le_mul_right X.K.toSubgroup.index deg
    rw [Subgroup.relIndex_mul_index E.le, (card_slot X).2, (card_slot X').2] at this
    rw [finrank_span_eq_card ind, finrank_span_eq_card sp.indep', Fintype.card_prod, (card_slot X).1, (card_slot X').1, Fintype.card_fin, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by linarith))
  obtain ⟨z, mz, cz⟩ := m.2
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 (eq.ge mz)
  exact ⟨_, sm _ _, cls_sum sp cl r c (fun i => (ch i).2) cz i⟩

end ArtinSoluble.L.Crys.CrystallineAscent
