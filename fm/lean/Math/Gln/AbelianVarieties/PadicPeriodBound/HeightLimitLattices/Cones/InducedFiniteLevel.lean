import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.LatticeDefs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP
namespace Gr
variable {A : Arith} {G σ : Type} [Group G] [Fintype G] [Fintype σ]

def ioS (π : G →* GG Name) (S : A.M.Sub σ) : A.M.Sub (G × σ) :=
  Arith.perm (Equiv.prodComm σ G) (Sub.pi fun g => (A.act.hom (π g)).app σ S)
variable {π : G →* GG Name}
omit [Group G] [Fintype G] [Fintype σ] in
theorem permMatrix_prodComm_eq_selection : bijectionMatrix ℚ (Equiv.prodComm σ G) = sel ℚ (Prod.swap : G × σ → σ × G) := by
  ext ⟨g, s⟩ ⟨s', g'⟩
  by_cases h : s' = s ∧ g' = g
  · simp [bijectionMatrix, sel, h]
  · have h' : ¬ (g' = g ∧ s' = s) := fun a => h a.symm
    simp [bijectionMatrix, sel, h, h']
theorem inducedSub_eq_map (S : A.M.Sub σ) :
    ioS π S = (Sub.pi fun g => (A.act.hom (π g)).app σ S).map (sel ℚ (Prod.swap : G × σ → σ × G)) := by
  rw [← permMatrix_prodComm_eq_selection]; rfl
theorem inducedSub_eq_comap (S : A.M.Sub σ) :
    ioS π S = (Sub.pi fun g => (A.act.hom (π g)).app σ S).comap (sel ℚ (Prod.swap : σ × G → G × σ)) := by
  classical
  rw [inducedSub_eq_map]
  exact Sub.map_eq_comap (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) _
theorem mem_inducedSub {S : A.M.Sub σ} {x} : x ∈ (ioS π S).1 ↔ ∀ g, (fun s => x (g, s)) ∈ ((A.act.hom (π g)).app σ S).1 := by
  rw [inducedSub_eq_comap, Sub.mem_comap_selection_iff, Sub.mem_pi]; rfl
theorem inducedSub_sup (S S' : A.M.Sub σ) : ioS π (S ⊔ S') = ioS π S ⊔ ioS π S' := by
  simp only [inducedSub_eq_map, Hom.app_sup]
  exact (congrArg _ (Sub.pi_sup _ _)).trans (Sub.map_sup _ _ _)
theorem inducedSub_inf (S S' : A.M.Sub σ) : ioS π (S ⊓ S') = ioS π S ⊓ ioS π S' := by
  simp only [inducedSub_eq_comap, Hom.app_inf]
  exact (congrArg _ (Sub.pi_inf _ _)).trans (Sub.comap_inf _ _ _)
theorem inducedSub_mono {S S' : A.M.Sub σ} (h : S ≤ S') : ioS π S ≤ ioS π S' :=
  Sub.map_mono _ (Sub.pi_mono fun _ => Hom.mono _ h)
theorem length_inducedSub (S : A.M.Sub σ) : lg (ioS π S) = card G * lg S := by
  classical
  have e : lg (Sub.pi fun g => (A.act.hom (π g)).app σ S : A.M.Sub (σ × G)) = card G * lg S := by
    rw [length_pi₂]; simp [A.act_length]
  rw [← e, inducedSub_eq_map]
  refine le_antisymm (length_map_le₆ _ _) ?_
  have := length_map_le₆ (sel ℚ (Prod.swap : σ × G → G × σ))
    ((Sub.pi fun g => (A.act.hom (π g)).app σ S).map (sel ℚ (Prod.swap : G × σ → σ × G)) : A.M.Sub (G × σ))
  rw [Sub.map_map, sel_mul_sel_eq_sel_comp] at this
  have e : sel ℚ ((Prod.swap : G × σ → σ × G) ∘ (Prod.swap : σ × G → G × σ)) = 1 := sel_id_eq_one
  rwa [e, Sub.map_one] at this
theorem word_inducedSub {S : A.M.Sub σ} (h : A.Word S) : A.Word (ioS π S) :=
  Arith.word_map _ (Arith.word_pi fun _ => Arith.word_act _ h)
theorem deg_inducedSub {dg : Degree A} (T : TauLaws dg) {S : A.M.Sub σ} (h : A.Word S) : dg.deg (ioS π S) = card G * dg.deg S := by
  rw [ioS, dg.reindex _ _ (Arith.word_pi fun _ => Arith.word_act _ h), T.deg_pi _ fun _ => Arith.word_act _ h]
  simp [dg.act _ _ h]
theorem map_translationKronecker_inducedSub_le (k : G) (t : Matrix σ σ ℚ) (S : A.M.Sub σ) :
    (ioS π S).map (kr ℚ k t) ≤ ioS π (((A.act.hom (π k⁻¹)).app σ S).map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_inducedSub.2 fun g => ?_
  rw [(A.act.hom (π g)).app_map, ← A.act.mul, ← map_mul]
  refine ⟨_, mem_inducedSub.1 hx (g * k⁻¹), funext fun s => ?_⟩
  rw [act_apply, act_apply, Fintype.sum_prod_type, Finset.sum_eq_single (g * k⁻¹)]
  · simp [kr, rightTranslationMatrix₂]
  · intro b _ hb
    simp [kr, rightTranslationMatrix₂, hb.symm]
  · simp

omit [Fintype G] [Fintype σ] in
theorem translationKronecker_cast (k : G) (t : Matrix σ σ ℤ) : (kr ℚ k (intCastMatrix₂ ℚ t)).map (fun q => (q : ℂ)) = kr ℂ k (intCastMatrix₂ ℂ t) := by
  ext ⟨g, s⟩ ⟨g', s'⟩
  simp only [kr, rightTranslationMatrix₂, intCastMatrix₂, map_apply, kronecker_apply]
  split_ifs <;> simp
theorem complexBoundedOn_of_entries_le {ι : Type} [Fintype ι] {t : Matrix ι ι ℂ} {a b : ℝ} (hc : (card ι : ℝ) ≤ Real.exp a)
    (h : ∀ i k, ‖t i k‖ ≤ Real.exp b) : CBdOn (a + b) t 0 := fun v _ => by
  have h1 : ∀ i, ‖(t *ᵥ v) i‖ ^ 2 ≤ Real.exp b ^ 2 * (card ι * ∑ k, ‖v k‖ ^ 2) := fun i => by
    have : ‖(t *ᵥ v) i‖ ≤ Real.exp b * ∑ k, ‖v k‖ := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h i k) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by positivity)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Real.exp (2 * (a + b)) = Real.exp a * (Real.exp b ^ 2 * Real.exp a) by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring, mul_assoc, mul_assoc]
  have : 0 ≤ ∑ k, ‖v k‖ ^ 2 := by positivity
  gcongr
omit [Fintype G] [Fintype σ] in
theorem norm_kronecker_entry_le (k : G) {t : Matrix σ σ ℤ} {c : ℝ} (h : ∀ a b, |(t a b : ℝ)| ≤ c) (i j) : ‖kr ℂ k (intCastMatrix₂ ℂ t) i j‖ ≤ c := by
  obtain ⟨g, s⟩ := i
  obtain ⟨g', s'⟩ := j
  simp only [kr, rightTranslationMatrix₂, intCastMatrix₂, map_apply, kronecker_apply]
  split_ifs
  · simpa using h s s'
  · simpa using (abs_nonneg _).trans (h s s')
theorem castM_mul (S : Type) [CommRing S] (t t' : Matrix σ σ ℤ) : intCastMatrix₂ S (t * t') = intCastMatrix₂ S t * intCastMatrix₂ S t' :=
  Matrix.map_mul (f := Int.castRingHom S)
omit [Fintype σ] in
theorem castM_one (S : Type) [CommRing S] [DecidableEq σ] : intCastMatrix₂ S (1 : Matrix σ σ ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
theorem isUnit_castMatrix (S : Type) [CommRing S] [DecidableEq σ] {t t' : Matrix σ σ ℤ} (h : t * t' = 1) : IsUnit (intCastMatrix₂ S t) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := intCastMatrix₂ S t') (by
    rw [← castM_mul, h, castM_one]))
theorem permKronecker_intCast_inv_mul [DecidableEq σ] (d : DecidableEq (G × σ)) (k : G) {t t' : Matrix σ σ ℤ} (h : t' * t = 1) :
    kr ℂ k⁻¹ (intCastMatrix₂ ℂ t') * kr ℂ k (intCastMatrix₂ ℂ t) = (letI := d; 1) := by
  classical
  have e : rightTranslationMatrix₂ ℂ k⁻¹⁻¹ * rightTranslationMatrix₂ ℂ k⁻¹ = 1 := by
    ext g g'
    have := Wc.rightTranslationMatrix_mulVec k⁻¹⁻¹ (fun a => rightTranslationMatrix₂ ℂ k⁻¹ a g') g
    rw [mul_apply]
    refine this.trans ?_
    simp [rightTranslationMatrix₂, one_apply]
  rw [kr, kr, ← mul_kronecker_mul, e, ← castM_mul, h, castM_one, one_kronecker_one]
  ext a b
  simp [one_apply]

theorem exists_dense {L N : Type} [RkLat L] [Fintype N] (D : Sublattice L) (hb : ⊥ ∈ D)
    (hD : ValLat.cl (D : Set L) = Set.univ) (e : N → LengthPreservingMonotoneMap L L) (he : ∀ n, ∀ x ∈ D, (e n).f x ∈ D) {x z : L}
    (h : ∀ n, (e n).f x ≤ z) {δ : ℝ} (hδ : 0 < δ) : ∃ x' ∈ D, ∃ z' ∈ D, (∀ n, (e n).f x' ≤ z') ∧
      ValLat.rel x x' ≤ δ ∧ ValLat.rel z' z ≤ δ := by
  have hN : (0 : ℝ) ≤ card N := Nat.cast_nonneg _
  obtain ⟨x', hw, hd⟩ := (hD.ge (Set.mem_univ x)) (δ / (card N + 1)) (by positivity)
  rw [ValLat.d1_eq, lt_div_iff₀ (by positivity)] at hd
  have h₁ := ValLat.rel_nonneg x x'
  have h₂ := ValLat.rel_nonneg x' x
  refine ⟨x', hw, Finset.univ.sup fun n => (e n).f x',
    Finset.sup_induction (p := (· ∈ D)) hb (fun _ a _ b => D.sup_mem a b) fun n _ => he n _ hw,
    fun n => Finset.le_sup (f := fun n => (e n).f x') (Finset.mem_univ n), by nlinarith, ?_⟩
  refine (Wc.rel_finsetSup _ _ _).trans ?_
  have : ∑ n, ValLat.rel ((e n).f x') z ≤ ∑ _n : N, ValLat.rel x' x := Finset.sum_le_sum fun n _ =>
    (ValLat.rel_anti_right _ (h n)).trans (ValLat.rel_map_le (f := (e n).f) (e n).f.monotone (e n).hv _ _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith
omit [Group G] [Fintype G] in
theorem closure_words_eq_univ [Nonempty σ] : ValLat.cl {x : Tm A.toLeveledPartitionPartyModel σ | ∀ u, x u ∈ {U : A.M.Sub σ | A.Word U}} = Set.univ :=
  FamT.dense (Set.eq_univ_of_forall fun U ε hε => let ⟨V, a, b⟩ := A.dense σ U ε hε; ⟨V, a, b⟩)

end Gr
end HeightLimitLattices
