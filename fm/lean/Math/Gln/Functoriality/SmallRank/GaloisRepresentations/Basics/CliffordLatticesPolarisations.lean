import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.GaloisRepresentationBasics
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
section cl
variable {E : Type} [Field E] {S N : Subgroup G} {R : Rep n E}
def IsInvariantSubmodule₂ (S : Subgroup G) (R : Rep n E) (U : Submodule E (Fin n → E)) : Prop :=
  ∀ g ∈ S, ∀ v ∈ U, (R g).val *ᵥ v ∈ U
def IsMinimalInvariantSubmodule (S : Subgroup G) (R : Rep n E) (U : Submodule E (Fin n → E)) : Prop :=
  IsInvariantSubmodule₂ S R U ∧ U ≠ ⊥ ∧ ∀ T ≤ U, IsInvariantSubmodule₂ S R T → T = ⊥ ∨ T = U
lemma IsInvariantSubmodule₂.inf {U W} (h : IsInvariantSubmodule₂ S R U) (h' : IsInvariantSubmodule₂ S R W) : IsInvariantSubmodule₂ S R (U ⊓ W) :=
  fun g hg v hv => ⟨h g hg v hv.1, h' g hg v hv.2⟩
lemma IsInvariantSubmodule₂.sup {U W} (h : IsInvariantSubmodule₂ S R U) (h' : IsInvariantSubmodule₂ S R W) : IsInvariantSubmodule₂ S R (U ⊔ W) := fun g hg v hv => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [mulVec_add]; exact Submodule.add_mem_sup (h g hg a ha) (h' g hg b hb)
lemma ex_min {W} (h : IsInvariantSubmodule₂ S R W) (h0 : W ≠ ⊥) : ∃ U ≤ W, IsMinimalInvariantSubmodule S R U := by
  obtain ⟨U, ⟨a, b, c⟩, m⟩ := exists_minimal_of_wellFoundedLT (fun U => U ≤ W ∧ IsInvariantSubmodule₂ S R U ∧ U ≠ ⊥) ⟨W, le_rfl, h, h0⟩
  exact ⟨U, a, b, c, fun T t i => or_iff_not_imp_left.2 fun e => le_antisymm t (m ⟨t.trans a, i, e⟩ t)⟩
lemma IsMinimalInvariantSubmodule.map (hR : IsHom S R) (hN : N ≤ S) (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) {U} (h : IsMinimalInvariantSubmodule N R U)
    {g} (hg : g ∈ S) : IsMinimalInvariantSubmodule N R (U.map (R g).val.mulVecLin) := by
  have c : ∀ g ∈ S, ∀ v, (R g⁻¹).val *ᵥ ((R g).val *ᵥ v) = v := fun g hg v => by
    rw [mulVec_mulVec, hR.inv hg]; simp
  have iv : ∀ g ∈ S, ∀ U, IsInvariantSubmodule₂ N R U → IsInvariantSubmodule₂ N R (U.map (R g).val.mulVecLin) := fun g hg U h u hu => by
    rintro _ ⟨v, hv, rfl⟩
    have hu' : g⁻¹ * u * g ∈ N := by simpa using nm _ (S.inv_mem hg) u hu
    refine ⟨_, h _ hu' v hv, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, ← Units.val_mul]
    rw [← hR g hg _ (hN hu'), ← hR u (hN hu) g hg]; simp [mul_assoc]
  refine ⟨iv g hg U h.1, fun e => h.2.1 (eq_bot_iff.2 fun v hv => ?_), fun T t i => ?_⟩
  · have : (R g).val *ᵥ v ∈ (⊥ : Submodule E _) := e ▸ ⟨v, hv, rfl⟩
    rw [← c g hg v, (Submodule.mem_bot _).1 this]; simp
  · have c' := c _ (S.inv_mem hg)
    rw [inv_inv] at c'
    refine (h.2.2 (T.map (R g⁻¹).val.mulVecLin) ?_ (iv _ (S.inv_mem hg) T i)).imp (fun e => ?_) fun e => ?_
    · rintro _ ⟨_, hv, rfl⟩
      obtain ⟨v, hv', rfl⟩ := t hv
      simpa [c g hg, -mulVec_mulVec] using hv'
    · refine eq_bot_iff.2 fun v hv => ?_
      have : (R g⁻¹).val *ᵥ v ∈ (⊥ : Submodule E _) := e ▸ ⟨v, hv, rfl⟩
      rw [← c' v, (Submodule.mem_bot _).1 this]; simp
    · refine le_antisymm t ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ : v ∈ T.map (R g⁻¹).val.mulVecLin := e ▸ hv
      simpa [c', -mulVec_mulVec] using hw
def IsCompletelyReducibleOn (S : Subgroup G) (R : Rep n E) : Prop := ∀ U, IsInvariantSubmodule₂ S R U → ∃ W, IsInvariantSubmodule₂ S R W ∧ IsCompl U W
lemma completelyReducible_of_normal (hR : IsHom S R) (hN : N ≤ S) (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) (h : IsCompletelyReducibleOn S R) :
    IsCompletelyReducibleOn N R := fun U hU => by
  have top : sSup {U | IsMinimalInvariantSubmodule N R U} = ⊤ := by
    obtain ⟨W, w1, w2⟩ := h (sSup {U | IsMinimalInvariantSubmodule N R U}) fun g hg v hv => by
      have : sSup {U | IsMinimalInvariantSubmodule N R U} ≤ (sSup {U | IsMinimalInvariantSubmodule N R U}).comap (R g).val.mulVecLin :=
        sSup_le fun T hT => Submodule.map_le_iff_le_comap.1 (le_sSup (hT.map hR hN nm hg))
      exact this hv
    by_cases e : W = ⊥
    · simpa [e] using w2.2.eq_top
    · obtain ⟨T, t, m⟩ := ex_min (S := N) (fun g hg => w1 g (hN hg)) e
      exact absurd (le_bot_iff.1 (w2.1 (le_sSup m) t)) m.2.1
  obtain ⟨C, ⟨a, b⟩, m⟩ := exists_maximal_of_wellFoundedGT (fun C => IsInvariantSubmodule₂ N R C ∧ Disjoint U C)
    ⟨⊥, fun _ _ v hv => by simp [(Submodule.mem_bot _).1 hv], disjoint_bot_right⟩
  refine ⟨C, a, b, codisjoint_iff.2 (eq_top_iff.2 (top ▸ sSup_le fun T hT => ?_))⟩
  rcases hT.2.2 (T ⊓ (U ⊔ C)) inf_le_left (hT.1.inf (hU.sup a)) with e | e
  · have d : Disjoint (U ⊔ C) T := (disjoint_iff.2 e).symm
    exact (le_sup_right.trans (m ⟨a.sup hT.1, b.disjoint_sup_right_of_disjoint_sup_left d⟩ le_sup_left)).trans
      le_sup_right
  · exact inf_eq_left.1 e
lemma completelyReducible_of_finiteIndex [CharZero E] (hR : IsHom S R) (hN : N ≤ S) (fi : (N.subgroupOf S).FiniteIndex) (h : IsCompletelyReducibleOn N R) :
    IsCompletelyReducibleOn S R := fun U hU => by
  obtain ⟨W, w, c⟩ := h U fun g hg => hU g (hN hg)
  obtain ⟨T, _, r, hr⟩ := exists_reps S N fi
  let p := U.projection W c
  have pc : ∀ u ∈ N, ∀ v, p ((R u).val *ᵥ v) = (R u).val *ᵥ p v := fun u hu v => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.2.eq_top ▸ Submodule.mem_top : v ∈ U ⊔ W)
    simp [p, mulVec_add, Submodule.projection_apply_of_mem_left c ha, Submodule.projection_apply_of_mem_right c hb,
      Submodule.projection_apply_of_mem_left c (hU u (hN hu) a ha), Submodule.projection_apply_of_mem_right c (w u hu b hb)]
  let F : G → (Fin n → E) →ₗ[E] (Fin n → E) := fun s => (R s).val.mulVecLin ∘ₗ p ∘ₗ (R s)⁻¹.val.mulVecLin
  have hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ N → F (s * u) = F s := fun s hs u hu hu' => LinearMap.ext fun v => by
    simp only [F, LinearMap.comp_apply, mulVecLin_apply, hR s hs u hu, _root_.mul_inv_rev, Units.val_mul,
      ← mulVec_mulVec]
    rw [← pc u hu', mulVec_mulVec _ (R u).val]; simp
  have hT : (Fintype.card T : E) ≠ 0 := by
    obtain ⟨t, -⟩ := hr.ex 1 S.one_mem
    have : Nonempty T := ⟨t⟩
    exact_mod_cast Fintype.card_ne_zero
  let q := (Fintype.card T : E)⁻¹ • ∑ t, F (r t)
  have q1 : ∀ v, q v ∈ U := fun v => U.smul_mem _ (by
    rw [LinearMap.sum_apply]
    exact U.sum_mem fun t _ => hU _ (hr.mem t) _ (Submodule.projection_apply_mem c _))
  have q2 : ∀ v ∈ U, q v = v := fun v hv => by
    have : ∀ t, F (r t) v = v := fun t => by
      have := hU _ (S.inv_mem (hr.mem t)) v hv
      rw [hR.inv (hr.mem t)] at this
      simp only [F, LinearMap.comp_apply, mulVecLin_apply, p, Submodule.projection_apply_of_mem_left c this]
      simp
    simp [q, this, ← Nat.cast_smul_eq_nsmul E, smul_smul, hT]
  refine ⟨LinearMap.ker q, fun g hg v hv => ?_, ?_, ?_⟩
  · have e := congr($(hr.sum_eq (hr.mul_left hg) F hF) ((R g).val *ᵥ v))
    have e2 : ∀ t, F (g * r t) ((R g).val *ᵥ v) = (R g).val *ᵥ F (r t) v := fun t => by
      simp only [F, LinearMap.comp_apply, mulVecLin_apply, hR g hg _ (hr.mem t), _root_.mul_inv_rev,
        Units.val_mul, ← mulVec_mulVec]
      rw [mulVec_mulVec v]; simp
    rw [LinearMap.mem_ker] at hv ⊢
    simp only [q, LinearMap.smul_apply, smul_eq_zero, inv_eq_zero, hT, false_or] at hv ⊢
    rw [e, LinearMap.sum_apply]
    simp only [e2]
    rw [← mulVec_sum, ← LinearMap.sum_apply, hv, mulVec_zero]
  · exact Submodule.disjoint_def.2 fun v a b => (q2 v a).symm.trans b
  · exact codisjoint_iff.2 (eq_top_iff.2 fun v _ => Submodule.mem_sup.2 ⟨q v, q1 v, v - q v,
      by rw [LinearMap.mem_ker, map_sub, q2 _ (q1 v), sub_self], by simp⟩)
end cl
theorem cliff : T.Cliff := fun n l _ k k' R fd hk hR h => by
  obtain ⟨N, a, b, c, -⟩ := exists_normal' fd
  have := finiteIndex_gal_of_finiteDimensional N
  exact completelyReducible_of_finiteIndex (hR.mono (Gal_anti hk)) (Gal_anti b) inferInstance
    (completelyReducible_of_normal hR (Gal_anti (hk.trans b)) (fun g _ => c g) h)

theorem lat : T.Lat := fun n l _ k fd => by
  refine ⟨fun R hR => ?_, fun H ρ ρ' _ _ e => ⟨fun h => ?_, TensorProductLifting.irr_gen⟩⟩
  swap
  · rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, fun _ _ => Subsingleton.elim _ _⟩
    · exact lattice hn e h
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact
  let M : (Fin n → Gal k × Fin n) → Matrix (Fin n) (Fin n) (Ql l) := fun x => of fun i j => (R (x j).1).val i (x j).2
  have hc : Continuous fun g : Gal k => (R g).val := continuousOn_iff_continuous_restrict.1 hR.2
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => by
    have : Continuous fun y : Gal k × Fin n => (R y.1).val i y.2 :=
      continuous_prod_of_discrete_right.2 fun b => (continuous_apply b).comp ((continuous_apply i).comp hc)
    exact this.comp (continuous_apply j)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨fun j => (1, j), trivial⟩ hM.matrix_det.norm.continuousOn
  have h0 : (M x).det ≠ 0 := fun e => by
    have := hx (Set.mem_univ fun j => (1, j))
    have e1 : M (fun j => (1, j)) = 1 := by ext i j; simp [M, hR.1.one]
    simp only [Set.mem_setOf_eq, e, e1, det_one, norm_one, norm_zero] at this
    exact absurd this (by norm_num)
  have key : ∀ g ∈ Gal k, ∀ i c, ‖((M x)⁻¹ * (R g).val) i c‖ ≤ 1 := fun g hg i c => by
    have e := congrFun (det_smul_inv_mulVec_eq_cramer (M x) (fun a => (R g).val a c) h0.isUnit) i
    have e2 : M (Function.update x i (⟨g, hg⟩, c)) = (M x).updateCol i fun a => (R g).val a c := by
      ext a b; by_cases h : b = i
      · subst h; simp [M]
      · simp [M, h]
    have := hx (Set.mem_univ (Function.update x i (⟨g, hg⟩, c)))
    simp only [Set.mem_setOf_eq, e2] at this
    rw [← cramer_apply, ← e, Pi.smul_apply, norm_smul] at this
    exact (mul_le_iff_le_one_right (norm_pos_iff.2 h0)).1 this
  let X : GL (Fin n) (Ql l) := GeneralLinearGroup.mkOfDetNeZero _ h0
  have key2 : ∀ g ∈ Gal k, ∀ i j, (X⁻¹ * R g * X).val i j ∈ Ol l := fun g hg i j => by
    have := key (g * (x j).1) (mul_mem hg (x j).1.2) i (x j).2
    rw [hR.1 g hg _ (x j).1.2, Units.val_mul, ← Matrix.mul_assoc, mul_apply] at this
    rw [mem_padicClosureIntegers_iff_norm_le_one₂, Units.val_mul, Units.val_mul, mul_apply, coe_units_inv]
    exact this
  have ex : ∀ g, ∃ Y : GL (Fin n) (Ol l), g ∈ Gal k →
      GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Y = X⁻¹ * R g * X := fun g => by
    by_cases hg : g ∈ Gal k
    · let A : ∀ g ∈ Gal k, Matrix (Fin n) (Fin n) (Ol l) := fun g hg => of fun i j => ⟨_, key2 g hg i j⟩
      have hA : ∀ g hg, (A g hg).map (algebraMap (Ol l) (Ql l)) = (X⁻¹ * R g * X).val := fun _ _ => rfl
      have : A g hg * A g⁻¹ (inv_mem hg) = 1 := by
        apply Matrix.map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective
        simp only [Matrix.map_mul, hA, ← Units.val_mul, hR.1.inv hg]
        rw [show X⁻¹ * R g * X * (X⁻¹ * (R g)⁻¹ * X) = 1 by group]
        exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
      exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext (hA g hg)⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ hρ using ex
  refine ⟨ρ, ⟨fun a ha b hb => gen_inj ?_, ?_⟩, X⁻¹, fun g hg => by rw [inv_inv]; exact hρ g hg⟩
  · rw [map_mul, hρ a ha, hρ b hb, hρ _ (mul_mem ha hb), hR.1 a ha b hb]; simp [mul_assoc]
  · refine ContinuousOn.congr (f := fun g => X⁻¹.val * (R g).val * X.val)
      ((continuousOn_const.mul hR.2).mul continuousOn_const) fun g hg => ?_
    simp only [gen, hρ g hg, Units.val_mul]

theorem cmf : T.CompositumIsCMField₂ := fun F E₀ hF hE => by
  obtain ⟨fd, cm⟩ := isCMField_sup_of_totallyReal_imaginaryQuadratic hF hE
  have nfE := nf (F ⊔ E₀)
  have c1 : ∀ c, IsCx c → c ∈ Gal F ∧ c ∉ Gal E₀ ∧ c * c = 1 := by
    rintro c ⟨φ, h⟩
    refine ⟨mem_Gal.2 fun x hx => φ.injective ?_, fun hc => ?_, AlgEquiv.ext fun z => φ.injective ?_⟩
    · have := hF.2
      have := hF.1
      have := nf F
      rw [h]
      exact RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F Qb))) ⟨x, hx⟩
    · obtain ⟨d, δ, hd, hδ, rfl⟩ := hE
      have e := h δ
      rw [mem_Gal_adjoin.1 hc] at e
      obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 e.symm
      have h1 := congrArg φ hδ
      rw [map_pow, hx, map_neg, map_natCast] at h1
      have h2 : x ^ 2 = -(d : ℝ) := by exact_mod_cast h1
      have : (0 : ℝ) < d := by exact_mod_cast hd
      nlinarith [sq_nonneg x]
    · simp [h]
  have c2 : ∃ c, IsCx c := by
    let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ)
    exact (exists_conj φ).imp fun c h => ⟨φ, h⟩
  have c3 : ∀ s s' : G, s ∉ Gal E₀ → s' ∉ Gal E₀ → s * s' ∈ Gal E₀ := fun s s' a b => by
    obtain ⟨d, δ, hd, hδ, rfl⟩ := hE
    have : ∀ g : G, g δ = δ ∨ g δ = -δ := fun g => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hδ]; simp)
    rw [mem_Gal_adjoin] at a b ⊢
    simp [(this s).resolve_left a, (this s').resolve_left b]
  refine ⟨fd, nfE, cm, c1, c2, fun s _ s' _ => c3 s s', fun s hs g hg => ?_, fun s hs hs' a => ?_⟩
  · rw [Gal_sup] at hg ⊢
    exact ⟨(Gal F).mul_mem ((Gal F).mul_mem hs hg.1) ((Gal F).inv_mem hs), hE.nml s g hg.2⟩
  · obtain ⟨c, hc⟩ := c2
    obtain ⟨a1, a2, a3⟩ := c1 c hc
    obtain ⟨φ, h⟩ := hc
    have e : (IsCMField.complexConj ↥(F ⊔ E₀) a : Qb) = c a := φ.injective (by
      rw [h]; exact IsCMField.complexEmbedding_complexConj _ (φ.comp (algebraMap _ Qb)) a)
    have m : s * c ∈ Gal (F ⊔ E₀) := Gal_sup F E₀ ▸ ⟨mul_mem hs a1, c3 s c hs' a2⟩
    rw [← mem_Gal.1 m _ (IsCMField.complexConj ↥(F ⊔ E₀) a).2, e]
    exact congr($(show s * c * c = s by rw [mul_assoc, a3, mul_one]) a)

lemma inv_pol {E : Type} [Field E] {A B J : Matrix (Fin n) (Fin n) E} {e : E} (hJ : J.det ≠ 0)
    (h : e • (Aᵀ * J * B) = J) : e • (B * J⁻¹ * Aᵀ) = J⁻¹ := by
  have h1 : (J⁻¹ * (e • Aᵀ * J)) * B = 1 := by
    rw [Matrix.mul_assoc, smul_mul_assoc, smul_mul_assoc, h, nonsing_inv_mul _ hJ.isUnit]
  have h2 := congrArg (· * J⁻¹) (mul_eq_one_comm.1 h1)
  simpa [Matrix.mul_assoc, mul_nonsing_inv _ hJ.isUnit] using h2
theorem pol' : T.PolarizationComparison := fun n l _ F E₀ R hF hE hR => by
  obtain ⟨-, -, -, c1, ⟨c, hc⟩, c3, c4, -⟩ := cmf F E₀ hF hE
  have hR := hR.gen
  have ci : ∀ c, IsCx c → c⁻¹ = c := fun c h => inv_eq_of_mul_eq_one_left (c1 c h).2.2
  refine ⟨fun h s hs hs' => ?_, fun ho hi h c hc => ?_⟩
  · obtain ⟨J, -, j, hJ⟩ := h c hc
    obtain ⟨a1, a2, a3⟩ := c1 c hc
    have m : s * c ∈ Gal (F ⊔ E₀) := Gal_sup F E₀ ▸ ⟨mul_mem hs a1, c3 s hs c a1 hs' a2⟩
    refine ⟨gen R (s * c) * (GeneralLinearGroup.mkOfDetNeZero J j)⁻¹, fun g hg => ?_⟩
    have m2 : c * g * c ∈ Gal (F ⊔ E₀) := by simpa [ci c hc] using c4 c a1 g hg
    have e : gen R (s * g * s⁻¹) * gen R (s * c) = gen R (s * c) * gen R (c * g * c) := by
      rw [← hR _ (c4 s hs g hg) _ m, ← hR _ m _ m2]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc c c, a3, one_mul]
    rw [Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul, e, coe_units_inv, Units.val_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, ← mul_smul_comm, ← Matrix.mul_assoc (gen R (c * g * c)).val]
    exact congrArg _ (inv_pol j (hJ g hg))
  · obtain ⟨a1, a2, a3⟩ := c1 c hc
    obtain ⟨X, hX⟩ := h c a1 a2
    rw [ci c hc] at hX
    have m2 : ∀ g ∈ Gal (F ⊔ E₀), c * g * c ∈ Gal (F ⊔ E₀) := fun g hg => by simpa [ci c hc] using c4 c a1 g hg
    have xd : X.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
    have hJ : ∀ g ∈ Gal (F ⊔ E₀), eps l g ^ (n - 1) • ((gen R g).valᵀ * X.val⁻¹ * (gen R (c * g * c)).val) =
        X.val⁻¹ := fun g hg => by
      simpa using inv_pol (A := (gen R (c * g * c)).valᵀ) xd (by simpa using hX g hg)
    obtain ⟨a, ha⟩ := hi.schur ho.pos (X.valᵀ * X.val⁻¹) fun g hg => by
      have h1 := congrArg transpose (hX g hg)
      have h2 := hJ _ (m2 g hg)
      have e1 : c * (c * g * c) * c = g := by
        rw [← mul_assoc, ← mul_assoc, a3, one_mul, mul_assoc, a3, mul_one]
      have e2 : eps l (c * g * c) = eps l g := by simpa [ci c hc] using GaloisComparison.eps_conj l c g
      rw [e1, e2] at h2
      simp only [transpose_smul, transpose_mul, transpose_transpose] at h1
      conv_lhs => rw [← h1]
      conv_rhs => rw [← h2]
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
    have h1 : X.valᵀ = a • X.val := by
      simpa [Matrix.mul_assoc, nonsing_inv_mul _ xd.isUnit] using congrArg (· * X.val) ha
    have h2 : a ^ n = 1 := by
      have := congrArg det h1
      rw [det_transpose, det_smul, Fintype.card_fin] at this
      exact (mul_eq_right₀ xd).1 this.symm
    have h3 : a ^ 2 = 1 := by
      have := congrArg transpose h1
      rw [transpose_transpose, transpose_smul, h1, smul_smul] at this
      have := sub_eq_zero.2 this
      nth_rewrite 1 [← one_smul (Ql l) X.val] at this
      rw [← sub_smul, smul_eq_zero] at this
      have : Nonempty (Fin n) := ⟨⟨0, ho.pos⟩⟩
      rw [pow_two]; exact (sub_eq_zero.1 (‹_ ∨ _›.resolve_right X.ne_zero)).symm
    obtain ⟨m, rfl⟩ := ho
    rw [pow_succ, pow_mul, h3, one_pow, one_mul] at h2
    rw [h2, one_smul] at h1
    exact ⟨X.val⁻¹, by rw [IsSymm, transpose_nonsing_inv, h1], by simpa using xd, hJ⟩
end AutomorphicRepresentationsGL.GaloisRepresentationBasics
