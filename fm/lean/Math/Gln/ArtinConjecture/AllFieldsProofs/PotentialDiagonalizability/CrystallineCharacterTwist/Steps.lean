import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CrystallineCharacterTwist
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

def tw {n : ℕ} (χ : Γ p → (Qp p)ˣ) (ρ : LRep p n) : LRep p n := fun g =>
  (Units.map (Matrix.scalar (Fin n)).toMonoidHom (χ g)) * ρ g

def chL (χ : Γ p → (Qp p)ˣ) : LRep p 1 := fun g => Units.map (Matrix.scalar (Fin 1)).toMonoidHom (χ g)

theorem tw_val {n : ℕ} (χ : Γ p → (Qp p)ˣ) (ρ : LRep p n) (g : Γ p) :
    ((tw χ ρ g : GL (Fin n) (Qp p)) : Matrix (Fin n) (Fin n) (Qp p)) =
      (χ g : Qp p) • (ρ g : Matrix (Fin n) (Fin n) (Qp p)) := by
  simp [tw, Matrix.smul_eq_diagonal_mul, Matrix.scalar_apply]

theorem characterRep_val_apply (χ : Γ p → (Qp p)ˣ) (g : Γ p) (i j : Fin 1) :
    ((chL χ g : GL (Fin 1) (Qp p)) : Matrix (Fin 1) (Fin 1) (Qp p)) i j = χ g := by
  rw [Subsingleton.elim i j]
  simp [chL, Matrix.scalar_apply]

theorem tw_tw_inv {n : ℕ} (χ : Γ p → (Qp p)ˣ) (ρ : LRep p n) : tw (fun g => (χ g)⁻¹) (tw χ ρ) = ρ := by
  funext g
  apply Units.ext
  rw [tw_val, tw_val, smul_smul]
  simp

theorem norm_le_one_of {c : Qp p} {r : ℝ} (hc : ‖c - 1‖ ≤ r) (hr : r < 1) : ‖c‖ ≤ 1 := by
  have e : c = (c - 1) + 1 := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc.trans hr.le) (by simp))

theorem norm_eq_one {c : Qp p} (h : ‖c - 1‖ < 1) : ‖c‖ = 1 := by
  refine le_antisymm (norm_le_one_of le_rfl h) ?_
  have e : (1 : Qp p) = c + (1 - c) := by ring
  have h2 := IsUltrametricDist.norm_add_le_max c (1 - c)
  rw [← e, norm_one, norm_sub_rev] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h (not_lt.2 h3)

theorem norm_inv_sub {c : Qp p} (h : ‖c - 1‖ < 1) : ‖c⁻¹ - 1‖ = ‖c - 1‖ := by
  have h1 := norm_eq_one h
  have hc : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have e : c⁻¹ - 1 = -(c - 1) * c⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, h1, inv_one, mul_one]

theorem tw_entry {n : ℕ} {c : Qp p} {A : Matrix (Fin n) (Fin n) (Qp p)} {r : ℝ} (hr : r < 1)
    (hc : ‖c - 1‖ ≤ r) (i j : Fin n) (hA : ‖(A - 1) i j‖ ≤ r) : ‖(c • A - 1) i j‖ ≤ r := by
  have e : (c • A - 1) i j = c * (A - 1) i j + (c - 1) * (1 : Matrix (Fin n) (Fin n) (Qp p)) i j := by
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of hc hr)).trans hA
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hc
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem tw_entry_lt {n : ℕ} {c : Qp p} {A : Matrix (Fin n) (Fin n) (Qp p)} (hc : ‖c - 1‖ < 1)
    (i j : Fin n) (hA : ‖(A - 1) i j‖ < 1) : ‖(c • A - 1) i j‖ < 1 :=
  lt_of_le_of_lt (tw_entry (max_lt hc hA) (le_max_left _ _) i j (le_max_right _ _)) (max_lt hc hA)

theorem crystalline_deRham_hodgeTate_of_isOpen_le {n : ℕ} {H H' : Subgroup (Γ p)} {a : LRep p n} (hH : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) :
    (Crys H a → Crys H' a) ∧ (DeR H a → DeR H' a) ∧ (IsHodgeTateLocal H a → ∀ γ M, HasHT H a γ M → HasHT H' a γ M) := by
  have R := (local_admissibility_laws p).res n H H' a a 1 1 ho (fun g hg => by simpa using hH hg) (fun g _ => by simp)
  exact ⟨R.1, R.2.2.1, fun h γ M hM => ((R.2.2.2.1 h).2 γ M).1 (by simpa using hM)⟩

def castDimensionRep : ∀ {m n : ℕ}, m = n → LRep p n → LRep p m
  | _, _, rfl, σ => σ

theorem castDimensionRep_val : ∀ {m n : ℕ} (e : m = n) (σ : LRep p n) (g : Γ p) (u v : Fin m),
    ((castDimensionRep e σ g : GL (Fin m) (Qp p)) : Matrix (Fin m) (Fin m) (Qp p)) u v =
      (σ g : Matrix (Fin n) (Fin n) (Qp p)) (Fin.cast e u) (Fin.cast e v)
  | _, _, rfl, _, _, _, _ => rfl

theorem transfer : ∀ {m n : ℕ} (e : m = n) (σ : LRep p n) (P : ∀ k, LRep p k → Prop), P m (castDimensionRep e σ) → P n σ
  | _, _, rfl, _, _, h => h

theorem tens_tw {n : ℕ} {H : Subgroup (Γ p)} (ψ : Γ p → (Qp p)ˣ) (a : LRep p n) :
    (Crys H a → Crys H (chL ψ) → Crys H (tw ψ a)) ∧ (DeR H a → DeR H (chL ψ) → DeR H (tw ψ a)) ∧
    (IsHodgeTateLocal H a → IsHodgeTateLocal H (chL ψ) → ∀ γ M M', HasHT H a γ M → HasHT H (chL ψ) γ M' →
      HasHT H (tw ψ a) γ (M.bind fun x => M'.map (x + ·))) := by
  have T := (local_admissibility_laws p).tens n 1 H a (chL ψ) (castDimensionRep (Nat.mul_one n) (tw ψ a)) (fun g _ => by
    have hu : ∀ w : Fin (n * 1), (finProdFinEquiv.symm w).1 = Fin.cast (Nat.mul_one n) w := fun w =>
      Fin.ext (by simp [finProdFinEquiv_symm_apply, Fin.coe_divNat])
    ext u v
    rw [castDimensionRep_val, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, characterRep_val_apply, tw_val,
      Matrix.smul_apply, smul_eq_mul, mul_comm, hu, hu])
  exact ⟨fun h1 h2 => transfer (Nat.mul_one n) (tw ψ a) (fun _ σ => Crys H σ) (T.1 h1 h2),
    fun h1 h2 => transfer (Nat.mul_one n) (tw ψ a) (fun _ σ => DeR H σ) (T.2.1 h1 h2),
    fun h1 h2 γ M M' hM hM' => transfer (Nat.mul_one n) (tw ψ a) (fun _ σ => HasHT H σ γ _)
      ((T.2.2 h1 h2).2 γ M M' hM hM')⟩

theorem hom_of {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hc : Crys H (chL ψ)) {a b : Γ p} (ha : a ∈ H)
    (hb : b ∈ H) : (ψ (a * b) : Qp p) = ψ a * ψ b := by
  have e := congrArg (fun u : GL (Fin 1) (Qp p) => (u : Matrix (Fin 1) (Fin 1) (Qp p)) 0 0) (hc.1.2.1 a ha b hb)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, characterRep_val_apply] at e
  exact e

theorem one_of {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hc : Crys H (chL ψ)) : (ψ 1 : Qp p) = 1 := by
  have e := hom_of hc H.one_mem H.one_mem
  rw [mul_one] at e
  have h0 : (ψ 1 : Qp p) ≠ 0 := (ψ 1).ne_zero
  exact (mul_left_cancel₀ h0 (e.symm.trans (mul_one _).symm)).symm ▸ rfl

theorem cont_of {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hc : Crys H (chL ψ)) :
    ContinuousOn (fun g => (ψ g : Qp p)) H := by
  have h := ((continuous_id (X := Matrix (Fin 1) (Fin 1) (Qp p))).matrix_elem 0 0).comp_continuousOn hc.1.2.2
  refine h.congr fun g _ => ?_
  simp [characterRep_val_apply]

theorem unif {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {f : Γ p → Qp p} (hf : ContinuousOn f H)
    (hr : ∀ g ∈ H, ‖f g - 1‖ < 1) : ∃ c < (1 : ℝ), ∀ g ∈ H, ‖f g - 1‖ ≤ c := by
  have hK : IsCompact (H : Set (Γ p)) := (Subgroup.isClosed_of_isOpen H ho).isCompact
  obtain ⟨g₀, hg₀, hmax⟩ := hK.exists_isMaxOn ⟨1, H.one_mem⟩
    (continuous_norm.comp_continuousOn (hf.sub continuousOn_const))
  exact ⟨‖f g₀ - 1‖, hr g₀ hg₀, fun g hg => hmax hg⟩

theorem near {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {f : Γ p → Qp p} (hf : ContinuousOn f H)
    (h1 : f 1 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ‖f g - 1‖ ≤ ε := by
  have hH : (H : Set (Γ p)) ∈ nhds (1 : Γ p) := ho.mem_nhds H.one_mem
  have hA : ContinuousAt f 1 := hf.continuousAt hH
  have hB : f ⁻¹' Metric.ball 1 ε ∈ nhds (1 : Γ p) := hA.preimage_mem_nhds (by rw [h1]; exact Metric.ball_mem_nhds 1 hε)
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 (Filter.inter_mem hH hB)
  refine ⟨E.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen E, fun g hg _ => ?_⟩
  have := (hsub hg).2
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  exact this.le

theorem crys_inv {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hc : Crys H (chL χ)) :
    Crys H (chL fun g => (χ g)⁻¹) := by
  refine ((local_admissibility_laws p).dual 1 H (chL χ) (chL fun g => (χ g)⁻¹) (fun g _ => ?_)).1 hc
  have e : chL (fun g => (χ g)⁻¹) g = (chL χ g)⁻¹ := map_inv _ _
  ext i j
  rw [e, Matrix.transpose_apply, Subsingleton.elim i j, Matrix.coe_units_inv]

theorem norm_inv_sub_one_lt_one_on_subgroup {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hr : ∀ g ∈ H, ‖(χ g : Qp p) - 1‖ < 1) :
    ∀ g ∈ H, ‖(((fun g => (χ g)⁻¹) g : (Qp p)ˣ) : Qp p) - 1‖ < 1 := fun g hg => by
  simp only [Units.val_inv_eq_inv_val]
  rw [norm_inv_sub (hr g hg)]; exact hr g hg

theorem conj_symm {M : PField p} {n : ℕ} {a b : LRep p n} (h : ConjStepM M a b) : ConjStepM M b a := by
  obtain ⟨H, X, hO, hc, ra, rb, e⟩ := h
  have hcb : Crys H b := ((local_admissibility_laws p).res n H H a b X 1 hO.1 (fun g hg => by simpa using hg)
    (fun g hg => by simpa using e g hg)).1 hc
  refine ⟨H, X⁻¹, hO, hcb, rb, ra, fun g hg => ?_⟩
  rw [e g hg]; group

theorem fam_symm {M : PField p} {n : ℕ} {a b : LRep p n} (h : FamStepM M a b) : FamStepM M b a := by
  obtain ⟨H, X, 𝒜, r, Mw, x, y, h1, h2, h3, h4, h5, h6, h7, rx, ry⟩ := h
  exact ⟨H, X, 𝒜, r, Mw, y, x, h1, h2, h3, h4, h5, h6, h7, ry, rx⟩

theorem repRelation_symm {M : PField p} {n : ℕ} {a b : LRep p n} (h : ConnectsWithin M a b) : ConnectsWithin M b a := by
  unfold ConnectsWithin at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact Relation.ReflTransGen.head (s.elim (fun c => Or.inl (conj_symm c)) fun f => Or.inr (fam_symm f)) ih

theorem residualCondition_inf_twist {n : ℕ} {H H₁ : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {a : LRep p n}
    (ra : IsResiduallyTrivialOn H₁ a) (hr : ∀ g ∈ H, ‖(ψ g : Qp p) - 1‖ < 1) : IsResiduallyTrivialOn (H₁ ⊓ H) (tw ψ a) := fun g hg i j => by
  rw [tw_val]; exact tw_entry_lt (hr g hg.2) i j (ra g hg.1 i j)

theorem conj_tw {M : PField p} {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {n : ℕ} (hO : IsFiniteSubextensionGroup M H)
    (hc : Crys H (chL ψ)) (hr : ∀ g ∈ H, ‖(ψ g : Qp p) - 1‖ < 1) {a b : LRep p n}
    (h : ConjStepM M a b) : ConjStepM M (tw ψ a) (tw ψ b) := by
  obtain ⟨H₁, X, hO₁, hc₁, ra, rb, e⟩ := h
  have ho : IsOpen ((H₁ ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact hO₁.1.inter hO.1
  refine ⟨H₁ ⊓ H, X, ⟨ho, le_inf hO₁.2 hO.2⟩,
    (tens_tw ψ a).1 ((crystalline_deRham_hodgeTate_of_isOpen_le inf_le_left ho).1 hc₁) ((crystalline_deRham_hodgeTate_of_isOpen_le inf_le_right ho).1 hc),
    residualCondition_inf_twist ra hr, residualCondition_inf_twist rb hr, fun g hg => Units.ext ?_⟩
  rw [tw_val, e g hg.1, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, tw_val, Matrix.mul_smul,
    Matrix.smul_mul]

theorem fam_tw {M : PField p} {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {n : ℕ} (hO : IsFiniteSubextensionGroup M H)
    (hc : Crys H (chL ψ)) (hr : ∀ g ∈ H, ‖(ψ g : Qp p) - 1‖ < 1) {a b : LRep p n}
    (h : FamStepM M a b) : FamStepM M (tw ψ a) (tw ψ b) := by
  obtain ⟨H₁, X, 𝒜, r, Mw, x, y, hO₁, hd, hcl, hmem, ⟨c, hc1, hcb⟩, heq, hall, rx, ry⟩ := h
  have ho : IsOpen ((H₁ ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact hO₁.1.inter hO.1
  have cψ : Crys (H₁ ⊓ H) (chL ψ) := (crystalline_deRham_hodgeTate_of_isOpen_le inf_le_right ho).1 hc
  have hψ : IsHodgeTateLocal (H₁ ⊓ H) (chL ψ) := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ cψ)
  obtain ⟨c', hc'1, hc'b⟩ := unif hO.1 (cont_of hc) hr
  refine ⟨H₁ ⊓ H, X, 𝒜, fun z => tw ψ (r z),
    fun γ => (Mw γ).bind fun t => (Classical.choose (hψ.2 γ)).map (t + ·), x, y,
    ⟨ho, le_inf hO₁.2 hO.2⟩, hd, hcl, ?_, ⟨max c c', max_lt hc1 hc'1, ?_⟩, ?_, ?_,
    congrArg (tw ψ) rx, congrArg (tw ψ) ry⟩
  · intro g hg i j
    have e : (fun z => (((tw ψ (r z) g : Matrix (Fin n) (Fin n) (Qp p)) i j : Qp p) : ℂ_[p])) =
        (ψ g : Qp p) • fun z => (((r z g : Matrix (Fin n) (Fin n) (Qp p)) i j : Qp p) : ℂ_[p]) :=
      funext fun z => by
        rw [Pi.smul_apply, Algebra.smul_def, UniformSpace.Completion.algebraMap_def,
          ← UniformSpace.Completion.coe_mul, tw_val, Matrix.smul_apply, smul_eq_mul]; rfl
    rw [e]; exact 𝒜.smul_mem (hmem g hg.1 i j) _
  · intro z g hg i j
    rw [tw_val]
    exact tw_entry (max_lt hc1 hc'1) ((hc'b g hg.2).trans (le_max_right _ _)) i j
      ((hcb z g hg.1 i j).trans (le_max_left _ _))
  · intro ε hε
    have hε' : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    obtain ⟨U, hU, hu⟩ := heq _ hε'
    obtain ⟨V, hV, hv⟩ := near hO.1 (cont_of hc) (one_of hc) hε'
    refine ⟨U ⊓ V, by rw [Subgroup.coe_inf]; exact hU.inter hV, fun g hg hg' z i j => ?_⟩
    rw [tw_val]
    exact (tw_entry (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (hv g hg.2 hg'.2) i j
      (hu g hg.1 hg'.1 z i j)).trans (min_le_left _ _)
  · intro z
    obtain ⟨cz, dz, hz⟩ := hall z
    have R := crystalline_deRham_hodgeTate_of_isOpen_le (a := r z) (inf_le_left : H₁ ⊓ H ≤ H₁) ho
    have T := tens_tw (H := H₁ ⊓ H) ψ (r z)
    have hx : IsHodgeTateLocal (H₁ ⊓ H) (r z) := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (R.2.1 dz)
    exact ⟨T.1 (R.1 cz) cψ, T.2.1 (R.2.1 dz) ((local_admissibility_laws p).cris_dR _ _ _ cψ), fun γ =>
      T.2.2 hx hψ γ _ _ (R.2.2 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ dz) γ _ (hz γ)) (Classical.choose_spec (hψ.2 γ)).2⟩

theorem repRelation_twist_of_crystalline {M : PField p} {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {n : ℕ} (hO : IsFiniteSubextensionGroup M H)
    (hc : Crys H (chL ψ)) (hr : ∀ g ∈ H, ‖(ψ g : Qp p) - 1‖ < 1) {a b : LRep p n}
    (h : ConnectsWithin M a b) : ConnectsWithin M (tw ψ a) (tw ψ b) := by
  unfold ConnectsWithin at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (s.elim (fun c => Or.inl (conj_tw hO hc hr c)) fun f => Or.inr (fam_tw hO hc hr f))

end ArtinAllFieldsProofs.CrystallineCharacterTwist
