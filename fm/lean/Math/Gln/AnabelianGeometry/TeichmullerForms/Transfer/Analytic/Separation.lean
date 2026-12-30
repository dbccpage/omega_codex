import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.NearbyPointsFibre
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Interpolation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory Siegel

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ} {s : F} {r : ℝ} {z z' : Point F}

section representation
variable {A : PeriodMap p F}
  {ρ : (Qbar ≃ₐ[ℚ] Qbar) → Matrix (Fin A.genus ⊕ Fin A.genus) (Fin A.genus ⊕ Fin A.genus) ℤ_[p]}

variable (A ρ) in
def HasRepresentation (z : Point F) : Prop := ∀ s, z.InChart A.t s → IsTateRepresentation (thetaNull A s z) ρ

theorem hasRepresentation_iff (hs : z.InChart A.t s) :
    HasRepresentation A ρ z ↔ IsTateRepresentation (thetaNull A s z) ρ := by
  refine ⟨fun h => h s hs, fun h s' hs' => ?_⟩
  convert isTateRepresentation_mul h (z (s / s')) with y
  rw [thetaNull, thetaNull, ← z.value_mul (hs.chart_le (A.θ_mem s hs.1 y)) (hs'.2 s hs.1),
    div_mul_div_cancel₀ (A.isLinearSystem.ne_zero hs.1)]

theorem exists_hasRepresentation (h : A.SameRepresentation z z') :
    ∃ ρ, HasRepresentation A ρ z ∧ HasRepresentation A ρ z' :=
  let ⟨_, _, ρ, hs, hs', h, h'⟩ := h
  ⟨ρ, (hasRepresentation_iff hs).2 h, (hasRepresentation_iff hs').2 h'⟩

theorem HasRepresentation.congr (h : HasRepresentation A ρ z) (hz : Point.SameCentre A.tower A.t z z') :
    HasRepresentation A ρ z' := fun s hs =>
  thetaNull_congr A hs hz.symm ▸ h s (hz.symm.inChart (isLinearSystem_tower A) hs)

theorem eventually_sameCentre_translate (z : Point F) (n : ℕ) (σ : F ≃ₐ[A.X] F) :
    ∀ᶠ σ' in 𝓝 σ, Point.SameCentre (A.level n) A.t (translate A z σ') (translate A z σ) := by
  have key i j : ∀ᶠ σ' in 𝓝 σ, ‖(A.ρ (σ⁻¹ * σ') - 1) i j‖ ≤ (p : ℝ) ^ (-n : ℤ) :=
    ((((A.continuous.comp (continuous_const_mul σ⁻¹)).sub (continuous_const (y := 1))).matrix_elem i j).norm.tendsto' σ 0
      (by simp)).eventually_le_const (zpow_pos (Nat.cast_pos.2 (Nat.pos_of_neZero p)) _)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (key i)] with σ' h
  exact sameCentre_of_fixes A ((A.fixes_level_iff _).2 fun i j =>
    Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (h i j))) z

variable (H : SiegelInputs p F)
include H

theorem HasRepresentation.of_same (h : HasRepresentation A ρ z) (hz : A.SameRepresentation z z') :
    HasRepresentation A ρ z' := by
  obtain ⟨s, s', ρ', hs, hs', h1, h2⟩ := hz
  obtain ⟨_, _, hp⟩ := exists_isPeriod A (complexEmbedding (none, 1)) hs
  refine (hasRepresentation_iff hs').2 ⟨(h s hs).tendsto, ?_⟩
  filter_upwards [hp.tateRepresentation_eq (H.uniqueness _) (h s hs) h1, h2.apply] with σ e h
  exact e ▸ h

theorem HasRepresentation.isClosed (h : HasRepresentation A ρ z) :
    IsClosed {σ | HasRepresentation A ρ (translate A z σ)} := by
  obtain ⟨s, hs⟩ := A.isLinearSystem.exists_inChart z
  obtain ⟨_, _, hp⟩ := exists_isPeriod A (complexEmbedding (none, 1)) hs
  obtain ⟨N, hN, e⟩ := hp.exists_isClosed (H.uniqueness _) (h s hs)
  simp only [hasRepresentation_iff (inChart_translate A hs _), thetaNull_translate A hs.1,
    e _ ((Group.isUnit _).map A.ρ)]
  exact hN.preimage A.continuous

theorem SameSheet.sameCentre (h : SameSheet A s (ι ∘ z) (ι ∘ z')) (hs : z.InChart A.t s) (hs' : z'.InChart A.t s)
    (hρ : HasRepresentation A ρ z) (hρ' : HasRepresentation A ρ z') : Point.SameCentre A.X A.t z z' := by
  obtain ⟨κ, hκ⟩ := SameLeaf.exists_eq_mul (ι := ι) (ϑ := thetaNull A s z) (ϑ' := thetaNull A s z') (H.uniqueness _)
    (H.faltings _) h.1 ((isHomOn_point hs.chart_le).isThetaNull A hs.1).1
    ((isHomOn_point hs'.chart_le).isThetaNull A hs.1).1 (hρ s hs) (hρ' s hs')
  have key s' (h : s' ∈ A.t) : ι (z (s' / s)) = κ * ι (z' (s' / s)) := by
    obtain ⟨y, rfl⟩ := A.subset_range h
    exact hκ y
  obtain rfl : 1 = κ := by simpa [A.isLinearSystem.ne_zero hs.1] using key s hs.1
  exact ⟨s, hs, hs', fun f hf => ι.injective (h.2 (by simpa using key) f hf)⟩

theorem eventually_sameCentre_of_nearIn
    (hr : ∀ z z' : Point F, (∀ n, NearIn ι (A.level n) A.t s r z z') → SameSheet A s (ι ∘ z) (ι ∘ z'))
    (h : HasRepresentation A ρ z) (h' : HasRepresentation A ρ z') :
    ∀ᶠ n in atTop, ∀ x x', Point.SameCentre A.X A.t z x → Point.SameCentre A.X A.t z' x' → HasRepresentation A ρ x →
      HasRepresentation A ρ x' → NearIn ι (A.level n) A.t s r x x' → Point.SameCentre A.X A.t x x' := by
  have ht := A.isLinearSystem
  by_cases hz : Point.SameCentre A.X A.t z z'
  · exact .of_forall fun _ x x' hx hx' _ _ _ => hx.symm.trans ht (hz.trans ht hx')
  obtain ⟨n, hn⟩ := ((h.isClosed H).prod (h'.isClosed H)).isCompact.elim_directed_cover
    (fun n => {σ | ¬ NearIn ι (A.level n) A.t s r (translate A z σ.1) (translate A z' σ.2)})
    (fun n => isOpen_iff_eventually.2 fun σ hσ => ((eventually_sameCentre_translate z n σ.1).prod_nhds
      (eventually_sameCentre_translate z' n σ.2)).mono fun _ e h => hσ (h.congr (isLinearSystem_level A n) e.1 e.2))
    (fun σ hσ => mem_iUnion.2 <| not_forall.1 fun h => hz <| (sameCentre_translate A z σ.1).trans ht <|
      ((hr _ _ h).sameCentre H (h 0).1 (h 0).2 hσ.1 hσ.2).trans ht (sameCentre_translate A z' σ.2).symm)
    (Monotone.directed_le fun m n hmn _ hσ h => hσ (h.mono (isLinearSystem_level A m) (A.level_mono hmn)))
  filter_upwards [eventually_ge_atTop n] with m hm x x' hx hx' hρ hρ' hnear
  obtain ⟨σ, hσ⟩ := exists_translate A hx
  obtain ⟨σ', hσ'⟩ := exists_translate A hx'
  exact (@hn (σ, σ') ⟨hρ.congr hσ, hρ'.congr hσ'⟩ ((hnear.mono (isLinearSystem_level A n) (A.level_mono hm)).congr
    (isLinearSystem_level A n) (hσ.mono (A.level_le_tower n)) (hσ'.mono (A.level_le_tower n)))).elim

end representation

theorem exists_representatives {K : IntermediateField Qbar F} {t : Set F} (ht : IsLinearSystem K t) {U : Set (Point F)}
    {E : Finset (Point F)} (h : ∀ z ∈ U, ∃ x ∈ E, Point.SameCentre K t z x) :
    ∃ S : Finset (Point F), ↑S ⊆ U ∧ (S : Set (Point F)).Pairwise (fun z z' => ¬ Point.SameCentre K t z z') ∧
      ∀ z ∈ U, ∃ x ∈ S, Point.SameCentre K t x z := by
  let R : Setoid (Point F) := ⟨Point.SameCentre K t, .refl ht, .symm, fun h => h.trans ht⟩
  obtain ⟨S, hS, hb⟩ := exists_subset_bijOn U (Quotient.mk R)
  lift S to Finset (Point F) using hb.finite_iff_finite.2 <| (E.finite_toSet.image (Quotient.mk R)).subset <|
    image_subset_iff.2 fun z hz => (h z hz).imp fun x hx => ⟨hx.1, Quotient.sound hx.2.symm⟩
  exact ⟨S, hS, fun z hz z' hz' hne h => hne (hb.injOn hz hz' (Quotient.sound h)),
    fun z hz => (hb.surjOn ⟨z, hz, rfl⟩).imp fun x hx => ⟨hx.1, Quotient.exact hx.2⟩⟩

variable (T : Tower p F) (H : SiegelInputs p F)
include H

theorem squareInterpolation : T.SquareInterpolation := by
  intro z₀ hz₀
  obtain ⟨r, hr, hsheet⟩ := exists_radius T H
  obtain ⟨u, c, hu, hz, -, hint⟩ := exists_interpolation_of_near T hz₀ hr
  refine ⟨u, c, hu, hz, fun Z hZ hX S hS hp => ?_⟩
  have ht n : IsLinearSystem (Z ⊔ T.level n) T.t := (isLinearSystem_level T.1 n).mono le_sup_right
  have mono : Monotone fun n => Z ⊔ T.level n := monotone_const.sup T.level_mono
  have key (z z' : Point F) s : ∀ᵐ w : Place, (∀ n, NearIn (complexEmbedding w) (T.level n) T.t s r z z') →
      Point.SameCentre T.X T.t z z' := by
    by_cases he : Point.Equivalent T.X₀ T.tower T.t z z'
    · obtain ⟨ρ, h1, h2⟩ := exists_hasRepresentation (T.sameRepresentation (H.uniqueness _) he)
      exact .of_forall fun w h => (hsheet _ _ _ _ h).sameCentre H (h 0).1 (h 0).2 h1 h2
    · filter_upwards [eventually_imp_distrib_left.2 fun h : _ ∧ _ => ae_not_sameLeaf (s := s) T H he h.1 h.2] with w hw h
      exact (hw ⟨(h 0).1, (h 0).2⟩ (hsheet _ _ _ _ h).1).elim
  filter_upwards [S.eventually_all.2 fun z _ => S.eventually_all.2 fun z' _ =>
    T.isLinearSystem.finite.eventually_all.2 fun s _ => key z z' s] with w hw hinf a ha
  have limit {P : ℕ → Prop} {Q : Prop} (hP : Antitone P) (h : (∀ n, P n) → Q) : ∀ᶠ n in atTop, P n → Q := by
    by_cases hQ : Q
    · simp [hQ]
    · obtain ⟨n, hn⟩ := not_forall.1 (mt h hQ)
      exact (eventually_ge_atTop n).mono fun m hm h => (hn (hP hm h)).elim
  have : ∀ᶠ n in atTop, ∀ z ∈ S, ∀ z' ∈ S, (Point.SameCentre (Z ⊔ T.level n) T.t z z' → z = z') ∧
      ∀ s ∈ T.t, NearIn (complexEmbedding w) (T.level n) T.t s r z z' → Point.SameCentre T.X T.t z z' := by
    refine S.eventually_all.2 fun z hz => S.eventually_all.2 fun z' hz' => .and
      (limit (fun _ _ hmn h => h.mono (mono hmn)) fun h => hp.eq hz hz' (not_not.2 ?_))
      (T.isLinearSystem.finite.eventually_all.2 fun s hs =>
        limit (fun m _ hmn h => h.mono (isLinearSystem_level T.1 m) (T.level_mono hmn)) (hw z hz z' hz' s hs))
    rwa [PeriodMap.tower, sup_iSup, Point.sameCentre_iSup mono.directed_le ht]
  obtain ⟨n, hn⟩ := this.exists
  rw [abs_eq_place hinf] at ha ⊢
  obtain ⟨f, hf, h⟩ := hint (complexEmbedding w) _ (IntermediateField.fg_sup hZ (T.level_fg n)) (hX.trans le_sup_left) S hS
    (fun z hz z' hz' => mt (hn z hz z' hz').1) (fun z hz z' hz' h => (h.exists_nearIn (ht n)).elim fun s h =>
      (hn z hz z' hz').2 s h.1 (h.2.mono (isLinearSystem_level T.1 n) le_sup_right)) a ha
  exact ⟨f, T.mem_sup_tower.2 ⟨n, hf⟩, h⟩

theorem classSeparation : T.ClassSeparation := by
  classical
  intro z₀ hz₀
  obtain ⟨r, hr, hsheet⟩ := exists_radius T H
  obtain ⟨u, c, hu, hz, hin, hint⟩ := exists_interpolation_of_near T hz₀ hr
  refine ⟨u, hu, hz, fun z hz => ?_⟩
  have ι := complexEmbedding (none, 1)
  have ht := T.isLinearSystem
  let U := {z' ∈ T.domain u | T.SameRepresentation z z'}
  obtain ⟨ρ, hρ, -⟩ := exists_hasRepresentation
    (T.sameRepresentation (H.uniqueness _) ((T.equivalence (H.uniqueness _)).refl z))
  replace hρ {x} (hx : x ∈ U) := hρ.of_same H hx.2
  obtain ⟨_, hfin⟩ := T.finiteClasses z (hin hz)
  obtain ⟨E, hE, -, hcov⟩ := exists_representatives ht (U := U) fun x hx => hfin x (hin hx.1) hx.2
  obtain ⟨n, hn⟩ := (E.eventually_all.2 fun x hx => E.eventually_all.2 fun x' hx' => ht.finite.eventually_all.2 fun s _ =>
    eventually_sameCentre_of_nearIn H (hsheet ι s) (hρ (hE hx)) (hρ (hE hx'))).exists
  have htn := isLinearSystem_level T.1 n
  choose fibre hfibre using Point.exists_finset_fibre ht (T.level_fg n)
  obtain ⟨S, hS, hp, hrep⟩ := exists_representatives htn (U := U) (E := E.biUnion fibre) fun y hy =>
    (hcov y hy).elim fun x hx => (hfibre x y hx.2).imp fun _ h => ⟨Finset.mem_biUnion.2 ⟨x, hx.1, h.1⟩, h.2⟩
  obtain ⟨m, hm⟩ := exists_gt S.card
  have hm0 : m ≠ 0 := by omega
  obtain ⟨f, hf, hd, hval⟩ := hint ι _ (T.level_fg n) (T.le_level n) S (fun _ h => (hS h).1) hp
    (fun y hy y' hy' h => by
      obtain ⟨s, hs, h⟩ := h.exists_nearIn htn
      obtain ⟨x, hx, e⟩ := hcov y (hS hy)
      obtain ⟨x', hx', e'⟩ := hcov y' (hS hy')
      exact hn x hx x' hx' s hs y y' e e' (hρ (hS hy)) (hρ (hS hy')) h)
    (fun x => if Point.SameCentre T.X T.t z x then (m : Qbar)⁻¹ else 0) (by
      refine (S.sum_le_card_nsmul _ ((m : ℝ) ^ 2)⁻¹ fun x _ => by split_ifs <;> simp).trans ?_
      rw [nsmul_eq_mul]
      exact mul_inv_le_one_of_le₀ (mod_cast hm.le.trans (Nat.le_self_pow two_ne_zero m)) (by positivity))
  refine ⟨(m : Qbar) • f, Submodule.smul_mem _ _ (hd.mem_sections (T.level_le_tower n hf)), fun y hy he => ?_⟩
  obtain ⟨x, hx, e⟩ := hrep y ⟨hy, T.sameRepresentation (H.uniqueness _) he⟩
  have e' := e.mono (T.le_level n)
  rw [Point.value_smul, ← e.value_eq htn (Point.mem_stalk_of_mem_sections htn
    (Subset.trans (hS hx).1 (Point.stalk_mono (T.le_level n))) (hd.mem_sections hf)), hval x hx]
  exact ⟨fun h => by simp [h.trans ht e'.symm, hm0], fun h => by rw [ite_eq_right fun h' => h (h'.trans ht e'), mul_zero]⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
