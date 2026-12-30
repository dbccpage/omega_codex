import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Filter
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {s : X.Au} {t : X.Ω}
def tsM (s : X.Au) (M : IntermediateField (Qb p) X.Ω) : IntermediateField (Qb p) X.Ω :=
  (M.toSubfield.comap (s⁻¹ : X.Au).toRingEquiv.toRingHom).toIntermediateField fun a => by
    change s⁻¹ (X.c a) ∈ M
    rw [← c_res_eq_apply_c]; exact M.algebraMap_mem _
theorem mem_tsM_iff_inv_apply_mem {M : IntermediateField (Qb p) X.Ω} {z : X.Ω} : z ∈ tsM s M ↔ s⁻¹ z ∈ M := Iff.rfl
theorem au_inv_apply_apply (s : X.Au) (z : X.Ω) : s⁻¹ (s z) = z := s.symm_apply_apply z
theorem apply_inv_apply_self (s : X.Au) (z : X.Ω) : s (s⁻¹ z) = z := s.apply_symm_apply z
theorem apply_mem_tsM_iff {M : IntermediateField (Qb p) X.Ω} (z : X.Ω) : s z ∈ tsM s M ↔ z ∈ M := by rw [mem_tsM_iff_inv_apply_mem, au_inv_apply_apply]
theorem conj_mem_fx_iff {T T' : Set X.Ω} (h : ∀ z, s z ∈ T' ↔ z ∈ T) {γ : X.Au} : s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup T' ↔ γ ∈ X.PointwiseFixingSubgroup T := by
  rw [mem_Fx_iff_forall_apply_eq, mem_Fx_iff_forall_apply_eq, s.surjective.forall]
  simp only [h, AlgEquiv.mul_apply, au_inv_apply_apply, s.injective.eq_iff]
theorem mem_fixing_iff_conj_mem_fixing {T T' : Set X.Ω} (h : ∀ z, s z ∈ T' ↔ z ∈ T) {γ : X.Au} : γ ∈ X.PointwiseFixingSubgroup T' ↔ s⁻¹ * γ * s ∈ X.PointwiseFixingSubgroup T := by
  rw [← conj_mem_fx_iff h]; simp [mul_assoc]
theorem au_conj_surjective (s : X.Au) : Function.Surjective fun γ : X.Au => s * γ * s⁻¹ := (MulAut.conj s).surjective
theorem conj_smul_smul_eq_iff (s γ : X.Au) (V W : X.ValuationRings) : (s * γ * s⁻¹) • s • V = s • W ↔ γ • V = W := by
  rw [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
theorem apply_mem_image_iff₂ (T : Set X.Ω) (z : X.Ω) : s z ∈ s '' T ↔ z ∈ T := s.injective.mem_set_image
theorem apply_mem_constants_iff (z : X.Ω) : s z ∈ X.ConstantField₃ ↔ z ∈ X.ConstantField₃ := by rw [← isAlgebraic_padic_iff_mem_Cs, ← isAlgebraic_padic_iff_mem_Cs]; exact isAlgebraic_algHom_iff s.toAlgHom s.injective
theorem apply_mem_insert_constants_iff (hs : s t = t) (z : X.Ω) : s z ∈ insert t X.ConstantField₃ ↔ z ∈ insert t X.ConstantField₃ := by
  rw [Set.mem_insert_iff, Set.mem_insert_iff, apply_mem_constants_iff]; conv_lhs => rw [← hs, s.injective.eq_iff]
theorem smul_valuation_apply_le_iff {V : X.ValuationRings} {f g : X.Ω} : (s • V).valuation (s f) ≤ (s • V).valuation (s g) ↔ V.valuation f ≤ V.valuation g := by
  simp only [ValuationSubring.valuation_le_iff, Subtype.exists, exists_prop, s.surjective.exists (p := fun a => a ∈ s • V ∧ _), apply_mem_smul_valuationSubring_iff, ← map_mul, s.injective.eq_iff]
theorem smul_valuation_apply_eq_iff {V : X.ValuationRings} {f g : X.Ω} : (s • V).valuation (s f) = (s • V).valuation (s g) ↔ V.valuation f = V.valuation g := by
  simp only [le_antisymm_iff, smul_valuation_apply_le_iff]
theorem pl_smul_iff {V : X.ValuationRings} : IsPlaceTrivialOnConstants ℚ_[p] (s • V) ↔ IsPlaceTrivialOnConstants ℚ_[p] V := ⟨fun h => by simpa using Pl_smul_valuationSubring h s⁻¹, fun h => Pl_smul_valuationSubring h s⟩
theorem ev_smul_eq_res_ev (hs : s t = t) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) : X.ev (s • V) t = X.res s (X.ev V t) := by
  rw [← ev_smul_apply_eq_res_ev v s m, hs]
theorem mem_smul_iff_of_fixed (hs : s t = t) {V : X.ValuationRings} : t ∈ s • V ↔ t ∈ V := by conv_lhs => rw [← hs, apply_mem_smul_valuationSubring_iff]
theorem smul_mem_pp_iff (hs : s t = t) {Z Z' : Set (Qb p)} (h : ∀ a, X.res s a ∈ Z' ↔ a ∈ Z) {V : X.ValuationRings} : s • V ∈ X.PP t Z' ↔ V ∈ X.PP t Z := by
  simp only [ClosedCurveField.PP, Set.mem_ofPred_eq, pl_smul_iff, mem_smul_iff_of_fixed hs]
  exact and_congr_right fun v => and_congr_right fun m => by rw [ev_smul_eq_res_ev hs v m, h]
theorem smul_mem_pp_image_iff (hs : s t = t) (Z : Set (Qb p)) {V : X.ValuationRings} : s • V ∈ X.PP t (X.res s '' Z) ↔ V ∈ X.PP t Z :=
  smul_mem_pp_iff hs fun _ => (X.res s).injective.mem_set_image
theorem smul_mem_pp_compl_image_iff (hs : s t = t) (Z : Set (Qb p)) {V : X.ValuationRings} : s • V ∈ X.PP t (X.res s '' Z)ᶜ ↔ V ∈ X.PP t Zᶜ :=
  smul_mem_pp_iff hs fun _ => not_congr (X.res s).injective.mem_set_image
theorem uniformizer_smul_apply_iff {T T' : Set X.Ω} (h : ∀ z, s z ∈ T' ↔ z ∈ T) {V : X.ValuationRings} {u : X.Ω} : IsUniformiserIn X T' (s • V) (s u) ↔ IsUniformiserIn X T V u := by
  simp only [IsUniformiserIn, s.surjective.forall (p := fun w => w ∈ T' → _), h, valuation_smul_apply_lt_one_iff, smul_valuation_apply_le_iff]
theorem sub_ev_smul_eq_apply_sub_ev (hs : s t = t) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) : t - X.c (X.ev (s • V) t) = s (t - X.c (X.ev V t)) := by
  rw [ev_smul_eq_res_ev hs v m, c_res_eq_apply_c, map_sub, hs]
theorem gn_transport_aut {M : IntermediateField (Qb p) X.Ω} {n : ℕ} (h : IsFunctionFieldOfGenus (Qb p) M n) : IsFunctionFieldOfGenus (Qb p) (tsM s M) n := by
  let e : M ≃+* tsM s M :=
    { toFun := fun z => ⟨s z, (apply_mem_tsM_iff _).2 z.2⟩
      invFun := fun z => ⟨s⁻¹ z, z.2⟩
      left_inv := fun z => Subtype.ext (au_inv_apply_apply s _)
      right_inv := fun z => Subtype.ext (apply_inv_apply_self s _)
      map_mul' := fun a b => Subtype.ext (map_mul s _ _)
      map_add' := fun a b => Subtype.ext (map_add s _ _) }
  exact ((genusBasicProperties_holds (Qb p) M (tsM s M) n h).1 (X.res s).toRingEquiv e (fun c => Subtype.ext (c_res_eq_apply_c s c).symm) n).2 rfl
theorem relfinrank_adjoin_tsM (hs : s t = t) (M : IntermediateField (Qb p) X.Ω) : relfinrank (Qb p)⟮t⟯ (tsM s M) = relfinrank (Qb p)⟮t⟯ M := by
  have k : ∀ s : X.Au, s⁻¹ t = t → (Qb p)⟮t⟯ ≤ tsM s (Qb p)⟮t⟯ := fun s h => adjoin_simple_le_iff.2 (by rw [mem_tsM_iff_inv_apply_mem, h]; exact mem_adjoin_simple_self _ _)
  have e : tsM s (Qb p)⟮t⟯ = (Qb p)⟮t⟯ := le_antisymm (fun z m => by
    have := k s⁻¹ (by simpa using hs) (mem_tsM_iff_inv_apply_mem.1 m)
    rwa [mem_tsM_iff_inv_apply_mem, inv_inv, apply_inv_apply_self] at this) (k s (by conv_lhs => rw [← hs, au_inv_apply_apply]))
  conv_lhs => rw [← e]
  exact Subfield.relfinrank_comap_comap_eq_relfinrank_of_surjective _ _ _ (s⁻¹ : X.Au).surjective
def tsK (M : Set X.Ω) (R : X.ValuationRings → Prop) (γ : X.PointwiseFixingSubgroup M) : Prop := ∀ N : Subgroup (X.PointwiseFixingSubgroup M), N.Normal → (∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) → (∃ j, N.index = p ^ j) →
    (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → R V → ∀ s : X.PointwiseFixingSubgroup M, s.1 • V = V → s ∈ N) → γ ∈ N
theorem tsK_conj_of_tsK {M M' : Set X.Ω} (h : ∀ z, s z ∈ M' ↔ z ∈ M) {R R' : X.ValuationRings → Prop} (r : ∀ V, R V → R' (s • V)) {γ : X.PointwiseFixingSubgroup M} {γ' : X.PointwiseFixingSubgroup M'}
    (e : γ'.1 = s * γ * s⁻¹) (k : tsK M R γ) : tsK M' R' γ' := by
  rintro N n ⟨S, f, l⟩ ⟨j, i⟩ u
  let φ : X.PointwiseFixingSubgroup M →* X.PointwiseFixingSubgroup M' := (((MulAut.conj s).toMonoidHom).comp (X.PointwiseFixingSubgroup M).subtype).codRestrict _ fun δ => (conj_mem_fx_iff h).2 δ.2
  have hφ : ∀ δ, (φ δ).1 = s * δ * s⁻¹ := fun _ => rfl
  have su : Function.Surjective φ := fun δ => ⟨⟨_, (mem_fixing_iff_conj_mem_fixing h).1 δ.2⟩, Subtype.ext (by simp [hφ, mul_assoc])⟩
  rw [show γ' = φ γ from Subtype.ext e]
  refine k (N.comap φ) inferInstance ⟨s ⁻¹' S, f.preimage s.injective.injOn, fun δ m => l ((conj_mem_fx_iff (T := s ⁻¹' S) fun _ => Iff.rfl).2 m)⟩
    ⟨j, by rw [N.index_comap_of_surjective su, i]⟩ fun V v a δ d => u (s • V) (pl_smul_iff.2 v) (r V a) _ ((conj_smul_smul_eq_iff _ _ _ _).2 d)
theorem tsK_conj_iff {M M' : Set X.Ω} (h : ∀ z, s z ∈ M' ↔ z ∈ M) {R R' : X.ValuationRings → Prop} (r : ∀ V, R' (s • V) ↔ R V) {γ : X.PointwiseFixingSubgroup M} {γ' : X.PointwiseFixingSubgroup M'}
    (e : γ.1 = s⁻¹ * γ' * s) : tsK M R γ ↔ tsK M' R' γ' :=
  ⟨tsK_conj_of_tsK h (fun V => (r V).2) (by simp [e, mul_assoc]), tsK_conj_of_tsK (s := s⁻¹) (fun z => by rw [← h, apply_inv_apply_self]) (fun V a => (r _).1 (by simpa using a)) (by simp [e])⟩
theorem exists_limit_point_frequently_eqOn (ht : Transcendental (Qb p) t) (f : ℕ → X.Au) (hf : ∀ k, f k t = t) : ∃ x : X.Au, ∀ T : Set X.Ω, T.Finite → ∃ᶠ k in atTop, ∀ z ∈ T, f k z = x z := by
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  have : CharZero ℚ_[p]⟮t⟯ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have := isGalois_of_isAlgClosed_charZero ℚ_[p]⟮t⟯ X.Ω
  have m : ∀ k, f k ∈ X.PointwiseFixingSubgroup (ℚ_[p]⟮t⟯ : IntermediateField ℚ_[p] X.Ω) := fun k => (Fx_adjoin_eq (X := X) {t}).ge (mem_Fx_iff_forall_apply_eq.2 (by simpa using hf k))
  let g : ℕ → (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) := fun k => (galEquivFixingSubgroup _).symm ⟨f k, m k⟩
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map g atTop)
  refine ⟨galEquivFixingSubgroup _ x, fun T hT => ?_⟩
  have o : ⋂ z ∈ T, (fun y => x⁻¹ * y) ⁻¹' (MulAction.stabilizer (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) z) ∈ nhds x :=
    (biInter_mem hT).2 fun z _ => ((stabilizer_isOpen_of_isIntegral z).preimage (by fun_prop)).mem_nhds (by simp)
  refine (frequently_map.1 (clusterPt_iff_frequently.1 hx _ o)).mono fun k h z a => ?_
  have := Set.mem_iInter₂.1 h z a
  rw [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this
  exact this
end ProPGrothendieck.SurfaceActionWeightCriterion
