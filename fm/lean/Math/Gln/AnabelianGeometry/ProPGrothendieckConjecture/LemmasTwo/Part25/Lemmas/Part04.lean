import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
  {V V₁ : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V₁] [Module ℚ_[p] V₁] {H : Type} [AddCommGroup H] [Module ℂ_[p] H]
  {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'}
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
omit [AddCommGroup V₁] [Module ℚ_[p] V₁] in
theorem exists_mem_span_sub_apply_mem {P : V₁ → H} {B : Set (H →ₗ[ℂ_[p]] CurveHomProduct p C)} {f : H} (sp : Submodule.span ℂ_[p] (insert f (Set.range P)) = ⊤) {S : Submodule ℚ_[p] (Fin r → PadicGermSpace p (Qb p) Ω')}
    (hS : ∀ φ, ∀ T ∈ B, ∀ v, linearFormGerms C φ (T (P v)) ∈ S) {w} (h : w ∈ ⨆ T ∈ B, T.range) : ∃ T ∈ Submodule.span ℂ_[p] B, ∀ φ, linearFormGerms C φ (w - T f) ∈ S := by
  rw [iSup_subtype'] at h
  induction h using Submodule.iSup_induction' with
  | mem T _ m =>
    obtain ⟨x, rfl⟩ := m
    obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.1 (sp.ge (Submodule.mem_top (x := x)))
    refine ⟨c • T.1, Submodule.smul_mem _ _ (Submodule.subset_span T.2), ?_⟩
    rw [map_add, map_smul, LinearMap.smul_apply, add_sub_cancel_left]
    induction hz using Submodule.span_induction with
    | mem _ m => obtain ⟨v, rfl⟩ := m; exact fun φ => hS φ _ T.2 v
    | zero => simp
    | add _ _ _ _ a b => intro φ; rw [map_add, map_add]; exact add_mem (a φ) (b φ)
    | smul c _ _ a => intro φ; rw [map_smul, linearFormGerms_smul]; exact a _
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨T, m, a⟩ := a
    obtain ⟨T', m', b⟩ := b
    exact ⟨T + T', add_mem m m', fun φ => by rw [LinearMap.add_apply, add_sub_add_comm, map_add]; exact add_mem (a φ) (b φ)⟩
def coprodSemilinearLine (c : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]) (f : H) (P : V₁ →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H) : V × V₁ →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H where
  toFun x := c x.1 • f + P x.2
  map_add' a b := by rw [Prod.fst_add, Prod.snd_add, map_add, map_add, add_smul, add_add_add_comm]
  map_smul' t a := by rw [Prod.smul_fst, Prod.smul_snd, map_smulₛₗ, map_smulₛₗ, smul_add, smul_assoc]
theorem span_range_coprodSemilinearLine_eq_top {c : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]} {f : H} {P : V₁ →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H} (sp : Submodule.span ℂ_[p] (insert f (Set.range P)) = ⊤) {v} (h : c v ≠ 0) :
    Submodule.span ℂ_[p] (Set.range (coprodSemilinearLine c f P)) = ⊤ := by
  refine top_unique (sp.ge.trans (Submodule.span_le.2 (Set.insert_subset ?_ ?_)))
  · refine (Submodule.smul_mem_iff _ h).1 (Submodule.subset_span ⟨(v, 0), ?_⟩)
    show c v • f + P 0 = _
    rw [map_zero, add_zero]
  · rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ⟨(0, x), ?_⟩
    show c 0 • f + P x = _
    rw [map_zero, zero_smul, zero_add]
theorem intertwines_of_mem_span {L M N : Type} [Field L] [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N] {B : Set (M →ₗ[L] N)} {a : End L M} {b : End L N} (h : ∀ T ∈ B, T ∘ₗ a = b ∘ₗ T) {T}
    (m : T ∈ Submodule.span L B) (x) : T (a x) = b (T x) := by
  induction m using Submodule.span_induction with
  | mem _ m => exact LinearMap.congr_fun (h _ m) x
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
set_option maxHeartbeats 1000000 in
theorem exists_map_factoring_through_inl [IsAlgClosed F] [IsAlgClosed Ω'] {ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]} {g : GaloisGroupOverLine k u →* End ℚ_[p] V} {g₁ : GaloisGroupOverLine k u →* End ℚ_[p] V₁} (cc : IsCyclicCoveringOfLine y π d m) (nw : IsNewPartAction d m ι g) {θ : ℂ_[p]}
    (hθ : IsPrimitiveRoot θ (p ^ (m + 1))) {η : GaloisGroupOverLine k u →* End ℂ_[p] H} {L : Ge (Qb p)⟮u, y⟯ → ℂ_[p]} {f : H} {P : V₁ →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H} {c : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]} {μ : GaloisGroupOverLine k u → ℂ_[p]}
    (L0 : L ≠ 0) (fr : finrank ℚ_[p] V ≤ p ^ m * (p - 1)) (hc : ∀ v, c v • L = fun x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) {v₀} (c0 : c v₀ ≠ 0)
    (cμ : ∀ γ v, c (g γ v) = c v * μ γ) (fμ : ∀ γ, η γ f = μ γ • f) (mL : ∀ γ : GaloisGroupOverLine k u, CarriesFunctionTo γ L (μ γ • L)) (mv : ∀ (γ : GaloisGroupOverLine k u) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v)
    (hd : η d = θ • 1) (sp : Submodule.span ℂ_[p] (insert f (Set.range P)) = ⊤) (eP : ∀ γ v, P (g₁ γ v) = η γ (P v)) {ε B} (mo : IsCurveMotiveRealization C (fun γ => π γ) η (Subfield.closure {θ}) ε B) (n0 : ∃ T ∈ B, T f ≠ 0) :
    ∃ Ψ : Submodule ℚ_[p] (V × V₁ →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω'), S.InertiaActsByCorrespondences₂ π d (fun γ => (g γ).prodMap (g₁ γ)) Ψ ∧ (∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0) ∧
      ((∀ n (W : Submodule ℚ_[p] ((Fin n → V₁) × V)), (∀ w ∈ W, ∀ γ, (g₁ γ ∘ w.1, g γ w.2) ∈ W) → ∀ w ∈ W, (0, w.2) ∈ W) → ∀ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0 → ∃ T ∈ Submodule.span ℂ_[p] B, T f ≠ 0 ∧
        ∃ T₀ : ℂ_[p] →ₗ[ℂ_[p]] CurveHomProduct p C, T₀ 1 = T f ∧ ∀ h (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = φ ∘ LinearMap.toSpanSingleton ℂ_[p] _ L h ∧ linearFormGerms C φ (T₀ h) = (ψ ∘ₗ .inl _ _ _) v) := by
  have rb := completeCurveMapsFreeValues_holds
  have ge := ge_holds
  obtain ⟨σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := mo
  have cv := fun i => (h1 i).1
  have hd : ∀ h, η d h = θ • h := fun h => by rw [hd]; rfl
  have eQ : ∀ γ x, coprodSemilinearLine c f P ((g γ).prodMap (g₁ γ) x) = η γ (coprodSemilinearLine c f P x) := fun γ x => by
    show c (g γ x.1) • f + P (g₁ γ x.2) = η γ (c x.1 • f + P x.2)
    rw [map_add, map_smul, fμ, cμ, eP, mul_smul]
  have i0 : ∀ v, coprodSemilinearLine c f P (v, 0) = c v • f := fun v => by
    show c v • f + P 0 = _
    rw [map_zero, add_zero]
  have sQ := span_range_coprodSemilinearLine_eq_top sp c0
  generalize coprodSemilinearLine c f P = Q at eQ i0 sQ
  have ev : ∀ e, ∀ T ∈ B, ∀ v, T (Q ((g e).prodMap (g₁ e) v)) = ρ e (T (Q v)) := fun e T m v => (congrArg T (eQ e v)).trans (LinearMap.congr_fun ((h2 e).2.2 T m) (Q v))
  have hR := fun γ => actsOnGermsByMatrix_of_symmetry rb ge cv (h2 γ).1 (b := fun i => ⟨(a γ i, (π γ).toRingEquiv), ((h2 γ).1 i).1⟩) fun _ => ⟨rfl, rfl⟩
  obtain ⟨A, mA, eA, a2⟩ := exists_matrix_id_on_images rb cv sQ hθ (D := ρ d) (by have : actsOnGermsByMatrix C (π d) _ := hR d; rwa [cc.2.2.2.2.1] at this) h3 h6
  have a1 : ∀ ψ ∈ linearFormOfValuesSpan Q B, ∀ v, ψ v = A (ψ v) := fun ψ => linearFormOfValuesSpan_apply_comm (D := 1) fun f T m v => by
    obtain ⟨w, e⟩ : T (Q v) ∈ ε.range := h6.ge (Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem m ⟨_, rfl⟩))
    refine (congrArg (linearFormGerms C f) ?_).trans (eA f (T (Q v)) ((ev d T m v).symm.trans ((congrArg T ((eQ d v).trans (hd _))).trans (T.map_smul _ _))))
    exact e.symm.trans ((LinearMap.congr_fun h4 w).symm.trans (congrArg ε e))
  obtain ⟨T₁, m₁, n₁⟩ := n0
  have dθ : μ d = θ := smul_left_injective ℂ_[p] (fun o => n₁ (by rw [o, map_zero]) : f ≠ 0) ((fμ d).symm.trans (hd f))
  refine ⟨linearFormOfValuesSpan Q B, tg_of_projector_onto_ranges h1 (fun e => (h2 e).1) ev (fun v => (eQ d v).trans (hd _)) h5 mA a1 a2, ?_, fun cl ψ mψ ψ0 => ?_⟩
  · by_contra! n
    refine smul_ne_zero c0 n₁ (eq_of_linearFormGerms_eq rb ge cv fun φ => ?_)
    rw [map_zero, ← map_smul, ← i0]
    exact LinearMap.congr_fun (n _ (Submodule.subset_span ⟨φ, T₁, m₁, rfl⟩)) v₀
  choose R _ eR using hR
  have eψ : ∀ γ v, (ψ ∘ₗ .inl _ _ _) (g γ v) = R γ ((ψ ∘ₗ .inl _ _ _) v) := fun γ v => by
    simpa using linearFormOfValuesSpan_apply_comm (D := (g γ).prodMap (g₁ γ)) (A := R γ) (fun f T m v => (congrArg (linearFormGerms C f) (ev γ T m v)).trans (eR γ f _)) mψ (v, 0)
  have aψ : ∀ v, (ψ ∘ₗ .inl _ _ _) v = A ((ψ ∘ₗ .inl _ _ _) v) := fun v => a1 ψ mψ _
  have gψ : ∀ v i, (ψ ∘ₗ .inl _ _ _) v i ∈ GermSpanOfClasses p (C i) := fun v => linearFormOfValuesSpan_apply_mem_germSpan rb cv mψ _
  generalize ψ ∘ₗ LinearMap.inl ℚ_[p] V V₁ = ψ₀ at ψ0 eψ aψ gψ ⊢
  obtain ⟨fd, cy, -⟩ := v1_of rb p F k u y π d m V ι g cc nw
  have iψ : ψ₀.ker = ⊥ := by_contra fun o => ψ0 (LinearMap.ker_eq_top.1 (eq_top_of_stable_of_min_dim cy fr (fun x m => LinearMap.mem_ker.2 (by rw [eψ, LinearMap.mem_ker.1 m, map_zero])) o))
  obtain ⟨T₀, hT⟩ := j1_T rb ge cv nw.1 (P := c) (J := LinearMap.toSpanSingleton ℂ_[p] _ L) (D := fun i v => g (d ^ i) v) hc
    (top_unique fun x _ => by simpa [c0] using Submodule.smul_mem _ (x * (c v₀)⁻¹) (Submodule.subset_span (R := ℂ_[p]) (Set.mem_range_self (f := c) v₀))) gψ
  have eT : ∀ γ, ρ γ (T₀ 1) = μ γ • T₀ 1 := fun γ => eq_of_linearFormGerms_eq rb ge cv fun φ => by
    obtain ⟨v, b, b'⟩ := hT 1 φ
    obtain ⟨v', e, e'⟩ := hT (μ γ • 1) φ
    rw [LinearMap.toSpanSingleton_apply, one_smul] at b
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one] at e
    rw [← map_smul, e', eR, b', mv γ v v' (fun x z o => (congrFun e z).trans ((congrArg φ (mL γ x z o)).trans (congrFun b x).symm)), eψ]
  have rg : T₀ 1 ∈ ⨆ T ∈ B, T.range := h6.le ⟨T₀ 1, eq_of_linearFormGerms_eq rb ge cv fun φ => by
    obtain ⟨v, -, b⟩ := hT 1 φ
    rw [eA φ _ (dθ ▸ eT d), b, ← aψ]⟩
  obtain ⟨T, mT, hS⟩ := exists_mem_span_sub_apply_mem sp (S := Submodule.span ℚ_[p] {x | ∃ ψ : V₁ →ₗ[ℚ_[p]] _, (∀ γ v, ψ (g₁ γ v) = R γ (ψ v)) ∧ ∃ v, ψ v = x}) (fun φ T m v => Submodule.subset_span
    ⟨linearFormOfValues P φ T, fun γ v => (congrArg (linearFormGerms C φ) ((congrArg T (eP γ v)).trans (LinearMap.congr_fun ((h2 γ).2.2 T m) (P v)))).trans (eR γ φ _), v, rfl⟩) rg
  have ew : ∀ γ, ρ γ (T₀ 1 - T f) = μ γ • (T₀ 1 - T f) := fun γ => by rw [map_sub, eT, ← intertwines_of_mem_span (h2 γ).2.2 mT, fμ, map_smul, smul_sub]
  have z : T₀ 1 = T f := sub_eq_zero.1 ((smul_eq_zero_iff_right c0).1 (eq_of_linearFormGerms_eq rb ge cv fun φ => by
    rw [map_zero]
    refine image_eq_zero_of_mem_other_images (R := R) cl (b := linearFormOfValues c φ (LinearMap.toSpanSingleton ℂ_[p] _ (T₀ 1 - T f))) (fun γ v => ?_) (v := v₀) (hS (φ ∘ₗ LinearMap.mulLeft _ (c v₀)))
    show linearFormGerms C φ (c _ • _) = R γ (linearFormGerms C φ (c v • _))
    rw [← eR, (ρ γ).map_smul, ew, cμ, mul_smul]))
  refine ⟨T, mT, fun o => L0 (funext fun x => ?_), T₀, z, hT⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => ?_
  obtain ⟨v, b, b'⟩ := hT 1 φ
  rw [z, o, map_zero] at b'
  rw [LinearMap.ker_eq_bot'.1 iψ v b'.symm, map_zero, LinearMap.toSpanSingleton_apply, one_smul] at b
  exact (congrFun b x).symm
set_option maxHeartbeats 1000000 in
theorem local_aux_statement_of_previous (lg : LG') : LC := by
  intro p _ F _ _ _ k u π
  obtain ⟨𝓕, nb, sh, lg⟩ := lg p F k u π
  refine ⟨𝓕, nb, sh, fun y d δ m V₁ _ _ g₁ cc tm rs Y θ τ H _ _ η l f P hY hθ l0 eg hd sp sy Ω' _ _ _ r C ε B mo n0 => ?_⟩
  obtain rfl : Y = fun _ => (Qb p)⟮u, y⟯ := funext fun i => by rw [Subsingleton.elim i 0, hY]
  obtain ⟨V, _, _, ι, g, nw⟩ := ((v0_holds p F k u y).2 π d m cc).2
  obtain ⟨L0, fr, c, hc, ⟨v₀, c0⟩, hμ⟩ := exists_coordinate_on_line cc nw hθ l0 eg fun γ => (sy γ).1
  choose μ lμ cμ using hμ
  have mv : ∀ (γ : GaloisGroupOverLine k u) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v := fun γ v v' h => nw.1 (j1_mv γ.toRingEquiv (fun z => (((sy γ).1 0).2.1 z).2) h (nw.2.1 γ v))
  have mL : ∀ γ : GaloisGroupOverLine k u, CarriesFunctionTo γ (l 0).1 (μ γ • (l 0).1) := fun γ a b o => by
    have := ((sy γ).1 0).2.2 l a b o
    rw [lμ] at this
    exact this
  obtain ⟨Ψ, tg, ne, fin⟩ := exists_map_factoring_through_inl cc nw hθ L0 fr hc c0 cμ (fun γ => (sy γ).2.1 _ (lμ γ)) mL mv hd sp (fun γ => (sy γ).2.2) mo n0
  obtain ⟨e1, e2⟩ := lg y d δ m V₁ g₁ cc tm rs V ι g nw fr
  obtain ⟨_, _, _, h1, -⟩ := mo
  filter_upwards [e1, e2 Ω' r Ψ tg ne] with X a b ng
  obtain ⟨ψ, mψ, ψ0, pr⟩ := b ng
  obtain ⟨T, mT, t0, T₀, z, hT⟩ := fin (a ng) ψ mψ ψ0
  obtain ⟨K₀, K₁, hK⟩ := j1_fin completeCurveMapsFreeValues_holds ge_holds AbsoluteGenusZero.N.liftingStatement_holds cc.2.2.1 (fun i => (h1 i).1) (j := LinearMap.toSpanSingleton ℂ_[p] _ l) (fun _ => rfl) hT pr
  refine ⟨T, mT, t0, K₀.image Subtype.val, Finset.univ.biUnion fun i => (K₁ i).image Subtype.val, fun G s q s' q' x s1 s2 f1 f2 e => ?_⟩
  rw [← z, ← map_smul]
  refine (hK G s q s' q' s1 s2 (fun z o => f1 _ (Finset.mem_image_of_mem _ o)) (fun i z o => f2 i _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩) z.2) 1 _ ?_).symm
  rw [map_smul, LinearMap.toSpanSingleton_apply, one_smul, e]
theorem first_aux_extension_statement_holds : OfS' := local_aux_statement_of_previous
end ProPGrothendieck.MotivicMarkedExtensions.S
