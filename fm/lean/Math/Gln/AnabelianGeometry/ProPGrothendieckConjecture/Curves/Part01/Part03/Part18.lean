import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FunctionFieldOverItself
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField
theorem isOpen_of_openSubgroup_mul_mem {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (O : OpenSubgroup Q) {S : Set Q} (h : ∀ o ∈ O, ∀ g ∈ S, o * g ∈ S) : IsOpen S :=
  isOpen_iff_mem_nhds.2 fun g m => mem_of_superset ((O.isOpen.preimage (continuous_mul_const g⁻¹)).mem_nhds (show g * g⁻¹ ∈ O by simp)) fun x o => by simpa using h _ o g m
theorem eventually_filled_marks_preserved {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Group E] [TopologicalSpace E] {κ : E →* MulAut Q} (kc : Continuous fun z : E × Q => κ z.1 z.2)
    {𝓘 F : Set (Set Q)} (cy : ∀ H ∈ 𝓘, ∃ u : Q, H = closure (Subgroup.zpowers u : Set Q)) (ml : ∀ H ∈ 𝓘, ∀ H' ∈ 𝓘, ∀ y ∈ H, y ∈ H' → y ≠ 1 → H = H') (cj : ∀ H ∈ 𝓘, ∀ g, (fun q => g * q * g⁻¹) '' H ∈ 𝓘)
    (f1 : F.Finite) (f2 : F ⊆ 𝓘) (f3 : ∀ H ∈ 𝓘, H ⊆ {1} ∨ ∃ H₀ ∈ F, ∃ g, H = (fun q => g * q * g⁻¹) '' H₀) (kp : ∀ e, ∀ y ∈ ⋃₀ 𝓘, κ e y ∈ ⋃₀ 𝓘)
    (O : OpenSubgroup Q) {R : Set Q → Prop} (r : ∀ H, R H → ∀ o ∈ O, R ((fun q => o * q * o⁻¹) '' H)) : ∀ᶠ e in 𝓝 1, ∀ H ∈ 𝓘, R H → ∀ y ∈ H, y = 1 ∨ ∃ H', R H' ∧ κ e y ∈ H' := by
  choose! u hu using cy
  let A : Set Q → Set Q := fun H => {g | R ((fun q => g * q * g⁻¹) '' H)}
  have a : ∀ H, ∀ o ∈ O, ∀ g ∈ A H, o * g ∈ A H := fun H o m g n => by
    have := r _ n o m
    rw [Set.image_image] at this
    simpa only [A, Set.mem_ofPred_eq, mul_inv_rev, mul_assoc] using this
  have a1 : ∀ H, IsClosed (A H) := fun H => ⟨isOpen_of_openSubgroup_mul_mem O fun o m g n k => n (by simpa using a H _ (inv_mem m) _ k)⟩
  have b : IsClosed (⋃ H ∈ F, (fun z : Q × Q => z.1 * z.2 * z.1⁻¹) '' ((A H)ᶜ ×ˢ H)) := f1.isClosed_biUnion fun H m =>
    (((isOpen_of_openSubgroup_mul_mem O (a H)).isClosed_compl.prod (hu H (f2 m) ▸ isClosed_closure)).isCompact.image (by fun_prop)).isClosed
  have um : ∀ H ∈ 𝓘, u H ∈ H := fun H m => (hu H m).ge (subset_closure (Subgroup.mem_zpowers _))
  have c : ∀ H ∈ F, ∀ᶠ e in 𝓝 (1 : E), ∀ g ∈ A H, u H ≠ 1 → κ e (g * u H * g⁻¹) ∉ ⋃ H ∈ F, (fun z : Q × Q => z.1 * z.2 * z.1⁻¹) '' ((A H)ᶜ ×ˢ H) := fun H m =>
    (a1 H).isCompact.eventually_forall_of_forall_eventually fun g n => by
      by_cases o : u H = 1
      · exact .of_forall fun _ k => (k o).elim
      refine mem_of_superset ((b.isOpen_compl.preimage (f := fun z : E × Q => κ z.1 (z.2 * u H * z.2⁻¹)) (kc.comp (f := fun z : E × Q => (z.1, z.2 * u H * z.2⁻¹)) (by fun_prop))).mem_nhds fun k => ?_) fun _ k _ => k
      obtain ⟨H', m', ⟨g', y⟩, ⟨n', y1⟩, y2⟩ := Set.mem_iUnion₂.1 k
      refine n' (show R _ from ml _ (cj H (f2 m) g) _ (cj H' (f2 m') g') _ ⟨_, um H (f2 m), rfl⟩ ⟨y, y1, by simpa using y2⟩ (by simpa using o) ▸ n)
  refine ((eventually_all_finite f1).2 c).mono fun e c H m₀ n y k => ?_
  obtain o | ⟨H, m, g, rfl⟩ := f3 H m₀
  · exact .inl (o k)
  obtain ⟨y, k, rfl⟩ := k
  rw [hu H (f2 m)] at k
  by_cases o : u H = 1
  · left
    simpa [o] using k
  obtain ⟨H', m', k'⟩ := kp e _ ⟨_, cj H (f2 m) g, u H, um H (f2 m), rfl⟩
  refine .inr ⟨H', ?_, ?_⟩
  · obtain t | ⟨H', m₁, g', rfl⟩ := f3 H' m'
    · exact (o (by simpa using t k')).elim
    obtain ⟨y', k', t⟩ := k'
    exact by_contra fun s => c H m g n o (Set.mem_iUnion₂.2 ⟨H', m₁, (g', y'), ⟨s, k'⟩, t⟩)
  rw [hu H' m'] at k' ⊢
  exact closure_minimal (t := ((Subgroup.zpowers (u H')).topologicalClosure.comap (κ e * MulAut.conj g).toMonoidHom : Subgroup Q)) (Subgroup.zpowers_le_of_mem k')
    (isClosed_closure.preimage (kc.comp (f := fun z : Q => (e, g * z * g⁻¹)) (by fun_prop))) k
open AbsoluteGrothendieck.ResiduesAndForms.C.Res in
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp Ine) in
theorem marks_conj_stable_and_finite {p : ℕ} [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    {L : IntermediateField (PadicAlgCl p) Ω} {C 𝓘} {h : Ge L →* Q} (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 L C h) :
    (∀ H ∈ 𝓘, ∃ u : Q, H = closure (Subgroup.zpowers u : Set Q)) ∧ (∀ H ∈ 𝓘, ∀ H' ∈ 𝓘, ∀ y ∈ H, y ∈ H' → y ≠ 1 → H = H') ∧ (∀ H ∈ 𝓘, ∀ g, (fun q => g * q * g⁻¹) '' H ∈ 𝓘) ∧
    ∃ F : Set (Set Q), F.Finite ∧ F ⊆ 𝓘 ∧ ∀ H ∈ 𝓘, H ⊆ {1} ∨ ∃ H₀ ∈ F, ∃ g, H = (fun q => g * q * g⁻¹) '' H₀ := by
  obtain ⟨⟨c, h1, h2, h3⟩, n⟩ := q2_gh mc
  obtain ⟨-, -, -, -, -, rfl⟩ := mc
  have := algebraicClosure.isAlgClosure (PadicAlgCl p) Ω
  have := IsAlgClosure.isAlgClosed (PadicAlgCl p) (K := algebraicClosure (PadicAlgCl p) Ω)
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : MeasureValuedCocycles.Pf Q := {}
  have := c.2.2.2.1
  have := hs_gal L
  obtain ⟨⟨_, _, _, _, -⟩, al, -, -, ψ, S, q1, -, q2, -, q3⟩ := geometricGroup_comparison p _ Ω L C c
  let D := ForallProSigmaSurfaceQuotients.functionFieldOverSelf (algebraicClosure (PadicAlgCl p) Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) Ω
  let π := h.comp ψ.toMonoidHom
  have hπ : Grp p S π := ⟨h1.comp q1, h2.comp ψ.surjective, fun γ => (SetLike.ext_iff.1 h3 _).trans (q3 γ)⟩
  let f := fun (W : ValuationSubring Ω) (hW : IsPlaceTrivialOnConstants (PadicAlgCl p) W) => (⟨W.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω), fun c => hW.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => hW.1
    (valuationSubring_eq_top_of_isAlgebraic (A := CurvesBelowTowersStatements.GeometricFunctionField L) W fun a => (show a ∈ W.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω) from e ▸ trivial))⟩ : Place (algebraicClosure (PadicAlgCl p) Ω) (CurvesBelowTowersStatements.GeometricFunctionField L))
  have key : ∀ W hW, AbsoluteGenusZero.InertiaImage h W = π '' {δ | Ine (f W hW) W δ} := fun W hW => Set.ext fun u => by
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨δ, rfl⟩ := ψ.surjective s
      exact ⟨δ, ⟨rfl, fun z => by rw [← q2]; exact ((MarkedLine.stabilizes_iff_inertia (AbsoluteGenusZero.trdeg_eq_one_of_isCurve c) hW _).2 hs z).symm⟩, rfl⟩
    · rintro ⟨δ, hδ, rfl⟩
      exact ⟨ψ δ, (MarkedLine.stabilizes_iff_inertia (AbsoluteGenusZero.trdeg_eq_one_of_isCurve c) hW _).1 fun z => by rw [q2]; exact (hδ.2 z).symm, rfl⟩
  have H := fun V hV => ForallProSigmaSurfaceQuotients.exists_ker_conj_valuationSubring_of_inertia_image_eq (C := D) hπ n (V := f V hV) (O := V) rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    obtain ⟨e, he⟩ := (H V hV).1
    exact ⟨_, (key V hV).trans (he.trans (ForallProSigmaSurfaceQuotients.range_eq_closure_zpowers e.toMonoidHom e.continuous))⟩
  · rintro _ ⟨V, hV, rfl⟩ _ ⟨W, hW, rfl⟩ y a₀ b o
    obtain ⟨δ, a, rfl⟩ := (key V hV).le a₀
    obtain ⟨δ', a', b⟩ := (key W hW).le b
    obtain ⟨m, m1, m2⟩ := (H V hV).2 _ W δ δ' a a' b.symm o
    have := AbsoluteGenusZero.iv_eq_conj_image (h := h) (ψ m) fun z => (Iff.of_eq (congrArg (· ∈ W) (q2 m z))).trans (m2 z)
    rw [show h (ψ m) = 1 from m1] at this
    simpa [AbsoluteGenusZero.InertiaImage] using this.symm
  · rintro _ ⟨V, hV, rfl⟩ g
    obtain ⟨s, rfl⟩ := h2 g
    obtain ⟨W, w, e⟩ := AbsoluteGenusZero.exists_place_apply_mem_iff hV s
    exact ⟨W, w, (AbsoluteGenusZero.iv_eq_conj_image s e).symm⟩
  choose! V v using fun (a : ValuationSubring L) (o : ∃ V, IsPlaceTrivialOnConstants (PadicAlgCl p) V ∧ V.comap (algebraMap L Ω) = a) => o
  refine ⟨(fun a => AbsoluteGenusZero.InertiaImage h (V a)) '' {a ∈ C | ∃ V, IsPlaceTrivialOnConstants (PadicAlgCl p) V ∧ V.comap (algebraMap L Ω) = a}, (c.2.2.2.2.sep _).image _, ?_, ?_⟩
  · rintro _ ⟨a, m, rfl⟩
    exact ⟨_, (v a m.2).1, rfl⟩
  rintro _ ⟨W, w, rfl⟩
  by_cases o : W.comap (algebraMap L Ω) ∈ C
  · obtain ⟨g, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ _ W (v _ ⟨W, w, rfl⟩).2
    exact .inr ⟨_, ⟨_, ⟨o, W, w, rfl⟩, rfl⟩, _, AbsoluteGenusZero.iv_eq_conj_image ⟨g, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed L g⟩ e⟩
  · left
    rintro _ ⟨s, m, rfl⟩
    exact h3.ge (Subgroup.mem_sInf.2 fun U k => k.2.2.2 W w o s m)
theorem exists_extension_of_filled_layer {K κ Q E P : Type} [Field K] [Field κ] [Algebra K κ] [IsGalois K κ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Group P] [TopologicalSpace P] [T2Space P] {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (jc : Continuous j) (ji : Function.Injective j) (πc : Continuous π) (ker : π.ker = j.range)
    {O : OpenSubgroup Q} {q : O.toSubgroup →* P} (qc : Continuous q) (qs : Function.Surjective q) {U : OpenSubgroup E} (a : ∀ y, j y ∈ U ↔ y ∈ O)
    (b : ∀ e ∈ U, ∀ y z : O.toSubgroup, q y = 1 → j z = e * j y * e⁻¹ → q z = 1) : ∃ (K' : IntermediateField K κ) (N : Subgroup U.toSubgroup) (_ : N.Normal) (_ : IsClosed (N : Set U.toSubgroup))
      (j' : P →* U.toSubgroup ⧸ N) (π' : U.toSubgroup ⧸ N →* (κ ≃ₐ[K'] κ)), Continuous j' ∧ Function.Injective j' ∧ Continuous π' ∧ Function.Surjective π' ∧ π'.ker = j'.range ∧
        (∀ (e : U.toSubgroup) (y z : O.toSubgroup), j z = e * j y * e.1⁻¹ → j' (q z) = e * j' (q y) * (e : _ ⧸ N)⁻¹) ∧ ∀ (e : U.toSubgroup) x, π' e x = π e x := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have nr : j.range.Normal := ker ▸ inferInstance
  let i : O.toSubgroup →* U.toSubgroup := (j.comp O.toSubgroup.subtype).codRestrict _ fun y => (a y).2 y.2
  have ic : Continuous i := (jc.comp continuous_subtype_val).subtype_mk _
  have ii : Function.Injective i := fun y z e => Subtype.ext (ji (congrArg Subtype.val e))
  have n : (q.ker.map i).Normal := ⟨by
    rintro _ ⟨y, m, rfl⟩ e
    obtain ⟨z, o⟩ := nr.conj_mem _ ⟨y, rfl⟩ e
    have : z ∈ O := (a z).1 (o ▸ (e * i y * e⁻¹).2)
    exact ⟨⟨z, this⟩, b e e.2 y _ m o, Subtype.ext o⟩⟩
  have cl : IsClosed (q.ker.map i : Set U.toSubgroup) := ((isClosed_singleton.preimage qc).isCompact.image ic).isClosed
  let t : U.toSubgroup →* (κ ≃ₐ[fixedField (U.toSubgroup.map π)] κ) := .mk' (fun e => AlgEquiv.ofRingEquiv (f := (π e).toRingEquiv) fun c => c.2 ⟨π e, e, e.2, rfl⟩)
    fun x y => AlgEquiv.ext fun z => DFunLike.congr_fun (map_mul π x.1 y.1) z
  have tc : Continuous t := e1_cont _ fun e z => ((e1_gal z).comp_continuous (πc.comp continuous_subtype_val)).eventually_eq e
  have tk : ∀ e, t e = 1 ↔ ∃ y, i y = e := fun e => ⟨fun o => by
    obtain ⟨y, m⟩ := ker.le (show π e = 1 from AlgEquiv.ext fun z => DFunLike.congr_fun o z)
    exact ⟨⟨y, (a y).1 (m ▸ e.2)⟩, Subtype.ext m⟩, by
    rintro ⟨y, rfl⟩
    exact AlgEquiv.ext fun z => DFunLike.congr_fun (show π (j y) = 1 from ker.ge ⟨y, rfl⟩) z⟩
  obtain ⟨j', j1, j2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift q ((QuotientGroup.mk' (q.ker.map i)).comp i) qc qs (QuotientGroup.continuous_mk.comp ic) fun y m => (QuotientGroup.eq_one_iff _).2 ⟨y, m, rfl⟩
  obtain ⟨π', p1, p2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (QuotientGroup.mk' (q.ker.map i)) t QuotientGroup.continuous_mk QuotientGroup.mk_surjective tc fun e m =>
    let ⟨y, _, o⟩ := (QuotientGroup.eq_one_iff _).1 m; (tk e).2 ⟨y, o⟩
  refine ⟨_, _, n, cl, j', π', j1, (injective_iff_map_eq_one _).2 (qs.forall.2 fun y m => ?_), p1, fun σ => ?_, Subgroup.ext ((QuotientGroup.mk'_surjective _).forall.2 fun e => ?_), fun e y z o => ?_, fun e x => DFunLike.congr_fun (p2 e) x⟩
  · obtain ⟨z, k, o⟩ := (QuotientGroup.eq_one_iff _).1 ((j2 y).symm.trans m)
    exact ii o ▸ k
  · obtain ⟨e, m, o⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup.map π, (U.isClosed.isCompact.image πc).isClosed⟩).le (show σ.restrictScalars K ∈ _ from fun z => σ.commutes z)
    exact ⟨_, (p2 ⟨e, m⟩).trans (AlgEquiv.ext fun z => DFunLike.congr_fun o z)⟩
  · refine ⟨fun o => ?_, fun ⟨y, o⟩ => ?_⟩
    · obtain ⟨y, rfl⟩ := (tk e).1 ((p2 e).symm.trans o)
      exact ⟨_, j2 y⟩
    · obtain ⟨y, rfl⟩ := qs y
      rw [MonoidHom.mem_ker, ← o, j2]
      exact (p2 _).trans ((tk _).2 ⟨y, rfl⟩)
  · rw [j2, j2]
    exact congrArg QuotientGroup.mk (show i z = e * i y * e⁻¹ from Subtype.ext o)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
theorem exists_local_element_near_one {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {Q K κ E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {h : ProPGrothendieck.Ge M →* Q} {C} (G : IsProPCurveGroup p C h)
    [Field K] [Field κ] [Algebra K κ] [Algebra.IsAlgebraic K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {ι} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (ji : Function.Injective j) (πc : Continuous π)
    (ker : π.ker = j.range) (lo : Lo ι h j π) {k : E →* MulAut Q} (kc : Continuous fun x : E × Q => k x.1 x.2) (hk : ∀ e y, j (k e y) = e * j y * e⁻¹) (U : Set E) (o : IsOpen U) (m : 1 ∈ U) :
    ∀ᶠ s in fixingFiniteSetFilter X.Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) → ∃ e ∈ U, ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·) := by
  have cl : ∀ x, IsClosed {e | π e x = x} := fun x => (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) x)).preimage πc
  have pa : ∀ x, ∀ᶠ γ in fixingFiniteSetFilter X.Ω, ∀ e, ExtendsImageOnConstants ι π γ e → π e x = x := fun x => ⟨{algebraMap _ X.Ω (ι x)}, fun γ m e ⟨g, c, d⟩ =>
    ι.injective ((d x).trans ((algebraMap _ X.Ω).injective ((c _).symm.trans (m _ (by simp)))))⟩
  have pj : ∀ {γ : RingAut X.Ω} {e} q, ExtendsImageOnConstants ι π γ e → ExtendsImageOnConstants ι π γ (j q * e) := fun q ⟨g, c, d⟩ => ⟨g, c, fun y => by rw [map_mul, show π (j q) = 1 from ker.ge ⟨q, rfl⟩, one_mul, d]⟩
  have op : IsOpen {e | ∃ q, q ∈ Subgroup.center Q ∧ j q * e ∈ U} := by
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun q => isOpen_const.inter (o.preimage (continuous_const_mul _))
  have := eventually_mem_open_of_iInter_closed_subset (F := fixingFiniteSetFilter X.Ω) (t := fun i : OpenSubgroup Q × Q × κ => {e | i.2.1⁻¹ * k e i.2.1 ∈ i.1} ∩ {e | π e i.2.2 = i.2.2}) (P := fun s e => ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·))
    (fun i => (i.1.isClosed.preimage (f := fun e => i.2.1⁻¹ * k e i.2.1) (continuous_const.mul (kc.comp (f := fun e => (e, i.2.1)) (by fun_prop)))).inter (cl _)) op (fun e m => by
      obtain ⟨q, rfl⟩ := ker.le (show π e = 1 from AlgEquiv.ext fun x => (m (⊤, 1, x)).2)
      refine ⟨q⁻¹, inv_mem (Subgroup.mem_center_iff.2 fun y => by_contra fun n => ?_), by simpa⟩
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y⁻¹ * k (j q) y)) fun e => n (ji (by
        have := hk (j q) y
        rw [← inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm] at this
        rw [map_mul, map_mul, ← eq_mul_inv_iff_mul_eq, ← this]))
      exact hN (m (N.toOpenSubgroup, y, 0)).1 rfl) fun i => ((eventually_inv_mul_mem_openSubgroup G i.1).and (pa i.2.2)).mono fun s c e d => ⟨c.1 _ d.2 _, c.2 e d.1⟩
  refine (this.and lo).mono fun s c f => ?_
  obtain ⟨e, d, x⟩ := c.2 f
  obtain ⟨q, z, m⟩ := c.1 e ⟨d, fun u => (x u).imp fun v w => ⟨w.1, ji ((hk ..).trans w.2.symm)⟩⟩
  refine ⟨_, m, pj q d, fun u => (x u).imp fun v w => ⟨w.1, ji ?_⟩⟩
  rw [hk, mul_inv_rev, ← mul_assoc, mul_assoc (j q), mul_assoc (j q), ← w.2, ← map_mul, ← Subgroup.mem_center_iff.1 z, map_mul, mul_inv_cancel_right]
theorem oneLevelConclusion_of_lemma (lf : LF) : OneLevelConclusion := by
  rintro p hq Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc - ker kp lo l me
  obtain ⟨G, -⟩ := q2_gh mc
  obtain ⟨T₀, -, ka⟩ := fieldMapsAct_holds p Ω Q M C r x h 𝓘 hp fe mc
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  have : CharZero κ := ι.charZero
  have : CharZero K := (algebraMap K κ).charZero
  have : IsGalois K κ := IsAlgClosure.isGalois _ _
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ jc ji πc ker
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }
  have : j.range.Normal := ker ▸ inferInstance
  obtain ⟨k, kc, hk⟩ := e1_kap jc ji
  replace kp : ∀ e, ∀ y ∈ ⋃₀ 𝓘, k e y ∈ ⋃₀ 𝓘 := fun e y m => let ⟨z, a, b⟩ := kp e y m; ji (b.trans (hk e y).symm) ▸ a
  obtain ⟨fe', ⟨C', 𝓙, mc'⟩, ge⟩ := l.fe
  have := mc'.1.2.2.2.1
  obtain ⟨qc, on⟩ := LayerWithFilledCusps.on (X := X) G l
  have up : ∀ u : ProPGrothendieck.Ge M, h u ∈ l.O → ∃ v : ProPGrothendieck.Ge l.L, ∀ z, u.1 z = v.1 z := fun u m =>
    (exists_geometric_element_eq_ringEquiv (X' := X) (M := l.L) u.1.toRingEquiv fun z o => (l.lk.1 z).1 o u m).imp fun _ e z => (e z).symm
  choose s s1 s2 using on
  have sq : ∀ v, l.q ⟨_, s1 v⟩ = l.k v := fun v => l.lk.2 _ _ _ (s2 v)
  have qs : Function.Surjective l.q := mc'.2.2.1.forall.2 fun v => ⟨_, sq v⟩
  let t : ProPGrothendieck.Ge l.L →* ProPGrothendieck.Ge M := .mk' s fun v w => Subtype.ext (AlgEquiv.ext fun z => (s2 _ z).trans ((s2 v _).trans (congrArg v.1 (s2 w z))).symm)
  have tc : Continuous t := Continuous.subtype_mk (e1_cont (fun u => (s u).1) fun v z => by
    simp only [s2]
    exact ((e1_gal z).comp_continuous continuous_subtype_val).eventually_eq v) _
  obtain ⟨cy, ml, cj, F, f1, f2, f3⟩ := marks_conj_stable_and_finite mc
  have gd := eventually_filled_marks_preserved kc cy ml cj f1 f2 f3 kp l.O (R := fun H => ∀ y : l.O.toSubgroup, y.1 ∈ H → l.q y = 1) fun H a o m y ⟨w, b, c⟩ => by
    have := a ((⟨o, m⟩ : l.O.toSubgroup)⁻¹ * y * ⟨o, m⟩) (by simpa [← c, mul_assoc] using b)
    rwa [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, right_eq_mul] at this
  obtain ⟨B, b1, b2, b3⟩ := eventually_nhds_iff.1 (gd.and ((l.O.isOpen.isClosed_compl.isCompact.image jc).isClosed.isOpen_compl.mem_nhds
    fun ⟨y, a, b⟩ => a (ji (b.trans (map_one j).symm) ▸ l.O.one_mem)))
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b2 b3
  let U : OpenSubgroup E := ⟨W.toSubgroup ⊔ l.O.toSubgroup.map j, Subgroup.isOpen_mono le_sup_left W.isOpen⟩
  have de : ∀ e ∈ U, ∃ w ∈ W, ∃ o ∈ l.O, w * j o = e := fun e m => by
    obtain ⟨w, a, _, ⟨o, b, rfl⟩, c⟩ := (Subgroup.normal_mul _ _).le m
    exact ⟨w, a, o, b, c⟩
  have ua : ∀ y, j y ∈ U ↔ y ∈ l.O := fun y => ⟨fun m => by
    obtain ⟨w, a, o, b, c⟩ := de _ m
    have : y * o⁻¹ ∈ l.O := by_contra fun n => (b1 w (hW a)).2 ⟨_, n, by simp [← c]⟩
    simpa using mul_mem this b, fun m => Subgroup.mem_sup_right ⟨y, m, rfl⟩⟩
  have kO : ∀ e ∈ U, ∀ y ∈ l.O, k e y ∈ l.O := fun e m y o => (ua _).1 (hk e y ▸ mul_mem (mul_mem m ((ua y).2 o)) (inv_mem m))
  have b0 : ∀ w (m : w ∈ W) (y : l.O.toSubgroup), l.q y = 1 → l.q ⟨_, kO w (Subgroup.mem_sup_left m) y y.2⟩ = 1 := fun w m ⟨y, y1⟩ o => by
    obtain ⟨u, rfl⟩ := G.2.2.1 y
    obtain ⟨v, e⟩ := up u y1
    obtain rfl : u = s v := Subtype.ext (AlgEquiv.ext fun z => (e z).trans (s2 v z).symm)
    let φ := l.q.comp (((k w).toMonoidHom.comp (h.comp t)).codRestrict _ fun v => kO w (Subgroup.mem_sup_left m) _ (s1 v))
    have φc : Continuous φ := qc.comp ((kc.comp (f := fun v => (w, h (t v))) (continuous_const.prodMk (G.2.1.comp tc))).subtype_mk _)
    by_contra n
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := φ v)) (Ne.symm n)
    refine hN (Subgroup.mem_sInf.1 (mc'.2.2.2.1.le ((sq v).symm.trans o)) (N.toSubgroup.comap φ) ⟨inferInstance, N.isOpen.preimage φc, fun a b c => ?_, fun V hV nV v' i => ?_⟩) rfl
    · obtain ⟨d, f⟩ := fe'.1 N.toOpenSubgroup
      rw [Subgroup.index_comap] at c
      exact (Nat.prime_dvd_prime_iff_eq b hq.1).1 (b.dvd_of_dvd_pow (f ▸ c.trans (Subgroup.relIndex_dvd_index_of_normal _ _)))
    refine show φ v' ∈ N from (?_ : φ v' = 1) ▸ N.one_mem
    obtain c | ⟨H, c, d⟩ := (b1 w (hW m)).1 _ (mc.2.2.2.2.2.ge ⟨V, hV, rfl⟩) (by
      rintro ⟨_, y1⟩ ⟨u, i, rfl⟩
      obtain ⟨v, e⟩ := up u y1
      exact (l.lk.2 u v y1 e).trans (mc'.2.2.2.1.ge (Subgroup.mem_sInf.2 fun N' c => c.2.2.2 V hV nV v fun z o => e z ▸ i z o))) (h (s v')) ⟨_, fun z o => (s2 v' z).symm ▸ i z o, rfl⟩
    · exact (congrArg l.q (Subtype.ext ((congrArg (k w) c).trans (map_one _)))).trans (map_one _)
    · exact c _ d
  obtain ⟨K', N, _, _, j', π', j1, j2, p1, p2, p3, j3, p4⟩ := exists_extension_of_filled_layer jc ji πc ker qc qs ua fun e m y z a b => by
    obtain ⟨w, c, o, d, rfl⟩ := de e m
    rw [← b0 w c (⟨o, d⟩ * y * ⟨o, d⟩⁻¹) (by simp [a])]
    exact congrArg _ (Subtype.ext (ji (by simp [b, hk, mul_assoc])))
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have : IsAlgClosure K' κ := ⟨inferInstance, inferInstance⟩
  have pa : ∀ (γ : RingAut Ω) (e : U.toSubgroup), ExtendsImageOnConstants ι π' γ e ↔ ExtendsImageOnConstants ι π γ e := fun γ e => by simp only [ExtendsImageOnConstants, p4]
  have xl : ∀ {γ : RingAut Ω} {α : Q → Q} (a : ∀ y ∈ l.O, α y ∈ l.O) {R}, ActsByRelation h γ (α · = ·) → (∀ y : l.O.toSubgroup, R (l.q y) (l.q ⟨_, a y y.2⟩)) → ActsByRelation l.k γ R := fun {γ α} a R b c v => by
    obtain ⟨u, u1, u2⟩ := b (s v)
    obtain ⟨w, e⟩ := up u (u2 ▸ a _ (s1 v))
    refine ⟨w, fun z => by rw [← e, u1, s2], ?_⟩
    have := c ⟨_, s1 v⟩
    simp only [u2] at this
    rwa [sq, l.lk.2 u w _ e] at this
  obtain ⟨S, hS⟩ := lf p Ω l.P l.L C' l.r l.x l.k 𝓙 hp fe' mc' K' κ (U.toSubgroup ⧸ N) ι j' π' j1 j2 p1 p2 p3 (QuotientGroup.mk_surjective.forall.2 fun e => by
      rw [mc'.2.2.2.2.2]
      rw [mc.2.2.2.2.2] at kp
      rintro _ ⟨_, ⟨V, hV, rfl⟩, v, i, rfl⟩
      obtain ⟨_, ⟨V', hV', rfl⟩, u, i', o⟩ := kp e _ ⟨_, ⟨V, hV, rfl⟩, s v, fun z o => (s2 v z).symm ▸ i z o, rfl⟩
      have m : h u ∈ l.O := o ▸ kO e e.2 _ (s1 v)
      obtain ⟨w, c⟩ := up u m
      exact ⟨_, ⟨_, ⟨V', hV', rfl⟩, w, fun z o => c z ▸ i' z o, rfl⟩, by rw [← l.lk.2 u w m c, ← sq]; exact j3 e _ _ ((congrArg j o).trans (hk e _))⟩)
    ((exists_local_element_near_one (X := X) G ji πc ker lo kc hk U U.isOpen U.one_mem).mono fun γ a b => let ⟨e, m, c, d⟩ := a b
      ⟨_, (pa γ ⟨e, m⟩).2 c, xl (kO e m) d fun y => j3 _ _ _ (hk e y)⟩) ge fun S rd => by
    obtain ⟨O, o, l₀, n, c, bl⟩ := me S rd
    refine ⟨O, o, l₀, n, c, fun l' c' d => (bl l' c' d).mono fun _ ⟨θ, ψ, a1, a2, T, V, nr⟩ => ⟨θ, ψ, a1, a2, ?_⟩⟩
    obtain ⟨T', hT⟩ := (eventually_inv_mul_mem_openSubgroup (X := X) G l.O).and ((show ∀ᶠ γ in fixingFiniteSetFilter Ω, _ from ⟨T₀, fun γ o g => ka γ g o⟩).and (show ∀ᶠ γ in fixingFiniteSetFilter Ω, _ from ⟨T, fun γ o => o⟩))
    refine ⟨T', ⟨(V.toSubgroup.subgroupOf U.toSubgroup).map (QuotientGroup.mk' N), QuotientGroup.isOpenMap_coe _ (V.isOpen.preimage continuous_subtype_val)⟩, ?_⟩
    rintro γ _ ⟨e, m, rfl⟩ f g
    obtain ⟨t1, t2, t3⟩ := hT γ f
    replace g := (pa γ e).1 g
    obtain ⟨α, -, xa, -⟩ := t2 _ g.choose_spec.1
    have aO : ∀ y ∈ l.O, α y ∈ l.O := fun y o => by simpa using mul_mem o (t1 α xa y)
    have := nr γ e m t3 g (fun y => ⟨_, aO y y.2⟩) (fun y => ⟨_, kO e e.2 y y.2⟩) (fun u => (xa u).imp fun v w => ⟨w.1, fun y o => w.2.symm.trans (congrArg α o)⟩) fun y => hk e y
    exact xl aO xa fun w c m y z z' e1 e2 e3 => this c m w y z z' e1.symm e2.symm (j2 (e3.trans (e1 ▸ (j3 e _ _ (hk e w)).symm)))
  refine ⟨S, U, fun γ e m a b f f' c d => (hS γ a _ ((pa γ ⟨e, m⟩).2 b)).imp fun g o ⟨w, w1⟩ => j2 ?_⟩
  obtain ⟨u, rfl⟩ := G.2.2.1 w
  obtain ⟨v, i⟩ := up u w1
  obtain ⟨v', v1, v2⟩ := o v
  have := q2_u (X := X) c (u := u) (v := s v') (fun z => by rw [s2, v1, i]) ⟨_, w1⟩ rfl
  rw [j3 ⟨e, m⟩ _ _ (d _), l.lk.2 u v w1 i, ← v2, ← sq]
  exact congrArg (fun z => j' (g * l.q z * g⁻¹)) (Subtype.ext this)
end ProPGrothendieck.CurveTowers.A
