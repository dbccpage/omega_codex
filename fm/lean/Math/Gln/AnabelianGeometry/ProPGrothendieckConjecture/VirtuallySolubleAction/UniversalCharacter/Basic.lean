import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.DeepGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.ValuesOnGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocycleExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology Classical
theorem exists_algebraMap_eq_of_finite_range {K L V : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [Monoid V] (ζ : V →* L) (f : (Set.range ζ).Finite) (y) : ∃ a, algebraMap K L a = ζ y := by
  obtain ⟨s, -, t, -, o, q⟩ := (Set.infinite_univ (α := ℕ)).exists_lt_map_eq_of_mapsTo (f := fun n => ζ y ^ n) (t := Set.range ζ) (fun n _ => ⟨y ^ n, map_pow ..⟩) f
  have i : IsIntegral K (ζ y) := ⟨.X ^ t - .X ^ s, (Polynomial.monic_X_pow t).sub_of_left (by simpa using o), by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X_pow]; exact sub_eq_zero.2 q.symm⟩
  exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I]
def IsUniversalCharacterBasis (x : I → V) (χ : V →* MvPowerSeries I ℤ_[p]) : Prop := CompactSpace V ∧ TotallyDisconnectedSpace V ∧ ProP p V ∧ Continuous χ ∧ (∀ i, χ (x i) = 1 + X i) ∧ Dense (Subgroup.closure (Set.range x) : Set V)
omit [IsTopologicalGroup V] in
theorem mem_boundedFunctions_congr {φ φ' : Pt p V → ℂ_[p]} (h : φ ∈ BoundedCharacterFunctions p V) (e : ∀ ψ : Pt p V, Continuous ψ → φ' ψ = φ ψ) : φ' ∈ BoundedCharacterFunctions p V := by
  simpa using add_mem h (Submodule.subset_span (show φ' - φ ∈ _ from ⟨0, fun ψ c => by simp [e ψ c]⟩))
variable {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]}
omit [Fintype I] in
theorem exists_continuous_ringHom_rename_one_add_X {J : Type} [Finite I] (σ : I → J) : ∃ r : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℤ_[p], Continuous r ∧ ∀ i, r (1 + X i) = 1 + X (σ i) :=
  (exists_continuous_eval_mvPowerSeries (fun i => X (σ i)) (by simp)).imp fun _ h => ⟨h.1, by simp [h.2]⟩
variable (u : IsUniversalCharacterBasis x χ)
include u
theorem fv_holds₂ : HasFreeFiniteRankHomology p V := by
  obtain ⟨r, c, h⟩ := exists_continuous_ringHom_rename_one_add_X (p := p) (Fintype.equivFin I)
  exact ⟨u.1, u.2.1, u.2.2.1, _, x ∘ (Fintype.equivFin I).symm, r.toMonoidHom.comp χ, c.comp u.2.2.2.1, fun i => by simpa [u.2.2.2.2.1] using h ((Fintype.equivFin I).symm i), by simpa using u.2.2.2.2.2⟩
omit [Fintype I] [IsTopologicalGroup V] in
theorem mem_closed_subgroup_of_generators_mem₄ (D : Subgroup V) (c : IsClosed (D : Set V)) (m : ∀ i, x i ∈ D) (y) : y ∈ D := c.closure_subset_iff.2 ((Subgroup.closure_le D).2 (Set.range_subset_iff.2 m)) (u.2.2.2.2.2 y)
omit [Fintype I] [IsTopologicalGroup V] in
theorem map_mem_topologicalClosure_closure {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (j : V →* W) (c : Continuous j) (S : Set W) (m : ∀ i, j (x i) ∈ S) (y) : j y ∈ (Subgroup.closure S).topologicalClosure :=
  mem_closed_subgroup_of_generators_mem₄ u (Subgroup.comap j (Subgroup.closure S).topologicalClosure) ((Subgroup.isClosed_topologicalClosure _).preimage c) (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (m i))) y
theorem exists_evaluation_universalCharacter : ∃ E : Pt p V → MvPowerSeries I ℤ_[p] →+* ℂ_[p], ∀ ψ : Pt p V, Continuous ψ → Continuous (E ψ) ∧ ∀ y, E ψ (χ y) = ψ y := by
  have := u.1
  have := u.2.1
  have := Nonempty.intro (exists_continuous_eval_hasSum (p := p) (I := I) 0 (by simp)).choose
  have : ∀ ψ : Pt p V, Continuous ψ → ∃ e : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous e ∧ ∀ y, e (χ y) = ψ y := fun ψ c => by
    obtain ⟨e, d, h, -⟩ := exists_continuous_eval_hasSum (fun i => ψ (x i) - 1) fun i => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ψ ⁻¹' Metric.ball 1 1) (Metric.isOpen_ball.preimage c) (by simp)
      obtain ⟨e, he⟩ := u.2.2.1 N.toSubgroup N.isOpen N.isNormal'
      have := N.isNormal'
      have := hN (N.toSubgroup.pow_index_mem (x i))
      rw [he, Set.mem_preimage, map_pow, mem_ball_iff_norm] at this
      exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ this
    exact ⟨e, d, mem_closed_subgroup_of_generators_mem₄ u ((e.toMonoidHom.comp χ).eqLocus ψ) (isClosed_eq (d.comp u.2.2.2.1) c) fun i => show e (χ _) = _ by simp [u.2.2.2.2.1, h]⟩
  choose! E h using this
  exact ⟨E, h⟩
omit [IsTopologicalGroup V] in
theorem ringHom_ext_of_character {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] {e e' : MvPowerSeries I ℤ_[p] →+* R} (c : Continuous e) (c' : Continuous e') (h : ∀ y, e (χ y) = e' (χ y)) : e = e' :=
  continuous_eval_mvPowerSeries_ext c c' fun i => by simpa [u.2.2.2.2.1] using h (x i)
omit [IsTopologicalGroup V] [Fintype I] in
theorem denseRange_linearCombination_character : DenseRange (Finsupp.linearCombination ℤ χ) := by
  let S := (Subring.closure (Set.range χ)).topologicalClosure
  have a : ∀ P : MvPolynomial I ℤ_[p], (P : MvPowerSeries I ℤ_[p]) ∈ S := fun P => by
    induction P using MvPolynomial.induction_on with
    | C z => exact PadicInt.denseRange_intCast.induction_on (p := fun z => C z ∈ S) z ((Subring.isClosed_topologicalClosure _).preimage WithPiTopology.continuous_C) (by simp) |> (MvPolynomial.coe_C z ▸ ·)
    | add _ _ s t => simpa using add_mem s t
    | mul_X _ i s => simpa [u.2.2.2.2.1] using mul_mem s (sub_mem (Subring.le_topologicalClosure _ (Subring.subset_closure ⟨x i, rfl⟩)) (one_mem S))
  refine fun f => closure_mono (fun g m => ?_) (DenseRange.induction_on (p := (· ∈ S)) WithPiTopology.denseRange_toMvPowerSeries f (Subring.isClosed_topologicalClosure _) a)
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination, ← Submodule.coe_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]
  rwa [SetLike.mem_coe, Subring.mem_closure_iff, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at m
theorem mem_bf_iff_exists_finsupp (φ) : φ ∈ BoundedCharacterFunctions p V ↔ ∃ f : MvPowerSeries I ℤ_[p] →₀ PadicAlgCl p, ∀ ev : _ →+* ℂ_[p], Continuous ev → φ (ev.toMonoidHom.comp χ) = f.sum fun g a => a • ev g := by
  have l : ∀ (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) (a : V →₀ ℤ), e (Finsupp.linearCombination ℤ χ a) = a.sum fun y c => c * e (χ y) := fun e a => by simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := Pi.compactSpace
  have : FirstCountableTopology (MvPowerSeries I ℤ_[p]) := inferInstanceAs (FirstCountableTopology (_ → ℤ_[p]))
  refine ⟨fun h => ?_, fun ⟨f, h⟩ => ?_⟩
  · induction h using Submodule.span_induction with
    | mem φ h =>
      obtain ⟨a, h⟩ := h
      obtain ⟨f, s, m, t⟩ := CompactSpace.tendsto_subseq fun n => Finsupp.linearCombination ℤ χ (a n)
      refine ⟨.single f 1, fun e c => ?_⟩
      rw [Finsupp.sum_single_index (by simp), one_smul]
      exact tendsto_nhds_unique ((h (e.toMonoidHom.comp χ) (c.comp u.2.2.2.1)).comp m.tendsto_atTop) (((c.tendsto f).comp t).congr fun n => l e (a (s n)))
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ s t => exact ⟨s.choose + t.choose, fun e c => by rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Pi.add_apply, s.choose_spec e c, t.choose_spec e c]⟩
    | smul a _ _ s => exact ⟨a • s.choose, fun e c => by rw [Finsupp.sum_smul_index' (by simp), Pi.smul_apply, s.choose_spec e c, Finsupp.smul_sum]; simp [mul_smul]⟩
  · obtain ⟨E, k⟩ := exists_evaluation_universalCharacter u
    refine mem_boundedFunctions_congr (φ := ∑ g ∈ f.support, f g • (E · g)) (sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)) fun ψ c => ?_
    · obtain ⟨s, m, t⟩ := mem_closure_iff_seq_limit.1 (denseRange_linearCombination_character u g)
      choose a e using m
      exact ⟨a, fun ψ c => (((k ψ c).1.tendsto g).comp t).congr fun n => by simp [← e, l, (k ψ c).2]⟩
    · rw [← show (E ψ).toMonoidHom.comp χ = ψ from MonoidHom.ext (k ψ c).2, h _ (k ψ c).1, show (E ψ).toMonoidHom.comp χ = ψ from MonoidHom.ext (k ψ c).2]; simp [Finsupp.sum]
omit u [IsTopologicalGroup V] in
theorem continuous_boundedFunctionRing_value (Ψ : ContinuousCharacterPoint p V) : Continuous (vl Ψ) := (continuous_apply Ψ).comp continuous_subtype_val
omit u [IsTopologicalGroup V] in
theorem boundedFunctionRing_ext {a b : Br p V} (h : ∀ Ψ, vl Ψ a = vl Ψ b) : a = b := Subtype.ext (funext h)
omit u [IsTopologicalGroup V] [TopologicalSpace V] in
theorem exists_padicAlgCl_eq_of_mem_finite_range {ζ : V →* ℂ_[p]} (f : (Set.range ζ).Finite) {t} (m : t ∈ Set.range ζ) : ∃ a, algebraMap (PadicAlgCl p) ℂ_[p] a = t := by
  obtain ⟨y, rfl⟩ := m
  exact exists_algebraMap_eq_of_finite_range ζ f y
theorem exists_continuous_ringHom_comp_eq {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (w : HasFreeFiniteRankHomology p W) {θ : V →* Br p W} {j : V → W} {ζ : Pt p V} (c : Continuous j) (z : ζ ∈ FiniteOrderCharacters₂ p V) (h : ∀ Ψ y, vl Ψ (θ y) = Ψ.1 (j y) * ζ y) :
    ∃ e : MvPowerSeries I ℤ_[p] →+* Br p W, Continuous e ∧ e.toMonoidHom.comp χ = θ := by
  obtain ⟨a1, a2, a3, n, x', χ', a4⟩ := w
  have w : IsUniversalCharacterBasis x' χ' := ⟨a1, a2, a3, a4⟩
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter u
  obtain ⟨E', k'⟩ := exists_evaluation_universalCharacter w
  have := u.1
  have : CompactSpace (MvPowerSeries (Fin n) ℤ_[p]) := Pi.compactSpace
  have f := (IsLocallyConstant.range_finite z).fintype
  replace k := fun Ψ : ContinuousCharacterPoint p W => k ((vl Ψ).toMonoidHom.comp θ) (Continuous.congr (f := fun y => Ψ.1 (j y) * ζ y) ((Ψ.2.comp c).mul (IsLocallyConstant.continuous z)) fun y => (h Ψ y).symm)
  let e := RingHom.pi fun Ψ : ContinuousCharacterPoint p W => E ((vl Ψ).toMonoidHom.comp θ)
  have ce : Continuous e := continuous_pi fun Ψ => (k Ψ).1
  let L : (Set.range ζ → MvPowerSeries (Fin n) ℤ_[p]) →+ ContinuousCharacterPoint p W → ℂ_[p] := .mk' (fun g Ψ => ∑ t, t.1 * E' Ψ.1 (g t)) fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  have cL : Continuous L := continuous_pi fun Ψ => continuous_finsetSum _ fun t _ => continuous_const.mul ((k' Ψ.1 Ψ.2).1.comp (continuous_apply t))
  have m : ∀ g, e g ∈ Br p W := fun g => by
    obtain ⟨g, b⟩ : e g ∈ L.range := DenseRange.induction_on (p := fun g => e g ∈ L.range) (denseRange_linearCombination_character u) g ((isCompact_range cL).isClosed.preimage ce) fun a => by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine sum_mem fun y _ => ?_
      rw [map_zsmul]
      refine L.range.zsmul_mem ⟨Pi.single ⟨_, y, rfl⟩ (χ' (j y)), funext fun Ψ => .trans ?_ (((k Ψ).2 y).trans (h Ψ y)).symm⟩ _
      simp [L, Pi.single_apply, apply_ite (E' _), (k' Ψ.1 Ψ.2).2, mul_comm]
    choose a r using fun t : Set.range ζ => exists_padicAlgCl_eq_of_mem_finite_range (Set.toFinite _) t.2
    refine Algebra.subset_adjoin ⟨fun Ψ => ∑ t, a t • E' Ψ (g t), (mem_bf_iff_exists_finsupp w _).2 ⟨∑ t, .single (g t) (a t), fun v d => ?_⟩, b.symm.trans (funext fun Ψ => Finset.sum_congr rfl fun t _ => by rw [Algebra.smul_def, r])⟩
    have := k' (v.toMonoidHom.comp χ') (d.comp a4.1)
    rw [ringHom_ext_of_character w this.1 d this.2, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul])]
    simp
  exact ⟨e.codRestrict (Br p W) m, continuous_induced_rng.2 ce, MonoidHom.ext fun y => Subtype.ext (funext fun Ψ => (k Ψ).2 y)⟩
theorem exists_isUniversalCharacterBasis_pi (K : Type) [Fintype K] : ∃ χ' : (K → V) →* MvPowerSeries (I × K) ℤ_[p], IsUniversalCharacterBasis (fun i : I × K => Pi.mulSingle i.2 (x i.1)) χ' := by
  have := u.1
  have := u.2.1
  choose r c h using fun k : K => exists_continuous_ringHom_rename_one_add_X (p := p) fun i : I => (i, k)
  refine ⟨∏ k, ((r k).toMonoidHom.comp χ).comp (Pi.evalMonoidHom _ k), inferInstance, inferInstance, fun N o _ => ?_, ?_, fun i => ?_, fun y => ?_⟩
  · have := N.quotient_finite_of_isOpen o
    choose e he using fun k => u.2.2.1 (N.comap (MonoidHom.mulSingle (fun _ => V) k)) (o.preimage (continuous_mulSingle k)) inferInstance
    refine IsPGroup.iff_card.1 (show IsPGroup p (_ ⧸ N) from fun g => g.induction_on fun y => ⟨∑ k, e k, (QuotientGroup.eq_one_iff _).2 (Subgroup.pi_mem_of_mulSingle_mem _ fun k => ?_)⟩)
    obtain ⟨d, b⟩ := pow_dvd_pow p (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    show Pi.mulSingle k (y k ^ _) ∈ N
    rw [b, pow_mul, ← he]
    exact pow_mem ((N.comap (MonoidHom.mulSingle (fun _ => V) k)).pow_index_mem (y k)) d
  · simp only [MonoidHom.coe_finsetProd]
    exact (continuous_finsetProd _ fun k _ => (c k).comp (u.2.2.2.1.comp (continuous_apply k))).congr fun y => (Finset.prod_apply ..).symm
  · rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i.2 (fun k _ n => by simp [n]) (by simp)]; simpa [u.2.2.2.2.1] using h i.2 i.1
  · exact Subgroup.pi_mem_of_mulSingle_mem (H := Subgroup.topologicalClosure _) y fun k => map_mem_topologicalClosure_closure u (MonoidHom.mulSingle (fun _ => V) k) (continuous_mulSingle k) _ (fun i => by exact ⟨(i, k), rfl⟩) _
theorem exists_isUniversalCharacterBasis_prod {W J : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Fintype J] {x' : J → W} {χ' : W →* MvPowerSeries J ℤ_[p]} (w : IsUniversalCharacterBasis x' χ') :
    ∃ χ'' : V × W →* MvPowerSeries (I ⊕ J) ℤ_[p], IsUniversalCharacterBasis (Sum.elim (fun i => (x i, 1)) fun j => (1, x' j)) χ'' := by
  have := u.1
  have := u.2.1
  have := w.1
  have := w.2.1
  obtain ⟨r, c, h⟩ := exists_continuous_ringHom_rename_one_add_X (p := p) (Sum.inl : I → I ⊕ J)
  obtain ⟨r', c', h'⟩ := exists_continuous_ringHom_rename_one_add_X (p := p) (Sum.inr : J → I ⊕ J)
  have s : ∀ (N : Subgroup (V × W)) (y : V × W), (y.1, 1) ∈ N → (1, y.2) ∈ N → y ∈ N := fun N y a b => by simpa using mul_mem a b
  refine ⟨(r.toMonoidHom.comp χ).coprod (r'.toMonoidHom.comp χ'), inferInstance, inferInstance, fun N o _ => ?_, (c.comp (u.2.2.2.1.comp continuous_fst)).mul (c'.comp (w.2.2.2.1.comp continuous_snd)), ?_, fun y => ?_⟩
  · have := N.quotient_finite_of_isOpen o
    obtain ⟨e, he⟩ := u.2.2.1 (N.comap (MonoidHom.inl V W)) (o.preimage (.prodMk_left 1)) inferInstance
    obtain ⟨d, hd⟩ := w.2.2.1 (N.comap (MonoidHom.inr V W)) (o.preimage (.prodMk_right 1)) inferInstance
    refine IsPGroup.iff_card.1 (show IsPGroup p (_ ⧸ N) from fun g => g.induction_on fun y => ⟨e + d, (QuotientGroup.eq_one_iff _).2 (s _ _ ?_ ?_)⟩)
    · rw [Prod.pow_fst, pow_add, pow_mul, ← he]; exact pow_mem ((N.comap (MonoidHom.inl V W)).pow_index_mem y.1) _
    · rw [Prod.pow_snd, pow_add, pow_mul', ← hd]; exact pow_mem ((N.comap (MonoidHom.inr V W)).pow_index_mem y.2) _
  · rintro (i | i)
    exacts [by simpa [u.2.2.2.2.1] using h i, by simpa [w.2.2.2.2.1] using h' i]
  · exact s (Subgroup.topologicalClosure _) y (map_mem_topologicalClosure_closure u (MonoidHom.inl V W) (.prodMk_left 1) _ (fun i => by exact ⟨.inl i, rfl⟩) _) (map_mem_topologicalClosure_closure w (MonoidHom.inr V W) (.prodMk_right 1) _ (fun i => by exact ⟨.inr i, rfl⟩) _)
omit u
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem ub_of_uv (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) : IsUniversalCharacterBasis x χ := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen u.1).isCompact
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, u.1.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  exact ⟨this, inferInstance, hO, u.2.2.1, u.2.2.2, SurfaceGroupOuterActions.M.mk_dense hO u.2.1 (Subgroup.topologicalClosure _) (Subgroup.isClosed_topologicalClosure _) (by
    rintro (i | i) <;> exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨_, rfl⟩))⟩
theorem t_conj_range_of_uv {T} (H : ForallSurfaceLayer T) (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) : T p O ((↑) '' ((MulAut.conj.range : Subgroup (MulAut O)) : Set (MulAut O))) ⊤ h (fun i => ⟨x i, trivial⟩) (χ.comp (Subgroup.subtype _)) := by
  have := (ub_of_uv hQ u).1
  refine H p O h _ _ _ p2 (ub_of_uv hQ u).2.2.1 u.2.1 le_rfl ?_ ⊤ h _ _ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ ⟨isOpen_univ, ⟨u.2.1.1, Subtype.ext ((ProSigmaSurfaceGroups.rel_comp_map (Subgroup.subtype ⊤) _ _).symm.trans u.2.1.2.1), fun P _ _ g α β r => ?_⟩,
    u.2.2.1.comp continuous_subtype_val, u.2.2.2⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
  · obtain ⟨t, a, b⟩ := u.2.1.2.2 P g α β r
    exact ⟨t.comp (Subgroup.subtype _), ⟨a.1.comp_continuous continuous_subtype_val, a.2⟩, fun s c => by
      rw [← b (s.comp ((MonoidHom.id O).codRestrict (⊤ : Subgroup O) fun _ => Subgroup.mem_top _)) ⟨c.1.comp_continuous (continuous_id.subtype_mk _), c.2⟩]; rfl⟩
theorem kf_holds : LayersAndProductsFreeHomology := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U U' o o'
  obtain ⟨_, _, _, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨_, _, _, u'⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U' o'
  exact ⟨fv_holds₂ (ub_of_uv h2 u), fv_holds₂ (exists_isUniversalCharacterBasis_prod (ub_of_uv h2 u) (ub_of_uv h2 u')).choose_spec, fun I _ => fv_holds₂ (exists_isUniversalCharacterBasis_pi (ub_of_uv h2 u) I).choose_spec⟩
end ProPGrothendieck.VirtuallySolubleAction
