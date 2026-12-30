import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.TameArcLimits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Places
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.OrbitSumMeasures
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.KidaCongruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.NormRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Descent
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Multivectors Function

variable {p : ℕ} [Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem padic_eq_of_bdd [NormedField C] [NormedAlgebra ℚ_[p] C] (ψ : ℤ_[p] →+* C) {M : ℝ} (h : ∀ a, ‖ψ a‖ ≤ M) (a) : ψ a = algebraMap ℚ_[p] C a := by
  refine congrFun (PadicInt.denseRange_natCast.equalizer (h := fun a : ℤ_[p] => algebraMap ℚ_[p] C a) (AddMonoidHomClass.continuous_of_bound ψ M fun a => ?_)
    ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val) (by ext; simp)) a
  obtain rfl | n := eq_or_ne a 0
  · simp
  rw [PadicInt.unitCoeff_spec n, map_mul, norm_mul, norm_mul, PadicInt.norm_units, one_mul, map_pow, norm_pow, norm_pow, map_natCast,
    ← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Padic.norm_p, PadicInt.norm_p]
  gcongr; exact h _

theorem IsWeights.exists_ne [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    {E : Edge p G} {P : Chars G C → C} (h : IsWeights E P) : ∃ χ, P χ ≠ 0 := by
  classical
  obtain ⟨α, s, c, κ, _, n, -, e⟩ := h
  obtain ⟨t, ht⟩ := (s.image fun i => -κ i / Chars.linForm (c i) E.ℓ).exists_notMem
  obtain ⟨χ, hχ⟩ := Chars.exists_char_padicLog_eq (p := p) (l := fun g => t * algebraMap ℚ_[p] C (E.ℓ g).toAdd)
    (continuous_const.mul ((continuous_algebraMap ℚ_[p] C).comp (continuous_toAdd.comp E.ℓ.continuous))) (by simp [mul_add])
  refine ⟨χ, (e χ).trans_ne (Finset.prod_ne_zero_iff.2 fun i m z => ht (Finset.mem_image.2 ⟨i, m, ?_⟩))⟩
  rw [div_eq_iff (n i m), neg_eq_of_add_eq_zero_left z]
  simp only [Chars.logForm, Chars.linForm, fun g => (hχ g).1, Finsupp.mul_sum, mul_left_comm]

variable {D : Setting p} {X : R.Slice D.toR} {S : Lev D} {L : D.Layer} {Q : Finset D.Probe}

theorem toT_marked (k : L.Splits Q) (z : L.Places Q) : S.toT L Q (cl _ _ (SliceTheory.marks L Q z).τ) = 1 ∧ S.toT L Q (cl _ _ (SliceTheory.marks L Q z).φ) = 1 := by
  have key (g : D.GK) (d : g.1 ∈ z.1.1.w.D) (m : (L.lift z.2 * g * (L.lift z.2)⁻¹).1 ∈ L.U) : S.toT L Q (cl _ _ (L.lift z.2 * g * (L.lift z.2)⁻¹).1) = 1 := by
    refine (D.toTorus_cl _ _ m).trans (?_ : D.toT S.S (L.lift z.2 * g * (L.lift z.2)⁻¹) = 1)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, z.1.1.toT_eq_one_of_mem_decomposition ((SliceTheory.allGood_lev S).probe _) d]
  have dp := R.Setting.Layer.marked_isDeep (k.split _ z.1.2) z.2
  exact ⟨key ⟨_, z.1.1.isDeep.isTau.1.2⟩ (Place.I_le_D _ z.1.1.isDeep.isTau.1.1) dp.isTau.1.2, key z.1.1.φK z.1.1.isDeep.isFrob.mem_D dp.isFrob.1⟩

theorem exists_expansion {M : SliceTheory.Meas X} (hM : M.Layers) (s : L.Safe) (k : L.Splits Q) (hR : D.R ⊆ S.S) (t) :
    letI E := Fam.edge D.B L.U (S.plus Q)
    ∃ c, (M.layerSystem t s).meas ⟨S.plus Q, Fact.out⟩ = Expansion.form c (fun z => (E.univ X.Λ (cl _ _ (SliceTheory.marks L Q z).τ)).1 - 1)
      (fun z => 1 - (E.univ X.Λ (cl _ _ (SliceTheory.marks L Q z).φ)).1) ∧ ∀ J, Edge.map (S.isHom_toT L Q) (.id X.Λ) (c J) = M.layerLeadingForm S L Q t J := by
  have eq : S.plus Q = (SliceTheory.layerLevel X L S).S ∪ Lines.primes L.U (SliceTheory.marks L Q) := by
    refine congrArg₂ _ (Set.union_eq_left.2 ?_).symm (by rw [SliceTheory.primes_marks k]; ext; simp [R.Setting.primesUnderProbes])
    have : pPlaces p ⊆ S.S := bot_le (a := S)
    unfold R.Slice.level; split_ifs; exacts [this, Set.union_subset this hR]
  have le : SliceTheory.layerLevel X L S ≤ ⟨S.plus Q, Fact.out⟩ := Set.subset_union_left.trans eq.superset
  obtain ⟨c, e, v⟩ := (hM.layerSystem_through_anticyclotomicTwist (S := S) s k t subset_rfl (SliceTheory.allGood_layerLevel X L S)).expands le
    fun z => eq.superset (.inr (Set.mem_iUnion.2 ⟨z, 1, one_mem _, one_smul _ _⟩))
  refine ⟨c, e, fun J => ?_⟩
  have v := v J
  rw [Set.diff_eq_empty.2 eq.subset, KuriharaNumbers.Sys.eul_toLead, Lead.Groups.eul_empty] at v
  have r := RingHom.congr_fun (eq_of_heq (KuriharaNumbers.BoundaryTwist.mk.inj (SliceTheory.anti_raise (X := X) (S := S) L.le_K Set.subset_union_left le)).2) (c J)
  rw [SliceTheory.Meas.layerLeadingForm, dif_pos s]
  exact r.symm.trans (v.trans ((congrArg (· * _) (RingHom.map_one _)).trans (one_mul _)))

variable {𝒯 : Fam.Tower D X.Λ} {V : Fam.Values D.B D.basic} (hM : (SliceTheory.Meas.of 𝒯 V).Layers)
include hM

theorem eventually_hasLead (s : L.Safe) (k : L.Splits Q) : ∀ᶠ S : Lev D in atTop, ∀ y, S.Arcs L Q y → ∀ (x : CPt p X.Λ) (h : Z.Reached D.toR L.U),
    letI E := Fam.edge D.B L.U (S.plus Q)
    ∃ χ₀ : Chars (Cl L.U.toSubgroup (S.plus Q)) x.𝒞, (∀ g, χ₀ (toCl _ _ g) = algebraMap ℚ_[p] x.𝒞 (D.sqrtEps ⟨g, L.le_K g.2⟩ : ℤ_[p])) ∧
      ∀ t J Θ, E.spec x.f (𝒯.Θ h V false _ t) = Θ → Θ.IsOver → (S.edge.spec x.f ((SliceTheory.Meas.of 𝒯 V).layerLeadingForm S L Q t J)).IsOver ∧
        ∀ᶠ χ in S.edge.near x.𝒞, HasLead (Fintype.card (L.Places Q)) (y J) (E.val x.ι Θ) (χ₀ * χ.comp (S.toT L Q))
          (S.edge.val x.ι (S.edge.spec x.f ((SliceTheory.Meas.of 𝒯 V).layerLeadingForm S L Q t J)) χ) := by
  filter_upwards [eventually_tame k, eventually_arcs k] with S tame ⟨hR, _⟩ y hy x h
  let E := Fam.edge D.B L.U (S.plus Q)
  let η := (Units.map x.f.toMonoidHom).comp (Fam.CentralTwist.half D X.Λ L.le_K (S.plus Q))
  obtain ⟨B, hB⟩ := x.point.bdd
  have val (g) : x.ι (η (toCl _ _ g)) = algebraMap ℚ_[p] x.𝒞 (D.sqrtEps ⟨g, L.le_K g.2⟩ : ℤ_[p]) :=
    padic_eq_of_bdd (x.ι.comp (x.f.comp (algebraMap ℤ_[p] X.Λ))) (fun _ => hB _) _
  obtain ⟨χ₀, hχ⟩ : ∃ χ₀ : Chars (Cl L.U.toSubgroup (S.plus Q)) x.𝒞, ∀ g, x.ι (η g) = χ₀ g := by
    refine ⟨⟨(Units.map x.ι.toMonoidHom).comp η, Continuous.of_coeHom_comp ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (.congr ?_ fun g => (val g).symm))⟩, fun _ => rfl⟩
    exact (continuous_algebraMap ℚ_[p] _).comp (continuous_subtype_val.comp (D.sqrtEps_spec.2.2.comp (continuous_subtype_val.subtype_mk _)))
  refine ⟨χ₀, fun g => (hχ _).symm.trans (val g), fun t J Θ eq ov => ?_⟩
  obtain ⟨c, e, v⟩ := exists_expansion hM s k hR t
  obtain ⟨hη, tw⟩ := Fam.AtAux.spec_twist (E := E) x.f _ (Fam.CentralTwist.half_mem D X.Λ L.le_K _) (𝒯.Θ h V false _ t)
  have un (g) : E.spec x.f (E.univ X.Λ g) = (E.univ x.C.WW g).1 := by simp [Edge.spec, Edge.univ]
  have e := (tw.symm.trans (congrArg (E.spec x.f) e)).trans (Expansion.map_form ..)
  simp only [E] at un
  simp only [E, comp_def, RingHom.map_sub, RingHom.map_one, un, eq] at e
  have H := hasLead_val (S.isHom_toT L Q) tame (Edge.isOver_twist _ _ hη ov) e (fun z => (toT_marked k z).1) (fun z => (toT_marked k z).2) x.point J
    (hy.edge J) (hy.τ J) (hy.φ J)
  rw [← Edge.spec_map, v] at H
  refine ⟨H.1, ?_⟩
  filter_upwards [H.2, ((S.isHom_toT L Q).tendsto x.𝒞).eventually (Arc.near (hy.edge J) (E.val_twist x.point η hη χ₀ hχ ov))] with χ l e
  exact Tendsto.congr (fun θ => by rw [mul_assoc, ← e]) l

theorem eventually_extends (s : L.Safe) (k : L.Splits Q) : ∀ᶠ S : Lev D in atTop, 
    (∀ h : Z.Reached D.toR L.U, HasPrim V (𝒯.forms h) (Fam.Ch.res (Fam.br D false) h.le) (S.plus Q)) →
    ∀ (x : Fam.Pt p X.Λ) (C : Type) [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [IsAlgClosed C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
    (j : x.C.WW →+* C) (inj : Injective j), PureOver S L Q 𝒯 V x j → ∃ pt, CPt.Extends S.edge ⟨x, C, j, pt, inj⟩ L.r ((SliceTheory.Meas.of 𝒯 V).layerLeadingForm S L Q) := by
  filter_upwards [eventually_hasLead hM s k, eventually_arcs k] with S lead arcs prim x C _ _ _ _ _ _ _ _ _ j inj pure
  obtain ⟨-, wide, y, hy⟩ := arcs
  have h : Z.Reached D.toR L.U := (SliceTheory.Fld.of (SliceTheory.lay s)).z
  obtain ⟨𝔏, F, η, Z, sub, eq, pure⟩ := pure h
  have wide : Wide D.B F.S₀ _ _ := { wide with sub := sub.trans wide.sub }
  have lead := lead y hy ⟨x, C, j, Z.point, inj⟩ h
  dsimp only at lead
  obtain ⟨χ₀, hχ, lead⟩ := lead
  have lead (t J) := lead t J _ (eq _ subset_rfl t) ((Z.hasΘ _ wide).2 t)
  refine ⟨Z.point, fun t J => (lead t J).1, ?_⟩
  obtain ⟨g, hg, g0, pure⟩ := pure χ₀ hχ y hy
  obtain ⟨c, c0, P, hP, eP⟩ := S.isWeights (C := C) L Q χ₀
  obtain ⟨T, _, le, prim⟩ := prim h
  obtain ⟨σ, -, bd⟩ := Z.boundary (wide.mono le) fun t => by rw [← eq T le, Edge.primitive_spec]; exact prim t
  have : Nonempty (Slot D.basic.N fun v : D.B.PrimesAboveP L.U => v.K) :=
    let v : D.B.PrimesAboveP L.U := Classical.arbitrary _; ((enum_bijective v.K).1.2 v.K.val).elim fun a _ => ⟨v, ⟨0, Nat.succ_pos _⟩, a.2⟩
  rw [← card_slot]
  refine extends_of_pure (C := C) (fun v : D.B.PrimesAboveP L.U => 𝔏.Bd v.K) S.edge (Z.analytic _ wide) D.p_ne_two χ₀ (S.toT L Q) hy.locs (S.isLocal L Q) (S.indep L Q)
    (u := fun χ => c * χ₀ (toCl _ _ Z.y) * χ (S.toT L Q (toCl _ _ Z.y))) hP (hg.mul hP.hol) (fun z => g0 ?_) ((Chars.Hol.const _).mul (.apply _)) (by simp [c0]) ?_
  · obtain ⟨χ, n⟩ := hP.exists_ne
    exact funext (hg.eq_zero_of_mul (p := p) hP.hol n fun χ => (mul_eq_zero.1 (congrFun z χ)).resolve_right)
  filter_upwards [pure, eventually_all.2 fun t => eventually_all.2 fun J => (lead t J).2,
    ((S.isHom_toT L Q).tendsto_affine χ₀).eventually ((bd _ le wide).2.and (eventually_all.2 fun J => Arc.near (hy.edge J) (bd _ le wide).2))]
    with χ pure lead bd ne
  obtain ⟨A, hA⟩ := pure (left_ne_zero_of_mul ne)
  refine ⟨A, fun t => σ t (fun v => (χ₀ * χ.comp (S.toT L Q)).comp (localToClassGroup D.B L.U _ v)) * (χ₀ * χ.comp (S.toT L Q)) (toCl _ _ (cond t 1 Z.y)), hA,
    right_ne_zero_of_mul ne, ?_, fun t J => (hA.lead J _).eq (lead t J) fun θ => ?_⟩
  · have := bd.1.1
    rw [Fintype.prod_bool, eP, Algebra.algebraMap_self_apply] at this
    rw [mul_mul_mul_comm, this]; simp; ring
  · have := (bd.2 J θ).2 t
    clear hA A bd lead pure
    generalize χ₀ * χ.comp (S.toT L Q) = ψ at this ⊢
    have same (v) : (ψ * θ.comp (y J)).comp (localToClassGroup D.B L.U _ v) = ψ.comp (localToClassGroup D.B L.U _ v) := ContinuousMonoidHom.ext fun u =>
      mul_eq_left.2 ((congrArg θ (hy.locs J v u)).trans (map_one θ))
    have b (β : Blocks D.basic.N C _) : blk β (localToClassGroup D.B L.U _) (ψ * θ.comp (y J)) = blk β (localToClassGroup D.B L.U _) ψ := by
      funext v i; simp only [blk, Blk.twist, same]
    rw [b, funext same] at this
    exact this

end ArtinSoluble.L.LagrangianBundles
