import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.FoxDerivatives
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.ConstantField
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantCount
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ConjugateTwist.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConstantFieldCardinality
open HE FoxDerivatives
theorem free {l : ℕ} [Fact l.Prime] {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] (j : Γ →* G) (hj : Topology.IsEmbedding j) (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (hl : N ≤ j.range) (I : Set G) (hI : I ⊆ N) (hc : ∀ g ∈ I, ∀ h, h * g * h⁻¹ ∈ I)
    (hU : ∀ U : OpenNormalSubgroup G, (∀ g ∈ I, g ∈ U) → IsPGroup l (j.range.map (QuotientGroup.mk' U.toSubgroup)) → N ≤ U.toSubgroup)
    (F) (hF : GroupRingUnramifiedFrobenius.Fre l (j.range.map (QuotientGroup.mk' N)) F) : ∃ (r : ℕ) (x : Fin r → Γ), FrI l (j ⁻¹' I) x := by
  obtain ⟨hn, -, -, -, ⟨r, x, hx⟩, -⟩ := hF
  have hn' : j.range.Normal := by
    rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' N) (H := j.range) (by rwa [QuotientGroup.ker_mk'])]; exact hn.comap _
  let q : Γ →* j.range.map (QuotientGroup.mk' N) := ((QuotientGroup.mk' N).comp j).codRestrict _ fun g => ⟨_, ⟨g, rfl⟩, rfl⟩
  have hq : Function.Surjective q := by rintro ⟨_, _, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
  have qc : Continuous q := (QuotientGroup.continuous_mk.comp hj.continuous).subtype_mk _
  have qq : Topology.IsQuotientMap q := qc.isClosedMap.isQuotientMap qc hq
  have qk : ∀ g, q g = 1 ↔ j g ∈ N := fun g => Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)
  choose s hs using id hq
  refine ⟨r, fun i => s (x i), fun Q _ _ hQ y => ?_⟩
  obtain ⟨f, ⟨f1, f2⟩, f3⟩ := hx Q hQ y
  refine ⟨f.comp q, ⟨f1.preimage qc, fun g hg => by simp [(qk g).2 (hI hg)], fun i => by simp [hs, f2]⟩, ?_⟩
  rintro f' ⟨g1, g2, g3⟩
  have hk : q.ker ≤ f'.ker := by
    obtain ⟨t, ht, e⟩ := hj.isOpen_iff.1 g1
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht (by
      have : (1 : Γ) ∈ j ⁻¹' t := e ▸ f'.ker.one_mem
      simpa using this)
    let U : OpenNormalSubgroup G := ⟨⟨(f'.ker.map j).normalCore ⊔ V.toSubgroup, Subgroup.isOpen_mono le_sup_right V.isOpen⟩, inferInstance⟩
    have := hU U (fun g hg => Subgroup.mem_sup_left fun b => ?_) ?_
    · intro g hg
      obtain ⟨a, ha, v, hv, e2⟩ := Subgroup.mem_sup_of_normal_right.1 (this ((qk g).1 hg))
      obtain ⟨a, ha', rfl⟩ := Subgroup.normalCore_le _ ha
      have : a⁻¹ * g ∈ j ⁻¹' t := hV (by rw [map_mul, ← e2, map_inv, inv_mul_cancel_left]; exact hv)
      rw [e] at this
      simpa using f'.ker.mul_mem ha' this
    · obtain ⟨a, ha⟩ := hl (hI (hc g hg b))
      exact ⟨a, g2 a (by rw [Set.mem_preimage, ha]; exact hc g hg b), ha⟩
    · rintro ⟨_, g, hg, rfl⟩
      obtain ⟨k, hk⟩ := hQ.exists_card_eq
      refine ⟨k, Subtype.ext ((QuotientGroup.eq_one_iff (g ^ l ^ k)).2 (Subgroup.mem_sup_left fun b => ?_))⟩
      obtain ⟨a, ha⟩ := hn'.conj_mem g hg b
      exact ⟨a ^ l ^ k, by show f' _ = 1; rw [map_pow, ← hk, pow_card_eq_one'], by rw [map_pow, ha, conj_pow]⟩
  have e := q.liftOfRightInverse_comp s hs ⟨f', hk⟩
  generalize q.liftOfRightInverse s hs ⟨f', hk⟩ = f'' at e
  simp only at e
  subst e
  rw [f3 f'' ⟨qq.isOpen_preimage.1 g1, fun i => by simpa [hs] using g3 i⟩]
variable {K : Type} [Field K]
theorem below_act_eq₂ (g : GK K) (s : ClosureValuationSubring K) : below (act g s) = below s := by
  ext a; simp [below, act]
theorem inertiaOff_conj_mem (Z : ValuationSubringSet K) (g : GK K) (hg : g ∈ InertiaOff₂ Z) (h : GK K) : h * g * h⁻¹ ∈ InertiaOff₂ Z := by
  obtain ⟨s, ⟨s1, s2⟩, s3⟩ := hg
  refine ⟨act h s, ⟨fun e => s1 (eq_top_iff.2 fun a _ => ?_), by rwa [below_act_eq₂]⟩, ModTwoSections.inertAt_conj_act s3⟩
  have : h a ∈ act h s := e ▸ trivial
  simpa [act] using this
theorem fin (H : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) (V : ValuationSubring K) : {o : PlaceOrbitQuotient H | below o.out = V}.Finite := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have := H.quotient_finite_of_isOpen hH
  rcases Set.eq_empty_or_nonempty {o : PlaceOrbitQuotient H | below o.out = V} with h | ⟨o₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  refine (Set.finite_range fun c : GK K ⧸ H => (Quot.mk _ (act c.out⁻¹ o₀.out) : PlaceOrbitQuotient H)).subset fun o ho => ?_
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj o₀.out o.out (h₀.trans ho.symm)
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  refine ⟨(g⁻¹ : GK K), Eq.trans (Quot.sound ⟨h, h.2, ?_⟩) o.out_eq⟩
  have : ∀ (a b : GK K) u, act a (act b u) = act (a * b) u := fun a b u => by ext; rfl
  rw [e, this, ← hg]; simp
theorem cst {l p : ℕ} {ka : Type} [Field ka] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (H : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) : ∃ r, 1 ≤ r ∧
    Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r ∧ (∀ g ∈ H, ∀ j, (∀ x ∈ kSet (K := K) p, g x = x ^ p ^ j) → r ∣ j) ∧
    ∃ F ∈ H, ∀ n, ∀ x ∈ kSet (K := K) p, (F ^ n) x = x ^ p ^ (r * n) := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨r, hr, h1, F, hF, h2⟩ := LabelledCurveModuli.openSubgroupActsOnConstants_holds p ka K hp hK H hH
  have cd : ∀ a, 1 ≤ a → Nat.card {x : Cl K // x ^ p ^ a = x} = p ^ a := fun a ha => AffineCurveCorrespondences.card_fixed_pow_prime_pow p a ha
  refine ⟨r, hr, ?_, fun g hg j hj => ?_, F, hF, fun n x hx => ?_⟩
  · rw [← cd r hr]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => by rw [← h2 x h.1, h.2 F hF], fun h => ⟨⟨r, hr, h⟩, fun g hg => h1 g hg x ⟨r, hr, h⟩ h⟩⟩)
  · obtain ⟨g', hg', e⟩ := LabelledCurveModuli.frobenius_on_constants_mod H r j ⟨F, hF, h2⟩ ⟨g, hg, hj⟩
    by_contra h
    have c := cd _ (Nat.pos_of_ne_zero fun e => h (Nat.dvd_of_mod_eq_zero e))
    have := Nat.finite_of_card_ne_zero (c ▸ pow_ne_zero _ hp.ne_zero)
    have := Nat.card_le_card_of_injective (Subtype.map (p := fun x : Cl K => x ^ p ^ r = x) (q := fun x => x ^ p ^ (j % r) = x) id fun x hx => by
      rw [id, ← e x ⟨r, hr, hx⟩, h1 g' hg' x ⟨r, hr, hx⟩ hx]) (Subtype.map_injective _ Function.injective_id)
    rw [c, cd r hr, Nat.pow_le_pow_iff_right hp.one_lt] at this
    exact absurd (Nat.mod_lt j hr) this.not_gt
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h2 x hx, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConstantFieldCardinality
