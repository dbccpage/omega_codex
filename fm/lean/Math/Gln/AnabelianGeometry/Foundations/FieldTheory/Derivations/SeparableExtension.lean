import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.DifferentAndSwanConductor
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.InertiaClosed
import Gln.AnabelianGeometry.Foundations.Algebra.Derivations.FormallyEtaleExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SeparableExtension
open HE HR FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations FinitelyManyRamifiedPlaces
theorem lift {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {p : ℕ} (hp : p.Prime) (A N : Subgroup G)
    (hA : IsClosed (A : Set G)) (hN : IsOpen (N : Set G)) {g : G} (hg : g ∈ A) {k : ℕ} (hk : g ^ p ^ k ∈ N) :
    ∃ w ∈ A, g⁻¹ * w ∈ N ∧ ∀ M : OpenNormalSubgroup G, ∃ n, w ^ p ^ n ∈ M := by
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup G).Normal⟩⟩
  have hc : ∀ M : OpenNormalSubgroup G, IsClosed {w | w ∈ A ∧ g⁻¹ * w ∈ N ∧ ∃ n, w ^ p ^ n ∈ M} := fun M => by
    refine hA.inter (((N.isClosed_of_isOpen hN).preimage (continuous_const_mul g⁻¹)).inter ?_)
    have := QuotientGroup.discreteTopology M.isOpen
    have e : {w | ∃ n, w ^ p ^ n ∈ M} = QuotientGroup.mk ⁻¹' {x : G ⧸ M.toSubgroup | ∃ n, x ^ p ^ n = 1} :=
      Set.ext fun w => exists_congr fun n => (QuotientGroup.eq_one_iff (N := M.toSubgroup) _).symm
    exact (e ▸ (isClosed_discrete _).preimage QuotientGroup.continuous_mk : IsClosed {w | ∃ n, w ^ p ^ n ∈ M})
  refine (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun M : OpenNormalSubgroup G => {w | w ∈ A ∧ g⁻¹ * w ∈ N ∧ ∃ n, w ^ p ^ n ∈ M})
    (fun M M' => ⟨M ⊓ M', fun w h => ⟨h.1, h.2.1, h.2.2.imp fun _ e => e.1⟩, fun w h => ⟨h.1, h.2.1, h.2.2.imp fun _ e => e.2⟩⟩)
    (fun M => ?_) (fun M => (hc M).isCompact) hc).elim fun w hw => ?_
  swap
  · rw [Set.mem_iInter] at hw
    exact ⟨w, (hw this.some).1, (hw this.some).2.1, fun M => (hw M).2.2⟩
  have := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  obtain ⟨j, a, ha, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.index_ne_zero_of_finite (H := M.toSubgroup)) p hp.ne_one
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.totient_pos.2 (pow_pos hp.pos k)).ne'
  have h := Nat.ModEq.pow_totient (((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm.pow_right k)
  obtain ⟨c, hc⟩ := h.symm.dvd
  refine ⟨g ^ a ^ (p ^ k).totient, pow_mem hg _, ?_, j, ?_⟩
  · rw [← zpow_natCast, eq_add_of_sub_eq' hc, zpow_add, Nat.cast_one, zpow_one, inv_mul_cancel_left, zpow_mul, zpow_natCast]
    exact zpow_mem hk _
  · rw [hf, pow_succ, ← pow_mul, mul_assoc, mul_comm a, ← e, pow_mul]
    exact M.toSubgroup.pow_index_mem _
variable {K : Type} [Field K] {l p : ℕ} [Fact l.Prime] {H U : Subgroup (GK K)} {s : ClosureValuationSubring K}
theorem core (h : IsOpenGaloisSubgroup₂ U) : IsOpenGaloisSubgroup₂ U.normalCore := by
  have := fi h
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen h))
theorem tame [hp : Fact p.Prime] (E : LocalFrobeniusFacts p K) (hH : IsOpenGaloisSubgroup₂ H) (hU : IsOpenGaloisSubgroup₂ U) (hs : s ≠ ⊤) (hw : H.carrier ∩ WildInertiaOver p {below s} ⊆ U) : ¬ p ∣ U.relIndex (H ⊓ InertiaGroupAt s) := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have := fi (core hU)
  have hi := (E H hH s hs).2.2.2.1
  obtain ⟨P⟩ : Nonempty (Sylow p (↥(H ⊓ InertiaGroupAt s) ⧸ U.normalCore.subgroupOf (H ⊓ InertiaGroupAt s))) := inferInstance
  refine fun h => P.not_dvd_index (h.trans ?_)
  rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  refine Subgroup.index_dvd_of_le fun g hg => ?_
  obtain ⟨k, hk⟩ := P.isPGroup' ⟨_, hg⟩
  obtain ⟨w, a, b, c⟩ := lift hp.out (H ⊓ InertiaGroupAt s) U.normalCore ((H.isClosed_of_isOpen hH).inter (by
    rw [show (InertiaGroupAt s).toSubmonoid = {g | InertAt g s} from Set.ext hi]; exact AffineCurveCorrespondences.inertClosed s)) (core hU) g.2 (k := k)
    ((QuotientGroup.eq_one_iff (N := U.normalCore.subgroupOf (H ⊓ InertiaGroupAt s)) (g ^ p ^ k)).1 (congrArg Subtype.val hk))
  exact inv_mem_iff.1 ((U.mul_mem_cancel_right (hw ⟨a.1, ⟨s, hs, rfl, (hi _).1 a.2⟩, c⟩)).1 (U.normalCore_le b))
def IsLeibnizOnSeparable (δ : Cl K →+ Cl K) : Prop := ∀ x y, ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ x → ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ y → δ (x * y) = x * δ y + y * δ x
def UniformizersAndApproximation (K : Type) [Field K] : Prop := ∀ H : Subgroup (GK K), IsOpenGaloisSubgroup₂ H → (∀ s ≠ ⊤, ∃ t, IsUniformizerFixedBy H s t) ∧ ∀ Z : ValuationSubringSet K, Z.Finite → ∀ a ρ : PlaceOrbitQuotient H → Cl K,
  (∀ o, ProductFormulaTraceTheory.IsSeparableFixedBy H (a o) ∧ ProductFormulaTraceTheory.IsSeparableFixedBy H (ρ o) ∧ ρ o ≠ 0) → ∃ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ∧ ∀ s ≠ ⊤, below s ∈ Z → s.valuation (y - a (mk H s)) < s.valuation (ρ (mk H s))
variable {ka : Type} [Field ka] [Algebra ka K] (hI : FieldOfCoverExists) (hB : IsFunctionFieldCharPrimeToEll l p ka K)
include hI hB
theorem fld (hH : IsOpenGaloisSubgroup₂ H) : ∃ (ka' K' : Type) (_ : Field ka') (_ : Field K') (_ : Algebra ka' K') (φ : K' →+* Cl K) (b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}),
    IsFunctionFieldCharPrimeToEll l p ka' K' ∧ (∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ ∃ x, y = φ x) ∧ ∀ s (hs : s ≠ ⊤), s.comap φ = (b.symm ⟨mk H s, out_ne hs⟩).1 := by
  obtain ⟨ka', K', _, _, _, j, i, r, b, hB', -, h1, h2, h3⟩ := hI l p ka K hB H hH
  refine ⟨ka', K', _, _, _, j.toRingHom.comp (algebraMap K' _), b, hB', h2, fun s hs => ?_⟩
  rw [← (h3 _).1, b.apply_symm_apply, ← out_cm _ fun x => (h2 _).2 ⟨x, rfl⟩]; rfl
theorem ak (E : LocalFrobeniusFacts p K) : UniformizersAndApproximation K := by
  intro H hH
  obtain ⟨ka', K', _, _, _, φ, b, ⟨-, -, _, -, hK⟩, h2, h3⟩ := fld hI hB hH
  have hb := base_holds ka' K' hK
  choose t ht using hb.1
  refine ⟨fun s hs => ⟨_, (uf_map_iff_isUnif φ h2 _ (h3 s hs) _).2 (ht _)⟩, fun Z hZ a ρ h => ?_⟩
  choose a' ha using fun o => (h2 _).1 (h o).1
  choose ρ' hρ using fun o => (h2 _).1 (h o).2.1
  choose D hD using fun o => hb.2.2.2.2.1 (ρ' o) fun e => (h o).2.2 (by rw [hρ, e, map_zero])
  have hM := (fin_r E hH hZ).preimage (f := fun x => (b x).1) (Subtype.val_injective.comp b.injective).injOn
  obtain ⟨n, hn⟩ := (hM.image fun x => D (b x).1 x).bddAbove
  obtain ⟨y, hy⟩ := hb.2.2.2.2.2.2.2.1 hM.toFinset (fun x => a' (b x).1) t (n + 1) fun x _ => ht x
  refine ⟨φ y, (h2 _).2 ⟨y, rfl⟩, fun s hs hz => ?_⟩
  have e := h3 s hs
  generalize hx : b.symm ⟨mk H s, out_ne hs⟩ = x at e
  have e' : mk H s = (b x).1 := by rw [← hx, b.apply_symm_apply]
  have m : (b x).1.out ≠ ⊤ ∧ below (b x).1.out ∈ Z := by
    obtain ⟨g, -, e⟩ := (mk_eq _).1 e'
    exact ⟨(b x).2, by rw [← e, below_act]; exact hz⟩
  rw [ha, hρ, ← map_sub, ← not_le, ← vle, e, e', not_le, hD _ x _ (ht x)]
  exact (hy x (hM.mem_toFinset.2 m)).trans_lt (zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero x (ht x))) (ht x).1
    (Int.lt_add_one_iff.2 (hn ⟨x, m, rfl⟩)))
theorem der (hD : DD) (hs : s ≠ ⊤) : ∃ d : Cl K →+ Cl K, IsLeibnizOnSeparable d ∧ ∀ H, IsOpenGaloisSubgroup₂ H → ∀ t, IsUniformizerFixedBy H s t → d t ≠ 0 ∧
    ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y → ProductFormulaTraceTheory.IsSeparableFixedBy H (d y / d t) ∧ ∀ δ, IsLeibnizOnSeparable δ → δ t = 1 → δ y = d y / d t := by
  have := hB.2.2.1
  obtain ⟨v, -⟩ := exists_place_eq_below (ka := ka) hs
  obtain ⟨t0, ht0⟩ := (base_holds ka K hB.2.2.2.2).1 v
  obtain ⟨δ0, a, -⟩ := hD l p ka K hB v t0 ht0
  let F := separableClosure K (Cl K)
  have := Algebra.FormallyEtale.of_isSeparable K F
  obtain ⟨d, hd⟩ := exists_derivation_extension_of_formallyEtale ka K F ((Algebra.linearMap K F).compDer δ0)
  obtain ⟨r, hr⟩ := (Algebra.linearMap F (Cl K)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap F _).injective)
  let d' : Cl K →+ Cl K := F.val.toRingHom.toAddMonoidHom.comp (d.toLinearMap.toAddMonoidHom.comp r.toAddMonoidHom)
  have e : ∀ x : F, d' x = d x := fun x => congrArg (fun y => (d y : Cl K)) (LinearMap.congr_fun hr x)
  have L : IsLeibnizOnSeparable d' := fun x y hx hy => by
    have := e (⟨x, hx.1⟩ * ⟨y, hy.1⟩)
    rw [d.leibniz] at this
    rw [e ⟨x, hx.1⟩, e ⟨y, hy.1⟩]; exact this
  have e1 : d' (algebraMap K _ t0) = 1 := (e (algebraMap K F t0)).trans (by simp [hd, a])
  refine ⟨d', L, fun H hH t ht => ?_⟩
  obtain ⟨ka', K', _, _, _, φ, b, hB', h2, h3⟩ := fld hI hB hH
  obtain ⟨u, rfl⟩ := (h2 t).1 ht.1
  obtain ⟨δ, -, -, c⟩ := DifferentAndSwanConductor.line hD hB' φ h2 ((uf_map_iff_isUnif φ h2 _ (h3 s hs) u).1 ht)
  have n : d' (φ u) ≠ 0 := fun z => by
    obtain ⟨x, hx⟩ := (h2 _).1 (fixedBy_of_le le_top ((DifferentAndSwanConductor.ft _).2 ⟨t0, rfl⟩))
    rw [hx, c d' L, z, mul_zero] at e1
    exact zero_ne_one e1
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := (h2 y).1 hy
  rw [c d' L x, mul_div_cancel_right₀ _ n]
  exact ⟨(h2 _).2 ⟨_, rfl⟩, fun δ' a b => by rw [c δ' a, b, mul_one]⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SeparableExtension
