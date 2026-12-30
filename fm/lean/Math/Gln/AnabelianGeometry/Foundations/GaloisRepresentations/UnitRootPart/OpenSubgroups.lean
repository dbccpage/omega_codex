import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRootPart.SlopeBounds
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.DegreeOneElement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRootPart.VirtualFormOpenSubgroup
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.GL1Converse
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.OpenSubgroups
open HE HR VirtualRepresentationBasic OpenNormalKernel DegreeOneElement UnitRootSlopeBounds DegreeCharacterDensity SlopeDecompositionMain ResiduePowerAction InertiaFrobeniusResidue ClosureIsoValuationTransport
variable {l : ℕ} [Fact l.Prime] (j : HR.Qb →+* PadicAlgCl l) (PP : ValuationSubring HR.Qb)
def UnitRootFrobeniusCondition (p : ℕ) {K : Type} [Field K] (H : Subgroup (GK K)) (S : ValuationSubringSet K) {d : ℕ} (f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (PadicAlgCl l) d) : Prop :=
  (∀ g ∈ H, ∀ D, IsInverseFrobeniusOutside p S g D → ∃ A : Multiset HR.Qb, A.map j = (f g).charpoly.roots) ∧
    ∀ t : HR.Qbˣ, HasVirtualUnitPartAndSlopeGap PP p j H fun g D => (f g).charpoly.roots.map (j t ^ D * ·)
def UnitRootStatementOnSubgroup (p : ℕ) (K : Type) [Field K] (H : Subgroup (GK K)) : Prop := ∀ (S : ValuationSubringSet K) (d : ℕ) (f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (PadicAlgCl l) d), S.Finite →
  (∃ s : ValuationSubring (Cl K), s ≠ ⊤ ∧ below s ∈ S) → ProductFormulaTraceTheory.IsEllAdicRepUnramifiedOff H S f → 1 ≤ d → Submodule.span (PadicAlgCl l) (f '' barPart p H) = ⊤ →
  ((fun g => (f g).det) '' H).Finite → UnitRootFrobeniusCondition j PP p H S f
variable {p : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
theorem chart (hc : HCh) (hK : B.IsFunField ka K) {S : ValuationSubringSet K} (hS : S.Finite) (h : ∃ s : ValuationSubring (Cl K), s ≠ ⊤ ∧ below s ∈ S) : ∃ C : CoordinateChart K, IsAdmissibleCurveCoordinates C ka S ∧ p = C.p := by
  obtain ⟨s, a, b⟩ := h
  obtain ⟨C, ok⟩ := hc ka K S hK hS ⟨_, b, CapGL1AConvA.below_ne_top s a⟩
  have := Fact.mk ok.1
  exact ⟨C, ok, CharP.eq ka ‹_› (chr ok).1⟩
def sys (C : CoordinateChart K) {S : ValuationSubringSet K} {d : ℕ} {f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (PadicAlgCl l) d} (h : ProductFormulaTraceTheory.IsEllAdicRepUnramifiedOff ⊤ S f) : Sys C l S :=
  ⟨1, d, le_rfl, (⟨⟨fun g => f g, h.1.1⟩, fun a b => h.1.2 a trivial b trivial⟩ : ConstantExtensionFixingSubgroup C 1 →* _).toHomUnits,
    fun u v => ((continuousOn_univ.1 h.2.1).comp continuous_subtype_val).matrix_elem u v, h.2.2.1.imp fun _ a => ⟨a.1, fun g => a.2 g trivial⟩,
    fun s a b g c => Units.ext (h.2.2.2 g trivial ⟨s, ⟨a, b⟩, c⟩)⟩
omit [Finite ka] in
theorem sys_ev {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) {d : ℕ} {f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (PadicAlgCl l) d} (h : ProductFormulaTraceTheory.IsEllAdicRepUnramifiedOff ⊤ S f) {n z s g} (hz : z ∈ RationalChartPoints C S n) (hs : ValuationLiesOverPoint C s z)
    (hg : Fr C.p g⁻¹ s (C.f * n)) : (sys C h).ev n z = (f g).charpoly.roots := by
  have := ev_eq ok (sys C h) hz hs (⟨g, gc1 ok g⟩ : ConstantExtensionFixingSubgroup C (sys C h).c)⁻¹ hg
  rwa [inv_inv] at this
theorem top (hc : HCh) (h1 : HCof) (h2 : QuotientForAll) (h3 : DescentForAll) (hl : l ≠ p) (hP : PP.valuation (p : HR.Qb) < 1) (hK : B.IsFunField ka K) : UnitRootStatementOnSubgroup j PP p K ⊤ := by
  intro S d f hS hs hf hd hsp hdet
  obtain ⟨C, ok, rfl⟩ := chart (p := p) hc hK hS hs
  have := Fact.mk ok.1
  obtain ⟨b, e₀, A, a1, a2, a3⟩ := h1 l ka K C S j (sys C hf) ok hl rfl ⟨hd, eq_top_iff.2 (hsp.ge.trans (Submodule.span_mono (by
    rintro _ ⟨g, hg, rfl⟩; exact ⟨⟨g, gc1 ok g⟩, hg, rfl⟩)))⟩
    ((hdet.preimage Units.val_injective.injOn).subset (by rintro _ ⟨g, rfl⟩; exact ⟨g, trivial, rfl⟩))
  refine ⟨fun g _ D ⟨s, a, b⟩ => ?_, fun t => ?_⟩
  · obtain ⟨n, z, rfl, hn, hz, hs⟩ := pt ok b a.1 a.2
    exact ⟨_, (a2 n hn z hz).symm.trans (sys_ev ok hf hz hs b)⟩
  obtain ⟨S', m, Ne, s1, sf, ne, ho⟩ := h3 ka K C S PP d b e₀ A (t ^ C.f) ok hP a1 fun j' e he he' => h2 ka K C S j' d b e A ok he.pos a1 (a3 e he he')
  have key : ∀ g D (A' : Multiset HR.Qb), IsInverseFrobeniusOutside C.p S' g D → A'.map j = (f g).charpoly.roots.map (j t ^ D * ·) →
      ∃ n z s, D = C.f * n ∧ z ∈ RationalChartPoints C S' n ∧ ValuationLiesOverPoint C s z ∧ Fr C.p g⁻¹ s (C.f * n) ∧ A' = (A n z).map ((t ^ C.f).1 ^ n * ·) := fun g D A' ⟨s, a, b⟩ e => by
    obtain ⟨n, z, rfl, hn, hz, hs⟩ := pt (okm ok s1 sf) b a.1 a.2
    refine ⟨n, z, s, rfl, hz, hs, b, Multiset.map_injective j.injective ?_⟩
    rw [e, ← sys_ev ok hf (mem_rationalChartPoints_of_subset s1 hz) hs b, a2 n hn z (mem_rationalChartPoints_of_subset s1 hz)]; simp [pow_mul]
  refine ⟨S', Ne * C.f, sf, Nat.mul_pos ne (chr ok).2.2, fun g _ D A' a b x hx => ?_, fun c hc => ?_⟩
  · obtain ⟨n, z, s, rfl, hz, hs, hg, rfl⟩ := key g D A' a b
    obtain ⟨_, _, _, -, -, -, h⟩ := ho 1 le_rfl
    rw [mul_comm C.f]
    exact Bd.mul ((h n z hz s _ hs hg).2 x hx) _
  · obtain ⟨m', U, U', u1, u2, u3, h⟩ := ho c hc
    refine ⟨U.ker ⊓ U'.ker, le_top, u1.inter u2, fun g ⟨_, s, a, b⟩ => u3 s a.1 a.2 g b, _, _, fun g => (U g).val, fun g => (U' g).val, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
      fun g hg => ⟨congrArg Units.val hg.1, congrArg Units.val hg.2⟩, ?_⟩
    rintro g - _ ⟨D, A', a, b, rfl⟩
    obtain ⟨n, z, s, rfl, hz, hs, hg, rfl⟩ := key g D A' a b
    have := (h n z hz s _ hs hg).1
    rw [inv_inv] at this
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← reverse_prod_X_sub_C_eq_pp, ← rev_mul (Polynomial.monic_multisetProd_X_sub_C _) (Matrix.charpoly_monic _), this, un, Multiset.map_map]; rfl
theorem sub (hc : HCh) (h1 : HCof) (h2 : QuotientForAll) (h3 : DescentForAll) (hl : l ≠ p) (hP : PP.valuation (p : HR.Qb) < 1) (hK : B.IsFunField ka K)
    (H : Subgroup (GK K)) (hH : IsOpen (H : Set (GK K))) : UnitRootStatementOnSubgroup j PP p K H := by
  intro S d f hS ⟨s₀, x1, x2⟩ hf hd hsp hdet
  obtain ⟨M, hM, rfl⟩ := OpenSubgroupFixedField₃.exists_fixingSubgroup_eq_of_isOpen₂ H hH
  obtain ⟨ka', _, _, _, _, hfun⟩ := FiniteExtensionFunctionField.funField p ka K hK M hM
  obtain ⟨φ, hφ, Φ, c1, c2, hΦ⟩ := galois_group_transport K M M (RingEquiv.refl M)
  have hbel := below_tr M φ hφ
  have hact := fun (σ : GK M) => acts_tr φ σ (Φ σ : GK K) (hΦ σ)
  have sur : ∀ g ∈ M.fixingSubgroup, ∃ σ, (Φ σ).1 = g := fun g hg => ⟨Φ.symm ⟨g, hg⟩, by simp⟩
  have of : ∀ (T : ValuationSubringSet K) (T' : ValuationSubringSet M), (∀ u ∈ T', u.comap (algebraMap K M) ∈ T) → ∀ s, ProductFormulaTraceTheory.IsPlaceOff T s → ProductFormulaTraceTheory.IsPlaceOff T' (s.comap φ.toRingHom) := fun T T' h s a =>
    ⟨ne_top_tr φ s a.1, fun b => a.2 (hbel s ▸ h _ b)⟩
  have fo : ∀ (T : ValuationSubringSet K) (T' : ValuationSubringSet M), (∀ u ∈ T', u.comap (algebraMap K M) ∈ T) → ∀ σ D, IsInverseFrobeniusOutside p T (Φ σ).1 D → IsInverseFrobeniusOutside p T' σ D := fun T T' h σ D ⟨s, a, b⟩ =>
    ⟨_, of T T' h s a, b.1, (hact σ⁻¹ s _).2 (by rw [map_inv]; exact b.2)⟩
  obtain ⟨k1, k2⟩ := top j PP hc h1 h2 h3 hl hP hfun {u | u.comap (algebraMap K M) ∈ S} d (fun σ => f (Φ σ)) (finite_places_above K M hM S hS)
    ⟨_, ne_top_tr φ s₀ x1, by rw [Set.mem_setOf_eq, hbel]; exact x2⟩
    ⟨⟨by simp [hf.1.1], fun a _ b _ => by simp only [map_mul]; exact hf.1.2 _ (Φ a).2 _ (Φ b).2⟩, (hf.2.1.restrict.comp c1).continuousOn,
      hf.2.2.1.imp fun E a => ⟨a.1, fun σ _ => a.2 _ (Φ σ).2⟩, fun σ _ ⟨s, a, b⟩ => hf.2.2.2 _ (Φ σ).2 ⟨s.comap φ.symm.toRingHom,
        ⟨ne_top_tr φ.symm s a.1, fun h => a.2 (by rw [Set.mem_setOf_eq, ← comap_symm φ s, hbel]; exact h)⟩, by rw [inert_iff, ← hact, comap_symm, ← inert_iff]; exact b⟩⟩
    hd (eq_top_iff.2 (hsp.ge.trans (Submodule.span_mono (by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨σ, rfl⟩ := sur g hg.1
      exact ⟨σ, ⟨trivial, fun x ⟨n, a, b⟩ => φ.injective (by rw [hΦ, hg.2 _ ⟨n, a, by rw [← map_pow, b]⟩])⟩, rfl⟩))))
    (hdet.subset (by rintro _ ⟨σ, -, rfl⟩; exact ⟨_, (Φ σ).2, rfl⟩))
  refine ⟨fun g hg D a => ?_, fun t => ?_⟩
  · obtain ⟨σ, rfl⟩ := sur g hg
    exact k1 σ trivial D (fo _ _ (fun _ => id) σ D a)
  obtain ⟨S', Ne, sf, ne, k2, k3⟩ := k2 t
  have im : ∀ u ∈ S', u.comap (algebraMap K M) ∈ (·.comap (algebraMap K M)) '' S' := fun u hu => ⟨u, hu, rfl⟩
  refine ⟨_, Ne, sf.image (·.comap (algebraMap K M)), ne, fun g hg D A a => ?_, fun c hc => ?_⟩
  · obtain ⟨σ, rfl⟩ := sur g hg
    exact k2 σ trivial D A (fo _ _ im σ D a)
  obtain ⟨N, -, n1, n2, n3⟩ := k3 c hc
  refine ⟨(N.comap Φ.symm.toMonoidHom).map (Subgroup.subtype _), Subgroup.map_subtype_le _, hH.isOpenMap_subtype_val _ (n1.preimage c2), fun g ⟨hg, s, a, b⟩ => ?_,
    (n3.pull le_top (fun g => if h : g ∈ M.fixingSubgroup then Φ.symm ⟨g, h⟩ else 1) (fun _ _ => trivial) ?_ fun a ha b hb => ?_).mono le_rfl fun g hg => ?_⟩
  · obtain ⟨σ, rfl⟩ := sur g hg
    exact ⟨Φ σ, by simpa using n2 ⟨trivial, _, of _ _ im s a, by rw [inert_iff, hact, ← inert_iff]; exact b⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩; simpa [-IntermediateField.mem_fixingSubgroup_iff] using hg
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]
    exact (inv_mul_cancel (Φ.symm ⟨a * b, mul_mem ha hb⟩)).symm ▸ one_mem _
  · obtain ⟨σ, rfl⟩ := sur g hg
    rintro _ ⟨D, A, a, b, rfl⟩
    simp only [dif_pos hg, Subtype.coe_eta, MulEquiv.symm_apply_apply]
    exact ⟨D, A, fo _ _ im σ D a, b, rfl⟩
end PadicSections.G.FunctionFieldLanglands.OpenSubgroups
