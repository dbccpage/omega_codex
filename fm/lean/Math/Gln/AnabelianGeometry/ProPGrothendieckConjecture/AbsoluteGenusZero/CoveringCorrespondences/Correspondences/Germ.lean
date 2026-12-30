import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.EquivariantMapsToImages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
def functionGerm (C : IntermediateField (Qb p) F) : (Ge C → ℚ_[p]) →ₗ[ℚ_[p]] PadicGermSpace p (Qb p) F where
  toFun l := (fun u : ConstantPreservingAutomorphisms (Qb p) F => if h : ∃ v : Ge C, ∀ z, u.1.1 z = v.1 z then l h.choose else 0 :)
  map_add' l l' := by rw [← Germ.coe_add]; congr 1; funext u; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c l := by rw [RingHom.id_apply, ← Germ.coe_smul]; congr 1; funext u; simp only [Pi.smul_apply]; split_ifs <;> simp
variable {C : IntermediateField (Qb p) F}
theorem isGermOf_functionGerm (l : Ge C → ℚ_[p]) : Gof l (functionGerm C l) := ⟨_, rfl, fun u v e => by
  have h : ∃ v : Ge C, ∀ z, u.1.1 z = v.1 z := ⟨v, e⟩
  rw [dif_pos h, show h.choose = v from Subtype.ext (AlgEquiv.ext fun z => (h.choose_spec z).symm.trans (e z))]⟩
def liftTrivialOnConstants (v : Ge C) : ConstantPreservingAutomorphisms (Qb p) F := ⟨(v.1.toRingEquiv, 1), fun c => v.1.commutes ⟨_, C.algebraMap_mem c⟩⟩
theorem j1_ev (cv : Cv C ∅) {N : Set (Ge C)} (h : N ∈ nhds 1) : ∀ᶠ u in NearIdentityFilter₃ (Qb p) F, ∃ v ∈ N, ∀ z, u.1.1 z = v.1 z := by
  obtain ⟨s, hs, e⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨J, hJ⟩ := exists_finset_fixing_subset_of_mem_nhds hs
  obtain ⟨t, ht⟩ := cv.1
  have a : ∀ᶠ u in NearIdentityFilter₃ (Qb p) F, ∀ z ∈ J ∪ t, u.1.1 z = z := (Filter.eventually_all_finset _).2 fun z _ => mem_inf_of_left (mem_iInf_of_mem z fun _ h => h)
  filter_upwards [a, show ∀ᶠ u in NearIdentityFilter₃ (Qb p) F, u.1.2 = 1 from mem_inf_of_right fun _ h => h] with u a b
  refine ⟨geometricElementOfFixing C u.1.1 fun z m => ringAut_eq_of_mem_adjoin (k' := Qb p) u.1.1 1 t (fun z m => a z (Finset.mem_union_right _ m)) (fun c => by rw [u.2 c, b]; rfl) z (ht ▸ m), e (hJ _ fun z m => a z (Finset.mem_union_left _ m)), fun _ => rfl⟩
theorem functionGerm_eq_of_isGermOf (cv : Cv C ∅) {l : Ge C → ℚ_[p]} {x} (h : Gof l x) : functionGerm C l = x := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨f', e, hf'⟩ := isGermOf_functionGerm l
  rw [e, Germ.coe_eq]
  filter_upwards [j1_ev cv univ_mem] with u ⟨v, _, o⟩
  rw [hf u v o, hf' u v o]
theorem j1_hg (cv : Cv C ∅) {x} : x ∈ GermSpanOfClasses p C ↔ ∃ l ∈ PadicH1OfSubfield p C, functionGerm C l = x :=
  ⟨fun h => (Submodule.span_le (p := (PadicH1OfSubfield p C).map (functionGerm C))).2 (by rintro _ ⟨l, o⟩; exact ⟨l.1, l.2, functionGerm_eq_of_isGermOf cv o⟩) h, fun ⟨l, m, e⟩ => Submodule.subset_span ⟨⟨l, m⟩, e ▸ isGermOf_functionGerm l⟩⟩
theorem j1_up {G : Type} [Group G] [TopologicalSpace G] {S : Set G} {l : G → ℚ_[p]} (h : l ∈ H1 p S) (c : ℂ_[p]) : (fun u => l u • c) ∈ Submodule.span ℂ_[p] (PadicComplexHoms p S) :=
  have a := h1_mem.1 h
  Submodule.subset_span ⟨a.1.smul continuous_const, fun x y => by simp only [a.2.1, add_smul], fun x o => by simp only [a.2.2 x o, zero_smul]⟩
theorem exists_conj_of_mapsTo {C' : IntermediateField (Qb p) F} (a : RingAut F) (h : ∀ z ∈ C, a z ∈ C') (v : Ge C') : ∃ u : Ge C, ∀ z, v.1 (a z) = a (u.1 z) :=
  ⟨geometricElementOfFixing C (a⁻¹ * (liftTrivialOnConstants v).1.1 * a) fun z m => a.symm_apply_eq.2 (v.1.commutes ⟨_, h z m⟩), fun _ => (a.apply_symm_apply _).symm⟩
theorem j1_mv {R : Type} {C' : IntermediateField (Qb p) F} (a : RingAut F) (h : ∀ z ∈ C, a z ∈ C') {l : Ge C → R} {m m' : Ge C' → R} (e : CarriesFunctionTo a l m) (e' : CarriesFunctionTo a l m') : m = m' :=
  funext fun v => let ⟨u, o⟩ := exists_conj_of_mapsTo a h v; (e u v o).trans (e' u v o).symm
variable [IsAlgClosed F]
theorem j1_dn (rb : CompleteCurveMapsFreeValues) (cv : Cv C ∅) (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (w : Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)))) : f ∘ w.1 ∈ PadicH1OfSubfield p C := by
  obtain ⟨g, x, -, b, c⟩ := rb p (Qb p) F C ⟨RingHom.id _⟩ cv
  choose l hl using fun j => b.2 (Pi.single j 1)
  have e : w.1 = ∑ j, fun u => (l j).1 u • w.1 (x j) := c.injOn (hc_mem.1 w.2) (hc_mem.1 (sum_mem fun j _ => j1_up (l j).2 _)) (funext fun i => by
    have : ∀ j, (l j).1 (x i) = (Pi.single j 1 : _ → ℚ_[p]) i := fun j => congrFun (hl j) i
    simp [this, Pi.single_apply, -Fintype.sum_sum_type])
  have : f ∘ w.1 = ∑ j, f (w.1 (x j)) • (l j).1 := funext fun u => by
    conv_lhs => rw [e]
    simp [mul_comm]
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (l j).2
theorem germ_action_eq_self_of_fixed (ge : GermsNatural) (cv : Cv C ∅) {a : ConstantPreservingAutomorphisms (Qb p) F} (h : ∀ z ∈ C, a.1.1 z = z) {x} (m : x ∈ GermSpanOfClasses p C) : ac p a x = x := by
  obtain ⟨l, n, rfl⟩ := (j1_hg cv).1 m
  exact ((ge p F C cv).2.2 C a cv (fun z m => (h z m).symm ▸ m) ⟨l, n⟩ _ (isGermOf_functionGerm l)).2.2 h
theorem germ_action_eq_of_agree (ge : GermsNatural) (cv : Cv C ∅) {a b : ConstantPreservingAutomorphisms (Qb p) F} (h : ∀ z ∈ C, a.1.1 z = b.1.1 z) {x} (m : x ∈ GermSpanOfClasses p C) : ac p a x = ac p b x := by
  rw [← mul_inv_cancel_left b a, (ge p F C cv).1.2, End.mul_apply, germ_action_eq_self_of_fixed ge cv (a := b⁻¹ * a) (fun z m => b.1.1.symm_apply_eq.2 (h z m)) m]
theorem j1_le (ge : GermsNatural) (cv : Cv C ∅) {X} (cx : Cv X ∅) (h : C ≤ X) {x} (m : x ∈ GermSpanOfClasses p C) : x ∈ GermSpanOfClasses p X := by
  obtain ⟨l, n, rfl⟩ := (j1_hg cv).1 m
  obtain ⟨⟨l', a⟩, b, c⟩ := (ge p F C cv).2.2 X 1 cx (fun _ m => h m) ⟨l, n⟩ _ (isGermOf_functionGerm l)
  exact Submodule.subset_span ⟨l', c (fun _ _ => rfl) ▸ (b l').1 a⟩
end ProPGrothendieck.AbsoluteGenusZero.N
