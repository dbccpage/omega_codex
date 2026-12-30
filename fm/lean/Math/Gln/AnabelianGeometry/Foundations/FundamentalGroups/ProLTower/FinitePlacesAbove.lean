import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.ConstantsUnramified
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusElements.ResiduePowers
import Gln.AnabelianGeometry.Foundations.Valuations.PointCount.FieldPullback

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldPlacesOver

open B HR AffineCurveCorrespondences ConstantCompositumTower FiniteSubfieldFrobenius

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP (HE.Cl K) p]

theorem kSet_map (g : HE.GK K) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : g c ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hc; exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem kSet_pow' {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (m : ℕ) : c ^ m ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hc; exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem frob_const {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {N : ℕ} (hF : HE.Fr p g w N)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : g c = c ^ p ^ N := by
  by_cases h0 : c = 0
  · rw [h0, map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have hcw : c ∈ w := (w.valuation_le_one_iff c).1 (ConstantExtensionLift.val_const p w hc h0).le
  exact ConstantExtensionLift.eq_of_close p w (kSet_map p g hc) (kSet_pow' p hc _) (hF.2.2 c hcw)

theorem pow_kSet {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {N : ℕ} (hF : HE.Fr p g w N) (j : ℕ)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : (g ^ j) c = c ^ (p ^ N) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, frob_const p hF hc, ← pow_mul, ← pow_succ']

theorem pow_mem {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {N : ℕ} (hF : HE.Fr p g w N) (j : ℕ)
    (z : HE.Cl K) : (g ^ j) z ∈ w ↔ z ∈ w := by
  induction j generalizing z with
  | zero => simp
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, hF.2.1, ih]

variable (F : IntermediateField K (HE.Cl K))

abbrev BoundedDegreeConstantCompositum (M : ℕ) : Subfield (HE.Cl K) :=
  Subfield.closure ((F : Set (HE.Cl K)) ∪ (Q (K := K) p M : Set (HE.Cl K)))

theorem LM_mono {M M' : ℕ} (h : M ∣ M') : BoundedDegreeConstantCompositum p F M ≤ BoundedDegreeConstantCompositum p F M' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (fun x hx => Q_le p h hx))

def UnionOfConstantComposita : Subfield (HE.Cl K) where
  carrier := {z | ∃ M, 1 ≤ M ∧ z ∈ BoundedDegreeConstantCompositum p F M}
  zero_mem' := ⟨1, le_rfl, Subfield.zero_mem _⟩
  one_mem' := ⟨1, le_rfl, Subfield.one_mem _⟩
  add_mem' := fun {a b} ⟨m, hm, ha⟩ ⟨k, hk, hb⟩ => ⟨m * k, Nat.mul_pos hm hk,
    Subfield.add_mem _ (LM_mono p F (dvd_mul_right m k) ha) (LM_mono p F (dvd_mul_left k m) hb)⟩
  mul_mem' := fun {a b} ⟨m, hm, ha⟩ ⟨k, hk, hb⟩ => ⟨m * k, Nat.mul_pos hm hk,
    Subfield.mul_mem _ (LM_mono p F (dvd_mul_right m k) ha) (LM_mono p F (dvd_mul_left k m) hb)⟩
  neg_mem' := fun {a} ⟨m, hm, ha⟩ => ⟨m, hm, Subfield.neg_mem _ ha⟩
  inv_mem' := fun a ⟨m, hm, ha⟩ => ⟨m, hm, Subfield.inv_mem _ ha⟩

theorem mem_LM {z : HE.Cl K} (hz : z ∈ Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) :
    ∃ M, 1 ≤ M ∧ z ∈ BoundedDegreeConstantCompositum p F M := by
  have h : Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤ UnionOfConstantComposita p F := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨n, hn, hx⟩)
    · exact ⟨1, le_rfl, Subfield.subset_closure (Or.inl hx)⟩
    · exact ⟨n, hn, Subfield.subset_closure (Or.inr hx)⟩
  exact h hz

theorem core {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {N : ℕ}
    (hg : g ∈ F.fixingSubgroup) (hF : HE.Fr p g w N) {e : HE.GK K} (he : e ∈ F.fixingSubgroup)
    (hfix : ∀ c ∈ Q (K := K) p N, e c = c) {z : HE.Cl K}
    (hz : z ∈ Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) : e z ∈ w ↔ z ∈ w := by
  obtain ⟨M, hM, hzM⟩ := mem_LM p F hz
  have hN : 1 ≤ N := hF.1
  have hE : 1 ≤ N * M := Nat.mul_pos hN hM
  obtain ⟨j, hj⟩ := frob_of_fix p (e : HE.Cl K →+* HE.Cl K) hN hE (dvd_mul_right N M) (fun c hc => hfix c hc)
  have hgj : g ^ j ∈ F.fixingSubgroup := Subgroup.pow_mem _ hg j
  have hle : BoundedDegreeConstantCompositum p F (N * M) ≤ RingHom.eqLocusField (e : HE.Cl K →+* HE.Cl K)
      ((g ^ j : HE.GK K) : HE.Cl K →+* HE.Cl K) := by
    rw [Subfield.closure_le]
    rintro x (hx | hx)
    · exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 he x hx).trans
        ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hgj x hx).symm
    · exact (hj x hx).trans (pow_kSet p hF j ⟨N * M, hE, hx⟩).symm
  have hzE : e z = (g ^ j) z := hle (LM_mono p F (dvd_mul_left M N) hzM)
  rw [hzE, pow_mem p hF]

theorem cl_map {σ : HE.GK K} (hσ : σ ∈ F.fixingSubgroup) {z : HE.Cl K}
    (hz : z ∈ Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) :
    σ z ∈ Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) := by
  have h : Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤
      (Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)).comap (σ : HE.Cl K →+* HE.Cl K) := by
    rw [Subfield.closure_le]
    rintro x (hx | hx)
    · show σ x ∈ Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x hx]
      exact Subfield.subset_closure (Or.inl hx)
    · exact Subfield.subset_closure (Or.inr (kSet_map p σ hx))
  exact h hz

theorem act_eq {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {N : ℕ}
    (hg : g ∈ F.fixingSubgroup) (hF : HE.Fr p g w N) {h h' : HE.GK K} (hh : h ∈ F.fixingSubgroup)
    (hh' : h' ∈ F.fixingSubgroup) (hQ : ∀ c ∈ Q (K := K) p N, h c = h' c) {z : HE.Cl K}
    (hz : z ∈ Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) :
    z ∈ HE.act h w ↔ z ∈ HE.act h' w := by
  have e1 : z ∈ HE.act h w ↔ h.symm z ∈ w := Iff.rfl
  have e2 : z ∈ HE.act h' w ↔ h'.symm z ∈ w := Iff.rfl
  have hy : h.symm z ∈ Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) :=
    cl_map p F (Subgroup.inv_mem _ hh) hz
  have he : h'⁻¹ * h ∈ F.fixingSubgroup := Subgroup.mul_mem _ (Subgroup.inv_mem _ hh') hh
  have hfix : ∀ c ∈ Q (K := K) p N, (h'⁻¹ * h) c = c := fun c hc => by
    rw [AlgEquiv.mul_apply, hQ c hc]; exact h'.symm_apply_apply c
  have key := core p F hg hF he hfix hy
  have e3 : h'.symm z = (h'⁻¹ * h) (h.symm z) := by
    rw [AlgEquiv.mul_apply, h.apply_symm_apply]; rfl
  rw [e1, e2, e3, key]

theorem act_inv (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) : HE.act σ⁻¹ (HE.act σ w) = w := by
  ext a
  show σ.symm ((σ⁻¹).symm a) ∈ w ↔ a ∈ w
  rw [show (σ⁻¹).symm a = σ a from rfl, AlgEquiv.symm_apply_apply]

theorem ne_top_of {V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p F)} {w : ValuationSubring (HE.Cl K)}
    (hwV : w.comap (algebraMap (CompositumWithConstants₂ p F) (HE.Cl K)) = V.1) : w ≠ ⊤ := by
  rintro rfl
  apply V.2.2
  rw [← hwV]; ext x; simp

theorem fin_over
    (hZ : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∃ N, ∃ g ∈ F.fixingSubgroup, HE.Fr p g w N)
    (hT : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ w' : ValuationSubring (HE.Cl K),
      (∀ z ∈ F, z ∈ w ↔ z ∈ w') → ∃ τ ∈ F.fixingSubgroup, HE.act τ w' = w)
    (v : ValuationSubring F) :
    {V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p F) | ∃ w : ValuationSubring (HE.Cl K),
      w.comap (algebraMap (CompositumWithConstants₂ p F) (HE.Cl K)) = V.1 ∧ w.comap (algebraMap F (HE.Cl K)) = v}.Finite := by
  classical
  by_cases h0 : ∃ w0 : ValuationSubring (HE.Cl K), w0 ≠ ⊤ ∧ w0.comap (algebraMap F (HE.Cl K)) = v
  swap
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro V ⟨w, hwV, hwv⟩
    exact (h0 ⟨w, ne_top_of p F hwV, hwv⟩).elim
  obtain ⟨w0, hw0, hv0⟩ := h0
  obtain ⟨N, g, hg, hF⟩ := hZ w0 hw0
  haveI : Finite (Q (K := K) p N) := finite_Q p hF.1
  have hmapQ : ∀ (h : HE.GK K) (c : Q (K := K) p N), h c ∈ Q (K := K) p N := fun h c => by
    rw [mem_Q, ← map_pow, (mem_Q p).1 c.2]
  let r : F.fixingSubgroup → (Q (K := K) p N → Q (K := K) p N) := fun h c => ⟨h.1 c, hmapQ h.1 c⟩
  let W : F.fixingSubgroup → ValuationSubring (CompositumWithConstants₂ p F) :=
    fun h => (HE.act h.1 w0).comap (algebraMap (CompositumWithConstants₂ p F) (HE.Cl K))
  have hW : ∀ h h', r h = r h' → W h = W h' := by
    intro h h' hrr
    ext z
    have hQ : ∀ c ∈ Q (K := K) p N, h.1 c = h'.1 c := fun c hc =>
      congrArg Subtype.val (congrFun hrr ⟨c, hc⟩)
    exact act_eq p F hg hF h.2 h'.2 hQ z.2
  have hA : (Set.range W).Finite := by
    have hsub : Set.range W ⊆ Set.range (fun φ : Set.range r => W (Classical.choose φ.2)) := by
      rintro _ ⟨h, rfl⟩
      exact ⟨⟨r h, h, rfl⟩, hW _ _ (Classical.choose_spec (⟨h, rfl⟩ : ∃ h', r h' = r h))⟩
    exact (Set.finite_range _).subset hsub
  refine (hA.preimage Subtype.val_injective.injOn).subset ?_
  rintro V ⟨w, hwV, hwv⟩
  have hag : ∀ z ∈ F, z ∈ w0 ↔ z ∈ w := fun z hz => by
    have h1 : (⟨z, hz⟩ : F) ∈ w0.comap (algebraMap F (HE.Cl K)) ↔
        (⟨z, hz⟩ : F) ∈ w.comap (algebraMap F (HE.Cl K)) := by rw [hv0, hwv]
    exact h1
  obtain ⟨τ, hτ, hτw⟩ := hT w0 hw0 w hag
  refine ⟨⟨τ⁻¹, Subgroup.inv_mem _ hτ⟩, ?_⟩
  show (HE.act τ⁻¹ w0).comap (algebraMap (CompositumWithConstants₂ p F) (HE.Cl K)) = V.1
  rw [← hτw, act_inv, hwV]

end ConstantFieldPlacesOver

namespace ConstantCompositumTower

theorem pSfin : PlacesOverExcludedFinite := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hZ : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∃ N, ∃ g ∈ X.F.fixingSubgroup, HE.Fr p g w N :=
    fun w hw => by
      obtain ⟨N, hN, -, hiff⟩ := AffineCurveCorrespondences.frobeniusDegreesAtPlace_holds p l hpl ka K hK X.F w hX hw
      exact ⟨N, (hiff N hN).2 dvd_rfl⟩
  have hT := fun (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) => (AffineCurveCorrespondences.decompositionGroupBasics_holds p l hpl ka K hK w hw).1 X.F
  refine (hS.biUnion fun v _ => ConstantFieldPlacesOver.fin_over p X.F hZ hT v).subset ?_
  rintro V ⟨w, hwV, hwS⟩
  exact Set.mem_biUnion hwS ⟨w, hwV, rfl⟩

end ConstantCompositumTower
end G
end PadicSections
