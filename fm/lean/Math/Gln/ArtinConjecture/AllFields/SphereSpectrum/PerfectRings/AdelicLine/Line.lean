import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.FayIdentity.KroneckerCocycle
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.Index
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings.AdelicHalfLine
open NumberField Topology
open ArtinSoluble.Z.K (Af Pl idem CMTypeData Witt)
open ArtinSoluble.Z.K.Ad (val val_eq val_alg ev_idem mem_box integralFiniteAdeles₈)
open FayIdentity (hl)
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime] (P : Set (Pl E))

lemma hl_coe_eq_self (y : half P) : hl P y = y := Subtype.ext y.2
lemma continuous_halfLine : Continuous (hl P) := (continuous_const.mul continuous_id).subtype_mk _
lemma hl_algebraMap (a : E) : hl P (algebraMap E _ a) = a • 1 := Subtype.ext ((mul_comm _ _).trans (Algebra.smul_def _ _).symm)

def lat : OpenAddSubgroup (half P) :=
  OpenAddSubgroup.comap (half P).subtype.toAddMonoidHom continuous_subtype_val ⟨(integralFiniteAdeles₈ E).toAddSubgroup, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂⟩

lemma compact_lat : IsCompact (lat P : Set (half P)) :=
  (isClosed_half P).isClosedEmbedding_subtypeVal.isCompact_preimage ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles

lemma hl_mem (a : Af E) : hl P a ∈ lat P ↔ ∀ w ∈ P, val w a ≤ 1 := by
  show (∀ w, val w (idem P * a) ≤ 1) ↔ _
  refine forall_congr' fun w => ?_
  by_cases h : w ∈ P <;> simp [val_eq (idem P), ev_idem, h]

lemma dense : DenseRange fun a : E => a • (1 : half P) := by
  simpa only [Function.comp_def, hl_algebraMap] using
    (Function.RightInverse.surjective (hl_coe_eq_self P)).denseRange.comp ArtinSoluble.Z.K.Ad.denseRange_algebraMap (continuous_halfLine P)

lemma fg (L : OpenAddSubgroup (half P)) :
    ∃ s : Finset (half P), (s : Set (half P)) ⊆ (L : Set (half P)) ∩ Set.range (fun a : E => a • (1 : half P)) ∧
      closure (AddSubgroup.closure (s : Set (half P)) : Set (half P)) ∈ 𝓝 0 := by
  obtain ⟨m, m0, hm⟩ := ArtinSoluble.Z.K.Ad.absorb (n := Unit) ArtinSoluble.Z.K.Ad.isCompact_pi
    ((L.isOpen.preimage ((continuous_halfLine P).comp (continuous_apply ()))).mem_nhds (by simp))
  let f : 𝓞 E →+ half P := .mk' (fun a => (m : E) • hl P (algebraMap E _ (a : E))) fun a b => by
    rw [← smul_add, ← map_add, ← map_add]; rfl
  have : AddGroup.FG (𝓞 E) := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨s, hs⟩ := (AddGroup.fg_iff_addSubgroup_fg f.range).1 inferInstance
  refine ⟨s, fun y h => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hs.le (AddSubgroup.subset_closure h)
    refine ⟨?_, m * a, (mul_smul _ _ _).trans (congrArg ((m : E) • ·) (hl_algebraMap P a).symm)⟩
    show (m : E) • hl P _ ∈ L
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
    have := hm (fun _ => algebraMap E (Af E) (a : E)) fun _ => ArtinSoluble.Z.K.Ad.alg_mem a
    exact this
  · rw [hs]
    filter_upwards [((lat P).isOpen.preimage (continuous_const_smul (m : E)⁻¹)).mem_nhds (x := 0) (by simp)] with y h
    have := ArtinSoluble.Z.K.Ad.of_dense ArtinSoluble.Z.K.Ad.denseRange_algebraMap ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂
      (C := {x | (m : E) • hl P x ∈ closure (f.range : Set (half P))}) (isClosed_closure.preimage ((continuous_halfLine P).const_smul (m : E)))
      (fun a h => by obtain ⟨a, rfl⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem h; exact subset_closure ⟨a, rfl⟩) (a := ((m : E)⁻¹ • y).1) h
    rwa [Set.mem_setOf_eq, hl_coe_eq_self, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at this

theorem isLine_of (h : ∏ᶠ w ∈ P, FinitePlace.mk w (p : E) = ((p : ℝ) ^ 1)⁻¹) : IsLine p E (half P) := by
  have p0 : (p : E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have mem (a : E) : a • (1 : half P) ∈ lat P ↔ ∀ w ∈ P, w.valuation E a ≤ 1 := by simp only [← hl_algebraMap, hl_mem, val_alg]
  have one : 1 ∈ lat P := by simpa using mem 1
  let L : AddSubgroup (Unit → E) := (lat P).toAddSubgroup.comap (.mk' (fun u => u () • 1) fun _ _ => add_smul _ _ _)
  let M := L.comap (nsmulAddMonoidHom p)
  have ix : L.relIndex M = p := by
    simpa using Kron.EulerLocalisation.index_eq (S := fun _ : Unit => P) (fun _ => h) one_ne_zero (L := L)
      fun u => (mem _).trans (by simp [Unique.forall_iff])
  have no : (p : E)⁻¹ • (1 : half P) ∉ lat P := fun m => hp.out.ne_one <| ix.symm.trans <| AddSubgroup.relIndex_eq_one.2 fun u hu =>
    (mem (u ())).2 fun w hw => by
      have := mul_le_one' ((mem _).1 m w hw) ((mem (p • u ())).1 hu w hw)
      rwa [← map_mul, nsmul_eq_mul, inv_mul_cancel_left₀ p0] at this
  have div (y : half P) : p • (p : E)⁻¹ • y = y := by rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ p0]
  refine ⟨dense P, ⟨lat P, compact_lat P, one, fun z m e => no ?_, fun y m => ?_⟩, fg P⟩
  · rwa [← e, smul_comm, div]
  obtain ⟨a, ha : a • (1 : half P) - (p : E)⁻¹ • y ∈ lat P⟩ :=
    (dense P).exists_mem_open ((lat P).isOpen.preimage (continuous_sub_right ((p : E)⁻¹ • y))) ⟨(p : E)⁻¹ • y, by simp⟩
  let g : M := ⟨fun _ => (p : E)⁻¹, show (p • (p : E)⁻¹) • (1 : half P) ∈ lat P by rwa [smul_assoc, div]⟩
  let x : M := ⟨fun _ => a, show (p • a) • (1 : half P) ∈ lat P by
    have := add_mem (nsmul_mem ha p) m
    rwa [smul_sub, div, sub_add_cancel, ← smul_assoc] at this⟩
  obtain ⟨i, hi⟩ := mem_zmultiples_of_prime_card (G := M ⧸ L.addSubgroupOf M) ix (g := g) (g' := x)
    fun e => no ((QuotientAddGroup.eq_zero_iff g).1 e)
  have : (a - i • (p : E)⁻¹) • (1 : half P) ∈ lat P :=
    (QuotientAddGroup.eq_iff_sub_mem (N := L.addSubgroupOf M) (x := x) (y := i • g)).1 hi.symm
  refine ⟨i, _, sub_mem this ha, ?_⟩
  rw [sub_smul, sub_sub_sub_cancel_left, smul_sub, div, smul_assoc, smul_comm p i, div, add_sub_cancel]

theorem isLine {X : CMTypeData E p} {χ : Eˣ →* Witt p} (q : Kron.IsQuad X χ) : IsLine p E (half X.conn) ∧ IsLine p E (half X.connᶜ) := by
  have s := q.isSide (K := E)
  have : Kron.above E X.conn = X.conn := Set.ext fun w =>
    ⟨fun ⟨v, h, e⟩ => (IsDedekindDomain.HeightOneSpectrum.ext (x := w) (y := v) e) ▸ h, fun h => ⟨w, h, rfl⟩⟩
  rw [this, Module.finrank_self] at s
  exact ⟨isLine_of _ s.half, isLine_of _ (Kron.EulerLocalisation.half_compl s)⟩

end ArtinAllFields.SphereSpectrum.PerfectRings.AdelicHalfLine
