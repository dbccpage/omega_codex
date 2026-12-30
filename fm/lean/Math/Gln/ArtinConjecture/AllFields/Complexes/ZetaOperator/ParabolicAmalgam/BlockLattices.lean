import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
variable {p q n : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} {b : Bool}
  {A A' : GA K n} {w w' : Fin n → Af K} {m a : LeviBlockGroup n (Af K)}

variable (S) in
def adelesIntegralOffS : Subring (Af K) := ⨅ v ∉ S, (ArtinSoluble.Z.K.Ad.val v).integer

theorem mem_adelesIntegralOffS {x : Af K} : x ∈ adelesIntegralOffS S ↔ ∀ v ∉ S, ArtinSoluble.Z.K.Ad.val v x ≤ 1 := by simp [adelesIntegralOffS, Subring.mem_iInf, Valuation.mem_integer_iff]

theorem idem_mem {x : Af K} : idem Sᶜ * x ∈ integralFiniteAdeles₈ K ↔ x ∈ adelesIntegralOffS S := by
  rw [mem_adelesIntegralOffS]
  exact forall_congr' fun v => by by_cases h : v ∈ S <;> simp [ArtinSoluble.Z.K.Ad.val_eq, ev_idem, h]

theorem part_entry (i j) : (part Sᶜ A).val i j ∈ integralFiniteAdeles₈ K ↔ A.val i j ∈ adelesIntegralOffS S := by
  rw [mem_adelesIntegralOffS]
  exact forall_congr' fun v => by by_cases h : v ∈ S <;> by_cases e : i = j <;> simp [ArtinSoluble.Z.K.Ad.val_eq, ev_idem, h, e, val_part]

theorem lat_entry (h : A ∈ lat p n S) (i j) : A.val i j ∈ adelesIntegralOffS S := (part_entry i j).1 (entry_mem_integers_of_mem_cong h i j)

theorem mem_lat (hw : wild p K ⊆ S) : A ∈ lat p n S ↔ (∀ i j, A.val i j ∈ adelesIntegralOffS S) ∧ ∀ i j, A⁻¹.val i j ∈ adelesIntegralOffS S := by
  refine ⟨fun h => ⟨lat_entry h, lat_entry (inv_mem h)⟩, fun h => ?_⟩
  have := part_mem_cong_of_tame (p := p) (T := Sᶜ) (a := part Sᶜ A) (fun v h k => h (hw k))
    (mem_cong_one.2 (by simpa only [← map_inv, part_entry] using h))
  rwa [part_part, Set.inter_self] at this

theorem levi_mem_cong (h : m.1 ∈ cong q K n) (k : m.2 ∈ cong q K 1) : levi m ∈ cong q K (n + 1) := by
  rw [mem_cong] at *
  refine ⟨?_, fun i j v => ?_⟩
  · rw [← map_inv]; simp [-map_inv, Fin.forall_fin_succ', h.1, k.1]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simpa using k.2 0 0 v
    · simp [(Fin.castSucc_lt_last _).ne']
    · simp
    · simpa [one_apply] using h.2 _ _ v

theorem par_mem_cong : rad b w * levi m ∈ cong q K (n + 1) ↔ rad b w ∈ cong q K (n + 1) ∧ m.1 ∈ cong q K n ∧ m.2 ∈ cong q K 1 := by
  refine ⟨fun h => ?_, fun h => mul_mem h.1 (levi_mem_cong h.2.1 h.2.2)⟩
  suffices k : _ from ⟨(Subgroup.mul_mem_cancel_right _ (levi_mem_cong (And.left k) (And.right k))).1 h, k⟩
  have cc (w) (m : LeviBlockGroup n (Af K)) (i j : Fin n) : (rad b w * levi m).val i.castSucc j.castSucc = m.1.val i j := by
    cases b <;> simp [mul_apply, Fin.sum_univ_castSucc]
  have ll (w) (m : LeviBlockGroup n (Af K)) : (rad b w * levi m).val (.last n) (.last n) = m.2.val 0 0 := by
    cases b <;> simp [mul_apply, Fin.sum_univ_castSucc]
  rw [mem_cong, Blk.par_inv] at h
  simp only [mem_cong, Fin.forall_fin_one]
  exact ⟨⟨fun i j => by simpa only [cc, Prod.fst_inv] using h.1 i.castSucc j.castSucc,
    fun i j => by simpa only [Matrix.sub_apply, cc, one_apply, Fin.castSucc_inj] using h.2 i.castSucc j.castSucc⟩,
    by simpa only [ll, Prod.snd_inv] using h.1 (.last n) (.last n), by simpa only [Matrix.sub_apply, ll, one_apply_eq] using h.2 (.last n) (.last n)⟩

theorem levi_mem_lat (h : m.1 ∈ lat p n S) (k : m.2 ∈ lat p 1 S) : levi m ∈ lat p (n + 1) S := by
  rw [Lat.mem, part_levi]; exact levi_mem_cong h k

theorem rad_mem_lat (hw : wild p K ⊆ S) : rad b w ∈ lat p (n + 1) S ↔ ∀ i, w i ∈ adelesIntegralOffS S := by
  rw [mem_lat hw, ← rad_neg]
  cases b <;> simp [Fin.forall_fin_succ', ite_mem]

theorem ad_mem_lat (hw : wild p K ⊆ S) (h : m.1 ∈ lat p n S) (k : m.2 ∈ lat p 1 S) : ad b m ∈ lat p n S := by
  rw [mem_lat hw] at *
  rw [← map_inv, val_ad, val_ad]
  cases b
  · exact ⟨fun i j => mul_mem (k.1 0 0) (h.2 j i), fun i j => mul_mem (k.2 0 0) (h.1 j i)⟩
  · exact ⟨fun i j => mul_mem (k.2 0 0) (h.1 i j), fun i j => mul_mem (k.1 0 0) (h.2 i j)⟩

variable (S A) in
def latticeOffS : AddSubgroup (Fin n → Af K) where
  carrier := {w | ∀ i, (A⁻¹.val *ᵥ w) i ∈ adelesIntegralOffS S}
  zero_mem' := by simp
  add_mem' h k i := by rw [mulVec_add]; exact add_mem (h i) (k i)
  neg_mem' h i := by rw [mulVec_neg]; exact neg_mem (h i)

theorem mem_latt_iff_inv_mulVec_mem : w ∈ latticeOffS S A ↔ ∀ i, (A⁻¹.val *ᵥ w) i ∈ adelesIntegralOffS S := .rfl

theorem idem_compl_smul_mem_latt_iff : idem Sᶜ • w ∈ latticeOffS S A ↔ w ∈ latticeOffS S A := by
  simp [mem_latt_iff_inv_mulVec_mem, ← idem_mem, mulVec_smul, ← mul_assoc]

theorem mem_latt_congr_of_idem_smul_eq (h : idem Sᶜ • w = idem Sᶜ • w') : w ∈ latticeOffS S A ↔ w' ∈ latticeOffS S A := by rw [← idem_compl_smul_mem_latt_iff, h, idem_compl_smul_mem_latt_iff]

@[simp] theorem mem_latt_of_univ : w ∈ latticeOffS .univ A := by simp [mem_latt_iff_inv_mulVec_mem, mem_adelesIntegralOffS]

theorem mulVec_mem_latt_mul_iff : A'.val *ᵥ w ∈ latticeOffS S (A' * A) ↔ w ∈ latticeOffS S A := by simp [mem_latt_iff_inv_mulVec_mem]

theorem latt_le_of_inv_mul_integral (h : ∀ i j, (A'⁻¹ * A).val i j ∈ adelesIntegralOffS S) : latticeOffS S A ≤ latticeOffS S A' := fun w k i => by
  rw [show A'⁻¹.val *ᵥ w = (A'⁻¹ * A).val *ᵥ A⁻¹.val *ᵥ w by simp]
  exact (adelesIntegralOffS S).sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)

theorem latticeOffS_eq_of_mem_lat (h : A⁻¹ * A' ∈ lat p n S) : latticeOffS S A' = latticeOffS S A :=
  (latt_le_of_inv_mul_integral (lat_entry h)).antisymm (latt_le_of_inv_mul_integral (lat_entry (p := p) (by simpa using inv_mem h)))

theorem latt_ad_eq_of_inv_mul_mem_lat (hw : wild p K ⊆ S) (h : a.1⁻¹ * m.1 ∈ lat p n S) (k : a.2⁻¹ * m.2 ∈ lat p 1 S) : latticeOffS S (ad b m) = latticeOffS S (ad b a) :=
  latticeOffS_eq_of_mem_lat (by rw [← map_inv, ← map_mul]; exact ad_mem_lat hw h k)

theorem par_mem_lat (hw : wild p K ⊆ S) : (levi a)⁻¹ * (rad b w * levi m) ∈ lat p (n + 1) S ↔
    w ∈ latticeOffS S (ad b a) ∧ a.1⁻¹ * m.1 ∈ lat p n S ∧ a.2⁻¹ * m.2 ∈ lat p 1 S := by
  rw [← map_inv, ← mul_assoc, Blk.levi_rad, mul_assoc, ← map_mul, Lat.mem, map_mul (part Sᶜ), part_rad, part_levi, par_mem_cong, ← part_rad, ← Lat.mem,
    rad_mem_lat hw, map_inv]
  rfl

theorem isClopen_coe_latt : IsClopen (latticeOffS S A : Set (Fin n → Af K)) := by
  convert (ArtinSoluble.Z.K.Ad.isClopen_box Sᶜ 0 (one_ne_zero' K)).preimage (f := fun w : Fin n → Af K => A⁻¹.val *ᵥ w) (by fun_prop)
  ext w
  simp [mem_latt_iff_inv_mulVec_mem, mem_adelesIntegralOffS, ArtinSoluble.Z.K.Ad.mem_box]

theorem isCompact_latt_inter_preimage {C : Set (Fin n → Af K)} (c : IsCompact C) : IsCompact {w | w ∈ latticeOffS S A ∧ idem S • w ∈ C} := by
  refine ((c.prod ArtinSoluble.Z.K.Ad.isCompact_pi).image (f := fun z => z.1 + A.val *ᵥ z.2) (by fun_prop)).of_isClosed_subset
    (isClopen_coe_latt.1.inter (c.isClosed.preimage (continuous_const_smul _))) fun w h => ⟨(idem S • w, idem Sᶜ • A⁻¹.val *ᵥ w), ⟨h.2, fun i => idem_mem.2 (h.1 i)⟩, ?_⟩
  simp [mulVec_smul, ← add_smul]

theorem isTest_latt_inter_preimage {U : Set (Fin n → Af K)} (c : IsTest .univ U) : IsTest .univ {w | w ∈ latticeOffS S A ∧ idem S • w ∈ U} :=
  ⟨isCompact_latt_inter_preimage c.1, isClopen_coe_latt.2.inter (c.2.preimage (continuous_const_smul _)), Set.subset_univ _⟩

variable {φ ψ : (Fin n → Af K) → W}

variable (S) in
def IsSchwartzOnS (φ : (Fin n → Af K) → W) : Prop := ∃ ψ, IsSch .univ ψ ∧ φ = fun w => ψ (idem S • w)

theorem IsSchwartzOnS.zero : IsSchwartzOnS S (0 : (Fin n → Af K) → W) := ⟨_, .zero, rfl⟩

theorem IsSchwartzOnS.add : IsSchwartzOnS S φ → IsSchwartzOnS S ψ → IsSchwartzOnS S (φ + ψ) := by rintro ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.add k, rfl⟩

theorem IsSchwartzOnS.comp {V : Type} [AddCommGroup V] (h : IsSchwartzOnS S φ) (f : W → V) (z : f 0 = 0) : IsSchwartzOnS S fun w => f (φ w) := by
  obtain ⟨_, h, rfl⟩ := h; exact ⟨_, h.comp f z, rfl⟩

theorem IsSchwartzOnS.smul (h : IsSchwartzOnS S φ) (r : R) : IsSchwartzOnS S (r • φ) := h.comp (r • ·) (smul_zero r)

theorem IsSchwartzOnS.congr (h : IsSchwartzOnS S φ) (e : idem S • w = idem S • w') : φ w = φ w' := by obtain ⟨_, h, rfl⟩ := h; simp only [e]

theorem IsSchwartzOnS.smooth (h : IsSchwartzOnS S φ) : IsLocallyConstant φ := by obtain ⟨_, h, rfl⟩ := h; exact h.1.comp_continuous (continuous_const_smul _)

theorem IsSchwartzOnS.shift (h : IsSchwartzOnS S φ) (t) : IsSchwartzOnS S fun w => φ (t + w) := by
  obtain ⟨_, h, rfl⟩ := h; exact ⟨_, h.precomp (Homeomorph.addLeft (idem S • t)).isClosedEmbedding, by simp⟩

theorem IsSchwartzOnS.act (h : IsSchwartzOnS S φ) (P γ) : IsSchwartzOnS S fun w => φ (Kron.act P γ w) := by
  obtain ⟨_, h, rfl⟩ := h; exact ⟨_, h.precomp (Kron.actHomeo P γ).isClosedEmbedding, by simp [Kron.act_smul]⟩

theorem mem_sch_iff_isSchwartzOnS {φ : (Fin n → Af K) → R} : φ ∈ schwartzOnComponents n R S ↔ IsSchwartzOnS S φ := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨U, t, rfl⟩ := h; exact ⟨_, .ite t 1, rfl⟩
    | zero => exact .zero
    | add _ _ _ _ h k => exact h.add k
    | smul r _ _ h => exact h.smul r
  · rintro ⟨ψ, h, rfl⟩
    refine h.induction (P := fun ψ => (fun w => ψ (idem S • w)) ∈ schwartzOnComponents n R S) (zero_mem _) (fun _ _ h k => add_mem h k) fun U x t => ?_
    convert (schwartzOnComponents n R S).smul_mem (ψ x) (Submodule.subset_span ⟨U, t, rfl⟩)
    simp

variable (S A) in
def onLat (φ : (Fin n → Af K) → W) (w : Fin n → Af K) : W := if w ∈ latticeOffS S A then φ w else 0

theorem IsSchwartzOnS.isSchwartz_onLat (h : IsSchwartzOnS S φ) (A) : IsSch .univ (onLat S A φ) := by
  refine ⟨(LocallyConstant.indicator ⟨φ, h.smooth⟩ (isClopen_coe_latt (S := S) (A := A))).2, ?_, Set.subset_univ _⟩
  obtain ⟨ψ, h, rfl⟩ := h
  exact .intro (isCompact_latt_inter_preimage (S := S) (A := A) h.2) fun w k => ite_eq_right_iff.2 fun l => image_eq_zero_of_notMem_tsupport (f := ψ) fun e => k ⟨l, e⟩

end ArtinAllFields.Zeta.ParabolicAmalgam
