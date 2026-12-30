import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.CommonCurve
open RingTheory.Sequence Ideal IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B]

theorem mem_sup {𝔶 : Ideal A} {x y : A} : x ∈ 𝔶 ⊔ span {y} ↔ ∃ c, x - c * y ∈ 𝔶 := by
  rw [sup_comm, mem_span_singleton_sup]
  exact exists_congr fun c => ⟨fun ⟨b, h, e⟩ => by simpa [← e] using h, fun h => ⟨_, h, by ring⟩⟩

theorem reg_snoc {l : List A} {y : A} : IsWeaklyRegular A (l ++ [y]) ↔ IsWeaklyRegular A l ∧ Reg (ofList l) y := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem]
  simp [Reg]

theorem ann_sup {𝔶 : Ideal A} {t γ y : A} (a : Ann 𝔶 t γ) (b : Ann 𝔶 γ t) (r : Reg 𝔶 y) : Ann (𝔶 ⊔ span {y}) t γ := fun z => by
  have h0 := (a γ).2 (mem_sup.2 ⟨1, by simp⟩)
  simp only [mem_sup]
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨d, hd⟩ := mem_sup.1 ((b c).1 (r _ (by convert sub_mem (𝔶.mul_mem_left z h0) (𝔶.mul_mem_left γ h) using 1; ring)))
    obtain ⟨e, he⟩ := mem_sup.1 ((a (z - d * y)).1 (by convert add_mem h (𝔶.mul_mem_left y hd) using 1; ring))
    exact ⟨e, d, by rwa [sub_right_comm]⟩
  · rintro ⟨e, d, h⟩
    exact ⟨t * d, by convert add_mem (𝔶.mul_mem_left e h0) (𝔶.mul_mem_left t h) using 1; ring⟩

theorem reg_pair {t γ : A} (a : Ann ⊥ t γ) (b : Ann ⊥ γ t) {l : List A} (r : IsWeaklyRegular A l) :
    Ann (ofList l) t γ ∧ Ann (ofList l) γ t ∧ IsWeaklyRegular (A ⧸ span {t}) (l.map (Ideal.Quotient.mk (span {t}))) := by
  induction l using List.reverseRecOn with
  | nil => simp [a, b]
  | append_singleton l y ih =>
    rw [reg_snoc] at r
    obtain ⟨a, b, c⟩ := ih r.1
    rw [ofList_append, ofList_singleton, List.map_append, List.map_singleton, reg_snoc, ← map_ofList]
    refine ⟨ann_sup a b r.2, ann_sup b a r.2, c, Ideal.Quotient.mk_surjective.forall.2 fun x => ?_⟩
    rw [← _root_.map_mul, mem_quotient_iff_mem_sup, mem_quotient_iff_mem_sup, ← b, ← b, mul_left_comm]
    exact r.2 _

theorem ann_loc {𝔞 : Ideal A} {t γ : A} (a : Ann 𝔞 t γ) (S : Submonoid (A ⧸ 𝔞)) [Algebra (A ⧸ 𝔞) B] [IsLocalization S B] :
    Ann ⊥ (algebraMap _ B (Ideal.Quotient.mk 𝔞 t)) (algebraMap _ B (Ideal.Quotient.mk 𝔞 γ)) := fun z => by
  have h : ∀ z, Ideal.Quotient.mk 𝔞 t * z = 0 ↔ Ideal.Quotient.mk 𝔞 γ ∣ z := Ideal.Quotient.mk_surjective.forall.2 fun z => by
    rw [← _root_.map_mul, Ideal.Quotient.eq_zero_iff_mem, a, sup_comm, ← mem_quotient_iff_mem_sup, map_span, Set.image_singleton, mem_span_singleton]
  generalize Ideal.Quotient.mk 𝔞 t = t at h ⊢
  generalize Ideal.Quotient.mk 𝔞 γ = γ at h ⊢
  rw [bot_sup_eq, mem_span_singleton]
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨⟨x, u⟩, hx⟩ := IsLocalization.surj S z
    obtain ⟨v, hv⟩ := (IsLocalization.map_eq_zero_iff S B (t * x)).1 (by rw [_root_.map_mul, ← hx, ← mul_assoc, e, zero_mul])
    have := _root_.map_dvd (algebraMap _ B) ((h (v * x)).1 (by rwa [mul_left_comm]))
    rwa [_root_.map_mul, ← hx, (IsLocalization.map_units B v).dvd_mul_left, (IsLocalization.map_units B u).dvd_mul_right] at this
  · rintro ⟨x, rfl⟩
    rw [← mul_assoc, ← _root_.map_mul, (h γ).2 dvd_rfl]; simp

variable [IsNoetherianRing A]

theorem cm_pair [IsLocalRing A] [IsCM A] {t γ : A} (a : Ann ⊥ t γ) (b : Ann ⊥ γ t) [IsLocalRing (A ⧸ span {t})] :
    IsCM (A ⧸ span {t}) ∧ (maximalIdeal A).height ≤ (maximalIdeal (A ⧸ span {t})).height := by
  obtain ⟨l, m, r, h⟩ := IsCM.out (maximalIdeal A) inferInstance
  have r' := (reg_pair a b r).2.2
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (span {t})) Ideal.Quotient.mk_surjective
  have m' : ∀ y ∈ l.map (Ideal.Quotient.mk (span {t})), y ∈ maximalIdeal _ := List.forall_mem_map.2 fun y hy => map_nonunit _ _ (m y hy)
  constructor
  · refine IsCM.of_regular ((IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal m').2 r') ((ringKrullDim_quotient_le _).trans ?_)
    rw [← maximalIdeal_height_eq_ringKrullDim, List.length_map]; exact_mod_cast h
  · have := (IsCM.length_le_height r').trans (height_mono (span_le.2 m'))
    rw [List.length_map] at this; exact h.trans this

open Pointwise in
theorem exists_seq [IsCM A] (𝔞 : Ideal A) (x : A) {f : ℕ} (H : ∀ Q : Ideal A, Q.IsPrime → 𝔞 ≤ Q → x ∈ Q → f + 1 ≤ Q.height) :
    ∃ (z : A) (l : List A), z - x ∈ 𝔞 ∧ (∀ y ∈ l, y ∈ 𝔞) ∧ l.length = f ∧ IsWeaklyRegular A (z :: l) := by
  classical
  have av : ∀ S : Finset (Ideal A), (∀ Q ∈ S, Q ∈ minimalPrimes A) → ∃ z, z - x ∈ 𝔞 ∧ ∀ Q ∈ S, z ∉ Q := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨x, by simp⟩
    | insert Q S hQ ih =>
      simp only [Finset.forall_mem_insert]
      rintro ⟨m, ms⟩
      obtain ⟨z, h1, h2⟩ := ih ms
      by_cases hz : z ∈ Q
      swap; exact ⟨z, h1, hz, h2⟩
      have pr : Q.IsPrime := m.1.1
      obtain ⟨y, hy, n⟩ := SetLike.not_le_iff_exists.1 (show ¬ 𝔞 ⊓ S.inf id ≤ Q by
        rw [pr.inf_le, pr.inf_le']
        rintro (h | ⟨Q', h, l⟩)
        · simpa [height_eq_zero_iff.2 m] using H Q pr h ((Q.sub_mem_iff_right hz).1 (h h1))
        · exact hQ (le_antisymm (a := Q') l (m.2 (ms _ h).1 l) ▸ h))
      exact ⟨y + z, by rw [add_sub_assoc]; exact add_mem hy.1 h1, by rwa [Q.add_mem_iff_left hz],
        fun Q' h => by rw [Q'.add_mem_iff_right (Finset.inf_le (f := id) h hy.2)]; exact h2 _ h⟩
  obtain ⟨z, h1, h2⟩ := av (minimalPrimes.finite_of_isNoetherianRing A).toFinset (by simp)
  have rz : IsSMulRegular A z := (isRegular_iff_mem_nonZeroDivisors.2 (IsCM.mem_nonZeroDivisors (by simpa using h2))).left
  have : IsCM (A ⧸ span {z}) := ofList_singleton z ▸ IsCM.quotient_regular ((isWeaklyRegular_singleton_iff _ _).2 rz)
  obtain ⟨l, m, r, len⟩ := IsCM.exists_regular (𝔞.map (Ideal.Quotient.mk (span {z}))) (n := f) (by
    rw [height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q m => ?_
    have pr : Q.IsPrime := m.1.1
    have l := map_le_iff_le_comap.1 m.1.2
    have hz : z ∈ Q.comap (Ideal.Quotient.mk (span {z})) := by simp
    have := (H _ inferInstance l ((Submodule.sub_mem_iff_right _ hz).1 (l h1))).trans (height_le_height_add_one_of_mem hz)
    rwa [map_comap_of_surjective _ Ideal.Quotient.mk_surjective, ENat.add_le_add_iff_right (by simp)] at this)
  simp only [mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at m
  choose! g g1 g2 using m
  refine ⟨z, l.map g, h1, List.forall_mem_map.2 g1, by simpa using len, .cons rz ?_⟩
  have e : z • (⊤ : Submodule A A) = span {z} := by rw [← Submodule.ideal_span_singleton_smul]; simp
  rwa [(Submodule.quotEquivOfEq _ _ e).isWeaklyRegular_congr, ← isWeaklyRegular_map_algebraMap_iff (A ⧸ span {z}), List.map_map,
    List.map_congr_left (f := algebraMap A (A ⧸ span {z}) ∘ g) (g := id) g2, List.map_id]

open TensorProduct in
theorem vector {s : A →+* A} {𝔓 𝔠 : Ideal A} [𝔓.IsPrime] [𝔠.IsPrime] (le : 𝔠 ≤ 𝔓) (fix : ∀ x, s x - x ∈ 𝔓) (off : ∃ x, s x - x ∉ 𝔠) :
    ∃ D : Derivation ℤ A 𝔓.ResidueField, D ≠ 0 ∧ ∀ x, s x - x ∈ 𝔠 → D x = 0 := by
  let N : Submodule A (A ⧸ 𝔠) := .span A (Set.range fun x => Ideal.Quotient.mk 𝔠 (s x - x))
  let d : A →+ N := .mk' (fun x => ⟨Ideal.Quotient.mk 𝔠 (s x - x), Submodule.subset_span ⟨x, rfl⟩⟩) fun x y => by ext; simp; ring
  have dm : ∀ x y, d (x * y) = s x • d y + y • d x := fun x y => by ext; simp [d, Algebra.smul_def]; ring
  have : Nontrivial (𝔓.ResidueField ⊗[A] N) := (Module.mem_support_iff_nontrivial_residueField_tensorProduct ⟨𝔓, ‹_›⟩).1 (by
    obtain ⟨x, hx⟩ := off
    refine Module.mem_support_iff'.2 ⟨d x, fun r hr e => ?_⟩
    have : r * (s x - x) ∈ 𝔠 := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val e)
    exact hr (le ((‹𝔠.IsPrime›.mem_or_mem this).resolve_right hx)))
  have : Nontrivial (N →ₗ[A] 𝔓.ResidueField) := (LinearMap.liftBaseChangeEquiv 𝔓.ResidueField).toEquiv.nontrivial
  obtain ⟨φ, h⟩ := exists_ne (0 : N →ₗ[A] 𝔓.ResidueField)
  have hs : ∀ x, algebraMap A 𝔓.ResidueField (s x) = algebraMap A _ x := fun x => by
    rw [← sub_eq_zero, ← map_sub]; exact algebraMap_residueField_eq_zero.2 (fix x)
  refine ⟨.mk' (φ.toAddMonoidHom.comp d).toIntLinearMap fun x y => by simp [dm, Algebra.smul_def, hs], fun e => h ?_, fun x hx => ?_⟩
  · refine (Submodule.linearMap_eq_zero_iff_of_eq_span φ rfl).2 ?_
    rintro ⟨_, x, rfl⟩; exact DFunLike.congr_fun e x
  · have : d x = 0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 hx)
    simp [this]

end ArtinAllFields.CyclicPatchedModules.CommonCurve
