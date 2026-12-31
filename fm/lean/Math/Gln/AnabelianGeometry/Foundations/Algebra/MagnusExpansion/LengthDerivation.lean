import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.AugmentationDecomposition
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius MonoidAlgebra
namespace PadicSections.G.LengthDerivation
variable {O : Type} [CommRing O] {M : Type} [Monoid M]
def rl (a b : M) : Prop := ∃ x y, a = x * y ∧ b = y * x
def rep (w : M) : M := (Quot.mk rl w).out
theorem rep_mul (a b : M) : rep (a * b) = rep (b * a) := congrArg Quot.out (Quot.sound ⟨a, b, rfl, rfl⟩)
theorem rep_gen (w : M) : Relation.EqvGen rl w (rep w) := Quot.eqvGen_exact (Quot.out_eq _).symm
theorem kill {V : Type} [AddCommGroup V] [Module O V] (L : MonoidAlgebra O M →ₗ[O] V)
    (h : ∀ a b, L (single (a * b) 1) = L (single (b * a) 1)) (a b : MonoidAlgebra O M) : L (a * b) = L (b * a) := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, mul_add, map_add, map_add, ha, ha']
  | single x c =>
    induction b using induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, mul_add, map_add, map_add, ha, ha']
    | single y d =>
      rw [single_mul_single, single_mul_single, mul_comm d c, ← mul_one (c * d), ← smul_single', ← smul_single', map_smul, map_smul, h]
variable (O) in
def pj : MonoidAlgebra O M →ₗ[O] MonoidAlgebra O M := mapDomainLinearMap O O rep
theorem classProjection_single (w : M) (c : O) : pj O (single w c) = single (rep w) c := mapDomainLinearMap_single ..
theorem pj_eq_zero_of_mem_cm {z : MonoidAlgebra O M} (hz : z ∈ CommutatorSubmodule O (MonoidAlgebra O M)) : pj O z = 0 := by
  have : CommutatorSubmodule O (MonoidAlgebra O M) ≤ LinearMap.ker (pj O) := by
    rw [CommutatorSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact kill _ (fun a b => by rw [classProjection_single, classProjection_single, rep_mul]) a b
  exact this hz
variable {len : M → ℕ}
theorem gen_ind (hl : ∀ a b, len (a * b) = len a + len b) (S : Set ℕ) (C : Submodule O (MonoidAlgebra O M))
    (h : ∀ a b, len (a * b) ∈ S → single (a * b) 1 - single (b * a) 1 ∈ C) {a b : M} (hab : Relation.EqvGen rl a b) :
    len a = len b ∧ (len a ∈ S → single a 1 - single b 1 ∈ C) := by
  induction hab with
  | rel a b hr => obtain ⟨x, y, rfl, rfl⟩ := hr; exact ⟨by rw [hl, hl, add_comm], h x y⟩
  | refl a => simp
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb => by simpa using neg_mem (ih.2 (ih.1 ▸ hb))⟩
  | trans a b c _ _ i1 i2 => exact ⟨i1.1.trans i2.1, fun ha => by simpa using add_mem (i1.2 ha) (i2.2 (i1.1 ▸ ha))⟩
theorem len_rep (hl : ∀ a b, len (a * b) = len a + len b) (w : M) : len (rep w) = len w :=
  (gen_ind (O := ℤ) hl ∅ ⊤ (by simp) (rep_gen w)).1.symm
theorem sub_classProjection_mem_commutator (z : MonoidAlgebra O M) : z - pj O z ∈ CommutatorSubmodule O (MonoidAlgebra O M) := by
  induction z using induction_linear with
  | zero => simp
  | add a b ha hb => convert add_mem ha hb using 1; rw [map_add]; abel
  | single w c =>
    have := (gen_ind (len := fun _ => 0) (by simp) Set.univ (CommutatorSubmodule O (MonoidAlgebra O M))
      (fun a b _ => Submodule.subset_span ⟨single a 1, single b 1, by simp [single_mul_single]⟩) (rep_gen w)).2 trivial
    simpa [classProjection_single, smul_sub] using Submodule.smul_mem _ c this
variable (O len) in
def F (S : Set ℕ) : Submodule O (MonoidAlgebra O M) := supported O O {w | len w ∈ S}
theorem F_le {S : Set ℕ} {C : Submodule O (MonoidAlgebra O M)} (h : ∀ w, len w ∈ S → single w 1 ∈ C) : F O len S ≤ C := by
  rw [F, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩; exact h w hw
theorem mem_F {S : Set ℕ} {w : M} (h : len w ∈ S) : single w (1 : O) ∈ F O len S := by
  rw [F, supported_eq_span_single]; exact Submodule.subset_span ⟨w, h, rfl⟩
theorem F_mono {S S' : Set ℕ} (h : S ⊆ S') : F O len S ≤ F O len S' := F_le fun _ hw => mem_F (h hw)
theorem F_union (S S' : Set ℕ) : F O len (S ∪ S') = F O len S ⊔ F O len S' :=
  le_antisymm (F_le fun _ hw => hw.elim (fun h => Submodule.mem_sup_left (mem_F h)) fun h => Submodule.mem_sup_right (mem_F h))
    (sup_le (F_mono Set.subset_union_left) (F_mono Set.subset_union_right))
theorem F_univ (z : MonoidAlgebra O M) : z ∈ F O len Set.univ := fun _ _ => trivial
theorem F_mul (hl : ∀ a b, len (a * b) = len a + len b) {S S' U : Set ℕ} (h : ∀ a ∈ S, ∀ b ∈ S', a + b ∈ U) :
    F O len S * F O len S' ≤ F O len U := by
  rw [F, F, supported_eq_span_single, supported_eq_span_single, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  simp only [single_mul_single, mul_one]
  exact mem_F (by rw [hl]; exact h _ ha _ hb)
theorem F_sat [IsDomain O] {S : Set ℕ} {a : O} {z : MonoidAlgebra O M} (ha : a ≠ 0) (h : a • z ∈ F O len S) : z ∈ F O len S := by
  rw [F, mem_supported'] at *
  intro w hw
  simpa [ha] using h w hw
theorem sup_iff (hl : ∀ a b, len (a * b) = len a + len b) {S : Set ℕ} {z : MonoidAlgebra O M} :
    z ∈ F O len S ⊔ CommutatorSubmodule O (MonoidAlgebra O M) ↔ pj O z ∈ F O len S := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    rw [map_add, pj_eq_zero_of_mem_cm hb, add_zero]
    exact Submodule.mem_comap.1 <| F_le (C := (F O len S).comap (pj O)) (fun w hw => by
      rw [Submodule.mem_comap, classProjection_single]; exact mem_F (by rwa [len_rep hl])) ha
  · intro h
    exact Submodule.mem_sup.2 ⟨_, h, _, sub_classProjection_mem_commutator z, by abel⟩
theorem sup_sat [IsDomain O] (hl : ∀ a b, len (a * b) = len a + len b) {S : Set ℕ} {a : O} {z : MonoidAlgebra O M} (ha : a ≠ 0)
    (h : a • z ∈ F O len S ⊔ CommutatorSubmodule O (MonoidAlgebra O M)) : z ∈ F O len S ⊔ CommutatorSubmodule O (MonoidAlgebra O M) := by
  rw [sup_iff hl] at *
  exact F_sat ha (by rwa [map_smul] at h)
theorem Cm_sat [IsDomain O] {a : O} {z : MonoidAlgebra O M} (ha : a ≠ 0)
    (h : a • z ∈ CommutatorSubmodule O (MonoidAlgebra O M)) : z ∈ CommutatorSubmodule O (MonoidAlgebra O M) := by
  have := pj_eq_zero_of_mem_cm h
  rw [map_smul, smul_eq_zero] at this
  simpa [this.resolve_left ha] using sub_classProjection_mem_commutator z
variable (O len) in
def LengthDerivation₂ : MonoidAlgebra O M →ₗ[O] MonoidAlgebra O M := (basis M O).constr O fun w => (len w : O) • single w 1
theorem dl_single_eq_len_smul (w : M) (c : O) : LengthDerivation₂ O len (single w c) = (len w : O) • single w c := by
  have := (basis M O).constr_basis O (fun w => (len w : O) • single w (1 : O)) w
  rw [basis_apply] at this
  rw [← mul_one c, ← smul_single', map_smul, LengthDerivation₂, this, smul_comm]
theorem lengthDerivation_mul (hl : ∀ a b, len (a * b) = len a + len b) (a b : MonoidAlgebra O M) : LengthDerivation₂ O len (a * b) = LengthDerivation₂ O len a * b + a * LengthDerivation₂ O len b := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
  | single x c =>
    induction b using induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [mul_add, map_add, ha, ha']; abel
    | single y d =>
      rw [single_mul_single, dl_single_eq_len_smul, dl_single_eq_len_smul, dl_single_eq_len_smul, hl, smul_mul_assoc, mul_smul_comm, single_mul_single, Nat.cast_add, add_smul]
end PadicSections.G.LengthDerivation
