import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.FiniteDimension
noncomputable section
namespace ArtinAllFields.Tr.CoversSameClass
open CategoryTheory Finset

variable {A : Type} [CommGroup A] {X : Space A} (y : Aut X) (m : ℕ) {n : SimplexCategoryᵒᵖ}

@[ext] structure Seq (n : SimplexCategoryᵒᵖ) where
  c : A
  x : ℕ → X.V.obj n
  per : ∀ i, x (i + m) = y • x i

abbrev seqs : Space A :=
  spaceMk (Seq y m) (fun φ s => ⟨s.c, fun i => X.V.map φ (s.x i), fun i => by rw [s.per, face_aut]⟩) (fun a s => ⟨a * s.c, s.x, s.per⟩)
    (by simp) (by simp) (by simp) (by simp [mul_assoc]) fun _ _ _ => rfl

def Rel (n) (s s' : Seq y m n) : Prop := ∃ b : ℕ → A, (∀ i < m, s.x i = b i • s'.x i) ∧ s.c * ∏ i ∈ range m, b i = s'.c

def power : Space A :=
  quot (seqs y m) (Rel y m)
    (fun φ s s' ⟨b, h, h'⟩ => ⟨b, fun i hi => by show X.V.map φ (s.x i) = _; rw [h i hi, face_smul]; rfl, h'⟩)
    fun _ a _ _ ⟨b, h, h'⟩ => ⟨b, h, (mul_assoc _ _ _).trans (congrArg (a * ·) h')⟩

variable {y m}

def cl (s : Seq y m n) : (power y m).V.obj n := Quot.mk _ s

theorem cl_surjective : Function.Surjective (cl : Seq y m n → _) := Quot.mk_surjective

theorem smul_cl (a : A) (s : Seq y m n) : a • cl s = cl ⟨a * s.c, s.x, s.per⟩ := rfl

theorem cl_eq {s s' : Seq y m n} : cl s = cl s' ↔ Rel y m n s s' :=
  Quot.eq.trans (Equivalence.eqvGen_iff ⟨fun s => ⟨1, by simp⟩,
    fun ⟨b, h, h'⟩ => ⟨b⁻¹, fun i hi => by simp [h i hi], by simp [← h']⟩,
    fun ⟨b, h, h'⟩ ⟨c, k, k'⟩ => ⟨b * c, fun i hi => by simp [h i hi, k i hi, mul_smul], by simp [← k', ← h', prod_mul_distrib, mul_assoc]⟩⟩)

theorem Seq.add_mul (s : Seq y m n) (i k : ℕ) : s.x (i + m * k) = y ^ k • s.x i := by
  induction k with
  | zero => simp
  | succ k h => rw [Nat.mul_succ, ← add_assoc, s.per, h, pow_succ', mul_smul]

variable (y m)

def diagEnd : Subgroup.centralizer {y} →* End (power y m) where
  toFun u := homMk (fun n => Quot.map (fun s : Seq y m n => (⟨s.c, fun i => u.1 • s.x i, fun i => by
      rw [s.per, smul_smul, smul_smul, u.2 y rfl]⟩ : Seq y m n))
      fun s s' ⟨b, h, h'⟩ => ⟨b, fun i hi => by dsimp only; rw [h i hi, smul_comm], h'⟩)
    (by rintro _ _ φ ⟨s⟩; exact congrArg cl (Seq.ext rfl (funext fun i => (face_aut φ u.1 _).symm))) (by rintro _ a ⟨s⟩; rfl)
  map_one' := hom_ext' (by rintro _ ⟨s⟩; rfl)
  map_mul' _ _ := hom_ext' (by rintro _ ⟨s⟩; rfl)

def diag : Subgroup.centralizer {y} →* Aut (power y m) := (Aut.unitsEndEquivAut _).toMonoidHom.comp (diagEnd y m).toHomUnits

variable {y m} in
def Seq.shift (k : ℕ) (s : Seq y m n) : Seq y m n := ⟨s.c, fun i => s.x (i + k), fun i => by rw [add_right_comm, s.per]⟩

variable [NeZero m]

theorem finDim (hX : FinDim X) : FinDim (power y m) := by
  refine FinDim.quot (((Seen.const (Z := (seqs y m).V) (fun _ s => s.c) fun _ _ => rfl).and
    (Seen.all (range m) fun i => Seen.of (Z := (seqs y m).V) hX (fun _ s => s.x i) fun _ _ => rfl)).finDim fun n s s' h => ?_) _ _ _
  refine Seq.ext h.1 (funext fun i => ?_)
  rw [← Nat.mod_add_div i m, Seq.add_mul, Seq.add_mul, h.2 _ (mem_range.2 (Nat.mod_lt _ (NeZero.pos m)))]

def shiftEnd : End (power y m) :=
  homMk (fun n => Quot.map (Seq.shift 1) fun s s' ⟨b, h, h'⟩ => ⟨fun i => b ((i + 1) % m), fun i _ => by
      have e := fun s : Seq y m n => s.add_mul ((i + 1) % m) ((i + 1) / m)
      simp only [Nat.mod_add_div] at e
      simp only [Seq.shift]; rw [e, e, h _ (Nat.mod_lt _ (NeZero.pos m)), smul_comm], by
      refine Eq.trans (congrArg (s.c * ·) ?_) h'
      rw [prod_range, prod_range]
      exact Fintype.prod_equiv (Equiv.addRight 1) _ _ fun i => by simp [Fin.val_add]⟩)
    (by rintro _ _ φ ⟨s⟩; rfl) (by rintro _ a ⟨s⟩; rfl)

theorem shiftEnd_pow : shiftEnd y m ^ m = diagEnd y m ⟨y, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ := by
  have : ∀ k n (s : Seq y m n), (shiftEnd y m ^ k).hom.app n (cl s) = cl (s.shift k) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k h => intro n s; rw [pow_succ]; exact h n (s.shift 1)
  exact hom_ext' (by rintro n ⟨s⟩; exact (this m n s).trans (congrArg cl (Seq.ext rfl (funext s.per))))

def root : Aut (power y m) :=
  Aut.unitsEndEquivAut _ (Units.ofPow ((diagEnd y m).toHomUnits _) (shiftEnd y m) (NeZero.ne m) (shiftEnd_pow y m))

theorem root_pow : root y m ^ m = diag y m ⟨y, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ := by
  rw [root, ← map_pow]; exact congrArg (Aut.unitsEndEquivAut _) (Units.ext (shiftEnd_pow y m))

variable {y m}

theorem root_pow_cl (k : ℕ) (s : Seq y m n) : root y m ^ k • cl s = cl (s.shift k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k h => rw [pow_succ, mul_smul]; exact h (s.shift 1)

theorem commute_root (u) : Commute (diag y m u) (root y m) := aut_ext (by rintro _ ⟨s⟩; rfl)

theorem fixed_iff (a : Subgroup.centralizer {y}) (r : ℕ) (s : Seq y m n) : ((root y m ^ r)⁻¹ * diag y m a) • cl s = cl s ↔
    ∃ b : ℕ → A, (∀ i < m, a.1 • s.x i = b i • s.x (i + r)) ∧ s.c * ∏ i ∈ range m, b i = s.c := by
  rw [mul_smul, inv_smul_eq_iff, root_pow_cl]; exact cl_eq

end ArtinAllFields.Tr.CoversSameClass
