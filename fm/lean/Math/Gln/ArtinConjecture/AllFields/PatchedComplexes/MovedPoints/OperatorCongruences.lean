import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory IsLocalRing ArtinSoluble.CA OperatorCalculus
variable {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} {Y : OperatorCalculus.Cx A} {z w f f' : End Y} {j : ℤ} {I I' B : Ideal R} {v v' : End Y → R}

theorem val_sq {r : R} : Val x (z ^ 2) j f r ↔ Val x z j f r := by
  simpa using val_pow_smul (x := x) (z := z) (j := j) (f := f) (r := r) two_ne_zero (c := 1) (by simp)

theorem cuts_sq : Cuts x (z ^ 2) j ↔ Cuts x z j := by
  refine ⟨fun h => ⟨(riesz_pow two_ne_zero).1 h.1, fun i hi => ?_, ?_⟩, fun h => by simpa using h.pow_smul two_ne_zero (c := 1) (by simp)⟩
  · exact (h.2 i hi).elim fun n h => ⟨2 * n, by rwa [pow_mul]⟩
  · exact h.3.elim fun n h => ⟨2 * n, by rwa [pow_mul]⟩

theorem defines_sq : Defines x B (z ^ 2) j I v ↔ Defines x B z j I v := by simp only [Defines, cuts_sq, ideal, val_sq]

theorem null_self : OperatorCalculus.Null x (z - z : End Y) := Htpy.null x ⟨.refl _⟩

theorem defines_ne [IsLocalRing R] {K : Type} [Field K] (d : Defines x (maximalIdeal R) z j I v) (g : R →+* K) [IsLocalHom g] :
    Cuts (g.comp x) z j ∧ (ideal (g.comp x) z j = ⊥ ↔ I ≠ ⊤) ∧ ∀ f, Val (g.comp x) z j f (g (v f)) := by
  have e : (maximalIdeal R).map g = ⊥ := le_bot_iff.1 ((map_maximalIdeal_le g).trans maximalIdeal_eq_bot.le)
  obtain ⟨a, b, c⟩ := d K g ⟨1, by simpa using e⟩
  refine ⟨a, b ▸ ⟨?_, fun h => le_bot_iff.1 (e ▸ Ideal.map_mono (le_maximalIdeal h))⟩, c⟩
  rintro h rfl
  simp [Ideal.map_top] at h

variable (x z j f) in
def UV : Prop := ∃ r, IsUnit r ∧ Val x z j f r

variable (z) in
def sandwichProduct : List (End Y) → End Y
  | [] => z ^ 2
  | f :: l => z ^ 2 * f * sandwichProduct l

section
variable [IsLocalRing R] (c : Cuts x z j) (s : Sharp x z) (ne : ideal x z j ≠ ⊤) {l : List (End Y)}
include c s ne

theorem UV.mul (h : UV x z f j) (h' : UV x z f' j) : UV x z (f * z ^ 2 * f') j := by
  obtain ⟨r, u, h⟩ := h
  obtain ⟨r', u', h'⟩ := h'
  obtain ⟨t, ht⟩ := c.exists_val z
  have := Common.isLocalRing_quot ne
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := ideal x z j))
  exact ⟨_, (u.mul ((this.1 _ (c.isUnit ht)).pow 2)).mul u', Val.mul_through ((s j).mono one_le_two) h ht h'⟩

theorem exists_sandwich_eq_sq_mul (h : ∀ f ∈ l, UV x z f j) : ∃ t, sandwichProduct z l = z ^ 2 * t ∧ ∀ f, UV x z f j → UV x z (t * f) j := by
  induction l with
  | nil => exact ⟨1, (mul_one _).symm, fun f h => by rwa [one_mul]⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨t, e, k⟩ := ih h.2
    exact ⟨a * z ^ 2 * t, by simp only [sandwichProduct, e, mul_assoc], fun f hf => by rw [mul_assoc]; exact h.1.mul c s ne (k f hf)⟩

theorem exists_sw_eq_mul_sq (h : ∀ f ∈ l, UV x z f j) : ∃ t, sandwichProduct z l = t * z ^ 2 ∧ ∀ f, UV x z f j → UV x z (f * t) j := by
  induction l with
  | nil => exact ⟨1, (one_mul _).symm, fun f h => by rwa [mul_one]⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨t, e, k⟩ := ih h.2
    exact ⟨z ^ 2 * a * t, by simp only [sandwichProduct, e, mul_assoc], fun f hf => by simpa only [mul_assoc] using k _ (hf.mul c s ne h.1)⟩

theorem operatorCongruence_sandwich_pow (h : ∀ f ∈ l, UV x z f j) (n : ℕ) : UV x z (sandwichProduct z l ^ n) j := by
  obtain ⟨t, e, k⟩ := exists_sandwich_eq_sq_mul c s ne h
  have o : UV x z 1 j := ⟨1, isUnit_one, val_one⟩
  induction n with
  | zero => exact o
  | succ n ih => simpa only [pow_succ' _ n, e, one_mul, mul_assoc] using o.mul c s ne (k _ ih)
end

variable [IsCNL R]

theorem defines_unique (d : Defines x (maximalIdeal R) z j I v) (d' : Defines x (maximalIdeal R) z j I' v') : I = I' :=
  (d.unique (maximalIdeal_le_jacobson _) d').1

theorem ideal_unique (d : Defines x (maximalIdeal R) z j I v) (d' : Defines x (maximalIdeal R) w j I' v') (ne : I ≠ ⊤)
    (u : ∀ n : ℕ, IsUnit (v (w ^ n))) : I' = I := by
  have (n : ℕ) : I' ⊔ maximalIdeal R ^ (n + 1) = I ⊔ maximalIdeal R ^ (n + 1) := by
    have le : I ⊔ maximalIdeal R ^ (n + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (sup_le (le_maximalIdeal ne) (Ideal.pow_le_self n.succ_ne_zero))
    have := Common.isLocalRing_quot (ne_top_of_le_ne_top le le_sup_right)
    let g := Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))
    have cm (J : Ideal R) : (J.map g).comap g = J ⊔ maximalIdeal R ^ (n + 1) := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    have nil : IsNilpotent ((maximalIdeal R).map g) := ⟨n + 1, by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _⟩
    obtain ⟨a, b, c⟩ := d _ g nil
    obtain ⟨a', b', -⟩ := d' _ g nil
    obtain ⟨m, hm⟩ := a'.1 j
    have := a.ideal_eq a' hm (a := 𝟙 _) (b := 𝟙 _) (by simpa using c (w ^ m)) ((u m).map g) fun h => le (by rw [← cm, ← b, h]; rfl)
    rw [← cm, ← cm, ← b, ← b', this]
  exact le_antisymm (fun a h => Common.mem_of_forall_pow fun n => this n ▸ Ideal.mem_sup_left h)
    fun a h => Common.mem_of_forall_pow fun n => (this n).symm ▸ Ideal.mem_sup_left h

structure Cut (x : A →+* R) (B : Ideal R) (z : End Y) (j : ℤ) (I : Ideal R) (v : End Y → R) : Prop where
  one : OneModule x z j
  df : Defines x (maximalIdeal R) z j I v
  riesz : Riesz ((Ideal.Quotient.mk B).comp x) z

theorem serves_sq (C : Coeff x) [∀ i, IsAdicComplete B ((C.cx.obj Y).X i)] (m : Model B (C.cx.map z)) :
    ∃ m' : Model B (C.cx.map (z ^ 2 : End Y)), m'.P = m.P :=
  ⟨(m.serves isUnit_one two_ne_zero ⟨.ofEq (by rw [one_smul]; exact map_pow (C.cx.mapEnd Y) z 2)⟩).model, rfl⟩

theorem cut_sq : Cut x B (z ^ 2) j I v ↔ Cut x B z j I v := by
  refine ⟨fun h => ⟨⟨cuts_sq.1 h.1.1, fun m => (serves_sq (hat x) m).elim fun m' e => e ▸ h.1.2 m'⟩, defines_sq.1 h.2, (riesz_pow two_ne_zero).1 h.3⟩,
    fun h => ⟨?_, defines_sq.2 h.2, (riesz_pow two_ne_zero).2 h.3⟩⟩
  obtain ⟨m, -⟩ := exists_summand h.1.1.1
  obtain ⟨m', e⟩ := serves_sq (hat x) m
  exact Summand.oneModule m' (cuts_sq.2 h.1.1) fun i hi => e ▸ h.1.2 m i hi.ne

theorem Cut.congr (h : Cut x B z j I v) (ne : B ≠ ⊤) (e : OperatorCalculus.Null ((Ideal.Quotient.mk B).comp x) (z - w : End Y)) :
    ∃ v', Cut x B w j I v' ∧ ∀ f, v' f - v f ∈ I ⊔ B := by
  have mp (T : Type) [CommRing T] (g : R ⧸ B →+* T) : OperatorCalculus.Null (g.comp ((Ideal.Quotient.mk B).comp x)) (z - w : End Y) :=
    fun i => (e i).of_ker (fun a h => by rw [RingHom.comp_apply, h, map_zero]) fun a h => h.map g
  obtain ⟨o, v', d, -⟩ := h.1.congr (w := w) h.2 (mp _ (Ideal.Quotient.factor (le_maximalIdeal ne)))
  refine ⟨v', ⟨o, d, h.3.congr e⟩, fun f => ?_⟩
  have := Common.isLocalRing_quot ne
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := B))
  have le := (pow_one _).trans_le (map_maximalIdeal_le (Ideal.Quotient.mk B))
  rw [← Ideal.mem_quotient_iff_mem_sup]
  refine ((d.map _ le).unique (I' := I.map (Ideal.Quotient.mk B)) (v' := Ideal.Quotient.mk B ∘ v) (maximalIdeal_le_jacobson _) fun T _ g n => ?_).2 f
  obtain ⟨a, -, c⟩ := h.2.map _ le T g n
  exact ⟨a.congr (mp T g), (d.map _ le T g n).2.1, fun f => (c f).congr (mp T g) null_self⟩

theorem cut_sandwich (o : OneModule x z j) (c : Cuts x z j) (s : Sharp x z) (ne : ideal x z j ≠ ⊤) {l : List (End Y)} (h : ∀ f ∈ l, UV x z f j)
    (hv : ∀ f, Val x z j f (v f)) : Cut x B (sandwichProduct z l) j (ideal x z j) v := by
  obtain ⟨t, e, k⟩ := exists_sandwich_eq_sq_mul c s ne h
  obtain ⟨t', e', k'⟩ := exists_sw_eq_mul_sq c s ne h
  obtain ⟨r, u, hr⟩ := k _ (k' _ ⟨1, isUnit_one, val_one⟩)
  obtain ⟨a, b, d⟩ := o.sandwich (f := t * (1 * t')) s (c.defines hv _) (by
    by_contra n
    exact (Submodule.sub_mem_iff_left (maximalIdeal R) n).1 (le_maximalIdeal ne (hr.iff.1 (hv _))) u)
  rw [← cut_sq, sq, congrArg₂ (· * ·) e e']
  simpa only [one_mul, mul_assoc] using Cut.mk (B := B) b d (a.riesz.map _)

end ArtinAllFields.CyclicPatchedModules.MovedPoints
