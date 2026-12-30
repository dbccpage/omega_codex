import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.ConjugateEigenvalues

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Function MatrixRepresentation MonoidAlgebra TrivSqZeroExt Module Submodule
open scoped Classical
variable {Γ R R₁ A Ω C Λ ι ι' : Type} [Monoid Γ] [CommRing R] [CommRing R₁] [CommRing A] [Field Ω] [Field C] [Fintype Λ] [Fintype ι] [Fintype ι']
def isCharacterSumWithDerivatives (T : Γ → C) (T' : Λ → Γ → C) (σ : ι → MatrixRepresentation Γ C) (δ : ι → Λ → Γ → C) : Prop := (∀ j, (σ j).IsAbsolutelyIrreducible₂) ∧ T = ∑ j, (σ j).ch ∧ ∀ (c : Λ → C) j,
  (∀ b b', (∀ i, (σ i).ch ≠ (σ j).ch → (σ i).ev (.id C) b = 0 ∧ (σ i).ev (.id C) b' = 0) → t0l (.id C) (fun g => ∑ a, c a * T' a g) (b * b') = 0) ↔ ∀ g, ∑ a, c a * δ j a g = 0
variable [CharZero C]
theorem t0_g0 {π : A →+* C} {d : Λ → A →+ C} (h : ∀ a, isDerivationAlong₃ π (d a)) {σ : ι → MatrixRepresentation Γ A} (I : ∀ j, ((σ j).mp π).IsAbsolutelyIrreducible₂) (e : ∀ i j, ((σ i).mp π).ch = ((σ j).mp π).ch → (σ i).ch = (σ j).ch) {T : Γ → A} (t : T = ∑ j, (σ j).ch) :
    isCharacterSumWithDerivatives (π ∘ T) (fun a g => d a (T g)) (fun j => (σ j).mp π) fun j a g => d a ((σ j).ch g) := by
  refine ⟨I, funext fun g => by simp [t, ch_mp_apply], fun c j => ?_⟩
  obtain ⟨w, q⟩ := exists_dualNumber_hom_of_derivations h c
  obtain rfl : π = (fstHom C C C).toRingHom.comp w := RingHom.ext fun x => (q x).1.symm
  have := direction_kills_iff_snd_character_eq_zero (fun m => (σ m).mp w) (fstHom C C C).toRingHom (fun _ => rfl) I (fun a b o => by funext g; rw [ch_mp_apply, ch_mp_apply, e a b o]) j
  simp only [ch_mp_apply, q] at this
  refine .trans (forall₃_congr fun b b' _ => Eq.congr_left ?_) this
  induction b * b' using induction_linear with
  | single g => simp only [semilinearExtension_single, Finset.sum_apply, ch_mp_apply, ← map_sum, algebraMap_eq_inl, DualNumber.snd_mul, q, t]; simp
  | zero => simp
  | add _ _ u v => rw [map_add, map_add, snd_add, u, v]
theorem exists_constituents_off_hypersurface [IsAlgClosed C] [CharZero Ω] [IsDomain R] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω] {E : Λ → Ω →+ Ω} {D : Λ → R → R} (hE : ∀ a, isDerivationAlong₃ (.id _) (E a) ∧ ∀ r, E a (algebraMap R Ω r) = algebraMap R Ω (D a r))
    {ρ : ι → MatrixRepresentation Γ Ω} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) {T : Γ → R} (h : algebraMap R Ω ∘ T = ∑ j, (ρ j).ch) (ψ : R₁ →+* R) (b₀ : R₁[Γ]) : ∃ d ≠ 0, ∀ e : R →+* C, e d ≠ 0 → ∃ (σ : ι → MatrixRepresentation Γ C) (δ : ι → Λ → Γ → C),
    (∀ (Λ' : Type) [Fintype Λ'] (s : Λ' → Λ), isCharacterSumWithDerivatives (e ∘ T) (fun a g => e (D (s a) (T g))) σ (fun j a => δ j (s a)) ∧ ∀ j, t0M (fun a => δ j (s a)) ↔ derivedCharacterRelation (E ∘ s) (ρ j).ch) ∧
    ∀ j, (∀ b, (ρ j).ev ((algebraMap R Ω).comp ψ) b = 0 → (σ j).ev (e.comp ψ) b = 0) ∧ (((ρ j).ev ((algebraMap R Ω).comp ψ) b₀).det ≠ 0 → ((σ j).ev (e.comp ψ) b₀).det ≠ 0) := by
  obtain ⟨F, f, k⟩ := t0_fs I
  let μ j a a' (g : Γ × Γ) := E a ((ρ j).ch g.1) * E a' ((ρ j).ch g.2) - E a' ((ρ j).ch g.1) * E a ((ρ j).ch g.2)
  choose! g n using fun j a a' (o : ∃ g, μ j a a' g ≠ 0) => o
  obtain ⟨d, d0, S, m, l, x⟩ := exists_point_extension_off_hypersurface (R := R) (k := C) (F := F ∪ (⋃ a, E a '' F) ∪ (⋃ j, ⋃ a, ⋃ a', {(μ j a a' (g j a a'))⁻¹}) ∪ ⋃ j, {((ρ j).ev ((algebraMap R Ω).comp ψ) b₀).det⁻¹})
    (((f.union (Set.finite_iUnion fun _ => f.image _)).union (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _)).union (Set.finite_iUnion fun _ => Set.finite_singleton _))
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.image_subset_iff, Set.singleton_subset_iff] at l
  refine ⟨d, d0, fun e o => ?_⟩
  obtain ⟨π, w⟩ := x e o
  have nz : ∀ y : S, y.1 ≠ 0 → y.1⁻¹ ∈ S → π y ≠ 0 := fun y a b => left_ne_zero_of_mul_eq_one (b := π ⟨_, b⟩) (by rw [← map_mul, ← map_one π]; exact congrArg π (Subtype.ext (mul_inv_cancel₀ a)))
  let B : Subring Ω := ⟨⟨⟨⟨{x | x ∈ S ∧ ∀ a, E a x ∈ S}, fun u v => ⟨mul_mem u.1 v.1, fun a => (hE a).1 _ _ ▸ add_mem (mul_mem u.1 (v.2 a)) (mul_mem (u.2 a) v.1)⟩⟩, one_mem _, fun a => (hE a).1.one ▸ zero_mem _⟩,
    fun u v => ⟨add_mem u.1 v.1, fun a => map_add (E a) .. ▸ add_mem (u.2 a) (v.2 a)⟩, zero_mem _, fun a => (map_zero (E a)).symm ▸ zero_mem _⟩, fun u => ⟨neg_mem u.1, fun a => map_neg (E a) _ ▸ neg_mem (u.2 a)⟩⟩
  have mB : ∀ r, algebraMap R Ω r ∈ B := fun r => ⟨m r, fun a => (hE a).2 r ▸ m _⟩
  obtain ⟨σ, s, q⟩ := k B (fun x u => ⟨l.1.1.1 u, fun a => l.1.1.2 a u⟩) fun g => h ▸ mB _
  let π' := π.comp (Subring.inclusion (show B ≤ S from fun _ => And.left))
  let φ := (algebraMap R Ω).codRestrict B mB
  let δ (a) : B →+ C := .mk' (fun x => π ⟨_, x.2.2 a⟩) fun x y => (congrArg π (Subtype.ext (map_add (E a) x.1 y.1))).trans (map_add π ⟨_, x.2.2 a⟩ ⟨_, y.2.2 a⟩)
  have c : ∀ j g, (ρ j).ch g = (σ j).ch g := fun j g => s j ▸ ch_mp_apply ..
  have pe : π'.comp (φ.comp ψ) = e.comp ψ := RingHom.ext fun r => w _
  refine ⟨fun j => (σ j).mp π', fun j a g => δ a ((σ j).ch g), fun Λ' _ z => ⟨?_, fun j => ?_⟩, fun j => ?_⟩
  · convert t0_g0 (d := δ ∘ z) (π := π') (T := φ ∘ T) (fun a x y => show π _ = π _ * π _ + π _ * π _ by rw [← map_mul, ← map_mul, ← map_add]; exact congrArg π (Subtype.ext ((hE _).1 x.1 y.1))) (q C π').1 (q C π').2
      (funext fun g => Subtype.ext ((congrFun h g).trans (by simp [c]))) using 1
    · exact funext fun g => (w _).symm
    · exact funext₂ fun a g => (w _).symm.trans (congrArg π (Subtype.ext ((hE _).2 _).symm))
    · rfl
  · refine ⟨fun o => (relation_map_iff_of_injective S.subtype_injective).2 (relation_of_relation_map (δ := fun a g => ⟨_, ((σ j).ch g).2.2 (z a)⟩) π o) |>.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => by simp [c], fun ⟨a, a', u, v, o⟩ => ⟨a, a', (g j (z a) (z a')).1, (g j (z a) (z a')).2, sub_ne_zero.1 ?_⟩⟩
    have := l.1.2 j (z a) (z a')
    have := n j _ _ ⟨(u, v), sub_ne_zero.2 o⟩
    simp only [μ, c] at *
    simpa only [δ, map_sub, map_mul, AddMonoidHom.mk'_apply] using nz (⟨_, ((σ j).ch _).2.2 _⟩ * ⟨_, ((σ j).ch _).2.2 _⟩ - ⟨_, ((σ j).ch _).2.2 _⟩ * ⟨_, ((σ j).ch _).2.2 _⟩) this ‹_›
  · have y : ∀ b, (σ j).ev (φ.comp ψ) b = 0 ↔ (ρ j).ev ((algebraMap R Ω).comp ψ) b = 0 := fun b => by
      rw [← s j, ← map_eq_zero_iff B.subtype.mapMatrix (Matrix.map_injective B.subtype_injective), ← ev_mp]; rfl
    have y' : ((σ j).ev (φ.comp ψ) b₀).det = ((ρ j).ev ((algebraMap R Ω).comp ψ) b₀).det := by rw [← s j]; exact (B.subtype.map_det _).trans (congrArg _ (ev_mp ..).symm)
    rw [← pe]
    exact ⟨fun b o => (ev_mp ..).trans (by rw [(y b).2 o, map_zero]), fun o => ((congrArg _ (ev_mp ..)).trans (π'.map_det _).symm).trans_ne (nz ⟨_, _⟩ (y'.trans_ne o) (Set.mem_of_eq_of_mem (congrArg _ y') (l.2 j)))⟩
def characterTypeDim (F : (Γ → C) → Prop) (T : Γ → C) : ℕ := Classical.epsilon fun n => ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → MatrixRepresentation Γ C), (∀ j, (ρ j).IsAbsolutelyIrreducible₂) ∧ T = ∑ j, (ρ j).ch ∧ n = dimOfCharacterType F ρ
theorem t0_v {ρ : ι → MatrixRepresentation Γ C} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) {T} (h : T = ∑ j, (ρ j).ch) (F) : characterTypeDim F T = dimOfCharacterType F ρ := by
  obtain ⟨_, _, σ, a, b, c⟩ := Classical.epsilon_spec (p := fun n => ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → MatrixRepresentation Γ C), (∀ j, (ρ j).IsAbsolutelyIrreducible₂) ∧ T = ∑ j, (ρ j).ch ∧ n = dimOfCharacterType F ρ) ⟨_, ι, _, ρ, I, h, rfl⟩
  exact c.trans (dimOfCharacterType_eq_of_sum_character_eq a I (b.symm.trans h) F)
def isSumOfIrreducibleCharacters (T : Γ → C) : Prop := ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → MatrixRepresentation Γ C), (∀ j, (ρ j).IsAbsolutelyIrreducible₂) ∧ T = ∑ j, (ρ j).ch
theorem characterTypeDim_add {T T' : Γ → C} (h : isSumOfIrreducibleCharacters T) (h' : isSumOfIrreducibleCharacters T') : isSumOfIrreducibleCharacters (T + T') ∧ ∀ F, characterTypeDim F (T + T') = characterTypeDim F T + characterTypeDim F T' := by
  obtain ⟨ι, _, ρ, a, b⟩ := h
  obtain ⟨ι', _, ρ', a', b'⟩ := h'
  have e : T + T' = ∑ j, (Sum.elim ρ ρ' j).ch := by simp [b, b']
  exact ⟨⟨_, _, _, Sum.rec a a', e⟩, fun F => by rw [t0_v (Sum.rec a a') e, t0_v a b, t0_v a' b']; exact Fintype.sum_sum_type _⟩
omit [CharZero C] in
theorem dimOfCharacterType_le_and_eq_case {ρ : ι → MatrixRepresentation Γ C} {σ : ι → MatrixRepresentation Γ A} {F F'} (d : ∀ j, (ρ j).d = (σ j).d) (h : ∀ j, F (ρ j).ch → F' (σ j).ch) : dimOfCharacterType F ρ ≤ dimOfCharacterType F' σ ∧ (dimOfCharacterType F' σ ≤ dimOfCharacterType F ρ → ∀ j, (ρ j).d ≠ 0 → F' (σ j).ch → F (ρ j).ch) := by
  have l : ∀ j ∈ Finset.univ, (if F (ρ j).ch then (ρ j).d else 0) ≤ if F' (σ j).ch then (σ j).d else 0 := fun j _ => by
    have := h j
    split_ifs <;> simp_all
  refine ⟨Finset.sum_le_sum l, fun o j n r => by_contra fun q => n ?_⟩
  simpa [q, r, ← d, eq_comm] using (Finset.sum_eq_sum_iff_of_le l).1 ((Finset.sum_le_sum l).antisymm o) j (Finset.mem_univ j)
variable [IsAlgClosed C] {E : Type} [AddCommGroup E] [Module C E] {a : Γ →* End C E} {B Z S' S : Submodule C E} [FiniteDimensional C Z]
omit [CharZero C] in
theorem t0_y (s' : isStableSubmodule₂ a B) (s : isStableSubmodule₂ a Z) (l : B ≤ Z) : isSumOfIrreducibleCharacters (t0t a Z - t0t a B) := let ⟨ι, i, ρ, h, e, _⟩ := t0_p2 s' s l; ⟨ι, i, ρ, fun j => (h j).1, e⟩
theorem characterTypeDim_sub_eq_ite (s' : isStableSubmodule₂ a B) (s : isStableSubmodule₂ a Z) (l : B ≤ Z) {F} {t : Prop} (h : ∀ T' T, B ≤ T' → T ≤ Z → isSimpleStableStep a T' T → (F (t0t a T - t0t a T') ↔ t)) : characterTypeDim F (t0t a Z - t0t a B) = if t then finrank C Z - finrank C B else 0 := by
  obtain ⟨ι, _, ρ, k, e, -⟩ := t0_p2 s' s l
  have := finiteDimensional_of_le l
  have q : ∀ j, F (ρ j).ch ↔ t := fun j => let ⟨_, _, _, u, v, w, x⟩ := k j; x ▸ h _ _ u v w
  have := congrFun e 1
  simp only [Pi.sub_apply, t0_t1 s, t0_t1 s', Finset.sum_apply, character_one_eq_dim₄, ← Nat.cast_sum, ← Nat.cast_sub (finrank_mono l), Nat.cast_inj] at this
  rw [t0_v (fun j => (k j).1) e, dimOfCharacterType, this]
  by_cases t <;> simp [*]
variable {ρ : ι → MatrixRepresentation Γ C} (s' : isStableSubmodule₂ a B) (s : isStableSubmodule₂ a Z) (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) (e : t0t a Z - t0t a B = ∑ j, (ρ j).ch)
include s' s I e
theorem t0_st (p : isSimpleStableStep a S' S) (u : B ≤ S') (v : S ≤ Z) : ∃ j, (ρ j).ch = t0t a S - t0t a S' := by
  have := finiteDimensional_of_le v
  have := finiteDimensional_of_le p.2.2.1.le
  obtain ⟨σ, i, c, -⟩ := t0_p1 p
  obtain ⟨_, _, τ, i', c'⟩ := (characterTypeDim_add (t0_y s' p.1 u) (t0_y p.2.1 s v)).1
  obtain ⟨j, o⟩ := t0_mem (ρ := fun o => Option.elim o σ τ) (Option.rec i i') I (by simp [c, ← c', ← e]; abel) none
  exact ⟨j, o.trans c⟩
theorem exists_isSimpleStableStep_character_eq (l : B ≤ Z) (j) : ∃ S' S, B ≤ S' ∧ S ≤ Z ∧ isSimpleStableStep a S' S ∧ (ρ j).ch = t0t a S - t0t a S' := by
  obtain ⟨_, _, τ, k, c, -⟩ := t0_p2 s' s l
  obtain ⟨i, o⟩ := t0_mem I (fun j => (k j).1) (e.symm.trans c) j
  exact o ▸ (k i).2
omit s' s I e [CharZero C] in
theorem ev_eq_zero_iff_actsIntoSubmodule {ρ : MatrixRepresentation Γ C} (i : ρ.IsAbsolutelyIrreducible₂) (p : isSimpleStableStep a B Z) (c : ρ.ch = t0t a Z - t0t a B) (b) : ρ.ev (.id C) b = 0 ↔ actsIntoSubmodule a B Z b := by
  obtain ⟨σ, i', c', k⟩ := t0_p1 p
  exact .trans ⟨t0_ker i' (c'.trans c.symm), t0_ker i (c.trans c'.symm)⟩ (k b)
end ProPGrothendieck.VirtuallySolubleAction
