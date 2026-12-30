import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Defs
namespace ArtinSoluble.L.Purity₂
set_option linter.unusedSectionVars false
variable {k Γ ι : Type} [Field k] [Group Γ] {L N : Subgroup Γ} {χ χ' : Γ → kˣ} {l g : Γ}

theorem IsChar.one : IsChar L (1 : Γ → kˣ) := by simp [IsChar]
theorem IsChar.mul (h : IsChar L χ) (h' : IsChar L χ') : IsChar L (χ * χ') := fun a i b j => by simp [h a i b j, h' a i b j, mul_mul_mul_comm]
theorem IsChar.inv (h : IsChar L χ) : IsChar L χ⁻¹ := fun a i b j => by simp [h a i b j, mul_comm]
theorem IsChar.mono (h : IsChar L χ) (le : N ≤ L) : IsChar N χ := fun a i b j => h a (le i) b (le j)
def IsChar.hom (h : IsChar L χ) : L →* kˣ := .mk' (χ ·) fun a b => h a a.2 b b.2
theorem IsChar.map_one (h : IsChar L χ) : χ 1 = 1 := h.hom.map_one
theorem IsChar.map_inv (h : IsChar L χ) (m : l ∈ L) : χ l⁻¹ = (χ l)⁻¹ := h.hom.map_inv ⟨l, m⟩
theorem IsChar.conj (h : IsChar L χ) (a : g ∈ L) (b : l ∈ L) : χ (g * l * g⁻¹) = χ l := by simp [h _ (mul_mem a b) _ (inv_mem a), h g a l b, h.map_inv a]
theorem CharOf.one : CharOf N L (1 : Γ → kˣ) := ⟨.one, fun _ _ => rfl⟩
theorem CharOf.mul (h : CharOf N L χ) (h' : CharOf N L χ') : CharOf N L (χ * χ') := ⟨h.1.mul h'.1, fun g m => by simp [h.2 g m, h'.2 g m]⟩
theorem CharOf.inv (h : CharOf N L χ) : CharOf N L χ⁻¹ := ⟨h.1.inv, fun g m => by simp [h.2 g m]⟩
theorem Reach.le (h : Reach L N) : N ≤ L := by
  induction h with | refl => rfl | tail _ a b => exact a.1.trans b

section
variable {X V : Type} [MulAction Γ X] {s t : X} {x y : X → V}
theorem mem_orb_self : s ∈ orb L s := ⟨1, one_mem _, one_smul _ _⟩
theorem orb_symm : t ∈ orb L s → s ∈ orb L t := fun ⟨l, m, e⟩ => ⟨l⁻¹, inv_mem m, inv_smul_eq_iff.2 e.symm⟩
theorem orb_subset : t ∈ orb L s → orb L t ⊆ orb L s := by rintro ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩; exact ⟨b * a, mul_mem j i, mul_smul _ _ _⟩
theorem orb_eq (h : t ∈ orb L s) : orb L t = orb L s := (orb_subset h).antisymm (orb_subset (orb_symm h))
theorem orb_mono (le : N ≤ L) : orb N s ⊆ orb L s := fun _ ⟨l, m, e⟩ => ⟨l, le m, e⟩
theorem smul_mem_orb (m : l ∈ L) : l • t ∈ orb L s ↔ t ∈ orb L s := ⟨fun h => orb_subset h (orb_symm ⟨l, m, rfl⟩), fun h => orb_subset h ⟨l, m, rfl⟩⟩
theorem SameAt.of_mem (h : SameAt L s χ χ') (a : IsChar L χ) (b : IsChar L χ') (m : t ∈ orb L s) : SameAt L t χ χ' := fun l i e => by
  obtain ⟨g, j, rfl⟩ := orb_symm m
  simpa only [a.conj j i, b.conj j i] using h _ (mul_mem (mul_mem j i) (inv_mem j)) (by simp [mul_smul, e])
theorem exists_eig (h : IsChar L χ) (s : X) (tv : ∀ l ∈ L, l • s = s → χ l = 1) : ∃ c : X → kˣ, c s = 1 ∧ ∀ l ∈ L, ∀ t ∈ orb L s, c (l • t) = χ l * c t := by
  choose! b m e using fun t (h : t ∈ orb L s) => h
  refine ⟨χ ∘ b, tv _ (m s mem_orb_self) (e s mem_orb_self), fun l i t o => ?_⟩
  have o' := (smul_mem_orb i).2 o
  have := tv _ (mul_mem (inv_mem (m _ o')) (mul_mem i (m t o))) (by rw [mul_smul, mul_smul, inv_smul_eq_iff, e t o, e _ o'])
  rwa [h _ (inv_mem (m _ o')) _ (mul_mem i (m t o)), h.map_inv (m _ o'), inv_mul_eq_one, h l i _ (m t o)] at this
theorem exists_orb_reps [Finite ι] (w : ι → X) (h : ∀ s, ∃ i, s ∈ orb L (w i)) (T : Set X) :
    ∃ (n : ℕ) (v : Fin n → X), (∀ a, v a ∈ T) ∧ (∀ a b, v a ∈ orb L (v b) → a = b) ∧ ∀ s ∈ T, ∃ a, s ∈ orb L (v a) := by
  obtain ⟨n, o, e⟩ := ((Set.finite_range (orb L ∘ w)).subset (t := orb L '' T) (Set.image_subset_iff.2 fun s _ => (h s).imp fun _ m => (orb_eq m).symm)).fin_embedding
  choose v m k using fun a => e.subset ⟨a, rfl⟩
  exact ⟨n, v, m, fun a b i => o.injective (by rw [← k, ← k, orb_eq i]), fun s i => (e.symm.subset ⟨s, i, rfl⟩).imp fun a j => by rw [k, j]; exact mem_orb_self⟩

@[simp] theorem tr_one : tr (1 : Γ) x = x := by ext; simp [tr]
theorem tr_mul : tr (g * l) x = tr g (tr l x) := by ext; simp [tr, mul_smul]
theorem Inv.mono (h : Inv L x) (le : N ≤ L) : Inv N x := fun l m => h l (le m)
theorem Inv.eq (h : Inv L x) : t ∈ orb L s → x t = x s := fun ⟨l, m, e⟩ => e ▸ h l m s
theorem Inv.tr_eq (h : Inv L x) (m : g ∈ L) : tr g x = x := funext (h _ (inv_mem m))
theorem Inv.tr (h : Inv N x) (ga : Galois N L) (m : g ∈ L) : Inv N (tr g x) := fun l i r => by
  simpa [Purity₂.tr, mul_smul] using h _ (ga.2 _ (inv_mem m) l i) (g⁻¹ • r)

variable [AddCommGroup V] [Module k V]
theorem Inv.zero : Inv L (0 : X → V) := fun _ _ _ => rfl
theorem Inv.add (a : Inv L x) (b : Inv L y) : Inv L (x + y) := fun l m r => by simp [a l m, b l m]
theorem Inv.sub (a : Inv L x) (b : Inv L y) : Inv L (x - y) := fun l m r => by simp [a l m, b l m]
theorem Inv.smul (a : Inv L x) (c : k) : Inv L (c • x) := fun l m r => by simp [a l m]
theorem Inv.sum {S : Finset ι} {x : ι → X → V} (a : ∀ i ∈ S, Inv L (x i)) : Inv L (∑ i ∈ S, x i) := Finset.sum_induction _ _ (fun _ _ => .add) .zero a
theorem Eig.zero : Eig L χ (0 : X → V) := by simp [Eig]
theorem Eig.add (a : Eig L χ x) (b : Eig L χ y) : Eig L χ (x + y) := fun l m r => by simp [a l m, b l m]
theorem Eig.smul (a : Eig L χ x) (c : k) : Eig L χ (c • x) := fun l m r => by rw [Pi.smul_apply, a l m, smul_comm]; rfl
theorem Eig.mono (h : Eig L χ x) (le : N ≤ L) : Eig N χ x := fun l m => h l (le m)
theorem Eig.inv_smul {φ : X → k} (a : Eig L χ⁻¹ φ) (b : Eig L χ x) : Inv L (φ • x) := fun l m r => by simp [a l m, b l m, smul_smul, mul_right_comm _ (φ r)]
theorem mix_comm (f : (X → V) → k) (x y y') : mix f x y y' = mix f x y' y := by rw [mix, mix, add_right_comm, mul_comm (f (x + y))]
end

namespace PreBlocks
variable {B : PreBlocks k Γ} {s t : B.S} {T T' : Set B.S} {φ φ' : B.X → k} {e e' d : B.Pt} {M : Type} [AddCommGroup M] [Module k M] {u v : B.X → M}
theorem VanishesOutsideSlots.mono (h : B.VanishesOutsideSlots T u) (le : T ⊆ T') : B.VanishesOutsideSlots T' u := fun r n => h r fun m => n (le m)
theorem VanishesOutsideSlots.add (a : B.VanishesOutsideSlots T u) (b : B.VanishesOutsideSlots T v) : B.VanishesOutsideSlots T (u + v) := fun r n => by simp [a r n, b r n]
theorem VanishesOutsideSlots.smul_left (a : B.VanishesOutsideSlots T u) (φ : B.X → k) : B.VanishesOutsideSlots T (φ • u) := fun r n => by simp [a r n]
theorem VanishesOutsideSlots.smul (a : B.VanishesOutsideSlots T u) (c : k) : B.VanishesOutsideSlots T (c • u) := a.smul_left fun _ => c
theorem IsRow.zero : B.IsRow L χ s 0 := ⟨.zero, fun _ _ => rfl⟩
theorem IsRow.add (a : B.IsRow L χ s φ) (b : B.IsRow L χ s φ') : B.IsRow L χ s (φ + φ') := ⟨a.1.add b.1, a.2.add b.2⟩
theorem IsRow.smul (a : B.IsRow L χ s φ) (c : k) : B.IsRow L χ s (c • φ) := ⟨a.1.smul c, a.2.smul c⟩
theorem IsRow.of_mem (a : B.IsRow L χ t φ) (m : t ∈ orb L s) : B.IsRow L χ s φ := ⟨a.1, a.2.mono (orb_subset m)⟩
theorem IsCol.zero : B.IsCol L χ s 0 := ⟨zero_mem _, .zero, fun _ _ => rfl⟩
theorem IsCol.add (a : B.IsCol L χ s e) (b : B.IsCol L χ s e') : B.IsCol L χ s (e + e') := ⟨add_mem a.1 b.1, a.2.add b.2, a.3.add b.3⟩
theorem IsCol.smul (a : B.IsCol L χ s e) (c : k) : B.IsCol L χ s (c • e) := ⟨B.cols.smul_mem c a.1, a.2.smul c, a.3.smul c⟩
theorem IsCol.of_mem (a : B.IsCol L χ t e) (m : t ∈ orb L s) : B.IsCol L χ s e := ⟨a.1, a.2, a.3.mono (orb_subset m)⟩
theorem IsRow.inv_smul (a : B.IsRow L χ s φ) (b : B.IsCol L χ t e) : Inv L (φ • e) := a.1.inv_smul b.2
theorem IsRow.smul_mem_directions_of_mem (a : B.IsRow L χ s φ) (b : B.IsCol L χ s e) (m : s ∈ T) : φ • e ∈ B.dirs L χ T := Submodule.subset_span ⟨s, m, φ, e, a, b, rfl⟩
variable (B L χ s) in
def rowSpace : Submodule k (B.X → k) := ⟨⟨⟨{φ | B.IsRow L χ s φ}, IsRow.add⟩, IsRow.zero⟩, fun c _ h => IsRow.smul h c⟩
variable (B L χ s) in
def colSpace : Submodule k B.Pt := ⟨⟨⟨{e | B.IsCol L χ s e}, IsCol.add⟩, IsCol.zero⟩, fun c _ h => IsCol.smul h c⟩
theorem Coupled.symm {f} : B.Coupled L f s t → B.Coupled L f t s := fun ⟨x, y, z, a, b, c, o, o', n⟩ => ⟨x, z, y, a, c, b, o', o, mix_comm f x y z ▸ n⟩

theorem dirs_mono_of_subset (h : T ⊆ T') : B.dirs L χ T ≤ B.dirs L χ T' := Submodule.span_mono fun _ ⟨s, m, e⟩ => ⟨s, h m, e⟩
theorem dirs_orb_eq_dirs_singleton : B.dirs L χ (orb L s) = B.dirs L χ {s} :=
  le_antisymm (Submodule.span_mono fun _ ⟨_, m, φ, e, a, b, c⟩ => ⟨s, rfl, φ, e, a.of_mem m, b.of_mem m, c⟩) (dirs_mono_of_subset (Set.singleton_subset_iff.2 mem_orb_self))
theorem exists_sum_row_smul_col_of_mem_dirs (h : d ∈ B.dirs L χ T) : ∃ (n : ℕ) (s : Fin n → B.S) (φ : Fin n → B.X → k) (e : Fin n → B.Pt),
    (∀ i, s i ∈ T ∧ B.IsRow L χ (s i) (φ i) ∧ B.IsCol L χ (s i) (e i)) ∧ ∑ i, φ i • e i = d := by
  obtain ⟨n, c, v, rfl⟩ := Submodule.mem_span_set'.1 h
  choose s m φ e a b eq using fun i => (v i).2
  exact ⟨n, s, fun i => c i • φ i, e, fun i => ⟨m i, (a i).smul _, b i⟩, by simp only [eq, smul_assoc]⟩
theorem dirs_induction_row_smul_col {P : B.Pt → Prop} (h : d ∈ B.dirs L χ T) (zero : P 0) (add : ∀ a ∈ B.dirs L χ T, ∀ b ∈ B.dirs L χ T, P a → P b → P (a + b))
    (one : ∀ s ∈ T, ∀ φ e, B.IsRow L χ s φ → B.IsCol L χ s e → P (φ • e)) : P d := by
  obtain ⟨n, s, φ, e, m, rfl⟩ := exists_sum_row_smul_col_of_mem_dirs h
  exact (Finset.sum_induction _ (fun d => d ∈ B.dirs L χ T ∧ P d) (fun a b i j => ⟨add_mem i.1 j.1, add a i.1 b j.1 i.2 j.2⟩) ⟨zero_mem _, zero⟩
    fun i _ => ⟨(m i).2.1.smul_mem_directions_of_mem (m i).2.2 (m i).1, one _ (m i).1 _ _ (m i).2.1 (m i).2.2⟩).2

theorem exists_row_reps (B : PreBlocks k Γ) (L : Subgroup Γ) [L.FiniteIndex] (T : Set B.X) :
    ∃ (n : ℕ) (v : Fin n → B.X), (∀ a, v a ∈ T) ∧ (∀ a b, v a ∈ orb L (v b) → a = b) ∧ ∀ s ∈ T, ∃ a, s ∈ orb L (v a) := by
  have := B.finite
  have := L.finite_quotient_of_finite_quotient_of_index_ne_zero (X := B.X) Subgroup.FiniteIndex.index_ne_zero
  exact exists_orb_reps (fun q : MulAction.orbitRel.Quotient L B.X => q.out)
    (fun r => have ⟨l, e⟩ := Quotient.mk_out (s := MulAction.orbitRel L B.X) r; ⟨Quotient.mk _ r, orb_symm ⟨l.1, l.2, e⟩⟩) T
theorem exists_slot_reps (B : PreBlocks k Γ) (L : Subgroup Γ) [L.FiniteIndex] (T : Set B.S) :
    ∃ (n : ℕ) (v : Fin n → B.S), (∀ a, v a ∈ T) ∧ (∀ a b, v a ∈ orb L (v b) → a = b) ∧ ∀ s ∈ T, ∃ a, s ∈ orb L (v a) :=
  have ⟨_, v, _, _, h⟩ := B.exists_row_reps L .univ
  exists_orb_reps (B.slot ∘ v) (B.slot_surj.forall.2 fun r => (h r trivial).imp fun _ ⟨l, m, e⟩ => ⟨l, m, e ▸ (B.slot_smul _ _).symm⟩) T
instance [L.FiniteIndex] : FiniteDimensional k (B.rowSpace L χ s) := by
  obtain ⟨n, v, -, -, h⟩ := B.exists_row_reps L .univ
  refine .of_injective (LinearMap.funLeft k k v ∘ₗ Submodule.subtype _) fun a b e => Subtype.ext (funext fun r => ?_)
  obtain ⟨i, l, m, rfl⟩ := h r trivial
  rw [a.2.1 l m, b.2.1 l m, show a.1 (v i) = b.1 (v i) from congrFun e i]

theorem null_le (h : IsChar L χ) (m : g ∈ L) (r) : B.null L χ r ≤ B.null L χ (g • r) :=
  sup_le_sup (B.commonKernel_smul g r).ge (Submodule.span_mono fun _ ⟨e, c, l, i, f, eq⟩ => ⟨_, B.cols_tr g e c, _, mul_mem (mul_mem m i) (inv_mem m),
    by simp [B.slot_smul, mul_smul, f], by simp [eq, tr, h.conj m i, mul_smul]⟩)
end PreBlocks

variable {B : Blocks k Γ} [L.FiniteIndex]
theorem finite_colSpace (h : IsChar L χ) (s) : FiniteDimensional k (B.colSpace L χ s) := by
  obtain ⟨n, b⟩ := B.bound L ‹_›
  rw [← (B.colSpace L χ s).span_eq]
  exact Module.rank_lt_aleph0_iff.1 ((b χ h s).trans_lt Cardinal.natCast_lt_aleph0)

theorem exists_mem_dirs_sub_mem_null {y : B.Pt} {T} (h : IsChar L χ) (hy : Inv L y) (on : B.VanishesOutsideSlots T y) : ∃ d ∈ B.dirs L χ T, ∀ r, y r - d r ∈ B.null L χ r := by
  have key : ∀ r, B.slot r ∈ T → ∃ d ∈ B.dirs L χ T, Inv L d ∧ (∀ t ∉ orb L r, d t = 0) ∧ y r - d r ∈ B.null L χ r := fun r m => by
    obtain ⟨e, he, n⟩ := B.full L χ ‹_› h r (y r)
    by_cases z : e r = 0
    · exact ⟨0, zero_mem _, .zero, fun _ _ => rfl, by simpa [z] using n⟩
    obtain ⟨c, c1, hc⟩ := exists_eig h.inv r fun l i f => inv_eq_one.2 (Units.ext (smul_left_injective k z (by simp [← he.eig l i, f])))
    have : B.IsRow L χ (B.slot r) ((orb L r).indicator fun t => (c t : k)) :=
      ⟨fun l i t => by by_cases o : t ∈ orb L r <;> simp [smul_mem_orb i, o, hc l i],
        fun t n => Set.indicator_of_notMem (s := orb L r) (fun ⟨l, i, e⟩ => n ⟨l, i, by rw [← e, B.slot_smul]⟩) _⟩
    exact ⟨_, this.smul_mem_directions_of_mem he m, this.inv_smul he, fun t n => by simp [n], by simpa [mem_orb_self, c1] using n⟩
  obtain ⟨n, v, m, inj, surj⟩ := B.exists_row_reps L {r | B.slot r ∈ T}
  choose d hd inv z nl using fun a => key _ (m a)
  refine ⟨∑ a, d a, sum_mem fun a _ => hd a, fun r => ?_⟩
  by_cases o : ∃ a, r ∈ orb L (v a)
  · obtain ⟨a, l, i, rfl⟩ := o
    rw [Finset.sum_apply, Fintype.sum_eq_single a fun b n => z b _ fun o => n (inj a b ((smul_mem_orb i).1 o)).symm, hy l i, inv a l i]
    exact B.null_le h i _ (nl a)
  · simp [on r (mt (surj r) o), z _ r (not_exists.1 o _)]

end ArtinSoluble.L.Purity₂
