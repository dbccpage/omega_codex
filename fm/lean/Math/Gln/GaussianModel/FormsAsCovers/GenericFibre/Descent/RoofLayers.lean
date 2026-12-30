import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good

variable {C M : Type*} [Category C] [Abelian C] [Category M] [Abelian M] {δ : C → ℝ} {E O P Q T X : C} {A η θ : ℝ} {R : Type*} [Ring R] {ξ : R}
  {S : Set R}

section
variable (u : End E) (f : E ⟶ T) (l : ℕ)

theorem comp_orbit_iff {t : X ⟶ E} : t ≫ orbit u f l = 0 ↔ ∀ i ≤ l, t ≫ (u ^ i : End E) ≫ f = 0 := by
  refine ⟨comp_orbit, fun h => ?_⟩
  induction l generalizing t with
  | zero => exact (t ≫= Category.id_comp f).symm.trans (h 0 le_rfl)
  | succ l ih =>
    exact comp_orbit_succ.2 ⟨ih fun i _ => h i (by omega), (Category.assoc ..).symm.trans (ih fun i _ => by simpa [pow_succ] using h (i + 1) (by omega))⟩

abbrev kernelOrbitInclusion : kernel (orbit u f (l + 1)) ⟶ kernel (orbit u f l) := kernel.lift _ (kernel.ι _) (comp_orbit_succ.1 (kernel.condition _)).1

abbrev kernelOrbitShift : kernel (orbit u f (l + 1)) ⟶ kernel (orbit u f l) :=
  kernel.lift _ (kernel.ι _ ≫ u) ((Category.assoc ..).trans (comp_orbit_succ.1 (kernel.condition _)).2)

theorem kernelOrbitInclusion_comp : kernelOrbitInclusion u f l ≫ kernel.ι _ ≫ u ≫ orbit u f l = 0 := by simpa using (comp_orbit_succ.1 (kernel.condition (orbit u f (l + 1)))).2

instance : Mono (cokernel.desc _ _ (kernelOrbitInclusion_comp u f l)) := (exact_of_lift (S := .mk _ _ (kernelOrbitInclusion_comp u f l)) fun t e =>
  ⟨kernel.lift _ (t ≫ kernel.ι _) (comp_orbit_succ.2 ⟨by simp, by simpa using e⟩), by dsimp; ext; simp⟩).mono_cokernelDesc

theorem exists_mono_layer : ∃ m : cokernel (kernelOrbitInclusion u f (l + 1)) ⟶ cokernel (kernelOrbitInclusion u f l), Mono m ∧ cokernel.π _ ≫ m = kernelOrbitShift u f l ≫ cokernel.π _ := by
  have w : kernelOrbitInclusion u f (l + 1) ≫ kernelOrbitShift u f l ≫ cokernel.π (kernelOrbitInclusion u f l) = 0 := by
    rw [reassoc_of% show kernelOrbitInclusion u f (l + 1) ≫ kernelOrbitShift u f l = kernelOrbitShift u f (l + 1) ≫ kernelOrbitInclusion u f l by ext; simp, cokernel.condition, comp_zero]
  refine ⟨_, (exact_of_lift (S := .mk _ _ w) fun t e => ?_).mono_cokernelDesc, cokernel.π_desc ..⟩
  exact ⟨kernel.lift _ (t ≫ kernel.ι _) (comp_orbit_succ.2 ⟨by simp, (Category.assoc ..).symm.trans <| comp_orbit_succ.2
    ⟨by simpa using t ≫= kernelOrbitInclusion_comp u f l, by simpa using e =≫ cokernel.desc _ _ (kernelOrbitInclusion_comp u f l)⟩⟩), by dsimp; ext; simp⟩

end

@[simps -isSimp] def both : (Bool → End P) →+* End (P ⊞ P) where
  toFun a := biprod.map (a true) (a false)
  map_one' := show biprod.map (𝟙 P) (𝟙 P) = 𝟙 _ by apply biprod.hom_ext <;> simp
  map_mul' a b := show biprod.map (b true ≫ a true) (b false ≫ a false) = biprod.map _ _ ≫ biprod.map _ _ by apply biprod.hom_ext <;> simp
  map_zero' := show biprod.map (0 : P ⟶ P) (0 : P ⟶ P) = 0 by apply biprod.hom_ext <;> simp
  map_add' a b := (fun a b c d : P ⟶ P => show biprod.map (a + b) (c + d) = biprod.map a c + biprod.map b d by apply biprod.hom_ext <;> simp)
    (a true) (b true) (a false) (b false)

theorem exists_common (add : IsAdditive δ) (q : Floor δ 0 Q) {ι : Type*} (p : ι → (E ⟶ Q)) (s : Finset ι) :
    ∃ (T : C) (f : E ⟶ T), Floor δ 0 T ∧ ∀ {X} (t : X ⟶ E), t ≫ f = 0 ↔ ∀ i ∈ s, t ≫ p i = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Q, 0, q, by simp⟩
  | cons i s _ h =>
    obtain ⟨T, f, t, h⟩ := h
    exact ⟨_, biprod.lift (p i) f, (q.ext add (.biprod ..) t).mono, by simp [biprod.ext_to_iff, h]⟩

variable [SemiLength C] [SemiLength M] {K : C ⥤ M} [K.Additive]

structure IsRows (K : C ⥤ M) [K.Additive] (δ : C → ℝ) (A : ℝ) : Prop where
  add : IsAdditive δ
  nonneg : 0 ≤ A
  right {S : ShortComplex C} : S.ShortExact → (S.map K).Exact ∧ Epi (K.map S.g)
  mono {S : ShortComplex C} : S.ShortExact → Floor δ 0 S.X₃ → Mono (K.map S.f)
  le {Y : C} {b c : ℝ} : Floor δ b Y → Ceil δ c Y → len (K.obj Y) ≤ A * (len Y + b + c)
  ge (Y : C) : len Y ≤ len (K.obj Y)

namespace IsRows
variable (h : IsRows K δ A)
include h

theorem exact {S : ShortComplex C} (s : S.ShortExact) (f : Floor δ 0 S.X₃) : (S.map K).ShortExact := .mk' (h.right s).1 (h.mono s f) (h.right s).2

theorem mono_kernel (t : Floor δ 0 T) (f : E ⟶ T) : Mono (K.map (kernel.ι f)) :=
  h.mono (shortExact_cokernel (kernel.ι f)) (t.sub (Abelian.factorThruCoimage f))

theorem rank_kernel (t : Floor δ 0 T) {f : E ⟶ T} {g : E ⟶ Q} (w) : RamanujanBound.rank (K.map (kernel.lift g (kernel.ι f) w)) = len (K.obj (kernel f)) :=
  have := h.mono_kernel t f
  @rank_of_mono _ _ _ _ _ _ _ (mono_of_mono_fac ((K.map_comp ..).symm.trans (congrArg K.map (kernel.lift_ι g (kernel.ι f) w))))

theorem copies (t : Floor δ 0 T) (l : ℕ) : Floor δ 0 (copies T l) := (t.copies h.add l).mono

theorem exists_scalars (a : R →+* End E) (sc : IsScalars ξ S) (q : Floor δ 0 Q) (p : E ⟶ Q) (n : ℕ) (pos : 0 < η) : ∃ (T : C) (f : E ⟶ T), Floor δ 0 T ∧
    (∀ {X} (t : X ⟶ E), (∀ g ∈ S, t ≫ a g ≫ p = 0) → t ≫ f = 0) ∧ (∀ {X} {t : X ⟶ E}, t ≫ f = 0 → t ≫ p = 0) ∧
    ∀ U : Finset R, ↑U ⊆ S → ∃ (X : ℕ → C) (k : ∀ l, X l ⟶ kernel (orbit (a ξ) f (l + 1))),
      ∑ l ∈ .range n, (len (K.obj (kernel (orbit (a ξ) f (l + 1)))) - RamanujanBound.rank (K.map (k l))) ≤ η ∧
        ∀ l, ∀ g ∈ U, (k l ≫ kernel.ι _ ≫ a g) ≫ orbit (a ξ) f l = 0 := by
  classical
  choose T f floor mem using exists_common h.add q fun g => a g ≫ p
  have iff {s l X} {t : X ⟶ E} : t ≫ orbit (a ξ) (f s) l = 0 ↔ ∀ i ≤ l, ∀ g ∈ s, t ≫ a (g * ξ ^ i) ≫ p = 0 := by
    rw [comp_orbit_iff]
    exact forall₂_congr fun i _ => by simpa using mem s (t ≫ (a ξ ^ i : End E))
  let size (s : {s : Finset R // 1 ∈ s ∧ ↑s ⊆ S}) := ∑ l ∈ .range n, len (K.obj (kernel (orbit (a ξ) (f s) (l + 1))))
  have : Nonempty {s : Finset R // 1 ∈ s ∧ ↑s ⊆ S} := ⟨{1}, by simpa using sc.one⟩
  obtain ⟨⟨s, one, sub⟩, best⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf size) pos)
  refine ⟨_, f s, floor s, fun t k => (mem s t).2 fun g m => k g (sub m), fun k => by simpa using (mem s _).1 k 1 one, fun U u => ?_⟩
  choose! x hx y hy eq using sc.koszul
  obtain ⟨s', hs⟩ : ∃ s', s' = s ∪ (Finset.image₂ x s U ∪ Finset.image₂ y s U) := ⟨_, rfl⟩
  have all (l) := iff.1 (kernel.condition (orbit (a ξ) (f s') (l + 1)))
  refine ⟨_, fun l => kernel.lift _ (kernel.ι (orbit (a ξ) (f s') (l + 1))) (iff.2 fun i k g m => all l i k g (by simp [hs, m])), ?_,
    fun l g m => iff.2 fun i k g' m' => ?_⟩
  · simp only [h.rank_kernel (h.copies (floor s') _), Finset.sum_sub_distrib]
    refine sub_le_iff_le_add'.2 (best.le.trans (add_le_add_left (ciInf_le (f := size) ⟨0, ?_⟩ ⟨s', by simp [hs, one], ?_⟩) _))
    · rintro _ ⟨s, rfl⟩; exact Finset.sum_nonneg fun _ _ => len_nonneg _
    simp only [hs, Finset.coe_union, Finset.coe_image₂, Set.union_subset_iff, Set.image2_subset_iff]
    exact ⟨sub, fun g m g' m' => hx g (sub m) g' (u m'), fun g m g' m' => hy g (sub m) g' (u m')⟩
  have e : a g ≫ a (g' * ξ ^ i) = (a (x g' g * ξ ^ i)).asHom + (a (y g' g * ξ ^ (i + 1))).asHom := by
    rw [← End.mul_def, ← map_mul, mul_assoc, ((sc.comm g (u m)).pow_left i).eq, ← mul_assoc, eq g' (sub m') g (u m), add_mul, mul_assoc, ← pow_succ',
      map_add]
  rw [kernel.lift_ι_assoc, Category.assoc, reassoc_of% e, Preadditive.add_comp, Preadditive.comp_add]
  exact (congrArg₂ (· + ·) (all l i (by omega) _ (hs ▸ Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image₂_of_mem m' m))))
    (all l _ (by omega) _ (hs ▸ Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem m' m))))).trans (add_zero 0)

variable (t : Floor δ 0 T) (u : End E) (f : E ⟶ T)
include t

theorem floor_layer (l) : Floor δ 0 (cokernel (kernelOrbitInclusion u f l)) := (h.copies t l).sub (cokernel.desc _ _ (kernelOrbitInclusion_comp u f l))

theorem spans (e : Floor δ 0 E) (n : ℕ) :
    ∑ l ∈ .range n, (len (K.obj (cokernel (kernelOrbitInclusion u f l))) - RamanujanBound.rank (K.map (kernelOrbitShift u f l) ≫ K.map (cokernel.π (kernelOrbitInclusion u f l)))) ≤
      A * (len (cokernel (kernelOrbitInclusion u f 0)) + 2 * δ (kernel (orbit u f 0))) := by
  let w (l) := A * (len (cokernel (kernelOrbitInclusion u f l)) + δ (kernel (orbit u f l)) + δ (kernel (orbit u f (l + 1))))
  have pos (l) := e (kernel.ι (orbit u f l)) inferInstance
  have := h.nonneg
  refine (Finset.sum_le_sum (g := fun l => w l - w (l + 1)) fun l _ => ?_).trans ?_
  · obtain ⟨m, _, k⟩ := exists_mono_layer u f l
    have c := ((h.floor_layer t u f l).ceil h.add).quot (cokernel.π m)
    have := (h.right (shortExact_cokernel (kernelOrbitInclusion u f (l + 1)))).2
    have x := len_of_exact (h.right (shortExact_cokernel m)).1
    rw [← K.map_comp, ← k, K.map_comp, rank_epi_comp]
    dsimp at x
    linear_combination x + rank_le_tgt (K.map (cokernel.π m)) + h.le (c.floor h.add) c - A * isAdditive_len.of_mono m + A * h.add.of_mono m -
      A * h.add.of_mono (kernelOrbitInclusion u f l) - A * h.add.of_mono (kernelOrbitInclusion u f (l + 1))
  rw [Finset.sum_range_sub']
  linear_combination A * (pos n + pos (n + 1) + len_nonneg (cokernel (kernelOrbitInclusion u f n)) + h.floor_layer t u f 0 (𝟙 _) inferInstance -
    h.add.of_mono (kernelOrbitInclusion u f 0))

end IsRows
end FormsAsCovers.GenericFibreTheory
