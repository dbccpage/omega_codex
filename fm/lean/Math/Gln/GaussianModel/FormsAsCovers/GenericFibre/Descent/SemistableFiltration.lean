import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.RoofLayers
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.FibreFunctionAction

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good

variable {C M : Type*} [Category C] [Abelian C] [Category M] [Abelian M] {δ : C → ℝ} {O P Q X : C} {A η : ℝ} {R R' : Type*} [Ring R] [Ring R'] {ξ : R}
  {S : Set R} {n : ℕ}

theorem Separated.map {Λ : Bool → R} (a : R →+* R') : Separated n Λ → Separated n fun s => a (Λ s) := fun ⟨N, k, z, h⟩ =>
  ⟨N, k, z, fun s => by simpa [apply_ite a] using congrArg a (h s)⟩

theorem Separated.half {Λ : Bool → End P} (h : Separated n Λ) (div : ∀ N : ℤ, N ≠ 0 → Mono (N • 𝟙 Q)) {t : X ⟶ P ⊞ P} {p : P ⊞ P ⟶ Q}
    (z : ∀ j ≤ n, t ≫ (both Λ ^ j : End _) ≫ p = 0) : t ≫ biprod.fst ≫ biprod.inl ≫ p = 0 := by
  obtain ⟨N, k, ne, h⟩ := h
  have := div N ne
  have e : ∑ j ∈ .range (n + 1), k j • (both Λ ^ j).asHom = biprod.map (N • 𝟙 P) (0 : P ⟶ P) := by
    have := congrArg both (show ∑ j ∈ .range (n + 1), k j • Λ ^ j = fun s => cond s (N • 1) 0 from funext fun s => by simpa using h s)
    simp only [map_sum, map_zsmul, map_pow] at this
    exact this
  have : t ≫ biprod.map (N • 𝟙 P) (0 : P ⟶ P) ≫ p = 0 := by
    rw [← e, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i m => by rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, z i (by grind), smul_zero]
  exact zero_of_comp_mono (N • 𝟙 Q) (by simpa [biprod.map_eq] using this)

variable [SemiLength C] [SemiLength M] {K : C ⥤ M} [K.Additive]

theorem IsRows.exists_layers (h : IsRows K δ A) {E T : C} (b : R → End E) (t : Floor δ 0 T) (f : E ⟶ T) {θ : ℝ} (last : len (K.obj (kernel (orbit (b ξ) f n))) ≤ θ)
    (spans : ∑ l ∈ .range n, (len (K.obj (cokernel (kernelOrbitInclusion (b ξ) f l))) - RamanujanBound.rank (K.map (kernelOrbitShift (b ξ) f l) ≫ K.map (cokernel.π (kernelOrbitInclusion (b ξ) f l)))) ≤ θ)
    (le : η ≤ θ) (scalars : ∀ U : Finset R, ↑U ⊆ S → ∃ (X : ℕ → C) (k : ∀ l, X l ⟶ kernel (orbit (b ξ) f (l + 1))),
      ∑ l ∈ .range n, (len (K.obj (kernel (orbit (b ξ) f (l + 1)))) - RamanujanBound.rank (K.map (k l))) ≤ η ∧
        ∀ l, ∀ g ∈ U, (k l ≫ kernel.ι _ ≫ b g) ≫ orbit (b ξ) f l = 0) :
    ∃ c : Chain (fun g => K.map (b g)) ξ S θ (K.obj (sumTo (cokernel <| kernelOrbitInclusion (b ξ) f ·) n)),
      c.Y c.n = K.obj (kernel (orbit (b ξ) f n)) ∧ c.Y 0 = K.obj (kernel (orbit (b ξ) f 0)) ∧ c.Lifts K _ := by
  have := preservesBinaryBiproducts_of_preservesBiproducts K
  refine ⟨⟨n, fun l => K.obj (kernel (orbit (b ξ) f l)), fun l => K.obj (cokernel (kernelOrbitInclusion (b ξ) f l)), fun _ => K.map (kernel.ι _), fun l => K.map (kernelOrbitInclusion _ f l),
    fun l => K.map (kernelOrbitShift _ f l), fun _ => K.map (cokernel.π _), fun l => h.mono_kernel (h.copies t l) _, fun l => by rw [← K.map_comp, kernel.lift_ι],
    fun l => by rw [← K.map_comp, kernel.lift_ι, K.map_comp], fun l => ⟨_, h.exact (shortExact_cokernel (kernelOrbitInclusion (b ξ) f l)) (h.floor_layer t _ f l)⟩,
    sumIso K _ n, last, spans, fun U u => ?_⟩, rfl, rfl, fun U u => ?_⟩
  · obtain ⟨X, k, l, z⟩ := scalars U u
    exact ⟨_, fun l => K.map (k l), l.trans le, fun l g m => ⟨K.map (kernel.lift _ _ (z l g m)), by simp only [← K.map_comp, kernel.lift_ι]⟩⟩
  obtain ⟨X, k, err, z⟩ := scalars U u
  obtain ⟨B, q, onto⟩ := exists_sumLift K (fun l => k l ≫ kernelOrbitShift (b ξ) f l ≫ cokernel.π (kernelOrbitInclusion (b ξ) f l)) n
  dsimp only
  refine ⟨B, sumLift (fun l => q l ≫ k l ≫ kernelOrbitShift (b ξ) f l ≫ cokernel.π (kernelOrbitInclusion (b ξ) f l)) n, fun l => K.map (q l ≫ k l), onto.trans (add_le_add le_rfl ?_),
    by simp only [map_sumLift, K.map_comp, Category.assoc], fun g m =>
      ⟨sumLift (fun l => (q l ≫ kernel.lift _ _ (z l g m)) ≫ cokernel.π (kernelOrbitInclusion (b ξ) f l)) n, fun l => K.map (q l ≫ kernel.lift _ _ (z l g m)),
        fun l => by simp only [← K.map_comp, Category.assoc, kernel.lift_ι], by simp only [map_sumLift, K.map_comp]⟩⟩
  refine le_trans ?_ ((add_le_add err spans).trans (by linarith))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [K.map_comp, K.map_comp]; linarith [rank_sylvester (K.map (k l)) (K.map (kernelOrbitShift (b ξ) f l) ≫ K.map (cokernel.π (kernelOrbitInclusion (b ξ) f l)))]

theorem IsRows.exists_chain (h : IsRows K δ A) (a : R →+* End P) (sc : IsScalars ξ S) {Λ : Bool → R} (sep : Separated n Λ) (comm : ∀ s, Commute (Λ s) ξ)
    (div : ∀ N : ℤ, N ≠ 0 → Mono (N • 𝟙 Q)) (fP : Floor δ 0 P) (fQ : Floor δ 0 Q) (v : Bool → (O ⟶ P)) (p₁ p₂ : P ⟶ Q)
    (kill : ∀ g ∈ S, ∀ i ≤ 1, ∀ j ≤ n, v true ≫ a ((Λ true * ξ) ^ j * g * ξ ^ i) ≫ p₁ + v false ≫ a ((Λ false * ξ) ^ j * g * ξ ^ i) ≫ p₂ = 0)
    (onto : ∀ s, len (K.obj P) ≤ RamanujanBound.rank (K.map (v s)) + η) (into : len (K.obj P) ≤ RamanujanBound.rank (K.map p₂) + η) (pos : 0 < η) :
    ∃ (X V : C) (e : X ⟶ P), Floor δ 0 X ∧ Floor δ 0 V ∧ isoError (K.map e) ≤ 3 * η ∧ δ V ≤ δ X ∧ len (K.obj V) ≤ len (K.obj P) + η ∧
      ∀ θ, 4 * η + A * (2 * η + 2 * δ X) ≤ θ → ∃ c : Chain (fun g => K.map (biprod.map (a g) (a g))) ξ S θ (K.obj V),
        len (c.Y c.n) ≤ 4 * η ∧ c.Y 0 = K.obj X ∧ c.Lifts K V := by
  have := preservesBinaryBiproducts_of_preservesBiproducts K
  have fE : Floor δ 0 (P ⊞ P) := (fP.ext h.add (.biprod ..) fP).mono
  let b : R →+* End (P ⊞ P) := both.comp ((Pi.constRingHom ..).comp a)
  let c := both fun s => a (Λ s)
  let p := biprod.desc p₁ p₂
  obtain ⟨T, f, t, big, sub, scalars⟩ := h.exists_scalars b sc (h.copies fQ n) (orbit (c * b ξ) p n) n pos
  have small : len (K.obj (kernel p)) ≤ len (K.obj P) + η := by
    have := h.mono_kernel fQ p
    have x := rank_add_rank_le (f := K.map (kernel.ι p)) (g := K.map p) (by simp [← K.map_comp])
    have y := rank_comp_le_right (K.map biprod.inr) (K.map p)
    rw [rank_of_mono, len_congr (K.mapBiprod P P), len_biprod] at x
    rw [← K.map_comp, biprod.inr_desc] at y; linarith
  have one : biprod.lift (v true) (v false) ≫ orbit (b ξ) f 1 = 0 := (comp_orbit_iff ..).2 fun i l => (Category.assoc ..).symm.trans <| big _ fun g m =>
    (Category.assoc ..).symm.trans <| (comp_orbit_iff ..).2 fun j k => by
      have e : (b ξ ^ i : End _) ≫ b g ≫ ((c * b ξ) ^ j : End _) = both fun s => a ((Λ s * ξ) ^ j * g * ξ ^ i) := by
        have k (x y z : Bool → End P) : (both x * both y) ^ j * both z * both y ^ i = both ((x * y) ^ j * z * y ^ i) := by simp only [map_mul, map_pow]
        exact (k (fun s => a (Λ s)) (fun _ => a ξ) fun _ => a g).trans (congrArg both (funext fun s => by simp only [map_mul, map_pow]; rfl))
      rw [Category.assoc, Category.assoc, reassoc_of% e, both_apply]
      exact .trans (by simp [p, biprod.map_eq, -map_mul]) (kill g m i l j k)
  have zero {X} {t : X ⟶ P ⊞ P} (z : t ≫ orbit (b ξ) f 0 = 0) : t ≫ p = 0 := (t ≫= Category.id_comp p).symm.trans (comp_orbit (sub z) 0 (by simp))
  have cover {Y} {g : P ⊞ P ⟶ Y} (z : biprod.lift (v true) (v false) ≫ g = 0) (s : Bool) :
      len (K.obj P) ≤ RamanujanBound.rank (K.map (kernel.ι g ≫ cond s biprod.fst biprod.snd)) + η := by
    refine (onto s).trans (add_le_add_left (.trans (le_of_eq ?_) (rank_comp_le_right (K.map (kernel.lift g _ z)) _)) _)
    rw [← K.map_comp]; cases s <;> simp
  have half {X} {k : X ⟶ P ⊞ P} (z : k ≫ p = 0) (s : Bool) (o : k ≫ cond s biprod.fst biprod.snd = 0) : RamanujanBound.rank (K.map k) ≤ 2 * η := by
    rw [← kernel.lift_ι p k z, K.map_comp]
    linarith [rank_comp_le_left (K.map (kernel.lift p k z)) (K.map (kernel.ι p)), cover (zero (comp_orbit_succ.1 one).1) s,
      rank_add_rank_le (f := K.map (kernel.lift p k z)) (g := K.map (kernel.ι p ≫ cond s biprod.fst biprod.snd)) (by
        rw [← K.map_comp, kernel.lift_ι_assoc, o, K.map_zero])]
  have last : len (K.obj (kernel (orbit (b ξ) f n))) ≤ 4 * η := by
    have := (isUnit_iff_isIso _).1 ((sc.unit.map b).pow n)
    have := h.mono_kernel (h.copies t n) (orbit (b ξ) f n)
    rw [← rank_of_mono (K.map (kernel.ι (orbit (b ξ) f n)) ≫ K.map (b ξ ^ n : End _)), ← K.map_comp]
    have z (j) (l : j ≤ n) : (kernel.ι (orbit (b ξ) f n) ≫ (b ξ ^ n : End _)) ≫ (c ^ j : End _) ≫ p = 0 := by
      have m : Commute c (b ξ) := (Commute.pi (x := fun s => a (Λ s)) (y := fun _ => a ξ) fun s => (comm s).map a).map both
      have x : (b ξ ^ n : End _) ≫ (c ^ j : End _) = (b ξ ^ (n - j) : End _) ≫ ((c * b ξ) ^ j : End _) := by
        rw [← End.mul_def, ← End.mul_def, m.mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' l]
      rw [Category.assoc, reassoc_of% x, ← Category.assoc]
      exact comp_orbit (sub ((Category.assoc ..).trans (comp_orbit (kernel.condition _) (n - j) (by omega)))) j l
    generalize kernel.ι (orbit (b ξ) f n) ≫ (b ξ ^ n : End _) = k at z
    have z₁ := (sep.map a).half div z
    have z₂ : k ≫ p = 0 := by simpa using z 0 (by simp)
    rw [← add_sub_cancel (k ≫ biprod.fst ≫ biprod.inl) k, K.map_add]
    exact ((rank_add_le ..).trans (add_le_add (half (by simpa using z₁) false (by simp)) (half (by simp [z₁, z₂]) true (by simp)))).trans (by linarith)
  have first : len (K.obj (kernel (orbit (b ξ) f 0))) ≤ len (K.obj P) + η :=
    ((h.rank_kernel (h.copies t 0) (zero (kernel.condition _))).ge.trans (rank_le_tgt _)).trans small
  have short (l) := h.exact (shortExact_cokernel (kernelOrbitInclusion (b ξ) f l)) (h.floor_layer t _ f l)
  have sum (l) : δ (kernel (orbit (b ξ) f 0)) = δ (sumTo (cokernel <| kernelOrbitInclusion (b ξ) f ·) l) + δ (kernel (orbit (b ξ) f l)) ∧
      len (K.obj (kernel (orbit (b ξ) f 0))) = len (K.obj (sumTo (cokernel <| kernelOrbitInclusion (b ξ) f ·) l)) + len (K.obj (kernel (orbit (b ξ) f l))) := by
    induction l with
    | zero => simp [sumTo, h.add.of_isZero (isZero_zero C), len_of_isZero (K.map_isZero (isZero_zero C))]
    | succ l e =>
      have := len_add _ (short l)
      rw [sumTo, h.add.biprod, len_congr (K.mapBiprod ..), len_biprod]
      dsimp at this; constructor <;> linarith [h.add.of_mono (kernelOrbitInclusion (b ξ) f l), e.1, e.2]
  refine ⟨_, sumTo (cokernel <| kernelOrbitInclusion (b ξ) f ·) n, kernel.ι (orbit (b ξ) f 0) ≫ cond true biprod.fst biprod.snd, fE.sub (kernel.ι _),
    (Floor.sumTo h.add fun l _ => h.floor_layer t _ f l).mono, by rw [isoError_eq]; linarith [cover (comp_orbit_succ.1 one).1 true],
    by linarith [(sum n).1, fE (kernel.ι (orbit (b ξ) f n)) inferInstance], by linarith [(sum n).2, len_nonneg (K.obj (kernel (orbit (b ξ) f n)))], fun θ le => ?_⟩
  have : 0 ≤ A * (2 * η + 2 * δ (kernel (orbit (b ξ) f 0))) := mul_nonneg h.nonneg (by linarith [fE (kernel.ι (orbit (b ξ) f 0)) inferInstance])
  have thin : len (cokernel (kernelOrbitInclusion (b ξ) f 0)) ≤ 2 * η := by
    have := len_add _ (short 0)
    dsimp at this
    linarith [h.ge (cokernel (kernelOrbitInclusion (b ξ) f 0)), (cover one true).trans (add_le_add_left (rank_le_src _) _)]
  obtain ⟨c, e, k⟩ := h.exists_layers (θ := θ) b t f (last.trans (by linarith))
    ((h.spans t (b ξ) f fE n).trans (by linarith [mul_le_mul_of_nonneg_left thin h.nonneg])) (by linarith) scalars
  exact ⟨c, (congrArg len e).trans_le last, k⟩

end FormsAsCovers.GenericFibreTheory
