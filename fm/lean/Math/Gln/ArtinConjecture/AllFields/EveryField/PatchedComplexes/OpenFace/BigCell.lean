import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
attribute [-simp] coe_units_inv
open Cx.End (eventually_unit finite_range)

theorem eventually_exists_lu_decomposition (fin : S.Finite) {P : (Fin n × Fin n' → Af K) → Prop} {Q : LeviGroup n n' (Af K) → Prop} (hP : ∀ᶠ w in 𝓝 0, P w) (hQ : ∀ᶠ m in 𝓝 1, Q m) :
    ∀ᶠ y : GA K (n + n') in 𝓝 1, ∃ w m z, P w ∧ Q m ∧ part S y = rad false w * levi m * rad true z := by
  have key {k : ℕ} (f : Fin k → Fin n ⊕ Fin n') (inj : Injective f) {V : Set (GA K k)} (nh : V ∈ 𝓝 1) :
      ∀ᶠ y : GA K (n + n') in 𝓝 1, ∃ g ∈ V, g.val = (bl (part S y)).submatrix f f := by
    refine (((continuous_toBlockMatrix.matrix_submatrix f f).tendsto' 1 1 ?_).eventually (eventually_unit fin nh)).mono fun y ⟨g, m, e⟩ => ⟨g, m, e.trans ?_⟩ <;>
      exact Matrix.ext fun i j => by simp [toBlockMatrix_apply, val_part', Matrix.one_apply, inj.eq_iff]
  have c : Continuous fun x : GA K (n + n') × GA K n => mat.symm ((bl (part S x.1)).toBlocks₂₁ * x.2⁻¹.val)ᵀ := continuous_pi fun j =>
    (((continuous_toBlockMatrix.comp ((continuous_part S).comp continuous_fst)).matrix_submatrix .inr .inl).matrix_mul
      (Units.continuous_coe_inv.comp continuous_snd)).matrix_elem j.2 j.1
  obtain ⟨U, hU, V, hV, le⟩ := mem_nhds_prod_iff.1 (c.tendsto' (1, 1) 0 (by simp only [map_one]; rw [← map_one levi, toBlockMatrix_levi]; simp [-fromBlocks_one]) hP)
  obtain ⟨V₁, h₁, V₂, h₂, le'⟩ := mem_nhds_prod_iff.1 hQ
  filter_upwards [hU, key _ Sum.inl_injective (inter_mem hV h₁), (continuous_inv.tendsto' 1 1 inv_one).eventually (key _ Sum.inr_injective (inv_mem_nhds_one _ h₂))]
  rintro y hy ⟨A, hA, eA⟩ ⟨D, hD, eD⟩
  obtain ⟨w, m, z, e⟩ := exists_block_lu_decomposition (g := part S y) ⟨A, eA⟩
  obtain rfl : A = m.1 := Units.ext (by rw [eA, e, toBlockMatrix_lower_mul_levi_mul_upper]; rfl)
  obtain rfl : D = m.2⁻¹ := Units.ext <| eD.trans <| show toBlocks₂₂ _ = _ by
    rw [map_inv, e]; simp only [_root_.mul_inv_rev, ← rad_neg, ← map_inv]; simp [-map_inv, fromBlocks_multiply]
  refine ⟨w, m, z, ?_, le' ⟨hA.2, by simpa using hD⟩, e⟩
  have : P (mat.symm ((bl (part S y)).toBlocks₂₁ * m.1⁻¹.val)ᵀ) := le (a := (y, m.1)) ⟨hy, hA.1⟩
  rwa [e, toBlockMatrix_lower_mul_levi_mul_upper, toBlocks_fromBlocks₂₁, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, transpose_transpose, mat.symm_apply_apply] at this

theorem levi_mem_cong {m : LeviGroup n n' (Af K)} (h : m ∈ (cong p K n).prod (cong p K n')) : levi m ∈ cong p K _ := by
  simp only [Subgroup.mem_prod, mem_cong, Matrix.sub_apply, Matrix.one_apply] at h
  rw [mem_cong, ← map_inv]
  simp only [finSumFinEquiv.surjective.forall, Matrix.sub_apply, Matrix.one_apply, ← toBlockMatrix_apply, toBlockMatrix_levi, finSumFinEquiv.injective.eq_iff]
  simp [h]

theorem mem_cong_of_par {w} {m : LeviGroup n n' (Af K)} (h : rad b w * levi m ∈ cong p K _) : m ∈ (cong p K n).prod (cong p K n') := by
  have key {k : ℕ} (f : Fin k → Fin n ⊕ Fin n') (inj : Injective f) {g} (h : g ∈ cong p K _) {a : GA K k} (e : (bl g).submatrix f f = a.val)
      (e' : (bl g⁻¹).submatrix f f = a⁻¹.val) : a ∈ cong p K k := by
    rw [mem_cong] at h ⊢
    rw [← e, ← e']
    exact ⟨fun i j => h.1 _ _, fun i j => by simpa [toBlockMatrix_apply, Matrix.one_apply, inj.eq_iff] using h.2 (finSumFinEquiv (f i)) (finSumFinEquiv (f j))⟩
  exact ⟨key _ Sum.inl_injective h (diagonalBlocks_radical_mul_levi w m).1 (by rw [par_inv]; exact (diagonalBlocks_radical_mul_levi _ _).1),
    key _ Sum.inr_injective h (diagonalBlocks_radical_mul_levi w m).2 (by rw [par_inv]; exact (diagonalBlocks_radical_mul_levi _ _).2)⟩

variable (p n n' S) in
def rightStabilizer₄ : Subgroup (GA K (n + n')) :=
  (MonoidHom.mk' (fun w : Multiplicative (Fin n × Fin n' → Af K) => rad true w.toAdd) fun _ _ => rad_add ..).range.comap (part S) ⊓ (cong p K _).comap (part Sᶜ)

theorem mem_fixer {q} : q ∈ rightStabilizer₄ p n n' S ↔ (∃ w, rad true w = part S q) ∧ part Sᶜ q ∈ cong p K _ := .rfl
theorem rad_mem_fixer (w) : part S (rad true w) ∈ rightStabilizer₄ p n n' S := mem_fixer.2 ⟨⟨_, by rw [part_rad, part_rad]⟩, by simp [part_part]⟩
theorem cong_mem_fixer {u} (h : u ∈ cong p K _) : part Sᶜ u ∈ rightStabilizer₄ p n n' S := mem_fixer.2 ⟨⟨0, by simp [part_part]⟩, part_mem_cong _ (part_mem_cong _ h)⟩

theorem conj_rad (m : LeviGroup n n' (Af K)) (w) : ∃ z, rad b z = (levi m)⁻¹ * rad b w * levi m := ⟨_, by rw [← map_inv, levi_rad, map_inv levi, inv_mul_cancel_right]⟩

variable (X S σ) in
structure IsRes (h : LeviGroup n n' (Af K) → W) : Prop where
  mem : ∀ m, (fun l => cellWt R X S false l • h (m * pm S l)) ∈ σ
  inv : ∀ u ∈ (cong p K n).prod (cong p K n'), ∀ m, h (m * pm Sᶜ u) = h m
  smooth : ∀ᶠ x in 𝓝 1, ∀ m, h (x * m) = h m
  supp : ∃ C, IsCompact C ∧ ∀ m, pm Sᶜ m ∉ C → h m = 0

theorem IsRes.zero : IsRes X S σ 0 := ⟨fun _ => by simp only [Pi.zero_apply, smul_zero]; exact σ.zero_mem, by simp, by simp, ∅, by simp⟩

theorem isRes_of_mem {f} (h : f ∈ coef S (cong p K _) (ind X S σ)) (a : GA K (n + n')) : IsRes X S σ fun m => f (a * levi m) := by
  obtain ⟨i, u, sm, C, c, z⟩ := h
  replace i := fun x => i x 1
  simp only [one_mul, part_part, Set.inter_self, map_one, mul_one] at i
  obtain ⟨_, D, -, d, le⟩ := par_proper true (c.image (continuous_const_mul (part Sᶜ a)⁻¹))
  refine ⟨fun m => ?_, fun x hx m => ?_, ?_, D, d, fun m k => z _ fun e => k (le 0 _ ⟨_, e, by simp [part_levi_eq_levi_leviPart]⟩).2⟩
  · simpa only [levi.map_mul, ← part_levi_eq_levi_leviPart, mul_assoc] using (i (a * levi m)).2
  · simpa only [levi.map_mul, ← part_levi_eq_levi_leviPart, mul_assoc] using u _ (levi_mem_cong hx) (a * levi m)
  · exact ((Continuous.tendsto' (f := fun m : LeviGroup n n' (Af K) => a * levi m * a⁻¹) ((continuous_levi.const_mul a).mul_const a⁻¹) 1 1 (by simp)).eventually sm).mono
      fun x e m => by simpa [mul_assoc] using e (a * levi m)

theorem exists_extension (fin : S.Finite) {κ : (Fin n × Fin n' → Af K) → LeviGroup n n' (Af K) → W} (lc : IsLocallyConstant κ) (cs : HasCompactSupport κ)
    (res : ∀ w, IsRes X S σ (κ w)) (lat : ∀ w w' m, ∀ u ∈ cong p K _, nu S b w' * levi m = nu S b w * levi m * part Sᶜ u → κ w' m = κ w m) :
    ∃ f ∈ coef S (cong p K _) (ind X S σ), (∀ w m, f (nu S b w * levi m) = κ w m) ∧
      ∀ a, f a ≠ 0 → ∃ w m, ∃ q ∈ rightStabilizer₄ p n n' S, nu S b w * levi m * q = a := by
  have wd {w w' m m' q} (hq : q ∈ rightStabilizer₄ p n n' S) (e : nu S b w * levi m * q = nu S b w' * levi m') : κ w' m' = κ w m := by
    obtain ⟨⟨y, hy⟩, hu⟩ := mem_fixer.1 hq
    obtain ⟨l, rfl⟩ := mul_left_surjective m m'
    have e₁ := congrArg (part S) e
    have e₂ := congrArg (part Sᶜ) e
    simp only [(part _).map_mul, part_nu, compl_nu, part_rad, part_levi_eq_levi_leviPart, ← hy] at e₁ e₂
    obtain ⟨rfl, -, hl⟩ := lower_mul_levi_mul_upper_unique e₁
    rw [map_mul, left_eq_mul] at hl
    have hl' : pm S l * pm Sᶜ l = l := Prod.ext (part_mul_compl ..) (part_mul_compl ..)
    have hq' := part_mul_compl S q
    rw [hl, one_mul] at hl'
    rw [← hy, rad_zero, one_mul] at hq'
    have ml := hu
    rw [eq_inv_mul_of_mul_eq e₂, par_inv, par_mul, (pm Sᶜ).map_mul, inv_mul_cancel_left, hl'] at ml
    replace ml := mem_cong_of_par ml
    refine .trans (by simpa only [hl'] using (res w').inv l ml m) (lat w w' m _ (mul_mem hu (inv_mem (levi_mem_cong ml))) ?_)
    rw [hq', map_mul, map_inv, hq', part_levi_eq_levi_leviPart, hl', ← mul_assoc, e]; simp [mul_assoc]
  obtain ⟨f, val, supp⟩ : ∃ f : GA K (n + n') → W, (∀ w m, ∀ q ∈ rightStabilizer₄ p n n' S, f (nu S b w * levi m * q) = κ w m) ∧
      ∀ a, f a ≠ 0 → ∃ w m, ∃ q ∈ rightStabilizer₄ p n n' S, nu S b w * levi m * q = a := by
    have h : FactorsThrough (fun x : _ × _ × rightStabilizer₄ p n n' S => κ x.1 x.2.1) fun x => nu S b x.1 * levi x.2.1 * x.2.2.1 := fun x y e =>
      (wd (mul_mem x.2.2.2 (inv_mem y.2.2.2)) ((mul_assoc ..).symm.trans (mul_inv_eq_of_eq_mul e))).symm
    exact ⟨_, fun w m q hq => h.extend_apply 0 (w, m, ⟨q, hq⟩), fun a => not_imp_comm.1 fun k => extend_apply' _ _ _ fun ⟨x, e⟩ => k ⟨_, _, _, x.2.2.2, e⟩⟩
  have sym {x y : W} (h : y ≠ 0 → x = y) (k : x ≠ 0 → y = x) : x = y := by grind
  have inv {q} (hq : q ∈ rightStabilizer₄ p n n' S) (a) : f (a * q) = f a := by
    have h {q} (hq : q ∈ rightStabilizer₄ p n n' S) (a) (ne : f a ≠ 0) : f (a * q) = f a := by
      obtain ⟨w, m, r, hr, rfl⟩ := supp a ne
      rw [mul_assoc, val _ _ _ hr, val _ _ _ (mul_mem hr hq)]
    exact sym (h hq a) (by simpa using h (inv_mem hq) (a * q))
  have right {q} (hq : q ∈ rightStabilizer₄ p n n' S) (w m l) : f (nu S b w * levi m * q * part S (levi l)) = κ w (m * pm S l) := by
    obtain ⟨⟨y, hy⟩, hu⟩ := mem_fixer.1 hq
    rw [← val w _ ((part S (levi l))⁻¹ * q * part S (levi l)) (mem_fixer.2 ⟨?_, by simpa [part_part] using hu⟩)]
    · simp [part_levi_eq_levi_leviPart, mul_assoc]
    · simpa [part_part, hy, ← part_levi_eq_levi_leviPart] using conj_rad (b := true) (pm S l) y
  obtain ⟨C, c, z⟩ : ∃ C, IsCompact C ∧ ∀ w m, κ w m ≠ 0 → pm Sᶜ m ∈ C := by
    choose! C c z using (Set.forall_mem_range.2 fun w => (res w).supp : ∀ h ∈ Set.range κ, ∃ C, IsCompact C ∧ ∀ m, pm Sᶜ m ∉ C → h m = 0)
    exact ⟨_, (finite_range lc cs).isCompact_biUnion c, fun w m ne => Set.mem_biUnion (Set.mem_range_self w) (not_imp_comm.1 (z _ ⟨w, rfl⟩ m) ne)⟩
  refine ⟨f, ⟨fun x a => ?_, fun u h => inv (cong_mem_fixer h), ?_, ?_⟩, fun w m => by simpa using val w m 1 (one_mem _), supp⟩
  · simp only [(part S).map_mul, part_part, Set.inter_self, ← mul_assoc]
    generalize x * part S a = x
    obtain ⟨h, m, r, e⟩ : ∃ h m, IsRes X S σ h ∧ ∀ l, f (x * part S (levi l)) = h (m * pm S l) := by
      by_cases! k : ∀ l, f (x * part S (levi l)) = 0
      · exact ⟨0, 1, .zero, k⟩
      obtain ⟨l, ne⟩ := k
      obtain ⟨w, m, q, hq, e⟩ := supp _ ne
      refine ⟨κ w, m * pm S l⁻¹, res w, fun l' => ?_⟩
      rw [mul_assoc, ← map_mul, ← right hq, e]; simp [mul_assoc]
    exact ⟨fun w => inv (rad_mem_fixer w) x, by simpa only [e] using r.mem m⟩
  · have conj : ∀ᶠ y : GA K (n + n') in 𝓝 1, ∀ l ∈ C, (levi l)⁻¹ * part Sᶜ y * levi l ∈ cong p K _ := c.eventually_forall_of_forall_eventually fun l _ =>
      ((isOpen_cong (p := p)).preimage (f := fun x : GA K (n + n') × LeviGroup n n' (Af K) => (levi x.2)⁻¹ * part Sᶜ x.1 * levi x.2) (by fun_prop)).mem_nhds (by simp)
    have near (w) : ∀ᶠ y in 𝓝 1, ∀ m, pm Sᶜ m ∈ C → f (nu S b w * y * levi m) = κ w m := by
      filter_upwards [conj, eventually_exists_lu_decomposition fin ((Continuous.tendsto' (f := fun z => w + sg K b • idem S • z) (by fun_prop) 0 w (by simp)).eventually
        (lc.eventually_eq w)) (((continuous_leviPart₄ S).tendsto' 1 1 (map_one _)).eventually (res w).smooth)]
      rintro y hy ⟨w', l, z, h₁, h₂, e⟩ m hm
      have s : nu S b (sg K b • idem S • w') = part S (rad false w') := by
        refine part_ext S ?_ ?_ <;> cases b <;> simp [part_nu, compl_nu, sg, part_rad, smul_smul, idem_mul]
      replace e := congrArg (part S) e
      rw [part_part, Set.inter_self] at e
      rw [← h₂, ← h₁, ← val _ _ ((part S (rad false w' * levi l) * levi m)⁻¹ * y * levi m) (mem_fixer.2 ⟨?_, ?_⟩), nu_add, s]
      · simp [part_levi_eq_levi_leviPart, mul_assoc]
      · simpa [part_part, e, ← part_levi_eq_levi_leviPart, ← part_rad, mul_assoc] using conj_rad (b := true) (pm S m) (idem S • z)
      · simpa [part_part, ← part_levi_eq_levi_leviPart] using hy _ hm
    have all : ∀ᶠ x in 𝓝 1, ∀ w ∈ tsupport κ, ∀ m, pm Sᶜ m ∈ C → f (x * nu S b w * levi m) = κ w m := cs.eventually_forall_of_forall_eventually fun w _ => by
      filter_upwards [(Continuous.tendsto' (f := fun x : GA K (n + n') × _ => (nu S b w)⁻¹ * (x.1 * nu S b x.2)) (by fun_prop) (1, w) 1 (by simp)).eventually (near w),
        (lc.comp_continuous continuous_snd).eventually_eq ((1 : GA K (n + n')), w)] with x h (e : κ x.2 = κ w)
      rwa [mul_inv_cancel_left, ← e] at h
    have h : ∀ᶠ x in 𝓝 1, ∀ a, f a ≠ 0 → f (x * a) = f a := all.mono fun x h a ne => by
      obtain ⟨w, m, q, hq, rfl⟩ := supp a ne
      rw [val _ _ _ hq] at ne ⊢
      rw [← mul_assoc, inv hq, ← mul_assoc, h w (subset_tsupport _ fun e => ne (congrFun e m)) m (z w m ne)]
    filter_upwards [h, (continuous_inv.tendsto' 1 1 inv_one).eventually h] with x h k a
    exact sym (h a) (by simpa using k (x * a))
  · refine ⟨_, ((cs.image ((continuous_part Sᶜ).comp (continuous_nu (S := S) (b := b)))).mul (c.image continuous_levi)).mul (isCompact_cong (p := p)),
      fun a => not_imp_comm.1 fun ne => ?_⟩
    obtain ⟨w, m, q, hq, rfl⟩ := supp a ne
    rw [val _ _ _ hq] at ne
    rw [map_mul, map_mul, part_levi_eq_levi_leviPart]
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨w, subset_tsupport _ fun e => ne (congrFun e m), rfl⟩ ⟨_, z w m ne, rfl⟩) hq.2

theorem cellWt_apply (m : LeviGroup n n' (Af K)) : cellWt R X S b m = eps p (if b then X.P ∪ Sᶜ else X.P) R (X.cls m.2 ^ n / X.cls m.1 ^ n') := rfl
theorem isUnit_wt (m : LeviGroup n n' (Af K)) : IsUnit (cellWt R X S b m) := Units.isUnit _
theorem wt_inv_smul (m : LeviGroup n n' (Af K)) (x : W) : cellWt R X S b m • cellWt R X S b m⁻¹ • x = x := by
  rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

theorem isRes_iff (c : IsStep X S π σ) (b) {h} : IsRes X S σ h ↔ (fun m => cellWt R X S b m • h m) ∈ lcoef p S σ := by
  have le : X.P ⊆ S := X.nonempty.2.le.trans c.lev.wild
  have onS (m : LeviGroup n n' (Af K)) : cellWt R X S b (pm S m) = cellWt R X S false m := by
    cases b <;> simp [cellWt_apply, leviPart_apply, cls_part, eps, part_part, Set.union_inter_distrib_right, Set.inter_eq_left.2 le]
  have hu (u) (m : u ∈ (cong p K n).prod (cong p K n')) : cellWt R X S b (pm Sᶜ u) = 1 := by
    simp [cellWt_apply, leviPart_apply, cls_part, eps_unit (R := R) _ _ c.lev.wild (isSUnit_cls X S m.1), eps_unit (R := R) _ _ c.lev.wild (isSUnit_cls X S m.2)]
  have lc : IsLocallyConstant (cellWt (n := n) (n' := n') R X S b) :=
    ((eps_smooth _ c.nil).comp_continuous (f := fun m : LeviGroup n n' (Af K) => X.cls m.2 ^ n / X.cls m.1 ^ n') (by fun_prop)).comp Units.val
  refine .trans ⟨fun k => And.intro k.1 (And.intro k.2 (And.intro k.3 k.4)), fun k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2⟩⟩
    (.and (forall_congr' fun m => ?_) (.and (forall₂_congr fun u m => ?_) (.and (eventually_congr ((lc.eventually_eq 1).mono fun x e => ?_)) ?_)))
  · simp only [map_mul, onS, mul_smul]; exact (σ.smul_mem_iff_of_isUnit (isUnit_wt m)).symm
  · simp only [map_mul, hu u m, mul_one, (isUnit_wt _).smul_left_cancel]
  · simp only [map_mul, e, map_one, one_mul, (isUnit_wt _).smul_left_cancel]
  · simp only [(isUnit_wt _).smul_eq_zero]

end ArtinAllFields.EF.Sh.Face
