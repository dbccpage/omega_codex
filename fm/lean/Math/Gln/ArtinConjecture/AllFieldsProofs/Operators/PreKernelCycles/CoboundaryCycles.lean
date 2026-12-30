import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cycle
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function
namespace ThetaMeasures.PreCyc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.Z.K (cob idem)

variable {p j a b : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing A] {χ : Kˣ →* A}

theorem move_univ {N : ℕ} (T : Set (Pl K)) (γ : GeneralLinearOver K N × GeneralLinearOver K N) (y : Mat K N N) : move .univ γ y = move Tᶜ γ (move T γ y) := by
  simp only [MayerVietoris₅.move_eq, Lc.idem_univ, Set.compl_univ, idem_empty, compl_compl, one_smul, zero_smul, add_zero, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, Lc.idem_sq, ArtinAllFields.Kron.idem_mul_compl, mul_comm (idem Tᶜ) (idem T), zero_smul, zero_add]
  rw [← add_smul, add_comm, idem_add_compl, one_smul]

theorem move_rad (T : Set (Pl K)) (w : Matrix (Fin a) (Fin b) K) (y : Mat K (a + b) (a + b)) :
    move T (1, rad w) y = tri 1 (idem T • w.map (algebraMap K (Af K))) * y := by
  have e : ((rat (rad w) : GA K (a + b)) : Mat K (a + b) (a + b)) = tri 1 (w.map (algebraMap K (Af K))) := by
    show (rad w).val.map (algebraMap K (Af K)) = _
    rw [KernelFaces.val_rad, KernelFaces.map_tri]
    simp
    rfl
  rw [MayerVietoris₅.move_eq, e]
  simp only [inv_one, map_one, Units.val_one, Matrix.mul_one]
  calc idem T • (tri 1 (w.map (algebraMap K (Af K))) * y) + idem Tᶜ • y
      = (idem T • tri 1 (w.map (algebraMap K (Af K))) + idem Tᶜ • tri 1 0) * y := by
        rw [tri_one, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = tri 1 (idem T • w.map (algebraMap K (Af K))) * y := by
        rw [KernelFaces.smul_tri, KernelFaces.smul_tri, KernelFaces.tri_add, smul_zero, add_zero, ← add_smul, idem_add_compl, one_smul]

omit [NumberField K] in
theorem above_mono {E E' : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)} (h : E ⊆ E') : above k E ≤ above k E' :=
  Submodule.span_mono (Set.image2_subset (Set.insert_subset_insert h) subset_rfl)

omit [Fact p.Prime] in
theorem int_of_lt {n : ℕ} {w : Matrix (Fin a) (Fin b) K} (h : w ∈ Tm.lt K a b n) : w.map (algebraMap K (Af K)) ∈ divOn a b (wild p K) 1 := by
  have hl : ∀ w ∈ Tm.lt K a b n, ∀ r c, algebraMap K (Af K) (w r c) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
    intro w hw
    unfold Tm.lt at hw
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, rfl⟩ := hx
      intro r c
      simp only [Matrix.smul_apply, Tm.dirs_eq_single_integralBasis, Matrix.single_apply, integralBasis_apply, nsmul_eq_mul, map_mul, map_natCast]
      split_ifs
      exacts [mul_mem (natCast_mem _ _) (ArtinSoluble.Z.K.Ad.alg_mem _), by simp]
    | zero => intro r c; simp
    | add x y _ _ hx hy => intro r c; simp only [Matrix.add_apply, map_add]; exact add_mem (hx r c) (hy r c)
    | neg x _ hx => intro r c; simp only [Matrix.neg_apply, map_neg]; exact neg_mem (hx r c)
  intro r c
  exact ⟨_, mul_mem (KernelFaces.idem_mem (wild p K)) (hl w h r c), by simp [Matrix.map_apply]⟩

omit [Fact p.Prime] in
theorem move_mem {n : ℕ} {Y : Set (Mat K (a + b) (a + b))} (inv : ∀ m ∈ divOn a b (wild p K) 1, ∀ y ∈ Y, tri 1 (idem (wild p K) • m) * y ∈ Y)
    (mv : ∀ w ∈ Tm.lt K a b n, move (wild p K)ᶜ (1, rad w) '' Y = Y) {w} (hw : w ∈ Tm.lt K a b n) {y} (hy : y ∈ Y) :
    move .univ (1, rad w) y ∈ Y := by
  rw [move_univ (wild p K), move_rad (wild p K)]
  exact (mv w hw).subset ⟨_, inv _ (int_of_lt hw) y hy, rfl⟩

omit [Fact p.Prime] in
theorem move_image {n : ℕ} {Y : Set (Mat K (a + b) (a + b))} (inv : ∀ m ∈ divOn a b (wild p K) 1, ∀ y ∈ Y, tri 1 (idem (wild p K) • m) * y ∈ Y)
    (mv : ∀ w ∈ Tm.lt K a b n, move (wild p K)ᶜ (1, rad w) '' Y = Y) {w} (hw : w ∈ Tm.lt K a b n) :
    move .univ ((1 : GeneralLinearOver K (a + b)), rad w) '' Y = Y := by
  refine subset_antisymm (Set.image_subset_iff.2 fun y hy => move_mem inv mv hw hy) fun y hy => ⟨_, move_mem inv mv (neg_mem hw) hy, ?_⟩
  rw [← MayerVietoris₅.move_mul]
  have : (((1 : GeneralLinearOver K (a + b)), rad w) * (1, rad (-w))) = 1 :=
    Prod.ext (mul_one _) ((Tm.rad_add w (-w)).symm.trans (by rw [add_neg_cancel]; exact Units.ext tri_one))
  rw [this, MayerVietoris₅.move_one]


theorem cycle_exact {L : Type} [Fintype L] [Nontrivial L] (e : L → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) {Y : Set (Mat K (a + b) (a + b))} (f : Fits p j k e Y)
    {d : List (MatrixSiteVertex k K (a + b)) → Set (Mat K (a + b) (a + b)) → A} (hd : (site p j k (a + b) χ ∅).IsExact d) :
    ∀ᶠ n in big p, cycle (d · Y) n e = 0 := by
  obtain ⟨h, hh, eq⟩ := hd
  filter_upwards [Tm.big_move (p := p) f.test] with n mv
  have e₁ : (fun s => d s Y) = cob fun x => h x Y := funext fun s => eq s Y trivial f.test
  rw [cycle, e₁]
  have : Nonempty (Dir K a b ⊕ L) := ⟨.inr (Classical.arbitrary L)⟩
  refine Tm.cube_cob fun i s hs => ?_
  rcases i with d₀ | l
  · let w₀ : Matrix (Fin a) (Fin b) K := n • Matrix.single d₀.1 d₀.2.1 (integralBasis K d₀.2.2)
    let γ : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b) := (1, rad w₀)
    have hw₀ : w₀ ∈ Tm.lt K a b n := AddSubgroup.subset_closure ⟨d₀, by simp only [w₀, Tm.dirs_eq_single_integralBasis]⟩
    have key : (s.map fun T : Set (Dir K a b ⊕ L) => (((1 : GeneralLinearOver K (a + b)), rad (∑ d with Sum.inl d ∈ insert (Sum.inl d₀) T, n • Matrix.single d.1 d.2.1 (integralBasis K d.2.2))),
        above k (e '' (Sum.inr ⁻¹' insert (Sum.inl d₀) T)))) =
        (s.map fun T : Set (Dir K a b ⊕ L) => (((1 : GeneralLinearOver K (a + b)), rad (∑ d with Sum.inl d ∈ T, n • Matrix.single d.1 d.2.1 (integralBasis K d.2.2))),
        above k (e '' (Sum.inr ⁻¹' T)))).map (MatrixSiteVertex.act γ) := by
      rw [List.map_map]
      refine List.map_congr_left fun T hT => ?_
      have hi : Sum.inl d₀ ∉ T := hs T hT
      refine Prod.ext ?_ ?_
      · show ((1 : GeneralLinearOver K (a + b)), ArtinAllFields.EF.Op.rad _) = ((1 : GeneralLinearOver K (a + b)) * 1, ArtinAllFields.EF.Op.rad w₀ * ArtinAllFields.EF.Op.rad _)
        rw [mul_one, ← Tm.rad_add]
        rw [show (Finset.univ.filter fun d => Sum.inl d ∈ insert (Sum.inl d₀) T) = insert d₀ (Finset.univ.filter fun d => Sum.inl d ∈ T) by ext; simp,
          Finset.sum_insert (by simpa using hi)]
      · show above k (e '' (Sum.inr ⁻¹' insert (Sum.inl d₀) T)) =
          (above k (e '' (Sum.inr ⁻¹' T))).map (LinearMap.mulLeftRight k ((rad w₀).val, ((1 : GeneralLinearOver K (a + b))⁻¹).val))
        rw [Tm.map_rad w₀ (.inr (.inr ⟨_, rfl⟩)), show Sum.inr ⁻¹' insert (Sum.inl d₀) T = Sum.inr ⁻¹' T by ext x; simp]
    have H := hh.sym (symOf (k := k) χ γ) ⟨γ, rfl⟩ (s.map fun T : Set (Dir K a b ⊕ L) => (((1 : GeneralLinearOver K (a + b)), ArtinAllFields.EF.Op.rad (∑ d with Sum.inl d ∈ T, n • Matrix.single d.1 d.2.1 (integralBasis K d.2.2))),
        above k (e '' (Sum.inr ⁻¹' T)))) Y trivial f.test
    have hdet : (rad w₀).det = 1 := Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply, KernelFaces.val_rad, KernelFaces.det_tri]; simp)
    have h₂ : (symOf (k := k) χ γ).2.2 = 1 := by
      show χ ((1 : GeneralLinearOver K (a + b)).det / (rad w₀).det) = 1
      rw [hdet]; simp
    rw [h₂, one_mul, show (symOf (k := k) χ γ).2.1 '' Y = Y from move_image f.inv mv hw₀, show (symOf (k := k) χ γ).1 = MatrixSiteVertex.act γ from rfl, ← key] at H
    convert H using 3
    funext T
    congr! 8
  · have ne₁ : ({l} : Set L) ≠ .univ := fun hu => (exists_ne l).elim fun l' hl' => hl' (show l' ∈ ({l} : Set L) from hu ▸ Set.mem_univ l')
    have ne₂ : ({l}ᶜ : Set L) ≠ ∅ := (exists_ne l).elim fun l' hl' => Set.nonempty_iff_ne_empty.1 ⟨l', hl'⟩
    have ne₃ : ({l}ᶜ : Set L) ≠ .univ := fun hu => (show l ∈ ({l}ᶜ : Set L) from hu ▸ Set.mem_univ l) rfl
    refine (hh.supp _ Y trivial f.test (Set.disjoint_left.2 fun y hy hsp => ?_)).trans (hh.supp _ Y trivial f.test (Set.disjoint_left.2 fun y hy hsp => ?_)).symm
    · refine (f.good _ ⟨{l}, Set.singleton_ne_empty l, ne₁, rfl⟩ y hy).2 (MayerVietoris₅.kills_anti ?_ hsp.2.1)
      refine le_iInf₂ fun x hx => ?_
      obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
      refine above_mono (Set.image_mono fun x hx => ?_)
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Set.mem_insert _ _
    · refine (f.good _ ⟨{l}ᶜ, ne₂, ne₃, rfl⟩ y hy).1 (MayerVietoris₅.near_mono (SetLike.coe_subset_coe.2 ?_) hsp.1)
      refine iSup₂_le fun x hx => ?_
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
      refine above_mono (Set.image_mono fun x hx hxl => hs T hT ?_)
      rw [Set.mem_singleton_iff] at hxl
      subst hxl
      exact hx

omit [Fact p.Prime] in
theorem apartment_coboundary_eq_zero {N : ℕ} {L : Type} [Fintype L] [Nontrivial L] (e : L → SquareMatrix₁₃ N K) {d : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A}
    (hd : (site p j k N χ ∅).IsExact d) {U : Set (Mat K N N)} (t : Kron.IsTest (dom p j K N) U)
    (g : ∀ y ∈ U, ∀ T : Set L, T ≠ ∅ → T ≠ .univ → ¬ Has p j (.span k (e '' T)) y ∧ ¬ Kills j (.span k (e '' T)) y) :
    apt (d · U) e = 0 := by
  obtain ⟨h, hh, eq⟩ := hd
  have e₁ : (fun s => d s U) = cob fun x => h x U := funext fun s => eq s U trivial t
  rw [apt, e₁]
  have : Nonempty L := ⟨Classical.arbitrary L⟩
  refine Tm.cube_cob fun l s hs => ?_
  have ne₁ : ({l} : Set L) ≠ .univ := fun hu => (exists_ne l).elim fun l' hl' => hl' (show l' ∈ ({l} : Set L) from hu ▸ Set.mem_univ l')
  have ne₂ : ({l}ᶜ : Set L) ≠ ∅ := (exists_ne l).elim fun l' hl' => Set.nonempty_iff_ne_empty.1 ⟨l', hl'⟩
  have ne₃ : ({l}ᶜ : Set L) ≠ .univ := fun hu => (show l ∈ ({l}ᶜ : Set L) from hu ▸ Set.mem_univ l) rfl
  refine (hh.supp _ U trivial t (Set.disjoint_left.2 fun y hy hsp => ?_)).trans (hh.supp _ U trivial t (Set.disjoint_left.2 fun y hy hsp => ?_)).symm
  · refine (g y hy {l} (Set.singleton_ne_empty l) ne₁).2 (MayerVietoris₅.kills_anti ?_ hsp.2.1)
    refine le_iInf₂ fun x hx => ?_
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
    refine Submodule.span_mono (Set.image_mono fun x hx => ?_)
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_insert _ _
  · refine (g y hy {l}ᶜ ne₂ ne₃).1 (MayerVietoris₅.near_mono (SetLike.coe_subset_coe.2 ?_) hsp.1)
    refine iSup₂_le fun x hx => ?_
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
    refine Submodule.span_mono (Set.image_mono fun x hx hxl => hs T hT ?_)
    rw [Set.mem_singleton_iff] at hxl
    subst hxl
    exact hx

omit [Fact p.Prime] in
theorem integ_apartment_coboundary_eq_zero {N : ℕ} {L : Type} [Fintype L] [Nontrivial L] (e : L → SquareMatrix₁₃ N K) {d : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A}
    (hd : (site p j k N χ ∅).IsExact d) {O : Set (Mat K N N)} (hO : O ⊆ dom p j K N)
    (g : ∀ y ∈ O, ∀ T : Set L, T ≠ ∅ → T ≠ .univ → ¬ Has p j (.span k (e '' T)) y ∧ ¬ Kills j (.span k (e '' T)) y)
    {F : Mat K N N → A} (s : Lc.IsSch O F) : integ (apt d e) F = 0 := by
  have z (U) (t : Kron.IsTest O U) : apt d e U = 0 := by
    rw [apt, Tm.cube_apply]
    exact apartment_coboundary_eq_zero e hd ⟨t.1, t.2, t.3.trans hO⟩ fun y hy => g y (t.3 hy)
  rw [KernelFaces.integ_erase s (z ∅ ⟨isCompact_empty, isOpen_empty, Set.empty_subset _⟩)]
  exact Finset.sum_eq_zero fun w hw => by rw [z _ (s.fibre (Finset.ne_of_mem_erase hw)), smul_zero]

theorem cycle_congr {L : Type} [Fintype L] [Nontrivial L] (e : L → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) {Y : Set (Mat K (a + b) (a + b))} (f : Fits p j k e Y)
    {c c₀ : List (MatrixSiteVertex k K (a + b)) → Set (Mat K (a + b) (a + b)) → A} (hd : (site p j k (a + b) χ ∅).IsExact (c - c₀)) :
    ∀ᶠ n in big p, cycle (c · Y) n e = cycle (c₀ · Y) n e :=
  (cycle_exact e f hd).mono fun n h => by
    rw [← sub_eq_zero, ← KernelFaces.cycle_sub]
    exact h
