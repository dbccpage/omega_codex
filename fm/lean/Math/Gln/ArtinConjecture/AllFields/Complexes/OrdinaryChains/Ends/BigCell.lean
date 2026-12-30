import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.LeviCoefficients
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.Cx
open Ch Lc Blk
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types}

namespace End
attribute [-simp] coe_units_inv
open ArtinSoluble.Z.K.Ad (ev_idem integralFiniteAdeles₈ isOpen_integral_finiteAdeles₂ isClopen_box mem_box_self)

theorem isUnit_of_val {x : Af K} (h : ∀ v, Valued.v (ev v x) = 1) : IsUnit x ∧ Ring.inverse x ∈ integralFiniteAdeles₈ K := by
  have e (v : Pl K) : x v = ev v x := rfl
  have u : IsUnit x := by
    simp only [IsDedekindDomain.FiniteAdeleRing.isUnit_iff, e, h, eventually_true, and_true]
    exact fun v z => by simpa [z] using h v
  refine ⟨u, fun v => ?_⟩
  have := congr(Valued.v (ev v $(Ring.inverse_mul_cancel _ u)))
  rw [map_mul, map_mul, h, mul_one, map_one, map_one] at this
  rw [ArtinSoluble.Z.K.Ad.val_eq, this]

theorem eventually_unit (fin : S.Finite) {V : Set (GA K n)} (nh : V ∈ 𝓝 1) : ∀ᶠ A in 𝓝 (1 : Mat K n n), ∃ g ∈ V, g.val = 1 + idem S • (A - 1) := by
  obtain ⟨q, q0, le⟩ := hasBasis_cong.mem_iff.1 nh
  have cont {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (e : B) :
      Tendsto (fun A : Matrix (Fin n) (Fin n) B => 1 + e • (A - 1)) (𝓝 1) (𝓝 1) ∧ Continuous fun (A : Matrix (Fin n) (Fin n) B) (i : Fin n × Fin n) => A i.1 i.2 :=
    ⟨Continuous.tendsto' (by fun_prop) 1 1 (by simp), continuous_pi fun i => continuous_id.matrix_elem i.1 i.2⟩
  suffices h : ∀ᶠ A in 𝓝 (1 : Mat K n n), (∀ v ∉ S, (ev v).mapMatrix A = 1) → ∃ g ∈ V, g.val = A by
    filter_upwards [(cont (idem S)).1.eventually h] with A h
    exact h fun v hv => by rw [map_add, map_one, RingHom.mapMatrix_apply, map_idem_smul, if_neg hv, add_zero]
  have e₁ : ∀ᶠ A in 𝓝 (1 : Mat K n n), ∀ v ∈ S, Valued.v (ev v A.det) = Valued.v (1 : v.adicCompletion K) := fin.eventually_all.2 fun v _ => by
    have c : Continuous fun A : Mat K n n => ev v A.det := (ArtinSoluble.Z.K.Ad.continuous_ev v).comp continuous_id.matrix_det
    have l := Valued.locally_const (x := (1 : v.adicCompletion K)) (by simp)
    have := (c.tendsto' 1 1 (by simp)).eventually l
    exact this
  have e₂ : ∀ᶠ A in 𝓝 (1 : Mat K n n), ∀ i j, A.adjugate i j ∈ integralFiniteAdeles₈ K := eventually_all.2 fun i => eventually_all.2 fun j => by
    have c : Continuous fun A : Mat K n n => A.adjugate i j := continuous_id.matrix_adjugate.matrix_elem i j
    exact c.continuousAt.eventually_mem <| isOpen_integral_finiteAdeles₂.mem_nhds (by by_cases h : i = j <;> simp [h])
  have e₃ := ((cont (idem S)).2.tendsto 1).eventually_mem ((ArtinSoluble.Z.K.Ad.hasBasis_box _).mem_of_mem q0)
  filter_upwards [e₁, e₂, e₃] with A h₁ h₂ h₃ off
  have one (v) : Valued.v (ev v A.det) = 1 := by
    by_cases h : v ∈ S
    · rw [h₁ v h, map_one]
    · rw [RingHom.map_det, off v h, det_one, map_one]
  obtain ⟨u, int⟩ := isUnit_of_val one
  obtain ⟨g, rfl⟩ := (isUnit_iff_isUnit_det _).2 u
  refine ⟨g, le ?_, rfl⟩
  rw [SetLike.mem_coe, mem_cong_box]
  refine ⟨fun i j => ?_, h₃⟩
  rw [coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  exact (integralFiniteAdeles₈ K).mul_mem int (h₂ i j)

theorem eventually_part_eq_lu_factorization (fin : S.Finite) {P : (Fin n → Af K) → Prop} {Q : LeviBlockGroup n (Af K) → Prop} (hP : ∀ᶠ w in 𝓝 0, P w) (hQ : ∀ᶠ m in 𝓝 1, Q m) :
    ∀ᶠ y : GA K (n + 1) in 𝓝 1, ∃ w m z, P w ∧ Q m ∧ part S y = rad false w * levi m * rad true z := by
  have key {k : ℕ} (f : Fin k → Fin n ⊕ Fin 1) (inj : Injective f) {V : Set (GA K k)} (nh : V ∈ 𝓝 1) :
      ∀ᶠ y : GA K (n + 1) in 𝓝 1, ∃ g ∈ V, g.val = (bl (part S y)).submatrix f f := by
    refine (((continuous_blocks₂.matrix_submatrix f f).tendsto' 1 1 ?_).eventually (eventually_unit fin nh)).mono fun y ⟨g, m, e⟩ => ⟨g, m, e.trans ?_⟩ <;>
      exact Matrix.ext fun i j => by simp [blocks_apply₂, val_part', Matrix.one_apply, inj.eq_iff]
  have c : Continuous fun x : GA K (n + 1) × GA K n => ((bl (part S x.1)).toBlocks₂₁ * x.2⁻¹.val) 0 := continuous_pi fun j =>
    (((continuous_blocks₂.comp ((continuous_part S).comp continuous_fst)).matrix_submatrix .inr .inl).matrix_mul
      (Units.continuous_coe_inv.comp continuous_snd)).matrix_elem 0 j
  obtain ⟨U, hU, V, hV, le⟩ := mem_nhds_prod_iff.1 (c.tendsto' (1, 1) 0 (by simp only [map_one]; rw [← map_one levi, blocks_levi]; simp; rfl) hP)
  obtain ⟨V₁, h₁, V₂, h₂, le'⟩ := mem_nhds_prod_iff.1 hQ
  filter_upwards [hU, key _ Sum.inl_injective (inter_mem hV h₁), (continuous_inv.tendsto' 1 1 inv_one).eventually (key _ Sum.inr_injective (inv_mem_nhds_one _ h₂))]
  rintro y hy ⟨A, hA, eA⟩ ⟨D, hD, eD⟩
  obtain ⟨w, m, z, e⟩ := exists_lu_factorization (g := part S y) ⟨A, eA⟩
  obtain rfl : A = m.1 := Units.ext (by rw [eA, e, blocks_rad_mul_levi_mul_rad]; rfl)
  obtain rfl : D = m.2⁻¹ := Units.ext <| eD.trans <| show toBlocks₂₂ _ = _ by
    rw [map_inv, e]; simp only [_root_.mul_inv_rev, ← rad_neg, ← map_inv]; simp [-map_inv, fromBlocks_multiply]
  refine ⟨w, m, z, ?_, le' ⟨hA.2, by simpa using hD⟩, e⟩
  have : P (((bl (part S y)).toBlocks₂₁ * m.1⁻¹.val) 0) := le (a := (y, m.1)) ⟨hy, hA.1⟩
  rwa [e, blocks_rad_mul_levi_mul_rad, toBlocks_fromBlocks₂₁, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this

theorem levi_mem_cong {m : LeviBlockGroup n (Af K)} (h : m ∈ (cong p K n).prod (cong p K 1)) : levi m ∈ cong p K _ := by
  simp only [Subgroup.mem_prod, mem_cong, Fin.forall_fin_one, Matrix.sub_apply, Matrix.one_apply, if_true] at h
  rw [mem_cong, ← map_inv]
  simp [-map_inv, Fin.forall_fin_succ', Matrix.one_apply, (Fin.castSucc_ne_last _).symm, h]

theorem mem_cong_of_par {w} {m : LeviBlockGroup n (Af K)} (h : rad b w * levi m ∈ cong p K _) : m ∈ (cong p K n).prod (cong p K 1) := by
  have key {k : ℕ} (f : Fin k → Fin n ⊕ Fin 1) (inj : Injective f) {g} (h : g ∈ cong p K _) {a : GA K k} (e : (bl g).submatrix f f = a.val)
      (e' : (bl g⁻¹).submatrix f f = a⁻¹.val) : a ∈ cong p K k := by
    rw [mem_cong] at h ⊢
    rw [← e, ← e']
    exact ⟨fun i j => h.1 _ _, fun i j => by simpa [blocks_apply₂, Matrix.one_apply, inj.eq_iff] using h.2 (finSumFinEquiv (f i)) (finSumFinEquiv (f j))⟩
  exact ⟨key _ Sum.inl_injective h (blocks_rad_mul_levi_diagonal w m).1 (by rw [par_inv]; exact (blocks_rad_mul_levi_diagonal _ _).1),
    key _ Sum.inr_injective h (blocks_rad_mul_levi_diagonal w m).2 (by rw [par_inv]; exact (blocks_rad_mul_levi_diagonal _ _).2)⟩

variable (S) in
theorem part_ext {a a' : GA K n} (h : part S a = part S a') (k : part Sᶜ a = part Sᶜ a') : a = a' := by rw [← part_mul_compl S a, h, k, part_mul_compl]

variable (K b) in
def sg : Af K := if b then -1 else 1

variable (S b) in
def nu (w : Fin n → Af K) : GA K (n + 1) := mix S (rad false (sg K b • w), rad b w)

theorem nu_add (w w' : Fin n → Af K) : nu S b (w + w') = nu S b w * nu S b w' := by simp only [nu, ← map_mul, smul_add, rad_add, Prod.mk_mul_mk]
theorem part_nu (w : Fin n → Af K) : part S (nu S b w) = part S (rad false (sg K b • w)) := by simp [nu, mix_eq, part_part]
theorem compl_nu (w : Fin n → Af K) : part Sᶜ (nu S b w) = part Sᶜ (rad b w) := by simp [nu, mix_eq, part_part]
@[fun_prop] theorem continuous_nu : Continuous (nu (n := n) S b) := by unfold nu; fun_prop

variable (p n S) in
def inducedRightStabiliser : Subgroup (GA K (n + 1)) :=
  (MonoidHom.mk' (fun w : Multiplicative (Fin n → Af K) => rad true w.toAdd) fun _ _ => rad_add ..).range.comap (part S) ⊓ (cong p K _).comap (part Sᶜ)

theorem mem_fixer {q} : q ∈ inducedRightStabiliser p n S ↔ (∃ w, rad true w = part S q) ∧ part Sᶜ q ∈ cong p K _ := .rfl
theorem rad_mem_fixer (w) : part S (rad true w) ∈ inducedRightStabiliser p n S := mem_fixer.2 ⟨⟨_, by rw [part_rad, part_rad]⟩, by simp [part_part]⟩
theorem cong_mem_fixer {u} (h : u ∈ cong p K _) : part Sᶜ u ∈ inducedRightStabiliser p n S := mem_fixer.2 ⟨⟨0, by simp [part_part]⟩, part_mem_cong _ (part_mem_cong _ h)⟩

theorem conj_rad (m : LeviBlockGroup n (Af K)) (w) : ∃ z, rad b z = (levi m)⁻¹ * rad b w * levi m := ⟨_, by rw [← map_inv, levi_rad, map_inv levi, inv_mul_cancel_right]⟩

variable [Algebra ℤ_[p] R]

variable (X S π χ) in
abbrev IsRes : (LeviBlockGroup n (Af K) → W) → Prop :=
  IsLevi p S π (fun g => eps p X.P R (X.cls g)⁻¹) fun t => (χ * eps p X.P R ^ n)⁻¹ (part S (X.cls t))

theorem isRes_of_mem {f} (h : f ∈ coef S (cong p K _) (X.ind S π χ)) (a : GA K (n + 1)) : IsRes X S π χ fun m => f (a * levi m) := by
  obtain ⟨i, u, sm, C, c, z⟩ := h
  replace i := fun x => i x 1
  simp only [one_mul, part_part, Set.inter_self, map_one, mul_one] at i
  obtain ⟨_, D, -, d, le⟩ := par_proper true (c.image (continuous_const_mul (part Sᶜ a)⁻¹))
  refine ⟨fun m => ?_, fun m t => ?_, fun x hx m => ?_, ?_, D, d, fun m k => z _ fun e => k (le 0 _ ⟨_, e, by simp [part_levi_eq_levi_partPair]⟩).2⟩
  · simpa only [levi.map_mul, ← part_levi_eq_levi_partPair, mul_assoc] using (i (a * levi m)).2.2
  · simpa only [levi.map_mul, ← part_levi_eq_levi_partPair, mul_assoc] using (i (a * levi m)).2.1 t
  · simpa only [levi.map_mul, ← part_levi_eq_levi_partPair, mul_assoc] using u _ (levi_mem_cong hx) (a * levi m)
  · exact ((Continuous.tendsto' (f := fun m : LeviBlockGroup n (Af K) => a * levi m * a⁻¹) ((continuous_levi.const_mul a).mul_const a⁻¹) 1 1 (by simp)).eventually sm).mono
      fun x e m => by simpa [mul_assoc] using e (a * levi m)

theorem exists_extension (fin : S.Finite) {κ : (Fin n → Af K) → LeviBlockGroup n (Af K) → W} (lc : IsLocallyConstant κ) (cs : HasCompactSupport κ)
    (res : ∀ w, IsRes X S π χ (κ w)) (lat : ∀ w w' m, ∀ u ∈ cong p K _, nu S b w' * levi m = nu S b w * levi m * part Sᶜ u → κ w' m = κ w m) :
    ∃ f ∈ coef S (cong p K _) (X.ind S π χ), (∀ w m, f (nu S b w * levi m) = κ w m) ∧
      ∀ a, f a ≠ 0 → ∃ w m, ∃ q ∈ inducedRightStabiliser p n S, nu S b w * levi m * q = a := by
  have wd {w w' m m' q} (hq : q ∈ inducedRightStabiliser p n S) (e : nu S b w * levi m * q = nu S b w' * levi m') : κ w' m' = κ w m := by
    obtain ⟨⟨y, hy⟩, hu⟩ := mem_fixer.1 hq
    obtain ⟨l, rfl⟩ := mul_left_surjective m m'
    have e₁ := congrArg (part S) e
    have e₂ := congrArg (part Sᶜ) e
    simp only [(part _).map_mul, part_nu, compl_nu, part_rad, part_levi_eq_levi_partPair, ← hy] at e₁ e₂
    obtain ⟨rfl, -, hl⟩ := lu_factorization_unique e₁
    rw [map_mul, left_eq_mul] at hl
    have hl' : pm S l * pm Sᶜ l = l := Prod.ext (part_mul_compl ..) (part_mul_compl ..)
    have hq' := part_mul_compl S q
    rw [hl, one_mul] at hl'
    rw [← hy, rad_zero, one_mul] at hq'
    have ml := hu
    rw [eq_inv_mul_of_mul_eq e₂, par_inv, par_mul, (pm Sᶜ).map_mul, inv_mul_cancel_left, hl'] at ml
    replace ml := mem_cong_of_par ml
    refine .trans (by simpa only [hl'] using (res w').inv l ml m) (lat w w' m _ (mul_mem hu (inv_mem (levi_mem_cong ml))) ?_)
    rw [hq', map_mul, map_inv, hq', part_levi_eq_levi_partPair, hl', ← mul_assoc, e]; simp [mul_assoc]
  obtain ⟨f, val, supp⟩ : ∃ f : GA K (n + 1) → W, (∀ w m, ∀ q ∈ inducedRightStabiliser p n S, f (nu S b w * levi m * q) = κ w m) ∧
      ∀ a, f a ≠ 0 → ∃ w m, ∃ q ∈ inducedRightStabiliser p n S, nu S b w * levi m * q = a := by
    have h : FactorsThrough (fun x : _ × _ × inducedRightStabiliser p n S => κ x.1 x.2.1) fun x => nu S b x.1 * levi x.2.1 * x.2.2.1 := fun x y e =>
      (wd (mul_mem x.2.2.2 (inv_mem y.2.2.2)) ((mul_assoc ..).symm.trans (mul_inv_eq_of_eq_mul e))).symm
    exact ⟨_, fun w m q hq => h.extend_apply 0 (w, m, ⟨q, hq⟩), fun a => not_imp_comm.1 fun k => extend_apply' _ _ _ fun ⟨x, e⟩ => k ⟨_, _, _, x.2.2.2, e⟩⟩
  have sym {x y : W} (h : y ≠ 0 → x = y) (k : x ≠ 0 → y = x) : x = y := by grind
  have inv {q} (hq : q ∈ inducedRightStabiliser p n S) (a) : f (a * q) = f a := by
    have h {q} (hq : q ∈ inducedRightStabiliser p n S) (a) (ne : f a ≠ 0) : f (a * q) = f a := by
      obtain ⟨w, m, r, hr, rfl⟩ := supp a ne
      rw [mul_assoc, val _ _ _ hr, val _ _ _ (mul_mem hr hq)]
    exact sym (h hq a) (by simpa using h (inv_mem hq) (a * q))
  have right {q} (hq : q ∈ inducedRightStabiliser p n S) (w m l) : f (nu S b w * levi m * q * part S (levi l)) = κ w (m * pm S l) := by
    obtain ⟨⟨y, hy⟩, hu⟩ := mem_fixer.1 hq
    rw [← val w _ ((part S (levi l))⁻¹ * q * part S (levi l)) (mem_fixer.2 ⟨?_, by simpa [part_part] using hu⟩)]
    · simp [part_levi_eq_levi_partPair, mul_assoc]
    · simpa [part_part, hy, ← part_levi_eq_levi_partPair] using conj_rad (b := true) (pm S l) y
  obtain ⟨C, c, z⟩ : ∃ C, IsCompact C ∧ ∀ w m, κ w m ≠ 0 → pm Sᶜ m ∈ C := by
    choose! C c z using (Set.forall_mem_range.2 fun w => (res w).supp : ∀ h ∈ Set.range κ, ∃ C, IsCompact C ∧ ∀ m, pm Sᶜ m ∉ C → h m = 0)
    exact ⟨_, (finite_range lc cs).isCompact_biUnion c, fun w m ne => Set.mem_biUnion (Set.mem_range_self w) (not_imp_comm.1 (z _ ⟨w, rfl⟩ m) ne)⟩
  refine ⟨f, ⟨fun x a => ?_, fun u h => inv (cong_mem_fixer h), ?_, ?_⟩, fun w m => by simpa using val w m 1 (one_mem _), supp⟩
  · simp only [(part S).map_mul, part_part, Set.inter_self, ← mul_assoc]
    generalize x * part S a = x
    obtain ⟨h, m, r, e⟩ : ∃ h m, IsRes X S π χ h ∧ ∀ l, f (x * part S (levi l)) = h (m * pm S l) := by
      by_cases! k : ∀ l, f (x * part S (levi l)) = 0
      · exact ⟨0, 1, .zero, k⟩
      obtain ⟨l, ne⟩ := k
      obtain ⟨w, m, q, hq, e⟩ := supp _ ne
      refine ⟨κ w, m * pm S l⁻¹, res w, fun l' => ?_⟩
      rw [mul_assoc, ← map_mul, ← right hq, e]; simp [mul_assoc]
    have e₁ : f x = h m := by simpa using e 1
    exact ⟨fun w => inv (rad_mem_fixer w) x, fun t => by rw [e, e₁, r.eqv], by simpa only [e] using r.mem m⟩
  · have conj : ∀ᶠ y : GA K (n + 1) in 𝓝 1, ∀ l ∈ C, (levi l)⁻¹ * part Sᶜ y * levi l ∈ cong p K _ := c.eventually_forall_of_forall_eventually fun l _ =>
      ((isOpen_cong (p := p)).preimage (f := fun x : GA K (n + 1) × LeviBlockGroup n (Af K) => (levi x.2)⁻¹ * part Sᶜ x.1 * levi x.2) (by fun_prop)).mem_nhds (by simp)
    have near (w) : ∀ᶠ y in 𝓝 1, ∀ m, pm Sᶜ m ∈ C → f (nu S b w * y * levi m) = κ w m := by
      filter_upwards [conj, eventually_part_eq_lu_factorization fin ((Continuous.tendsto' (f := fun z => w + sg K b • idem S • z) (by fun_prop) 0 w (by simp)).eventually
        (lc.eventually_eq w)) (((continuous_partPair S).tendsto' 1 1 (map_one _)).eventually (res w).smooth)]
      rintro y hy ⟨w', l, z, h₁, h₂, e⟩ m hm
      have s : nu S b (sg K b • idem S • w') = part S (rad false w') := by
        refine part_ext S ?_ ?_ <;> cases b <;> simp [part_nu, compl_nu, sg, part_rad, smul_smul, idem_mul]
      replace e := congrArg (part S) e
      rw [part_part, Set.inter_self] at e
      rw [← h₂, ← h₁, ← val _ _ ((part S (rad false w' * levi l) * levi m)⁻¹ * y * levi m) (mem_fixer.2 ⟨?_, ?_⟩), nu_add, s]
      · simp [part_levi_eq_levi_partPair, mul_assoc]
      · simpa [part_part, e, ← part_levi_eq_levi_partPair, ← part_rad, mul_assoc] using conj_rad (b := true) (pm S m) (idem S • z)
      · simpa [part_part, ← part_levi_eq_levi_partPair] using hy _ hm
    have all : ∀ᶠ x in 𝓝 1, ∀ w ∈ tsupport κ, ∀ m, pm Sᶜ m ∈ C → f (x * nu S b w * levi m) = κ w m := cs.eventually_forall_of_forall_eventually fun w _ => by
      filter_upwards [(Continuous.tendsto' (f := fun x : GA K (n + 1) × _ => (nu S b w)⁻¹ * (x.1 * nu S b x.2)) (by fun_prop) (1, w) 1 (by simp)).eventually (near w),
        (lc.comp_continuous continuous_snd).eventually_eq ((1 : GA K (n + 1)), w)] with x h (e : κ x.2 = κ w)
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
    rw [map_mul, map_mul, part_levi_eq_levi_partPair]
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨w, subset_tsupport _ fun e => ne (congrFun e m), rfl⟩ ⟨_, z w m ne, rfl⟩) hq.2

variable (n R X S b) in
def wtHom : LeviBlockGroup n (Af K) →* Rˣ := (eps p (if b then X.P ∪ Sᶜ else X.P) R).comp (X.cls.comp (.snd _ _) ^ n / X.cls.comp (.fst _ _))
theorem cellWt_eq (m : LeviBlockGroup n (Af K)) : X.cellWt R S b m = wtHom n R X S b m := rfl

theorem isRes_iff (c : IsChar p S fun _ : Fin 1 => χ) (b) {h} : IsRes X S π χ h ↔ (fun m => X.cellWt R S b m • h m) ∈ leviSpan X S π χ := by
  have le : X.P ⊆ S := X.nonempty.2.le.trans c.lev.wild
  have pt (T m) : wtHom n R X S b (pm T m) = eps p (if b then X.P ∪ Sᶜ else X.P) R (part T (X.cls m.2 ^ n / X.cls m.1)) := by
    simp [wtHom, partPair_apply, cls_part]
  have onS (b : Bool) (x) : eps p (if b then X.P ∪ Sᶜ else X.P) R (part S x) = eps p X.P R x := by
    cases b <;> simp [eps, part_part, Set.union_inter_distrib_right, Set.inter_eq_left.2 le]
  have on' (x) : eps p X.P R (part S x) = eps p X.P R x := onS false x
  have hu (u) (m : u ∈ (cong p K n).prod (cong p K 1)) : wtHom n R X S b (pm Sᶜ u) = 1 := by
    simp [pt, eps_unit (R := R) _ _ c.lev.wild (isSUnit_cls X S m.1), eps_unit (R := R) _ _ c.lev.wild (isSUnit_cls X S m.2)]
  have lc : IsLocallyConstant (wtHom n R X S b) := (eps_smooth _ c.nil).comp_continuous (f := fun m : LeviBlockGroup n (Af K) => X.cls m.2 ^ n / X.cls m.1) (by fun_prop)
  have sm := lc.eventually_eq 1
  rw [map_one] at sm
  rw [mem_leviSpan c]
  refine ⟨fun k => k.twist (wtHom n R X S b) (by simp [pt, onS]) (by simp [pt, onS, on', chr, ← mul_assoc, ← mul_pow]) hu sm, fun k => ?_⟩
  have : IsRes X S π χ _ := k.twist (wtHom n R X S b)⁻¹ (by simp [pt, onS]) (by simp [pt, onS, on', chr]) (fun u m => by simp [hu u m]) (by simpa using sm)
  simpa [cellWt_eq, smul_smul] using this

end End
end ArtinAllFields.Cx
