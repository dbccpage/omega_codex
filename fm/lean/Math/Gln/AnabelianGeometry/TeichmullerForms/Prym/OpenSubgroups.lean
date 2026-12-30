import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.SurfaceGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Function Multiplicative
open AnabelianReciprocityLaw (surfaceWord)
open scoped commutatorElement

variable {p g n : ℕ} {G Q : Type} [Group G] [Group Q] {P P' : ProfiniteGrp.{0}}

theorem surfaceWord_succ (a b : Fin (n + 1) → G) :
    surfaceWord a b ![] = ⁅a 0, b 0⁆ * surfaceWord (Fin.tail a) (Fin.tail b) ![] := by
  simp [surfaceWord, commutatorElement_def, Fin.tail]

theorem isPGroup_zmod_pow (r : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ r))) :=
  .of_card (Nat.card_zmod _)

theorem isPGroup_zmod : IsPGroup p (Multiplicative (ZMod p)) :=
  .of_card ((Nat.card_zmod p).trans (pow_one p).symm)

namespace Schreier

def generated (a b : Fin n → G) : Subgroup G := .closure (Set.range a ∪ Set.range b)

theorem generated_le {a b : Fin n → G} {K : Subgroup G} :
    generated a b ≤ K ↔ ∀ i, a i ∈ K ∧ b i ∈ K := by
  simp [generated, Set.range_subset_iff, forall_and]

theorem generated_cons_le {t s : G} {a b : Fin n → G} {K : Subgroup G} :
    generated (Fin.cons t a) (Fin.cons s b) ≤ K ↔ (t ∈ K ∧ s ∈ K) ∧ generated a b ≤ K := by
  simp [generated_le, Fin.forall_fin_succ]

theorem surfaceWord_mem {a b : Fin n → G} {K : Subgroup G} (h : ∀ i, a i ∈ K ∧ b i ∈ K) :
    surfaceWord a b ![] ∈ K := by
  have := (surfaceWord (G := K) (fun i => ⟨_, (h i).1⟩) (fun i => ⟨_, (h i).2⟩) ![]).2
  rwa [← K.subtype_apply, map_surfaceWord] at this

theorem surfaceWord_cons (t s : G) (a b : Fin n → G) :
    surfaceWord (Fin.cons t a) (Fin.cons s b) ![] = ⁅t, s⁆ * surfaceWord a b ![] :=
  surfaceWord_succ ..

theorem isProPresentation_comp {a b : Fin g → P} (h : IsProPresentation p a b) (e : P ≃ₜ* P') :
    IsProPresentation p (e ∘ a) (e ∘ b) := by
  refine ⟨surfaceWord_comp_eq_one h.1 e.toMonoidHom, fun Q _ _ a' b' hQ h' => ?_⟩
  obtain ⟨f, ⟨hf, rfl, rfl⟩, unique⟩ := h.existsUnique Q a' b' hQ h'
  refine ⟨f.comp e.symm.toMonoidHom, ⟨hf.comp_continuous e.symm.continuous, ?_⟩, fun f' h => ?_⟩
  · constructor <;> exact funext fun i => congrArg f (e.symm_apply_apply _)
  · rw [← unique (f'.comp e.toMonoidHom) ⟨h.1.comp_continuous e.continuous, h.2⟩]
    exact MonoidHom.ext fun x => congrArg f' (e.apply_symm_apply x).symm

noncomputable def equivOfBijective (f : P →ₜ* P') (hf : Bijective f) : P ≃ₜ* P' :=
  ⟨.ofBijective f hf, map_continuous f,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := .ofBijective f hf) (map_continuous f)⟩

theorem isProPresentation_of_dense (hP : IsProSurfaceGroup p g P) {a b : Fin g → P}
    (h : surfaceWord a b ![] = 1) (dense : Dense (generated a b : Set P)) : IsProPresentation p a b := by
  obtain ⟨a', b', h'⟩ := hP.exists_presentation
  obtain ⟨f, rfl, rfl⟩ := h'.exists_lift hP.1 h
  have hf : Surjective f := fun x => closure_minimal
    ((generated_le (K := f.toMonoidHom.range)).2 fun i => ⟨⟨_, rfl⟩, _, rfl⟩)
    (isCompact_range (map_continuous f)).isClosed (dense x)
  exact isProPresentation_comp h' (equivOfBijective f ⟨hP.injective_of_surjective hP f hf, hf⟩)

theorem isProPGroup_of_injective (hP : IsProPGroup p P) (f : P' →ₜ* P) (hf : Injective f) :
    IsProPGroup p P' := fun N => QuotientGroup.forall_mk.2 fun x => by
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((map_continuous f).isClosedMap _ N.isOpen.isClosed_compl).isOpen_compl
    fun ⟨y, hy, e⟩ => hy ((map_eq_one_iff f hf).1 e ▸ one_mem _)
  refine (hP M (f x)).imp fun k hk => (QuotientGroup.eq_one_iff _).2 (not_not.1 fun h => ?_)
  exact hM ((QuotientGroup.eq_one_iff _).1 hk) ⟨_, h, map_pow f x _⟩

variable (p) in
def sheets {α : Type} (x : ℕ → Fin n → α) (m : Fin (p * n)) : α := x m.divNat m.modNat

theorem sheets_mkDivMod {α : Type} (x : ℕ → Fin n → α) (j : Fin p) (i : Fin n) :
    sheets p x (j.mkDivMod i) = x j i := by
  simp only [sheets, Fin.divNat_mkDivMod, Fin.modNat_mkDivMod]

theorem exists_sheets (a : Fin (p * n + 1) → G) : ∃ t x, Fin.cons t (sheets p x) = a := by
  refine ⟨a 0, fun j i => if h : j < p then a (Fin.mkDivMod ⟨j, h⟩ i).succ else 1,
    funext (Fin.cases rfl fun m => ?_)⟩
  simp only [Fin.cons_succ, sheets, m.divNat.2, dite_true, Fin.eta, Fin.divNat_mkDivMod_modNat]

def sheetWord (x y : ℕ → Fin n → G) (m : ℕ) : G :=
  (List.ofFn fun j : Fin m => surfaceWord (x j) (y j) ![]).prod

@[simp] theorem sheetWord_zero (x y : ℕ → Fin n → G) : sheetWord x y 0 = 1 := by simp [sheetWord]

theorem sheetWord_succ (x y : ℕ → Fin n → G) (m : ℕ) :
    sheetWord x y (m + 1) = sheetWord x y m * surfaceWord (x m) (y m) ![] := by
  rw [sheetWord, List.ofFn_succ', List.prod_concat]
  rfl

theorem surfaceWord_sheets (x y : ℕ → Fin n → G) :
    surfaceWord (sheets p x) (sheets p y) ![] = sheetWord x y p := by
  have (z : ℕ → Fin n → G) (j : Fin p) (i : Fin n) (h) : sheets p z ⟨j * n + i, h⟩ = z j i :=
    (congrArg _ (Fin.ext (by simp [mul_comm]))).trans (sheets_mkDivMod z j i)
  simp [surfaceWord, sheetWord, List.ofFn_mul, List.prod_flatten, comp_def, this]

def conjugates (t : G) (a : Fin n → G) (j : ℕ) : Fin n → G := MulAut.conj (t ^ j) ∘ a

theorem sheetWord_conjugates {t s : G} {a b : Fin n → G} (h : ⁅t, s⁆ * surfaceWord a b ![] = 1) (m : ℕ) :
    sheetWord (conjugates t a) (conjugates t b) m = ⁅t ^ m, s⁆⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : t ^ m * _ * (t ^ m)⁻¹ = surfaceWord (conjugates t a m) (conjugates t b m) ![] :=
      map_surfaceWord (MulAut.conj (t ^ m)).toMonoidHom a b
    rw [sheetWord_succ, ih, ← this, eq_inv_of_mul_eq_one_right h]
    group

variable [Fact p.Prime]

theorem exists_mul_zpow_mem {t s x : G} {a b : Fin n → G} (h : ⁅t, s⁆ * surfaceWord a b ![] = 1)
    {K : Subgroup G} (ht : t ^ p ∈ K) (hs : s ∈ K)
    (hab : ∀ j < p, ∀ i, conjugates t a j i ∈ K ∧ conjugates t b j i ∈ K)
    (hx : x ∈ generated (Fin.cons t a) (Fin.cons s b)) : ∃ d : ℤ, x * t ^ d ∈ K := by
  let L : Subgroup G :=
    { carrier := {x | ∃ d : ℤ, ∀ k : ℤ, t ^ k * x * t ^ (d - k) ∈ K}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d + e, fun k => by
        convert mul_mem (hd k) (he (k - d)) using 1; group⟩
      inv_mem' := fun ⟨d, hd⟩ => ⟨-d, fun k => by convert inv_mem (hd (k + d)) using 1; group⟩ }
  have mem (y : G) (hy : ∀ j < p, t ^ j * y * (t ^ j)⁻¹ ∈ K) : y ∈ L := by
    refine ⟨0, (Int.divModEquiv p).symm.surjective.forall.2 fun ⟨q, j⟩ => ?_⟩
    convert mul_mem (mul_mem (zpow_mem ht q) (hy j j.2)) (zpow_mem ht (-q)) using 1
    simp only [Int.divModEquiv_symm_apply]
    group
  have hs' : s ∈ L := mem s fun j hj => by
    have : sheetWord (conjugates t a) (conjugates t b) j ∈ K :=
      list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => surfaceWord_mem (hab i (i.2.trans hj)))
    rw [sheetWord_conjugates h, inv_mem_iff] at this
    exact (K.mul_mem_cancel_right (inv_mem hs)).1 this
  have ht' : t ∈ L := ⟨-1, fun k => by convert K.one_mem using 1; group⟩
  obtain ⟨d, hd⟩ := generated_cons_le.2 ⟨⟨ht', hs'⟩, generated_le.2 fun i =>
    ⟨mem _ fun j hj => (hab j hj i).1, mem _ fun j hj => (hab j hj i).2⟩⟩ hx
  exact ⟨d, by simpa using hd 0⟩

theorem exists_pow_eq {z : Multiplicative (ZMod p)} (hz : z ≠ 1) (w) : ∃ k : ℕ, z ^ k = w :=
  mem_powers_of_prime_card (G := Multiplicative (ZMod p)) (Nat.card_zmod p) hz

theorem exists_handle (χ : G →* Multiplicative (ZMod p)) (a b : G) : ∃ t s, ⁅t, s⁆ = ⁅a, b⁆ ∧
    χ s = 1 ∧ ∀ K : Subgroup G, t ∈ K ∧ s ∈ K → a ∈ K ∧ b ∈ K := by
  by_cases ha : χ a = 1
  · exact ⟨a * b, a⁻¹, by group, by simpa, fun K h => ⟨inv_mem_iff.1 h.2, by simpa using mul_mem h.2 h.1⟩⟩
  · obtain ⟨k, hk⟩ := exists_pow_eq ha (χ b)⁻¹
    exact ⟨a, b * a ^ k, by group, by simp [hk],
      fun K h => ⟨h.1, (K.mul_mem_cancel_right (pow_mem h.1 k)).1 h.2⟩⟩

theorem exists_two_handles (χ : G →* Multiplicative (ZMod p)) (a c : G) {b d : G} (hb : χ b = 1)
    (hd : χ d = 1) : ∃ t s u v, ⁅t, s⁆ * ⁅u, v⁆ = ⁅a, b⁆ * ⁅c, d⁆ ∧ (χ u = 1 ∧ χ v = 1) ∧
      ∀ K : Subgroup G, t ∈ K ∧ s ∈ K → u ∈ K ∧ v ∈ K → (a ∈ K ∧ b ∈ K) ∧ c ∈ K ∧ d ∈ K := by
  by_cases ha : χ a = 1
  ·
    refine ⟨c, d, ⁅d, c⁆ * a * ⁅d, c⁆⁻¹, ⁅d, c⁆ * b * ⁅d, c⁆⁻¹, by group,
      by simp [-commutatorElement_inv, ha, hb], fun K h h' => ⟨?_, h⟩⟩
    have : ⁅d, c⁆ ∈ K := mul_mem (mul_mem (mul_mem h.2 h.1) (inv_mem h.2)) (inv_mem h.1)
    simpa only [K.mul_mem_cancel_right (inv_mem this), K.mul_mem_cancel_left this] using h'
  obtain ⟨e, he⟩ : ∃ e, e = b * a⁻¹ * b⁻¹ * c * d * c⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := exists_pow_eq (z := χ e) (by simpa [he, hb, hd]) (χ c)⁻¹
  have fixed : e ^ k * b * a⁻¹ * (e ^ k * b)⁻¹ * (e ^ k * c) * d * (e ^ k * c)⁻¹ = e :=
    calc _ = e ^ k * (b * a⁻¹ * b⁻¹ * c * d * c⁻¹) * (e ^ k)⁻¹ := by group
      _ = e := by rw [← he]; group
  refine ⟨a, e ^ k * b, e ^ k * c, d, ?_, by simp [hk, hd], fun K h h' => ?_⟩
  · simpa only [commutatorElement_def, mul_assoc] using congrArg (a * · * d⁻¹) (fixed.trans he)
  have := mul_mem (mul_mem (mul_mem (mul_mem (mul_mem h.2 (inv_mem h.1)) (inv_mem h.2)) h'.1) h'.2)
    (inv_mem h'.1)
  rw [fixed] at this
  simpa only [K.mul_mem_cancel_left (pow_mem this k)] using And.intro h h'

theorem exists_adapted (χ : G →* Multiplicative (ZMod p)) (t s : G) (a b : Fin n → G) :
    ∃ (t' s' : G) (a' b' : Fin n → G), ⁅t', s'⁆ * surfaceWord a' b' ![] = ⁅t, s⁆ * surfaceWord a b ![] ∧
      χ s' = 1 ∧ generated a' b' ≤ χ.ker ∧ ∀ K : Subgroup G,
        (t' ∈ K ∧ s' ∈ K) ∧ generated a' b' ≤ K → (t ∈ K ∧ s ∈ K) ∧ generated a b ≤ K := by
  induction n generalizing t s with
  | zero =>
    obtain ⟨t', s', e, hs, h⟩ := exists_handle χ t s
    exact ⟨t', s', a, b, by rw [e], hs, generated_le.2 finZeroElim, fun K => .imp_left (h K)⟩
  | succ n ih =>
    induction a using Fin.consCases with | _ c a
    induction b using Fin.consCases with | _ d b
    obtain ⟨c', d', a', b', e₀, hd, hab, h₀⟩ := ih c d a b
    obtain ⟨t₁, s₁, e₁, hs₁, h₁⟩ := exists_handle χ t s
    obtain ⟨t₂, s₂, u, v, e₂, huv, h₂⟩ := exists_two_handles χ t₁ c' hs₁ hd
    obtain ⟨t₃, s₃, e₃, hs₃, h₃⟩ := exists_handle χ t₂ s₂
    refine ⟨t₃, s₃, Fin.cons u a', Fin.cons v b', ?_, hs₃, generated_cons_le.2 ⟨huv, hab⟩, fun K h => ?_⟩
    · rw [surfaceWord_cons, surfaceWord_cons, e₃, ← mul_assoc, e₂, e₁, mul_assoc, e₀]
    rw [generated_cons_le] at h ⊢
    exact (h₂ K (h₃ K h.1) h.2.1).imp (h₁ K) fun h' => h₀ K ⟨h', h.2.2⟩

variable (p) in
def base : (ℕ → Q) →* Q ≀ᵣ Multiplicative (ZMod p) :=
  .mk' (fun f => ⟨fun j => f j.toAdd.val, 1⟩) fun _ _ => by ext <;> simp

variable (p) in
def shift (T : Q) : Q ≀ᵣ Multiplicative (ZMod p) :=
  ⟨fun j => if j.toAdd.val + 1 = p then T else 1, (ofAdd 1)⁻¹⟩

theorem shift_conj_base {T : Q} {f : ℕ → Q} (h : T * f 0 * T⁻¹ = f p) :
    shift p T * base p f * (shift p T)⁻¹ = base p fun j => f (j + 1) := by
  refine RegularWreathProduct.ext (funext fun j => ?_) (by simp [base])
  have : (1 + j.toAdd).val = (j.toAdd.val + 1) % p := by rw [add_comm, ZMod.val_add, ZMod.val_one]
  by_cases hj : j.toAdd.val + 1 = p
  · simp [shift, base, this, hj, h]
  · simp [shift, base, this, hj, Nat.mod_eq_of_lt (lt_of_le_of_ne j.toAdd.val_lt hj)]

theorem right_shift_pow (T : Q) (j : ℕ) : (shift p T ^ j).right = (ofAdd (j : ZMod p))⁻¹ :=
  (map_pow RegularWreathProduct.rightHom _ j).trans (by simp [shift, ← ofAdd_nsmul])

theorem left_shift_pow (T : Q) {j : ℕ} (hj : j ≤ p) : (shift p T ^ j).left 1 = if j = p then T else 1 := by
  induction j with
  | zero => simp [NeZero.ne']
  | succ j ih =>
    rw [pow_succ, RegularWreathProduct.mul_left, Pi.mul_apply, ih (by lia), ite_eq_right (by lia),
      right_shift_pow]
    simp [shift, Nat.mod_eq_of_lt hj]

theorem exists_hom_ker [TopologicalSpace G] {t s : G} {a b : Fin n → G}
    (h : IsProPresentation p (Fin.cons t a) (Fin.cons s b)) {χ : G →* Multiplicative (ZMod p)}
    (hχ : IsLocallyConstant χ) (ht : χ t ≠ 1) (hs : χ s = 1) (hab : ∀ i, χ (a i) = 1 ∧ χ (b i) = 1)
    [Finite Q] (hQ : IsPGroup p Q) {T S : Q} {x y : ℕ → Fin n → Q} (rel : ⁅T, S⁆ * sheetWord x y p = 1) :
    ∃ f : G → Q, IsLocallyConstant f ∧ (∀ u ∈ χ.ker, ∀ v, f (u * v) = f u * f v) ∧ f (t ^ p) = T ∧
      f s = S ∧ ∀ j < p, ∀ i, f (conjugates t a j i) = x j i ∧ f (conjugates t b j i) = y j i := by
  have hW : IsPGroup p (Q ≀ᵣ Multiplicative (ZMod p)) := by
    obtain ⟨k, hk⟩ := hQ.exists_card_eq
    exact .of_card (n := k * p + 1) (by simp [RegularWreathProduct.card, hk, pow_succ, pow_mul])
  obtain ⟨F, ⟨hF, ha, hb⟩, -⟩ := h.existsUnique _ (Fin.cons (shift p T) (base p ∘ swap x))
      (Fin.cons (base p fun j => (sheetWord x y j)⁻¹ * S) (base p ∘ swap y)) hW <| by
    rw [surfaceWord_cons, ← map_surfaceWord, commutatorElement_def, shift_conj_base, ← map_inv, ← map_mul,
      ← map_mul, ← map_one (base p)]
    · refine congrArg _ (funext fun j => ?_)
      have : surfaceWord (swap x) (swap y) ![] j = surfaceWord (x j) (y j) ![] :=
        map_surfaceWord (Pi.evalMonoidHom _ j) (swap x) (swap y)
      simp [this, sheetWord_succ, mul_assoc]
    · rw [eq_inv_of_mul_eq_one_right rel, sheetWord_zero]
      group
  simp only [funext_iff, Fin.forall_fin_succ, comp_apply, Fin.cons_zero, Fin.cons_succ] at ha hb
  obtain ⟨k, hk⟩ := exists_pow_eq ht (ofAdd 1)⁻¹
  have right : ∀ u, (F u).right = χ u ^ k := DFunLike.congr_fun <|
    h.hom_ext (f := RegularWreathProduct.rightHom.comp F) (f' := χ ^ k) isPGroup_zmod
      (hF.comp RegularWreathProduct.right) (hχ.comp (· ^ k))
      (by simp [funext_iff, Fin.forall_fin_succ, ha, hk, hab, shift, base])
      (by simp [funext_iff, Fin.forall_fin_succ, hb, hs, hab, base])
  refine ⟨fun u => (F u).left 1, hF.comp (·.left 1), fun u (hu : χ u = 1) v => by simp [right, hu],
    by simp [ha, left_shift_pow], by simp [hb, base], fun j hj i => ?_⟩
  simp only [conjugates, comp_apply, MulAut.conj_apply]
  simp [ha, hb, base, right_shift_pow, left_shift_pow T hj.le, hj.ne, Nat.mod_eq_of_lt hj, swap]

theorem exists_presentation_ker_of_adapted (hP : IsProPGroup p P) {t s : P} {a b : Fin n → P}
    (h : IsProPresentation p (Fin.cons t a) (Fin.cons s b)) {χ : P →* Multiplicative (ZMod p)}
    (hχ : IsLocallyConstant χ) (ht : χ t ≠ 1) (hs : χ s = 1) (hab : ∀ i, χ (a i) = 1 ∧ χ (b i) = 1) :
    ∃ A B : Fin (p * n + 1) → χ.ker, IsProPresentation p A B := by
  have rel := (surfaceWord_cons ..).symm.trans h.1
  have htp : χ t ^ p = 1 := by ext; simp
  let A : Fin (p * n + 1) → χ.ker := Fin.cons ⟨t ^ p, by simpa⟩ <|
    sheets p fun j i => ⟨conjugates t a j i, χ.normal_ker.conj_mem _ (hab i).1 _⟩
  let B : Fin (p * n + 1) → χ.ker := Fin.cons ⟨s, hs⟩ <|
    sheets p fun j i => ⟨conjugates t b j i, χ.normal_ker.conj_mem _ (hab i).2 _⟩
  have dense : Dense (generated A B : Set χ.ker) := by
    refine ((h.dense hP).preimage (hχ.isOpen_fiber 1).isOpenMap_subtype_val).mono fun (x : χ.ker) hx => ?_
    obtain ⟨⟨hT, hS⟩, hAB⟩ := generated_cons_le.1 (le_refl (generated A B))
    let K := (generated A B).map χ.ker.subtype
    have mem {y : χ.ker} : y.1 ∈ K ↔ y ∈ generated A B := Subgroup.mem_map_iff_mem χ.ker.subtype_injective
    obtain ⟨d, hd⟩ := exists_mul_zpow_mem rel (mem.2 hT) (mem.2 hS) (fun j hj i => by
      simpa only [sheets_mkDivMod, ← mem] using generated_le.1 hAB (Fin.mkDivMod ⟨j, hj⟩ i)) hx
    have : χ t ^ d = 1 := by simpa [χ.mem_ker.1 x.2] using Subgroup.map_subtype_le _ hd
    rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_eq_prime htp ht] at this
    obtain ⟨d, rfl⟩ := this
    rw [zpow_mul, zpow_natCast] at hd
    exact mem.1 ((K.mul_mem_cancel_right (zpow_mem (mem.2 hT) d)).1 hd)
  refine ⟨A, B, χ.ker.subtype_injective ?_, fun Q _ _ A' B' hQ rel' => existsUnique_of_exists_of_unique ?_
    fun f f' hf hf' => eq_of_eqOn_generators dense hf.1 hf'.1 (by simp [Set.eqOn_range, hf, hf'])⟩
  · rw [map_surfaceWord, surfaceWord_succ]
    exact mul_eq_one_iff_eq_inv'.2 ((surfaceWord_sheets ..).trans (sheetWord_conjugates rel p))
  obtain ⟨T, x, rfl⟩ := exists_sheets A'
  obtain ⟨S, y, rfl⟩ := exists_sheets B'
  rw [surfaceWord_cons, surfaceWord_sheets] at rel'
  obtain ⟨f, hf, mul, hT, hS, hxy⟩ := exists_hom_ker h hχ ht hs hab hQ rel'
  exact ⟨.mk' (f ·) fun u v => mul u u.2 v, hf.comp_continuous continuous_subtype_val,
    funext (Fin.cases hT fun m => (hxy _ m.divNat.2 _).1),
    funext (Fin.cases hS fun m => (hxy _ m.divNat.2 _).2)⟩

theorem exists_presentation_ker (hP : IsProSurfaceGroup p (n + 1) P) {χ : P →* Multiplicative (ZMod p)}
    (hχ : IsLocallyConstant χ) (onto : Surjective χ) :
    ∃ A B : Fin (p * n + 1) → χ.ker, IsProPresentation p A B := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  induction a using Fin.consCases with | _ t a
  induction b using Fin.consCases with | _ s b
  obtain ⟨t', s', a', b', rel, hs, hab, le⟩ := exists_adapted χ t s a b
  simp only [← generated_cons_le, ← surfaceWord_cons] at le rel
  have dense := (h.dense hP.1).mono (le _ le_rfl)
  refine exists_presentation_ker_of_adapted hP.1 (isProPresentation_of_dense hP (rel.trans h.1) dense) hχ
    (fun ht => ?_) hs (generated_le.1 hab)
  obtain ⟨x, hx⟩ := onto (ofAdd 1)
  have : χ x = 1 := closure_minimal (generated_cons_le.2 ⟨⟨ht, hs⟩, hab⟩) (hχ.isClosed_fiber 1) (dense x)
  simp [hx] at this

end Schreier

variable [Fact p.Prime]

theorem exists_character_of_ne_top (hP : IsProPGroup p P) {N : Subgroup P} (hN : IsOpen (N : Set P))
    (ne : N ≠ ⊤) : ∃ χ : P →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ Surjective χ ∧ N ≤ χ.ker := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  let π := QuotientGroup.mk' M.toSubgroup
  have hπ : Surjective π := QuotientGroup.mk_surjective
  obtain ⟨k, hk⟩ := ((hP M).to_subgroup (N.map π)).exists_card_eq
  obtain ⟨_ | j, hj⟩ := (hP M).index (N.map π)
  · exact (ne (N.index_eq_one.1 ((N.index_map_eq hπ ((QuotientGroup.ker_mk' _).trans_le hM)).symm.trans hj))).elim
  have card : Nat.card (P ⧸ M.toSubgroup) = p ^ (k + j + 1) := by
    rw [← (N.map π).card_mul_index, hk, hj, ← pow_add, add_assoc]
  obtain ⟨K, hK, le⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := k + j) ⟨p, card⟩ _ hk le_self_add
  have index : K.index = p := by simpa [hK, card, pow_succ, hp.ne_zero] using K.card_mul_index
  have : K.Normal := K.normal_of_index_eq_minFac_card (by rw [index, card, hp.pow_minFac (by lia)])
  let e : _ ⧸ K ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq index (Nat.card_zmod p)
  let χ := e.toMonoidHom.comp (QuotientGroup.mk' K)
  exact ⟨χ.comp π, (isLocallyConstant_mk M).comp χ, (e.surjective.comp QuotientGroup.mk_surjective).comp hπ,
    fun x hx => e.map_eq_one_iff.2 ((QuotientGroup.eq_one_iff _).2 (le ⟨x, hx, rfl⟩))⟩

open Schreier in
theorem isProSurfaceGroup_of_isOpen_range (hP : IsProSurfaceGroup p (n + 1) P) (f : P' →ₜ* P)
    (hf : Injective f) (isOpen : IsOpen (f.range : Set P)) : IsProSurfaceGroup p (f.range.index * n + 1) P' := by
  induction hd : f.range.index using Nat.strong_induction_on generalizing P n with | _ d ih
  subst hd
  by_cases top : f.range = ⊤
  · obtain ⟨a, b, h⟩ := hP.exists_presentation
    have h' := isProPresentation_comp h (equivOfBijective f ⟨hf, MonoidHom.range_eq_top.1 top⟩).symm
    rw [top, Subgroup.index_top, one_mul]
    exact ⟨isProPGroup_of_injective hP.1 f hf, _, _, h'.1, h'.2⟩
  obtain ⟨χ, hχ, onto, le⟩ := exists_character_of_ne_top hP.1 isOpen top
  obtain ⟨A, B, h⟩ := exists_presentation_ker hP hχ onto
  let K := ProfiniteGrp.ofClosedSubgroup ⟨χ.ker, hχ.isClosed_fiber 1⟩
  have hK : IsProSurfaceGroup p (p * n + 1) K :=
    ⟨isProPGroup_of_injective hP.1 ⟨χ.ker.subtype, continuous_subtype_val⟩ Subtype.val_injective, A, B, h.1, h.2⟩
  let f' : P' →ₜ* K := ⟨f.codRestrict χ.ker fun x => le ⟨x, rfl⟩, (map_continuous f).subtype_mk _⟩
  have range : f'.range = f.range.subgroupOf χ.ker := (f.subgroupOf_range_eq_of_le le).symm
  have index : f'.range.index * p = f.range.index := by
    rw [← Subgroup.relIndex_mul_index le, Subgroup.index_ker, MonoidHom.range_eq_top.2 onto, Subgroup.card_top]
    exact congrArg₂ (·.index * ·) range (Nat.card_zmod p).symm
  have isOpen' : IsOpen (f'.range : Set K) := range ▸ isOpen.preimage continuous_subtype_val
  have := f'.range.quotient_finite_of_isOpen isOpen'
  rw [← index] at ih ⊢
  rw [mul_assoc]
  exact ih _ (lt_mul_right Nat.card_pos (Fact.out : p.Prime).one_lt) hK f' (.of_comp (f := Subtype.val) hf)
    isOpen' rfl

theorem isProSurfaceGroup_openSubgroup (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (N : OpenSubgroup P) :
    IsProSurfaceGroup p (N.index * (g - 1) + 1) (.ofClosedSubgroup ⟨N.toSubgroup, N.isClosed⟩) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  let f : ProfiniteGrp.ofClosedSubgroup ⟨N.toSubgroup, N.isClosed⟩ →ₜ* P := ⟨N.subtype, continuous_subtype_val⟩
  have range : f.range = N := N.range_subtype
  have := isProSurfaceGroup_of_isOpen_range hP f Subtype.val_injective (by rw [range]; exact N.isOpen)
  rwa [range] at this

theorem exists_homology_openSubgroup (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (N : OpenSubgroup P) (r : ℕ) :
    ∃ f : N.toSubgroup →* Multiplicative (Fin (2 * (N.index * (g - 1) + 1)) → ZMod (p ^ r)),
      IsLocallyConstant f ∧ Surjective f :=
  (isProSurfaceGroup_openSubgroup hg hP N).exists_homology r

theorem exists_lift_of_surjective (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (N : OpenSubgroup P)
    {A : Type} [CommGroup A] [Finite A] (hA : IsPGroup p A) {π : A →* Q} (hπ : Surjective π)
    {χ : N.toSubgroup →* Q} (hχ : IsLocallyConstant χ) :
    ∃ ψ : N.toSubgroup →* A, IsLocallyConstant ψ ∧ π.comp ψ = χ := by
  have := Finite.of_surjective π hπ
  obtain ⟨a, b, h⟩ : ∃ a b : Fin _ → N.toSubgroup, IsProPresentation p a b :=
    (isProSurfaceGroup_openSubgroup hg hP N).exists_presentation
  obtain ⟨a', ha⟩ := hπ.comp_left (χ ∘ a)
  obtain ⟨b', hb⟩ := hπ.comp_left (χ ∘ b)
  obtain ⟨ψ, ⟨hψ, rfl, rfl⟩, -⟩ := h.existsUnique A a' b' hA (by simp [surfaceWord])
  exact ⟨ψ, hψ, h.hom_ext (hA.of_surjective π hπ) (hψ.comp π) hχ ha hb⟩

theorem exists_lift_character (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (N : OpenSubgroup P) {m r : ℕ}
    (hm : m ∣ p ^ r) {χ : N.toSubgroup →* Multiplicative (ZMod m)} (hχ : IsLocallyConstant χ) :
    ∃ ψ : N.toSubgroup →* Multiplicative (ZMod (p ^ r)), IsLocallyConstant ψ ∧
      ∀ γ, ZMod.castHom hm (ZMod m) (ψ γ).toAdd = (χ γ).toAdd :=
  (exists_lift_of_surjective hg hP N (isPGroup_zmod_pow r)
    (π := (ZMod.castHom hm (ZMod m)).toAddMonoidHom.toMultiplicative) (ZMod.castHom_surjective hm) hχ).imp
    fun _ h => ⟨h.1, DFunLike.congr_fun h.2⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
