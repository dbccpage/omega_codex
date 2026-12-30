import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RankOneLaplace
open Equiv

abbrev HalfSet (h : ℕ) := {I : Finset (Fin (2 * h)) // I.card = h}

def twoBlockEquiv (h : ℕ) : Fin h ⊕ Fin h ≃ Fin (2 * h) := finSumFinEquiv.trans (finCongr (two_mul h).symm)

@[simp] lemma twoBlockEquiv_inl_val {h : ℕ} (k : Fin h) : ((twoBlockEquiv h (Sum.inl k) : Fin (2 * h)) : ℕ) = k := by
  simp [twoBlockEquiv]

@[simp] lemma twoBlockEquiv_inr_val {h : ℕ} (k : Fin h) : ((twoBlockEquiv h (Sum.inr k) : Fin (2 * h)) : ℕ) = h + k := by
  simp [twoBlockEquiv]; omega

lemma lapSum_injective {h : ℕ} (I : HalfSet h) :
    Function.Injective (Sum.elim (I.1.orderEmbOfFin I.2) (I.1ᶜ.orderEmbOfFin (card_compl_half I))) := by
  rintro (x | x) (y | y) hxy
  · exact congrArg Sum.inl ((I.1.orderEmbOfFin I.2).injective hxy)
  · exfalso
    have h1 := I.1.orderEmbOfFin_mem I.2 x
    have h2 := I.1ᶜ.orderEmbOfFin_mem (card_compl_half I) y
    simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    rw [hxy] at h1
    exact (Finset.mem_compl.1 h2) h1
  · exfalso
    have h1 := I.1ᶜ.orderEmbOfFin_mem (card_compl_half I) x
    have h2 := I.1.orderEmbOfFin_mem I.2 y
    simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    rw [hxy] at h1
    exact (Finset.mem_compl.1 h1) h2
  · exact congrArg Sum.inr ((I.1ᶜ.orderEmbOfFin (card_compl_half I)).injective hxy)

def lapSumE {h : ℕ} (I : HalfSet h) : Fin h ⊕ Fin h ≃ Fin (2 * h) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨lapSum_injective I, by simp [Fintype.card_sum]; omega⟩)

@[simp] lemma lapSumE_inl {h : ℕ} (I : HalfSet h) (k : Fin h) : lapSumE I (Sum.inl k) = I.1.orderEmbOfFin I.2 k := rfl
@[simp] lemma lapSumE_inr {h : ℕ} (I : HalfSet h) (k : Fin h) :
    lapSumE I (Sum.inr k) = I.1ᶜ.orderEmbOfFin (card_compl_half I) k := rfl

def lapSigma {h : ℕ} (I : HalfSet h) : Perm (Fin (2 * h)) := (twoBlockEquiv h).symm.trans (lapSumE I)

lemma lapSigma_apply {h : ℕ} (I : HalfSet h) (x : Fin (2 * h)) : lapSigma I x = lapSumE I ((twoBlockEquiv h).symm x) := rfl

lemma swap_adj_strictMono {n k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) (a b : Fin n) (hab : (b : ℕ) = a + 1)
    (hnot : ∀ x y, f x = a → f y = b → False) : StrictMono (fun x => swap a b (f x)) := by
  intro x y hxy
  have hv : (f x : ℕ) < f y := hf hxy
  have n1 : ¬ ((f x : ℕ) = a ∧ (f y : ℕ) = b) := fun ⟨h1, h2⟩ => hnot x y (Fin.ext h1) (Fin.ext h2)
  have n2 : ¬ ((f y : ℕ) = a ∧ (f x : ℕ) = b) := fun ⟨h1, h2⟩ => hnot y x (Fin.ext h1) (Fin.ext h2)
  show swap a b (f x) < swap a b (f y)
  rw [Fin.lt_def, swap_apply_def, swap_apply_def]
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> omega

lemma lapSign_eq_one_of {h : ℕ} (I : HalfSet h) (hI : ∀ x : Fin (2 * h), x ∈ I.1 ↔ (x : ℕ) < h) :
    lapSumE I = twoBlockEquiv h := by
  have h1 : ∀ k, I.1.orderEmbOfFin I.2 k = twoBlockEquiv h (Sum.inl k) := by
    intro k
    refine (congrFun (Finset.orderEmbOfFin_unique I.2 (f := fun k => twoBlockEquiv h (Sum.inl k)) ?_ ?_) k).symm
    · intro x; rw [hI]; simp
    · intro x y hxy; rw [Fin.lt_def]; simpa using hxy
  have h2 : ∀ k, I.1ᶜ.orderEmbOfFin (card_compl_half I) k = twoBlockEquiv h (Sum.inr k) := by
    intro k
    refine (congrFun (Finset.orderEmbOfFin_unique (card_compl_half I) (f := fun k => twoBlockEquiv h (Sum.inr k)) ?_ ?_) k).symm
    · intro x; rw [Finset.mem_compl, hI]; simp
    · intro x y hxy; rw [Fin.lt_def]; simpa using hxy
  ext x
  rcases x with k | k
  · simp [h1]
  · simp [h2]

theorem lapSigma_sign {h : ℕ} (I : HalfSet h) : ((Perm.sign (lapSigma I) : ℤˣ) : ℤ) = lapSign I.1 := by
  suffices H : ∀ s (I : HalfSet h), ∑ i ∈ I.1, (i : ℕ) = s → ((Perm.sign (lapSigma I) : ℤˣ) : ℤ) = lapSign I.1 from
    H _ I rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro I hs
  by_cases hd : ∃ i ∈ I.1, ∃ a : Fin (2 * h), (i : ℕ) = a + 1 ∧ a ∉ I.1
  · obtain ⟨i, hi, a, hia, ha⟩ := hd
    have hai : a ≠ i := fun e => by rw [e] at hia; omega
    let I' : HalfSet h := ⟨I.1.map (swap a i).toEmbedding, by rw [Finset.card_map, I.2]⟩
    have hsum : ∑ x ∈ I'.1, (x : ℕ) + 1 = ∑ x ∈ I.1, (x : ℕ) := by
      simp only [I', Finset.sum_map, Equiv.coe_toEmbedding]
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase I.1 _ hi]
      have : ∑ x ∈ I.1.erase i, ((swap a i x : Fin (2 * h)) : ℕ) = ∑ x ∈ I.1.erase i, (x : ℕ) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hxi : x ≠ i := Finset.ne_of_mem_erase hx
        have hxa : x ≠ a := fun e => ha (e ▸ Finset.mem_of_mem_erase hx)
        rw [swap_apply_of_ne_of_ne hxa hxi]
      rw [this, swap_apply_right]
      omega
    have hsig : lapSigma I' = swap a i * lapSigma I := by
      have e1 : ∀ k, I'.1.orderEmbOfFin I'.2 k = swap a i (I.1.orderEmbOfFin I.2 k) := by
        intro k
        refine (congrFun (Finset.orderEmbOfFin_unique I'.2 (f := fun k => swap a i (I.1.orderEmbOfFin I.2 k)) ?_ ?_) k).symm
        · intro x; exact Finset.mem_map_of_mem _ (I.1.orderEmbOfFin_mem I.2 x)
        · refine swap_adj_strictMono _ (I.1.orderEmbOfFin I.2).strictMono a i hia (fun x y hx _ => ?_)
          exact ha (hx ▸ I.1.orderEmbOfFin_mem I.2 x)
      have e2 : ∀ k, I'.1ᶜ.orderEmbOfFin (card_compl_half I') k =
          swap a i (I.1ᶜ.orderEmbOfFin (card_compl_half I) k) := by
        intro k
        refine (congrFun (Finset.orderEmbOfFin_unique (card_compl_half I')
          (f := fun k => swap a i (I.1ᶜ.orderEmbOfFin (card_compl_half I) k)) ?_ ?_) k).symm
        · intro x
          have hx := I.1ᶜ.orderEmbOfFin_mem (card_compl_half I) x
          rw [Finset.mem_compl] at hx ⊢
          simp only [I', Finset.mem_map_equiv, symm_swap, swap_apply_self]
          exact hx
        · refine swap_adj_strictMono _ (I.1ᶜ.orderEmbOfFin (card_compl_half I)).strictMono a i hia (fun x y _ hy => ?_)
          have := I.1ᶜ.orderEmbOfFin_mem (card_compl_half I) y
          rw [hy, Finset.mem_compl] at this
          exact this hi
      ext x
      rw [Perm.mul_apply, lapSigma_apply, lapSigma_apply]
      rcases (twoBlockEquiv h).symm x with k | k
      · simp [e1]
      · simp [e2]
    have hIH := ih (∑ x ∈ I'.1, (x : ℕ)) (by omega) I' rfl
    have h1 : ((Perm.sign (lapSigma I') : ℤˣ) : ℤ) = -((Perm.sign (lapSigma I) : ℤˣ) : ℤ) := by
      rw [hsig, Perm.sign_mul, Perm.sign_swap hai]; simp
    have h2 : lapSign I'.1 = - lapSign I.1 := by
      simp only [lapSign]
      rw [← hsum, show ∑ x ∈ I'.1, (x : ℕ) + 1 + ∑ k ∈ Finset.range h, k =
        (∑ x ∈ I'.1, (x : ℕ) + ∑ k ∈ Finset.range h, k) + 1 by omega, pow_succ]
      ring
    rw [hIH, h2] at h1
    linarith
  · push Not at hd
    have down : ∀ d : ℕ, ∀ x ∈ I.1, ∀ y : Fin (2 * h), (y : ℕ) + d = x → y ∈ I.1 := by
      intro d
      induction d with
      | zero => intro x hx y hy; rwa [show y = x from Fin.ext (by omega)]
      | succ d ihd =>
        intro x hx y hy
        exact ihd ⟨(x : ℕ) - 1, by omega⟩ (hd x hx ⟨(x : ℕ) - 1, by omega⟩ (by simp; omega)) y (by simp; omega)
    have hI : ∀ x : Fin (2 * h), x ∈ I.1 ↔ (x : ℕ) < h := by
      intro x
      constructor
      · intro hx
        have hsub : Finset.Iic x ⊆ I.1 := fun y hy => down ((x : ℕ) - y) x hx y (by
          have := Finset.mem_Iic.1 hy; rw [Fin.le_iff_val_le_val] at this; omega)
        have := Finset.card_le_card hsub
        rw [Fin.card_Iic, I.2] at this
        omega
      · intro hx
        by_contra hxI
        have hsub : I.1 ⊆ Finset.Iio x := fun y hy => by
          rw [Finset.mem_Iio, Fin.lt_def]
          by_contra hyx
          exact hxI (down ((y : ℕ) - x) y hy x (by omega))
        have := Finset.card_le_card hsub
        rw [Fin.card_Iio, I.2] at this
        omega
    have hE := lapSign_eq_one_of I hI
    have hsig : lapSigma I = 1 := by
      ext x; simp [lapSigma_apply, hE]
    have hsumI : ∑ i ∈ I.1, (i : ℕ) = ∑ k ∈ Finset.range h, k := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ I.1 I.2]
      rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have := congrArg (fun e => ((e (Sum.inl k) : Fin (2 * h)) : ℕ)) hE
      simpa using this
    rw [hsig, lapSign, hsumI, ← two_mul, pow_mul]
    simp

section Alt
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {h : ℕ}

lemma exists_perm_of_range {X : Type} {k : ℕ} (u w : Fin k → X) (hu : Function.Injective u)
    (huw : ∀ a, u a ∈ Set.range w) : ∃ π : Perm (Fin k), ∀ a, w (π a) = u a := by
  choose f hf using huw
  have hinj : Function.Injective f := fun a b hab => hu (by rw [← hf a, ← hf b, hab])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun a => hf a⟩

def alternatingOfProdUnit (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) : M [⋀^Fin h]→ₗ[A] A := L.domDomCongr (Equiv.prodPUnit (Fin h))

lemma lapL'_apply (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) (w : Fin h → M) : alternatingOfProdUnit L w = L (fun i => w i.1) := rfl

def lapBlock (L' : M [⋀^Fin h]→ₗ[A] A) : MultilinearMap A (fun _ : Fin h ⊕ Fin h => (Fin h → A) × M) A :=
  (LinearMap.mul' A A).compMultilinearMap
    ((Matrix.detRowAlternating.compLinearMap (LinearMap.fst A (Fin h → A) M)).toMultilinearMap.domCoprod
      (L'.compLinearMap (LinearMap.snd A (Fin h → A) M)).toMultilinearMap)

lemma lapBlock_apply (L' : M [⋀^Fin h]→ₗ[A] A) (w : Fin h ⊕ Fin h → (Fin h → A) × M) :
    lapBlock L' w = (Matrix.of fun k => (w (Sum.inl k)).1).det * L' (fun k => (w (Sum.inr k)).2) := by
  simp [lapBlock, MultilinearMap.domCoprod_apply]
  rfl

lemma lapBlock_perm (L' : M [⋀^Fin h]→ₗ[A] A) (w : Fin h ⊕ Fin h → (Fin h → A) × M) (π1 π2 : Perm (Fin h)) :
    lapBlock L' (fun x => w (Perm.sumCongr π1 π2 x)) =
      (((Perm.sign π1 : ℤˣ) : ℤ) : A) * (((Perm.sign π2 : ℤˣ) : ℤ) : A) * lapBlock L' w := by
  rw [lapBlock_apply, lapBlock_apply]
  simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  have e1 : (Matrix.of fun k => (w (Sum.inl (π1 k))).1) = (Matrix.of fun k => (w (Sum.inl k)).1).submatrix π1 id := rfl
  have e2 : (fun k => (w (Sum.inr (π2 k))).2) = (fun k => (w (Sum.inr k)).2) ∘ π2 := rfl
  rw [e1, e2, Matrix.det_permute, AlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul]
  ring

def lapMulti (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) : MultilinearMap A (fun _ : Fin (2 * h) => (Fin h → A) × M) A :=
  ∑ I : HalfSet h, ((lapSign I.1 : ℤ) : A) • (lapBlock (alternatingOfProdUnit L)).domDomCongr (lapSumE I)

lemma lapMulti_apply (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) (r : Fin (2 * h) → (Fin h → A) × M) :
    lapMulti L r = ∑ I : HalfSet h, ((lapSign I.1 : ℤ) : A) * lapBlock (alternatingOfProdUnit L) (fun x => r (lapSumE I x)) := by
  simp [lapMulti, MultilinearMap.domDomCongr_apply]

lemma lapMulti_eq_zero (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) (r : Fin (2 * h) → (Fin h → A) × M) (i j : Fin (2 * h))
    (hij : r i = r j) (hne : i ≠ j) : lapMulti L r = 0 := by
  rw [lapMulti_apply]
  set τ := swap i j with hτ
  have hr : ∀ x, r (τ x) = r x := by
    intro x; rw [hτ, swap_apply_def]; split_ifs with h1 h2
    · rw [h1, hij]
    · rw [h2, hij]
    · rfl
  let g : HalfSet h → HalfSet h := fun I => ⟨I.1.map τ.toEmbedding, by rw [Finset.card_map, I.2]⟩
  have hgmem : ∀ (I : HalfSet h) x, x ∈ (g I).1 ↔ τ x ∈ I.1 := by
    intro I x; simp [g, Finset.mem_map_equiv, hτ]
  have hg : ∀ I, g (g I) = I := by
    intro I; apply Subtype.ext; ext x; rw [hgmem, hgmem, hτ, swap_apply_self]
  have pair : ∀ I : HalfSet h, ((lapSign I.1 : ℤ) : A) * lapBlock (alternatingOfProdUnit L) (fun x => r (lapSumE I x)) =
      -(((lapSign (g I).1 : ℤ) : A) * lapBlock (alternatingOfProdUnit L) (fun x => r (lapSumE (g I) x))) := by
    intro I
    obtain ⟨π1, hπ1⟩ : ∃ π : Perm (Fin h), ∀ k, (g I).1.orderEmbOfFin (g I).2 (π k) = τ (I.1.orderEmbOfFin I.2 k) := by
      refine exists_perm_of_range _ _ (τ.injective.comp (I.1.orderEmbOfFin I.2).injective) (fun k => ?_)
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe, hgmem, hτ, swap_apply_self]
      exact I.1.orderEmbOfFin_mem I.2 k
    obtain ⟨π2, hπ2⟩ : ∃ π : Perm (Fin h), ∀ k, (g I).1ᶜ.orderEmbOfFin (card_compl_half (g I)) (π k) =
        τ (I.1ᶜ.orderEmbOfFin (card_compl_half I) k) := by
      refine exists_perm_of_range _ _ (τ.injective.comp (I.1ᶜ.orderEmbOfFin (card_compl_half I)).injective) (fun k => ?_)
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_compl, hgmem, hτ, swap_apply_self]
      exact Finset.mem_compl.1 (I.1ᶜ.orderEmbOfFin_mem (card_compl_half I) k)
    have hκ : ∀ x, lapSumE (g I) (Perm.sumCongr π1 π2 x) = τ (lapSumE I x) := by
      rintro (k | k)
      · simp only [Perm.sumCongr_apply, Sum.map_inl, lapSumE_inl, hπ1]
      · simp only [Perm.sumCongr_apply, Sum.map_inr, lapSumE_inr, hπ2]
    have hT : lapBlock (alternatingOfProdUnit L) (fun x => r (lapSumE I x)) = (((Perm.sign π1 : ℤˣ) : ℤ) : A) *
        (((Perm.sign π2 : ℤˣ) : ℤ) : A) * lapBlock (alternatingOfProdUnit L) (fun x => r (lapSumE (g I) x)) := by
      rw [← lapBlock_perm]
      congr 1; funext x; rw [hκ, hr]
    have hs : lapSigma (g I) * (twoBlockEquiv h).permCongr (Perm.sumCongr π1 π2) = τ * lapSigma I := by
      ext x; simp only [Perm.mul_apply, lapSigma_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hκ]
    have key : (lapSign I.1 : ℤ) * ((Perm.sign π1 : ℤˣ) : ℤ) * ((Perm.sign π2 : ℤˣ) : ℤ) = -(lapSign (g I).1 : ℤ) := by
      have := congrArg (fun p => ((Perm.sign p : ℤˣ) : ℤ)) hs
      simp only [Perm.sign_mul, Perm.sign_permCongr, Perm.sign_sumCongr, hτ, Perm.sign_swap hne, Units.val_mul,
        Units.val_neg, Units.val_one] at this
      rw [← lapSigma_sign, ← lapSigma_sign]
      have u1 : ((Perm.sign π1 : ℤˣ) : ℤ) * ((Perm.sign π1 : ℤˣ) : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have u2 : ((Perm.sign π2 : ℤˣ) : ℤ) * ((Perm.sign π2 : ℤˣ) : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      linear_combination (((Perm.sign π1 : ℤˣ) : ℤ) * ((Perm.sign π2 : ℤˣ) : ℤ)) * this
        - ((Perm.sign (lapSigma (g I)) : ℤˣ) : ℤ) * u1
        - ((Perm.sign (lapSigma (g I)) : ℤˣ) : ℤ) * ((Perm.sign π1 : ℤˣ) : ℤ) * ((Perm.sign π1 : ℤˣ) : ℤ) * u2
    have keyA := congrArg (Int.cast : ℤ → A) key
    push_cast at keyA
    rw [hT]
    linear_combination (lapBlock (alternatingOfProdUnit L) (fun x => r (lapSumE (g I) x))) * keyA
  have fixz : ∀ I : HalfSet h, g I = I → lapBlock (alternatingOfProdUnit L) (fun x => r (lapSumE I x)) = 0 := by
    intro I hgI
    have hmem : ∀ x, τ x ∈ I.1 ↔ x ∈ I.1 := by
      intro x; rw [← hgmem, hgI]
    rw [lapBlock_apply]
    by_cases hi : i ∈ I.1
    · have hj : j ∈ I.1 := by have := (hmem i).2 hi; rwa [hτ, swap_apply_left] at this
      have ri : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hi
      have rj : j ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨k1, hk1⟩ := ri
      obtain ⟨k2, hk2⟩ := rj
      have hk : k1 ≠ k2 := fun e => hne (by rw [← hk1, ← hk2, e])
      have hz : (Matrix.of fun k => (r (lapSumE I (Sum.inl k))).1).det = 0 :=
        Matrix.det_zero_of_row_eq hk (by
          show (r (lapSumE I (Sum.inl k1))).1 = (r (lapSumE I (Sum.inl k2))).1
          rw [lapSumE_inl, lapSumE_inl, hk1, hk2, hij])
      rw [hz, zero_mul]
    · have hj : j ∉ I.1 := fun hj => hi (by have := (hmem j).2 hj; rwa [hτ, swap_apply_right] at this)
      have ri : i ∈ Set.range (I.1ᶜ.orderEmbOfFin (card_compl_half I)) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.2 hi
      have rj : j ∈ Set.range (I.1ᶜ.orderEmbOfFin (card_compl_half I)) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.2 hj
      obtain ⟨k1, hk1⟩ := ri
      obtain ⟨k2, hk2⟩ := rj
      have hk : k1 ≠ k2 := fun e => hne (by rw [← hk1, ← hk2, e])
      have hz : alternatingOfProdUnit L (fun k => (r (lapSumE I (Sum.inr k))).2) = 0 :=
        AlternatingMap.map_eq_zero_of_eq _ _ (by simp only [lapSumE_inr, hk1, hk2, hij]) hk
      rw [hz, mul_zero]
  refine Finset.sum_involution (fun I _ => g I) (fun I _ => by rw [pair I]; ring)
    (fun I _ hI hgI => hI (by rw [fixz I hgI, mul_zero])) (fun _ _ => Finset.mem_univ _) (fun I _ => hg I)

def lapAlt (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) : ((Fin h → A) × M) [⋀^Fin (2 * h)]→ₗ[A] A :=
  { lapMulti L with map_eq_zero_of_eq' := fun r i j hij hne => lapMulti_eq_zero L r i j hij hne }

lemma lapAlt_apply (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) (r : Fin (2 * h) → (Fin h → A) × M) :
    lapAlt L r = lapMulti L r := rfl

end Alt

lemma alt_change {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ} (F : N [⋀^Fin n]→ₗ[A] A)
    (w : Fin n → N) (P : Matrix (Fin n) (Fin n) A) : F (fun i => ∑ l, P i l • w l) = P.det * F w := by
  have H := AlternatingMap.eq_smul_basis_det (Pi.basisFun A (Fin n)) (F.compLinearMap (Fintype.linearCombination A w))
  have H2 := DFunLike.congr_fun H (fun i l => P i l)
  rw [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply,
    Pi.basisFun_det] at H2
  simp only [Fintype.linearCombination_apply, Pi.basisFun_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at H2
  rw [H2, smul_eq_mul, mul_comm]
  rfl

end ArtinAllFieldsProofs.RankOneLaplace
