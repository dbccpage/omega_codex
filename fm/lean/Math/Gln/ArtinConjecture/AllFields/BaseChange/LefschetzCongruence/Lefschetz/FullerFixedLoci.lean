import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FullerTensorInduction
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.SmithTheorem
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.PowerFormula
noncomputable section
namespace ArtinAllFields.Tr.CoversSameClass
open CategoryTheory Finset
open scoped TensorProduct

variable {A R : Type} [CommGroup A] [CommRing R] {χ ψ : A →* R}

section Tensor
variable {S T M : Type} [MulAction A S] [MulAction A T] [AddCommGroup M] [Module R M]

theorem multi_ext {r : ℕ} {f g : MultilinearMap R (fun _ : Fin r => TwistedCoefficientModule ψ S) M}
    (h : ∀ x : Fin r → S, f (TwistedCoefficientModule.of ψ ∘ x) = g (TwistedCoefficientModule.of ψ ∘ x)) : f = g := by
  induction r with
  | zero => ext x; convert h Fin.elim0
  | succ r ih =>
    rw [← f.uncurry_curryLeft, ← g.uncurry_curryLeft]
    congr 1
    exact TwistedCoefficientModule.hom_ext ψ fun s => ih fun x => by simpa [Fin.comp_cons] using h (Fin.cons s x)

theorem multi_lift {r : ℕ} (f : (Fin r → S) → M) (hf : ∀ (b : Fin r → A) x, f (b • x) = ψ (∏ i, b i) • f x) :
    ∃ g : MultilinearMap R (fun _ : Fin r => TwistedCoefficientModule ψ S) M, ∀ x, g (TwistedCoefficientModule.of ψ ∘ x) = f x := by
  induction r with
  | zero => exact ⟨.constOfIsEmpty _ _ (f Fin.elim0), fun x => congrArg f (Subsingleton.elim _ _)⟩
  | succ r ih =>
    have key : ∀ (a : A) (b : Fin r → A) (s : S) (x : Fin r → S), f (Fin.cons (a • s) (b • x)) = ψ (a * ∏ i, b i) • f (Fin.cons s x) :=
      fun a b s x => by rw [← Fin.prod_cons, ← hf]; congr 1; ext i; cases i using Fin.cases <;> simp
    choose g hg using fun s => ih (fun x => f (Fin.cons s x)) fun b x => by simpa using key 1 b s x
    refine ⟨LinearMap.uncurryLeft (TwistedCoefficientModule.lift ψ g fun a s => multi_ext fun x => by simpa [hg] using key a 1 s x), fun x => ?_⟩
    rw [LinearMap.uncurryLeft_apply, Function.comp_apply, TwistedCoefficientModule.lift_of]
    exact (hg _ (Fin.tail x)).trans (by rw [Fin.cons_self_tail])

theorem exists_tensor (hχ : Faithful χ) (hψ : Faithful ψ) {r q : ℕ} (hq : ∀ a, χ (a ^ q) = ψ a) (μ : (Fin r → S) → T)
    (hμ : ∀ (b : Fin r → A) x, μ (b • x) = (∏ i, b i) ^ q • μ x) (inj : ∀ (c : A) x x', c • μ x = μ x' → ∃ b : Fin r → A, x = b • x')
    (free : ∀ x, (∀ i (a : A), a • x i = x i → a = 1) → ∀ c : A, c • μ x = μ x → c = 1)
    (surj : ∀ t : T, (∀ a : A, a • t = t → a = 1) → ∃ (c : A) (x : _), c • μ x = t) :
    ∃ e : (⨂[R] _ : Fin r, TwistedCoefficientModule ψ S) ≃ₗ[R] TwistedCoefficientModule χ T, ∀ x, e (⨂ₜ[R] i, TwistedCoefficientModule.of ψ (x i)) = TwistedCoefficientModule.of χ (μ x) := by
  classical
  obtain ⟨g, hg⟩ := multi_lift (ψ := ψ) (fun x => TwistedCoefficientModule.of χ (μ x)) fun b x => by rw [hμ, TwistedCoefficientModule.of_smul, hq]
  let u : A × (Fin r → S) → T := fun z => z.1 • μ z.2
  let v : A × (Fin r → S) → ⨂[R] _ : Fin r, TwistedCoefficientModule ψ S := fun z => χ z.1 • ⨂ₜ[R] i, TwistedCoefficientModule.of ψ (z.2 i)
  have hv : v.FactorsThrough u := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ (h : c • μ x = c' • μ x')
    rw [← inv_smul_eq_iff, smul_smul] at h
    obtain ⟨b, rfl⟩ := inj _ _ _ h
    simp only [v, Pi.smul_apply', TwistedCoefficientModule.of_smul, MultilinearMap.map_smul_univ]
    by_cases hx : ∀ i (a : A), a • x' i = x' i → a = 1
    · rw [hμ, smul_smul, mul_assoc] at h
      rw [inv_mul_eq_one.1 (free _ hx _ h), map_mul, hq, map_prod, mul_smul]
    · push Not at hx
      obtain ⟨i, a, h, ha⟩ := hx
      simp [(PiTensorProduct.tprod R).map_coord_zero (m := fun i => TwistedCoefficientModule.of ψ (x' i)) i (hψ.of_eq_zero ha h)]
  let w := Function.extend u v 0
  have hw : ∀ (c : A) x, w (c • μ x) = χ c • ⨂ₜ[R] i, TwistedCoefficientModule.of ψ (x i) := fun c x => hv.extend_apply 0 (c, x)
  have hw' : ∀ (a : A) t, w (a • t) = χ a • w t := fun a t => by
    by_cases h : ∃ z, u z = t
    · obtain ⟨z, rfl⟩ := h; simp only [u, smul_smul, hw, map_mul]
    · have : ¬∃ z, u z = a • t := fun ⟨z, hz⟩ => h ⟨(a⁻¹ * z.1, z.2), by simpa only [u, mul_smul, inv_smul_eq_iff] using hz⟩
      simp only [w, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ this, Pi.zero_apply, smul_zero]
  have hg' : ∀ x : Fin r → S, g (fun i => TwistedCoefficientModule.of ψ (x i)) = TwistedCoefficientModule.of χ (μ x) := hg
  refine ⟨.ofLinear (PiTensorProduct.lift g) (TwistedCoefficientModule.lift χ w hw') (TwistedCoefficientModule.hom_ext χ fun t => ?_) (PiTensorProduct.ext (multi_ext fun x => ?_)),
    fun x => (PiTensorProduct.lift.tprod _).trans (hg x)⟩
  · by_cases h : ∀ a : A, a • t = t → a = 1
    · obtain ⟨c, x, rfl⟩ := surj t h
      rw [LinearMap.comp_apply, TwistedCoefficientModule.lift_of, hw]; simp [hg', TwistedCoefficientModule.of_smul]
    · push Not at h
      obtain ⟨a, h, ha⟩ := h
      rw [hχ.of_eq_zero ha h, map_zero, map_zero]
  · simpa [Function.comp_def, hg'] using hw 1 x

end Tensor

theorem prod_mod {r : ℕ} [NeZero r] (b : Fin r → A) (q : ℕ) : ∏ i ∈ range (r * q), b (Fin.ofNat r i) = (∏ i, b i) ^ q := by
  induction q with
  | zero => simp
  | succ q h =>
    rw [Nat.mul_succ, prod_range_add, h, pow_succ, prod_range]
    congr! with i; ext; simp [Nat.mod_eq_of_lt]

variable {X : Space A} {y h : Aut X} {m r q : ℕ} [NeZero m] {a : Subgroup.centralizer {y}} {n : SimplexCategoryᵒᵖ}

theorem commute_of (ha : a.1 ^ q = y * h) : Commute h a.1 := by
  rw [eq_inv_mul_of_mul_eq ha.symm]; exact (Commute.inv_left (a.2 y rfl)).mul_left (Commute.pow_self _ _)

section
variable [NeZero r] (hm : r * q = m) (ha : a.1 ^ q = y * h)

def extend (x : Fin r → (fix h).V.obj n) : Seq y m n where
  c := 1
  x i := a.1 ^ (i / r) • (x (Fin.ofNat r i)).1
  per i := by
    have h₁ : Fin.ofNat r (i + r * q) = Fin.ofNat r i := Fin.ext (Nat.add_mul_mod_self_left ..)
    have h₂ : h • (x (Fin.ofNat r i)).1 = _ := (x _).2
    rw [← hm, h₁, Nat.add_mul_div_left _ _ (NeZero.pos r), pow_add, ha, mul_smul, mul_smul, h₂, smul_smul, smul_smul,
      (Commute.pow_right (a.2 y rfl) _).eq]

def mu (x : Fin r → (fix h).V.obj n) : (fix ((root y m ^ r)⁻¹ * diag y m a)).V.obj n :=
  ⟨cl (extend hm ha x), (fixed_iff a r _).2 ⟨1, fun i _ => by
    have h₁ : Fin.ofNat r (i + r) = Fin.ofNat r i := Fin.ext (Nat.add_mod_right ..)
    simp only [extend, h₁, Nat.add_div_right _ (NeZero.pos r), pow_succ', mul_smul, Pi.one_apply, one_smul], by simp⟩⟩

theorem mu_eq_iff (c : A) (x x' : Fin r → (fix h).V.obj n) : c • mu hm ha x = mu hm ha x' ↔
    ∃ b : ℕ → A, (∀ i < m, x (Fin.ofNat r i) = b i • x' (Fin.ofNat r i)) ∧ c * 1 * ∏ i ∈ range m, b i = 1 := by
  refine Subtype.ext_iff.trans (cl_eq.trans (exists_congr fun b => and_congr_left' (forall₂_congr fun i _ => ?_)))
  show a.1 ^ (i / r) • (x _).1 = b i • a.1 ^ (i / r) • (x' _).1 ↔ _
  rw [← smul_comm (a.1 ^ (i / r)), smul_left_cancel_iff]
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem mu_surj {k : ℕ} (hk : h ^ k = 1) (hA : ∀ b : A, b ^ k = 1 → b = 1) (t : (fix ((root y m ^ r)⁻¹ * diag y m a)).V.obj n)
    (ht : ∀ c : A, c • t = t → c = 1) : ∃ (c : A) (x : _), c • mu hm ha x = t := by
  obtain ⟨t, hs⟩ := t
  obtain ⟨s, rfl⟩ := cl_surjective t
  obtain ⟨b, hb, -⟩ := (fixed_iff a r s).1 hs
  have h₁ : ∀ i : Fin r, ∀ j ≤ q, ∃ d : A, a.1 ^ j • s.x i = d • s.x (i + r * j) := fun i j => by
    induction j with
    | zero => exact fun _ => ⟨1, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨d, hd⟩ := ih (by omega)
      exact ⟨d * b (i + r * j), by rw [pow_succ', mul_smul, hd, smul_comm, hb _ (by nlinarith [i.2]), mul_smul, Nat.mul_succ, add_assoc]⟩
  have h₂ : ∀ i : Fin r, h • s.x i = s.x i := fun i => by
    obtain ⟨d, hd⟩ := h₁ i q le_rfl
    rw [hm, s.per, ha, mul_smul, ← smul_comm y d, smul_left_cancel_iff] at hd
    have e : ∀ j : ℕ, h ^ j • s.x i = d ^ j • s.x i := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, mul_smul, hd, smul_comm, ih, pow_succ', mul_smul]
    have hi : i.1 < m := i.2.trans_le (Nat.le_of_dvd (NeZero.pos m) ⟨q, hm.symm⟩)
    have : cl s = d ^ k • cl s := by
      rw [smul_cl, cl_eq]
      refine ⟨fun j => if j = i then d ^ k else 1, fun j _ => ?_, by simp [hi, mul_comm]⟩
      by_cases hj : j = i <;> simp [hj, ← e, hk]
    rw [hd, hA d (ht _ (Subtype.ext this.symm)), one_smul]
  choose! d hd using h₁
  refine ⟨s.c / ∏ i ∈ range m, d (Fin.ofNat r i) (i / r), fun i => ⟨s.x i, h₂ i⟩,
    Subtype.ext (cl_eq.2 ⟨fun i => d (Fin.ofNat r i) (i / r), fun i hi => ?_, ?_⟩)⟩
  · exact (hd (Fin.ofNat r i) (i / r) (Nat.div_le_of_le_mul (by omega))).trans (by rw [Fin.val_ofNat, Nat.mod_add_div])
  · show s.c / _ * 1 * _ = s.c
    simp

end

theorem lefschetz_fixed_locus_eq [IsDomain R] [CharZero R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hχ : Faithful χ) (hψ : Faithful ψ) (hq : ∀ b, χ (b ^ q) = ψ b) (hm : (r + 1) * q = m) (ha : a.1 ^ q = y * h) {k : ℕ} (hk : h ^ k = 1)
    (hA : ∀ b : A, b ^ k = 1 → b = 1) (hf : FiniteCoh ((chains ψ).obj (fix h))) :
    FiniteCoh ((chains χ).obj (fix ((root y m ^ (r + 1))⁻¹ * diag y m a))) ∧
      lefschetzOnFixed χ ((root y m ^ (r + 1))⁻¹ * diag y m a) (root y m) = lefschetzOnFixed ψ h a.1 := by
  have hr : r + 1 ≤ m := Nat.le_of_dvd (NeZero.pos m) ⟨q, hm.symm⟩
  choose e he using fun n => exists_tensor hχ hψ hq (mu (n := n) hm ha)
    (fun b x => ((mu_eq_iff hm ha _ _ _).2 ⟨fun i => (b (Fin.ofNat _ i))⁻¹, by simp, by
      rw [prod_inv_distrib, ← hm, prod_mod]; simp⟩).symm)
    (fun c x x' e => by
      obtain ⟨b, hb, -⟩ := (mu_eq_iff hm ha _ _ _).1 e
      exact ⟨fun i => b i, funext fun i => by simpa using hb i (by omega)⟩)
    (fun x hx c e => by
      obtain ⟨b, hb, hc⟩ := (mu_eq_iff hm ha _ _ _).1 e
      rwa [prod_eq_one fun i hi => hx _ _ (hb i (mem_range.1 hi)).symm, mul_one, mul_one] at hc)
    (mu_surj hm ha hk hA)
  have hc : Commute ((root y m ^ (r + 1))⁻¹ * diag y m a) (root y m) := (Commute.pow_self _ _).inv_left.mul_left (commute_root a)
  have key : ∀ n n' (σ : Equiv.Perm (Fin (r + 1))) (f : Fin (r + 1) → (fix h).V.obj n → (fix h).V.obj n')
      (hf : ∀ i (b : A) s, f i (b • s) = b • f i s) F hF, (∀ x, F (mu hm ha x) = mu hm ha fun i => f i (x (σ i))) →
      ∀ x : Fin (r + 1) → TwistedCoefficientModule ψ ((fix h).V.obj n), TwistedCoefficientModule.map χ F hF (e n (⨂ₜ[R] i, x i)) = e n' (⨂ₜ[R] i, TwistedCoefficientModule.map ψ (f i) (hf i) (x (σ i))) := by
    intro n n' σ f hf F hF H x
    exact DFunLike.congr_fun (multi_ext (f := (TwistedCoefficientModule.map χ F hF ∘ₗ (e n).toLinearMap).compMultilinearMap (PiTensorProduct.tprod R))
      (g := (((e n').toLinearMap.compMultilinearMap (PiTensorProduct.tprod R)).compLinearMap fun i => TwistedCoefficientModule.map ψ (f i) (hf i)).domDomCongr σ)
      fun x => by simp [Function.comp_def, he, H]) x
  have : ∀ n, Module.Free R (((linearize ψ).obj (fix h)).obj n) := fun n => hψ.free _
  rw [lefschetzOnFixed, lefschetzOnFixed, dif_pos hc, dif_pos (commute_of ha)]
  refine lef_cyclic_shift_eq (M := (linearize ψ).obj (fix h)) (N := (linearize χ).obj (fix _)) hf e (fun n n' φ => ?_)
    ((linearize ψ).map (fixMap (commute_of ha))) ((linearize χ).map (fixMap hc)) fun n x => ?_
  · exact key n n' 1 (fun _ x => (fix h).V.map φ x) (fun _ => face_smul φ) _ (face_smul φ)
      fun x => Subtype.ext (congrArg cl (Seq.ext rfl (funext fun i => face_aut φ _ _)))
  · refine (key n n (Equiv.addRight 1) (fun i x => if i = Fin.last r then (fixMap (commute_of ha)).hom.app n x else x)
      (fun i b s => by split_ifs; exacts [hom_smul _ b s, rfl]) _ (hom_smul (fixMap hc)) (fun x => ?_) x).trans ?_
    · refine Subtype.ext (congrArg cl (Seq.ext rfl (funext fun i => ?_)))
      have h₁ : Fin.ofNat (r + 1) (i + 1) = Fin.ofNat _ i + 1 := by ext; simp [Fin.val_add]
      have h₂ : r + 1 ∣ i + 1 ↔ Fin.ofNat (r + 1) i = Fin.last r := by
        rw [← add_left_inj (1 : Fin (r + 1)), ← h₁, Fin.last_add_one, Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]; rfl
      simp only [Seq.shift, extend, Nat.succ_div, h₁, h₂, pow_add, mul_smul, Equiv.coe_addRight]
      split_ifs <;> rfl
    · refine congrArg (fun z => e n (PiTensorProduct.tprod R z)) (funext fun i => ?_)
      by_cases hi : i = Fin.last r
      · simp only [hi, if_true, Equiv.coe_addRight, Fin.last_add_one]; rfl
      · simp only [hi, if_false]
        exact DFunLike.congr_fun (TwistedCoefficientModule.hom_ext ψ (g := .id) fun s => TwistedCoefficientModule.map_of ..) _

end ArtinAllFields.Tr.CoversSameClass
