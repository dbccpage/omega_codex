import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix

variable {g n : ℕ} {R S : Type} [CommRing R] [CommRing S] (c χ η ε : Fin g → ZMod 2)

def charSign : R := (-1) ^ (χ ⬝ᵥ η).val

def parity (a : Level g n) : Fin g → ZMod 2 := fun i => (a i).val

theorem charSign_comm : (charSign χ η : R) = charSign η χ := by rw [charSign, dotProduct_comm, charSign]

@[simp] theorem charSign_zero_right : (charSign χ 0 : R) = 1 := by simp [charSign]

@[simp] theorem charSign_zero_left : (charSign 0 η : R) = 1 := by simp [charSign]

theorem charSign_add_right : (charSign χ (η + ε) : R) = charSign χ η * charSign χ ε := by
  simp only [charSign, dotProduct_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem charSign_add_left : (charSign (c + χ) η : R) = charSign c η * charSign χ η := by
  rw [charSign_comm, charSign_add_right, charSign_comm η, charSign_comm η]

@[simp] theorem charSign_mul_self : (charSign χ η : R) * charSign χ η = 1 := by simp [charSign, ← mul_pow]

@[simp] theorem map_charSign (f : R →+* S) : f (charSign χ η) = charSign χ η := by simp [charSign]

theorem Series.sum_charSign_mul_add (f : (Fin g → ZMod 2) → R) :
    ∑ ε, charSign χ ε * f (η + ε) = charSign χ η * ∑ ε, charSign χ ε * f ε := by
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft η) _ _ fun ε => by simp [charSign_add_right, ← mul_assoc]

theorem sum_charSign : ∑ χ, (charSign χ η : R) = if η = 0 then 2 ^ g else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have H := Series.sum_charSign_mul_add η (Pi.single i (η i)⁻¹) fun _ => (1 : ℤ)
  rw [charSign, dotProduct_single, mul_inv_cancel₀ hi, ZMod.val_one] at H
  simp only [mul_one, charSign_comm η] at H
  simpa only [map_sum, map_charSign, map_zero] using
    congrArg (Int.castRingHom R) (show ∑ χ, charSign χ η = 0 by omega)

theorem Series.sum_charSign_mul_sum (f : (Fin g → ZMod 2) → R) :
    ∑ χ, charSign χ ε * ∑ η, charSign χ η * f η = 2 ^ g * f ε := by
  simp only [Finset.mul_sum, ← mul_assoc, ← charSign_add_right]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, sum_charSign, ← ZModModule.sub_eq_add, sub_eq_zero]

theorem sum_sum_charSign (f : (Fin g → ZMod 2) → R) : ∑ χ, ∑ η, charSign χ η * f η = 2 ^ g * f 0 := by
  simpa using Series.sum_charSign_mul_sum 0 f

theorem Series.sum_mul_sum (f f' : (Fin g → ZMod 2) → R) :
    (∑ η, charSign c η * f η) * ∑ η, charSign χ η * f' η =
      ∑ η, charSign c η * ∑ ε, charSign (c + χ) ε * (f (η + ε) * f' ε) := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine .trans (Finset.sum_congr rfl fun ε _ => ?_) Finset.sum_comm
  refine (Fintype.sum_equiv (Equiv.addRight ε) _ _ fun η => ?_).symm
  rw [Equiv.coe_addRight, charSign_add_left, charSign_add_right]
  ring

theorem Series.parseval (f f' : (Fin g → ZMod 2) → R) :
    ∑ χ, (∑ η, charSign χ η * f η) * ∑ η, charSign χ η * f' η = 2 ^ g * ∑ η, f η * f' η := by
  simp [Series.sum_mul_sum, ZModModule.add_self, sum_sum_charSign]

theorem parity_toLevel (hn : 2 ∣ n) (a : Fin g → ℤ) : parity (toLevel n a) = toLevel 2 a := by
  ext i
  obtain rfl | _ := eq_zero_or_neZero n
  · exact (Nat.cast_natAbs (a i)).trans (ZMod.intCast_abs_mod_two _)
  · exact (ZMod.natCast_val _).trans (ZMod.cast_intCast hn _)

theorem parity_add (hn : 2 ∣ n) (a b : Level g n) : parity (a + b) = parity a + parity b := by
  obtain ⟨a, rfl⟩ := toLevel_surjective n a
  obtain ⟨b, rfl⟩ := toLevel_surjective n b
  simp only [← toLevel_add, parity_toLevel hn]

theorem parity_neg (hn : 2 ∣ n) (a : Level g n) : parity (-a) = parity a := by
  obtain ⟨a, rfl⟩ := toLevel_surjective n a
  rw [← toLevel_neg, parity_toLevel hn, parity_toLevel hn, toLevel_neg, ZModModule.neg_eq_self]

theorem parity_add_shift (hn : 4 ∣ n) (a : Level g n) : parity (a + shift n (n / 2) η) = parity a := by
  obtain ⟨m, rfl⟩ := toLevel_surjective 2 η
  rw [parity_add (by omega), shift_toLevel (by omega), parity_toLevel (by omega), add_eq_left, ← toLevel_zero]
  exact toLevel_eq_iff.2 ⟨(n / 4) • m, by rw [zero_add, smul_smul]; congr 1; omega⟩

theorem Series.toLevel_two_sub (a b : Fin g → ℤ) : toLevel 2 (a - b) = toLevel 2 (a + b) := by
  rw [toLevel_sub, ZModModule.sub_eq_add, toLevel_add]

section
variable (θ θ' : Level g n → R) (a : Level g n)

theorem classPart_apply : classPart θ c χ a =
    if parity a = c then ∑ η, charSign χ η * θ (a + shift n (n / 2) η) else 0 := rfl

theorem classPart_map (f : R →+* S) : classPart (f ∘ θ) c χ a = f (classPart θ c χ a) := by
  simp [classPart_apply, apply_ite f]

theorem classPart_add : classPart (θ + θ') c χ = classPart θ c χ + classPart θ' c χ := by
  ext; simp [classPart_apply, mul_add, Finset.sum_add_distrib, ite_add_ite]

theorem classPart_smul (r : R) : classPart (r • θ) c χ = r • classPart θ c χ := by
  ext; simp [classPart_apply, Finset.mul_sum, mul_left_comm]

theorem classPart_add_shift (hn : 4 ∣ n) :
    classPart θ c χ (a + shift n (n / 2) η) = charSign χ η * classPart θ c χ a := by
  simp only [classPart_apply, parity_add_shift _ hn, mul_ite, mul_zero, ← Series.sum_charSign_mul_add,
    shift_add (show n = 2 * (n / 2) by omega), add_assoc]

theorem classPart_neg (hn : 2 ∣ n) : classPart θ c χ (-a) = classPart (fun a => θ (-a)) c χ a := by
  simp only [classPart_apply, parity_neg hn, neg_add, neg_shift (show n = 2 * (n / 2) by omega)]

theorem sum_classPart : ∑ χ, classPart θ (parity a) χ a = 2 ^ g * θ a := by
  simp [classPart_apply, sum_sum_charSign]

variable {θ θ'}

theorem eq_of_classPart_eq (h2 : IsUnit (2 : R)) (h : classPart θ = classPart θ') : θ = θ' :=
  funext fun a => (h2.pow g).mul_left_cancel (by rw [← sum_classPart, h, sum_classPart])

theorem exists_classPart_eq (h2 : IsUnit (2 : R)) {f : (c χ : Fin g → ZMod 2) → Level g n → R} (hn : 4 ∣ n)
    (h0 : ∀ c χ a, parity a ≠ c → f c χ a = 0)
    (hs : ∀ c χ η a, f c χ (a + shift n (n / 2) η) = charSign χ η * f c χ a) : ∃ θ, classPart θ = f := by
  obtain ⟨r, hr⟩ := (h2.pow g).exists_left_inv
  refine ⟨r • fun a => ∑ χ, f (parity a) χ a, funext₃ fun c χ a => ?_⟩
  rw [classPart_smul, Pi.smul_apply, classPart_apply]
  split_ifs with h
  · simp only [parity_add_shift _ hn, h, hs]
    rw [← one_mul (f c χ a), ← hr, mul_assoc, ← Series.sum_charSign_mul_sum χ (f c · a)]
    exact congrArg _ (Finset.sum_congr rfl fun η _ => by simp only [charSign_comm η])
  · simp [h0 c χ a h]

theorem IsNondegenerate.map (h : IsNondegenerate θ) (f : R →+* S) : IsNondegenerate (f ∘ θ) := fun c χ => by
  rw [← Ideal.map_top f, ← h c χ, Ideal.map_span, ← Set.range_comp]
  exact congrArg _ (congrArg _ (funext fun a => classPart_map c χ θ a f))

theorem IsNondegenerate.smul (h : IsNondegenerate θ) {r : R} (hr : IsUnit r) : IsNondegenerate (r • θ) := fun c χ => by
  rw [eq_top_iff, ← h c χ, Ideal.span_le, Set.range_subset_iff, classPart_smul]
  exact fun a => (Ideal.unit_mul_mem_iff_mem _ hr).1 (Ideal.subset_span ⟨a, rfl⟩)

theorem IsNondegenerate.cancel (h : IsNondegenerate θ) {x y : R}
    (H : ∀ a, x * classPart θ c χ a = y * classPart θ c χ a) : x = y := by
  simpa using LinearMap.congr_fun (LinearMap.ext_on_range (f := .mulLeft R x) (g := .mulLeft R y) (h c χ) H) 1

theorem isNondegenerate_iff {k : Type} [Field k] {θ : Level g n → k} :
    IsNondegenerate θ ↔ ∀ c χ, ∃ a, classPart θ c χ a ≠ 0 := by
  refine ⟨fun h c χ => ?_, fun h c χ => ?_⟩
  · by_contra! H
    exact zero_ne_one (h.cancel c χ (by simp [H]))
  · obtain ⟨a, ha⟩ := h c χ
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a, rfl⟩) ha.isUnit

end

def block (T : Level g n → Level g n → R) (c χ : Fin g → ZMod 2) (s t : Level g (2 * n)) : R :=
  if parity s = c ∧ parity t = c then ∑ η, charSign χ η *
    T (toLevel n (fun i => ((s i).cast + (t i).cast) / 2) + shift n (n / 2) η)
      (toLevel n (fun i => ((s i).cast - (t i).cast) / 2) + shift n (n / 2) η) else 0

variable (T T' : Level g n → Level g n → R) (s t : Level g (2 * n))

theorem exists_add_sub {s t : Level g (2 * n)} (h : parity s = parity t) :
    ∃ a b, s = toLevel _ (a + b) ∧ t = toLevel _ (a - b) := by
  obtain ⟨s, rfl⟩ := toLevel_surjective _ s
  obtain ⟨t, rfl⟩ := toLevel_surjective _ t
  simp only [parity_toLevel (dvd_mul_right 2 n)] at h
  obtain ⟨m, rfl⟩ := toLevel_eq_iff.1 h
  exact ⟨t + m, m, congrArg _ (by module), by simp⟩

theorem Series.parity_cases : ¬(parity s = c ∧ parity t = c) ∨
    ∃ a b, c = toLevel 2 (a + b) ∧ s = toLevel _ (a + b) ∧ t = toLevel _ (a - b) := by
  refine not_or_of_imp fun ⟨hs, ht⟩ => ?_
  obtain ⟨a, b, rfl, rfl⟩ := exists_add_sub (hs.trans ht.symm)
  exact ⟨a, b, hs ▸ parity_toLevel (dvd_mul_right 2 n) _, rfl, rfl⟩

theorem block_toLevel (a b : Fin g → ℤ) :
    block T (toLevel 2 (a + b)) χ (toLevel _ (a + b)) (toLevel _ (a - b)) =
      ∑ η, charSign χ η * T (toLevel n a + shift n (n / 2) η) (toLevel n b + shift n (n / 2) η) := by
  have H (x : Fin g → ℤ) (i) : ∃ m : ℤ, (toLevel (2 * n) x i).cast = x i - 2 * (n * m) :=
    ⟨x i / (2 * n), by simp [toLevel, ZMod.coe_intCast, Int.emod_def, mul_assoc]⟩
  choose m hm using H
  simp only [block, parity_toLevel (dvd_mul_right 2 n), Series.toLevel_two_sub, and_self, ite_true, hm]
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 3
  · exact toLevel_eq_iff.2 ⟨-m (a + b) - m (a - b), funext fun i => by simp [mul_sub]; omega⟩
  · exact toLevel_eq_iff.2 ⟨m (a - b) - m (a + b), funext fun i => by simp [mul_sub]; omega⟩

theorem block_eq_zero (h : ¬(parity s = c ∧ parity t = c)) : block T c χ s t = 0 := ite_eq_right h

theorem sum_block (a b : Fin g → ℤ) : ∑ χ, block T (toLevel 2 (a + b)) χ (toLevel _ (a + b)) (toLevel _ (a - b)) =
    2 ^ g * T (toLevel n a) (toLevel n b) := by
  simp [block_toLevel, sum_sum_charSign]

theorem block_add : block (T + T') c χ s t = block T c χ s t + block T' c χ s t := by
  simp [block, mul_add, Finset.sum_add_distrib, ite_add_ite]

theorem block_neg_right : block T c χ s (-t) = block (fun a b => T b a) c χ s t := by
  obtain h | ⟨a, b, rfl, rfl, rfl⟩ := Series.parity_cases c s t
  · simp only [block, parity_neg (dvd_mul_right 2 n), h, ite_false]
  rw [block_toLevel, ← toLevel_neg, neg_sub, add_comm a, block_toLevel]

theorem block_swap (hn : 2 ∣ n) : block T c χ t s = block (fun a b => T a (-b)) c χ s t := by
  obtain h | ⟨a, b, rfl, rfl, rfl⟩ := Series.parity_cases c s t
  · rw [block_eq_zero _ _ _ _ _ h, block_eq_zero _ _ _ _ _ (mt And.symm h)]
  have := block_toLevel χ T a (-b)
  rw [sub_neg_eq_add, ← sub_eq_add_neg, Series.toLevel_two_sub] at this
  simp only [this, block_toLevel, toLevel_neg, neg_add, neg_shift (show n = 2 * (n / 2) by omega)]

theorem block_add_shift (hn : 2 ∣ n) : block T c χ (s + shift _ n η) t = charSign χ η * block T c χ s t := by
  have hp : parity (s + shift _ n η) = parity s := by simpa using parity_add_shift η (by omega) s
  have hk : n = 2 * (n / 2) := by omega
  obtain h | ⟨a, b, rfl, rfl, rfl⟩ := Series.parity_cases c s t
  · simp only [block, hp, h, ite_false, mul_zero]
  obtain ⟨m, rfl⟩ := toLevel_surjective 2 η
  simp only [shift_toLevel rfl, ← toLevel_add, parity_toLevel (dvd_mul_right 2 n)] at hp ⊢
  have := block_toLevel χ T (a + (n / 2) • m) (b + (n / 2) • m)
  rw [add_sub_add_right_eq_sub, add_add_add_comm, ← add_smul, ← two_mul, ← hk, hp] at this
  rw [this, block_toLevel, ← Series.sum_charSign_mul_add]
  simp only [shift_add hk, shift_toLevel hk, toLevel_add, add_assoc]

variable {T T'} {θ : Level g n → R} {u v : Level g (2 * n) → R}

theorem eq_of_block_eq (h2 : IsUnit (2 : R)) (h : block T = block T') : T = T' :=
  funext₂ <| (toLevel_surjective n).forall₂.2 fun a b =>
    (h2.pow g).mul_left_cancel (by rw [← sum_block, h, sum_block])

theorem productSum_congr {a b a' b' : Fin g → ℤ} (ha : toLevel n a = toLevel n a') (hb : toLevel n b = toLevel n b') :
    productSum n u v a b = productSum n u v a' b' := by
  obtain ⟨x, rfl⟩ := toLevel_eq_iff.1 ha
  obtain ⟨y, rfl⟩ := toLevel_eq_iff.1 hb
  refine Fintype.sum_equiv (Equiv.addLeft (toLevel 2 (x + y))) _ _ fun η => ?_
  rw [add_add_add_comm, add_sub_add_comm, ← smul_add, ← smul_sub, toLevel_add (a' + b'), toLevel_add (a' - b'),
    ← shift_toLevel rfl, ← shift_toLevel rfl, Series.toLevel_two_sub]
  simp only [Equiv.coe_addLeft, shift_add rfl, add_assoc]

theorem block_eq_mul (hn : 2 ∣ n) (h : ∀ a b, T (toLevel n a) (toLevel n b) = productSum n u v a b) (c χ s t) :
    block T c χ s t = classPart u c χ s * classPart v c χ t := by
  rw [classPart_apply, classPart_apply, ite_zero_mul_ite_zero]
  obtain H | ⟨a, b, rfl, rfl, rfl⟩ := Series.parity_cases c s t
  · simp only [block, H, ite_false]
  simp [block_toLevel, Series.apply_add_shift (show n = 2 * (n / 2) by omega) h, parity_toLevel,
    Series.toLevel_two_sub, Series.sum_mul_sum, ZModModule.add_self]

theorem sum_classPart_mul (u v : Level g (2 * n) → R) (a b : Fin g → ℤ) :
    ∑ χ, classPart u (toLevel 2 (a + b)) χ (toLevel _ (a + b)) * classPart v (toLevel 2 (a + b)) χ (toLevel _ (a - b)) =
      2 ^ g * productSum n u v a b := by
  simp [classPart_apply, parity_toLevel, Series.toLevel_two_sub, Series.parseval, productSum]

theorem eq_productSum_iff (hn : 2 ∣ n) (h2 : IsUnit (2 : R)) :
    (∀ a b, T (toLevel n a) (toLevel n b) = productSum n u v a b) ↔
      ∀ c χ s t, block T c χ s t = classPart u c χ s * classPart v c χ t :=
  ⟨block_eq_mul hn, fun h a b => (h2.pow g).mul_left_cancel (by simp only [← sum_block, h, sum_classPart_mul])⟩

theorem block_mul (θ θ' : Level g n → R) (a b : Fin g → ℤ) :
    2 ^ g * block (fun a b => θ a * θ' b) (toLevel 2 (a + b)) χ (toLevel _ (a + b)) (toLevel _ (a - b)) =
      ∑ ψ, classPart θ (parity (toLevel n a)) (χ + ψ) (toLevel n a) *
        classPart θ' (parity (toLevel n b)) ψ (toLevel n b) := by
  simp only [block_toLevel, classPart_apply, ite_true, add_comm χ, charSign_add_left, mul_assoc, Series.parseval]

theorem classPart_mul_mem_span (hn : 4 ∣ n) (θ θ' : Level g n → R) (c' χ' a b) :
    classPart θ c χ a * classPart θ' c' χ' b ∈
      Submodule.span ℤ (Set.range (block (fun a b => θ a * θ' b) (c + c') (χ + χ')).uncurry) := by
  rw [classPart_apply, classPart_apply, ite_zero_mul_ite_zero, Series.sum_mul_sum]
  refine ite_mem.2 ⟨fun h => sum_mem fun η _ => ?_, fun _ => zero_mem _⟩
  obtain ⟨x, hx⟩ := toLevel_surjective n (a + shift n (n / 2) η)
  obtain ⟨y, rfl⟩ := toLevel_surjective n b
  have hc : c + c' = toLevel 2 (x + y) := by
    rw [← h.1, ← h.2, ← parity_add_shift η hn a, ← hx]
    simp only [parity_toLevel (show 2 ∣ n by omega), toLevel_add]
  rw [← map_charSign χ η (algebraMap ℤ R), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(toLevel _ (x + y), toLevel _ (x - y)), ?_⟩)
  simp only [Function.uncurry, hc, block_toLevel, hx, shift_add (show n = 2 * (n / 2) by omega), add_assoc]

theorem IsNondegenerate.ascend (h : IsNondegenerate θ) (hn : 4 ∣ n)
    (hu : ∀ a b, θ (toLevel n a) * θ (toLevel n b) = productSum n u u a b) : IsNondegenerate u := fun c χ => by
  rw [eq_top_iff, ← Ideal.mul_top ⊤]
  refine (Ideal.mul_mono (h c χ).ge (h 0 0).ge).trans ?_
  rw [Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun x => ?_)
    (Submodule.span_subset_span ℤ R _ (classPart_mul_mem_span c χ hn θ θ 0 0 a b))
  rw [Function.uncurry, block_eq_mul (by omega) hu, add_zero, add_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

theorem IsNondegenerate.productSum_injective (h : IsNondegenerate u) (hn : 2 ∣ n) (h2 : IsUnit (2 : R)) :
    Function.Injective fun v => productSum n v u := fun v v' hv => by
  choose l hl using toLevel_surjective (g := g) n
  have H (v) := block_eq_mul (T := fun a b => productSum n v u (l a) (l b)) hn
    fun _ _ => productSum_congr (hl _) (hl _)
  exact eq_of_classPart_eq h2 (funext₃ fun c χ s => h.cancel c χ fun t => by simp only [← H, hv])

theorem Series.isIntegral_two_pow_mul [Algebra S R] (hn : 2 ∣ n) (hθ : ∀ a, IsIntegral S (θ a))
    (hu : ∀ a b, θ (toLevel n a) * θ (toLevel n b) = productSum n u u a b) (s) : IsIntegral S (2 ^ g * u s) := by
  rw [← sum_classPart]
  refine .sum _ fun χ _ => .of_pow two_pos ?_
  rw [sq, ← block_eq_mul (T := fun a b => θ a * θ b) hn hu, block, ite_eq_left ⟨rfl, rfl⟩]
  exact .sum _ fun η _ => (isIntegral_one.neg.pow _).mul ((hθ _).mul (hθ _))

theorem isIntegral_of_productSum [Algebra S R] (hn : 2 ∣ n) (h2 : IsUnit (2 : S)) (hθ : ∀ a, IsIntegral S (θ a))
    (hu : ∀ a b, θ (toLevel n a) * θ (toLevel n b) = productSum n u u a b) (s) : IsIntegral S (u s) := by
  obtain ⟨r, hr⟩ := (h2.pow g).exists_left_inv
  have := (Series.isIntegral_two_pow_mul hn hθ hu s).smul r
  rwa [← map_ofNat (algebraMap S R) 2, ← map_pow, ← Algebra.smul_def, smul_smul, hr, one_smul] at this

theorem Series.productSum_smul (r r' : R) (a b) :
    productSum n (r • u) (r' • v) a b = r * r' * productSum n u v a b := by
  simp only [productSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm r r']

theorem Series.productSum_map (f : R →+* S) (a b) : productSum n (f ∘ u) (f ∘ v) a b = f (productSum n u v a b) := by
  simp [productSum]

theorem Series.exists_ringHom_extend [Algebra S R] [Algebra.IsIntegral S R] {k : Type} [Field k] [IsAlgClosed k]
    (φ : S →+* k) (h : ∀ x, algebraMap S R x = 0 → φ x = 0) : ∃ ψ : R →+* k, ∀ x, ψ (algebraMap S R x) = φ x := by
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal R) h
  have : Q.LiesOver (RingHom.ker φ) := ⟨hQ.symm⟩
  let := φ.kerLift.toAlgebra
  have : Module.IsTorsionFree (S ⧸ RingHom.ker φ) k :=
    Module.isTorsionFree_iff_algebraMap_injective.2 φ.kerLift_injective
  have : Module.IsTorsionFree (S ⧸ RingHom.ker φ) (R ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : R ⧸ Q →ₐ[S ⧸ RingHom.ker φ] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun x => ψ.commutes (Ideal.Quotient.mk _ x)⟩

theorem Series.exists_lift [Algebra S R] {k : Type} [Field k] [IsAlgClosed k] (φ : S →+* k) (hn : 2 ∣ n)
    (h2 : (2 : k) ≠ 0) (h : ∀ x, algebraMap S R x = 0 → φ x = 0) (x : Level g n → S) (hu : IsNull u)
    (hx : ∀ a b, algebraMap S R (x (toLevel n a)) * algebraMap S R (x (toLevel n b)) = productSum n u u a b) :
    ∃ u, IsNull u ∧ ∀ a b, φ (x (toLevel n a)) * φ (x (toLevel n b)) = productSum n u u a b := by
  let w (s) : integralClosure S R :=
    ⟨_, Series.isIntegral_two_pow_mul (θ := algebraMap S R ∘ x) hn (fun _ => isIntegral_algebraMap) hx s⟩
  let f := algebraMap (integralClosure S R) R
  have hf : Function.Injective f := Subtype.val_injective
  have hw : f ∘ w = (2 ^ g : R) • u := rfl
  obtain ⟨ψ, hψ⟩ := Series.exists_ringHom_extend (R := integralClosure S R) φ fun y hy => h y (congrArg f hy)
  refine ⟨_, ((IsNull.of_map (hw ▸ hu.smul _) hf).map ψ).smul (2 ^ g)⁻¹, fun a b => ?_⟩
  have : productSum n w w a b = 2 ^ g * 2 ^ g * (algebraMap S _ (x (toLevel n a)) * algebraMap S _ (x (toLevel n b))) :=
    hf (by rw [← Series.productSum_map, hw, Series.productSum_smul, ← hx]; rfl)
  simp only [Series.productSum_smul, Series.productSum_map, this, map_mul, map_pow, map_ofNat, hψ]
  field_simp

theorem nullsLift : NullsLift := by
  intro g n k _ _ θ hn h4 h2 hθ
  let x (n) (a : Level g n) (y : {Ω : Matrix (Fin g) (Fin g) ℂ // IsPeriodMatrix Ω} × ℂ) : ℂ :=
    (y.2 • thetaSeries n y.1.1 0) a
  have hx (n) (P : MvPolynomial (Level g n) ℤ) (y) :
      MvPolynomial.eval₂Hom (Int.castRingHom _) (x n) P y = MvPolynomial.aeval (y.2 • thetaSeries n y.1.1 0) P :=
    (Series.aeval_comp (Pi.evalRingHom (fun _ => ℂ) y) (x n) P).symm
  let := (MvPolynomial.eval₂Hom (Int.castRingHom _) (x n)).toAlgebra
  simpa using Series.exists_lift (u := x (2 * n)) (MvPolynomial.aeval (R := ℤ) θ).toRingHom (by omega) h2
    (fun P hP => hθ P fun Ω c hΩ => (hx n P (⟨Ω, hΩ⟩, c)).symm.trans (congrFun hP _)) MvPolynomial.X
    (fun P hP => funext fun y => (hx _ P y).trans (hP _ _ y.1.2)) fun a b => funext fun y => by
      have := multiplicationFormula g n _ hn y.1.2 0 0 a b
      rw [add_zero, sub_zero] at this
      simp [RingHom.algebraMap_toAlgebra, x, mul_mul_mul_comm y.2 (thetaSeries _ _ _ _), this, productSum,
        Finset.mul_sum]

def pairSum (T T' : Level g 16 → Level g 16 → R) (a : Fin 4 → Level g 16) : R :=
  ∑ η, T (a 0 + shift 16 8 η) (a 1 + shift 16 8 η) * T' (a 2 + shift 16 8 η) (a 3 + shift 16 8 η)

theorem riemannSum_eq_pairSum (f₀ f₁ f₂ f₃ : Level g 16 → R) :
    riemannSum ![f₀, f₁, f₂, f₃] = pairSum (fun a b => f₀ a * f₁ b) fun a b => f₂ a * f₃ b := by
  ext; simp [riemannSum, pairSum, Fin.prod_univ_four, mul_assoc]

theorem Series.two_pow_mul_pairSum {ι : Type} [Fintype ι] (A B : ι → Level g 16 → Level g 16 → R)
    {a b a' b' : Fin g → ℤ} (h : toLevel 2 (a + b) = c) (h' : toLevel 2 (a' + b') = c) :
    2 ^ g * (∑ i, pairSum (A i) (B i)) ![toLevel 16 a, toLevel 16 b, toLevel 16 a', toLevel 16 b'] =
      ∑ χ, ∑ i, block (A i) c χ (toLevel _ (a + b)) (toLevel _ (a - b)) *
        block (B i) c χ (toLevel _ (a' + b')) (toLevel _ (a' - b')) := by
  rw [Finset.sum_comm, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => (Series.parseval _ _).symm.trans (Finset.sum_congr rfl fun χ _ => ?_)
  congr 1
  · rw [← h, block_toLevel]; rfl
  · rw [← h', block_toLevel]; rfl

theorem Series.block_relation_of_sum {ι : Type} [Fintype ι] (hn : 2 ∣ n) (h2 : IsUnit (2 : R))
    (A B A' B' : ι → Level g n → Level g n → R) (s' t')
    (H : ∀ s, parity s = c ∧ parity t = c → parity s' = c ∧ parity t' = c →
      ∑ χ, ∑ i, block (A i) c χ s t * block (B i) c χ s' t' =
        ∑ χ, ∑ i, block (A' i) c χ s' (-t) * block (B' i) c χ s (-t')) :
    ∑ i, block (A i) c χ s t * block (B i) c χ s' t' = ∑ i, block (A' i) c χ s' (-t) * block (B' i) c χ s (-t') := by
  by_cases h : (parity s = c ∧ parity t = c) ∧ parity s' = c ∧ parity t' = c
  · have inv {f f' : (Fin g → ZMod 2) → R} (h : ∀ η, ∑ χ, charSign η χ * f χ = ∑ χ, charSign η χ * f' χ) : f = f' :=
      funext fun χ => (h2.pow g).mul_left_cancel (by
        rw [← Series.sum_charSign_mul_sum χ f, ← Series.sum_charSign_mul_sum χ f']; simp only [h])
    revert χ
    refine funext_iff.1 (inv fun η => ?_)
    have hp : parity (s + shift _ n η) = parity s := by simpa using parity_add_shift η (by omega) s
    refine .trans ?_ ((H (s + shift _ n η) ⟨hp.trans h.1.1, h.1.2⟩ h.2).trans ?_)
    all_goals
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.mul_sum, charSign_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [block_add_shift _ _ _ _ _ _ hn]; ring
  · have h' : ¬((parity s' = c ∧ parity t = c) ∧ parity s = c ∧ parity t' = c) :=
      fun k => h ⟨⟨k.2.1, k.1.2⟩, k.1.1, k.2.2⟩
    simp only [block, ite_zero_mul_ite_zero, parity_neg (dvd_mul_right 2 n), h, h', ite_false]

theorem Series.isHadamardPair_iff_sum {ι : Type} [Fintype ι] (h2 : IsUnit (2 : R))
    (A B A' B' : ι → Level g 16 → Level g 16 → R) :
    IsHadamardPair (∑ i, pairSum (A i) (B i)) (∑ i, pairSum (A' i) (B' i)) ↔
      ∀ a b a' b' m, a + b + (a' + b') = m + m → letI c := toLevel 2 (a + b); letI l := toLevel (g := g) (2 * 16)
        ∑ χ, ∑ i, block (A i) c χ (l (a + b)) (l (a - b)) * block (B i) c χ (l (a' + b')) (l (a' - b')) =
          ∑ χ, ∑ i, block (A' i) c χ (l (a' + b')) (-l (a - b)) * block (B' i) c χ (l (a + b)) (-l (a' - b')) := by
  refine Series.isHadamardPair_iff.trans (forall₅_congr fun a b a' b' m => imp_congr_right fun h => ?_)
  have hc : toLevel 2 (a' + b') = toLevel 2 (a + b) :=
    toLevel_eq_iff.2 ⟨m - (a + b), by linear_combination (norm := module) h⟩
  have e : m - a + (m - b) = a' + b' := by linear_combination -h
  have e' : m - a' + (m - b') = a + b := by linear_combination -h
  rw [← (h2.pow g).mul_right_inj, Series.two_pow_mul_pairSum _ A B rfl hc,
    Series.two_pow_mul_pairSum _ A' B' ((congrArg _ e).trans hc) (congrArg _ e')]
  simp only [e, e', sub_sub_sub_cancel_left, ← toLevel_neg, neg_sub]

theorem isHadamardPair_iff_block {ι : Type} [Fintype ι] (h2 : IsUnit (2 : R)) (A B A' B' : ι → Level g 16 → Level g 16 → R) :
    IsHadamardPair (∑ i, pairSum (A i) (B i)) (∑ i, pairSum (A' i) (B' i)) ↔ ∀ c χ s t s' t',
      ∑ i, block (A i) c χ s t * block (B i) c χ s' t' = ∑ i, block (A' i) c χ s' (-t) * block (B' i) c χ s (-t') := by
  rw [Series.isHadamardPair_iff_sum h2]
  refine ⟨fun H c χ s t s' t' => Series.block_relation_of_sum c χ s t ⟨8, rfl⟩ h2 A B A' B' s' t' fun s h h' => ?_,
    fun H _ _ _ _ _ _ => by simp only [H]⟩
  obtain ⟨a, b, rfl, rfl, rfl⟩ := (Series.parity_cases c s t).neg_resolve_left h
  obtain ⟨a', b', hc, rfl, rfl⟩ := (Series.parity_cases _ s' t').neg_resolve_left h'
  obtain ⟨m, hm⟩ := toLevel_eq_iff.1 hc
  exact H a b a' b' (m + (a' + b')) (by rw [hm]; module)

variable {θ : Level g 16 → R} {u : Level g (2 * 16) → R}

theorem Series.isHadamardPair_iff_exists (h2 : IsUnit (2 : R)) (h : IsNondegenerate u)
    (hu : ∀ a b, θ (toLevel 16 a) * θ (toLevel 16 b) = productSum 16 u u a b)
    (T : Level g 16 → Level g 16 → R) (hT : ∀ a b, T b a = T a b) :
    IsHadamardPair (pairSum T fun a b => θ a * θ b) (pairSum (fun a b => θ a * θ b) T) ↔
      ∃ v, ∀ a b, T (toLevel 16 a) (toLevel 16 b) = productSum 16 v u a b := by
  have hn : 2 ∣ 16 := by omega
  have H := isHadamardPair_iff_block (ι := Unit) h2 (fun _ => T) (fun _ a b => θ a * θ b)
    (fun _ a b => θ a * θ b) fun _ => T
  simp only [Fintype.sum_unique, block_neg_right] at H
  rw [H, show (fun a b => T b a) = T from funext₂ hT,
    show (fun a b => θ b * θ a) = fun a b => θ a * θ b from funext₂ fun _ _ => mul_comm _ _]
  simp only [eq_productSum_iff hn h2, block_eq_mul (T := fun a b => θ a * θ b) hn hu]
  refine ⟨fun H => ?_, fun ⟨v, hv⟩ c χ s t s' t' => by rw [hv, hv]; ring⟩
  choose w hw using fun c χ => Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 (h c χ))
  obtain ⟨v, hv⟩ := exists_classPart_eq (f := fun c χ s => ∑ t, w c χ t * block T c χ s t) h2 (by omega)
    (fun c χ s hs => by simp [block, hs]) fun c χ η s => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, ← block_add_shift _ _ _ _ _ _ hn]
  refine ⟨v, fun c χ s t => ?_⟩
  rw [hv, ← one_mul (block T c χ s t), ← hw c χ, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t' _ => h.cancel c χ fun s' => by linear_combination w c χ t' * H c χ s t s' t'

theorem isOnQuadrics_iff (h2 : IsUnit (2 : R)) (h : IsNondegenerate u)
    (hu : ∀ a b, θ (toLevel 16 a) * θ (toLevel 16 b) = productSum 16 u u a b) (X : Level g 16 → R) :
    IsOnQuadrics θ X ↔ ∃ X', ∀ a b, X (toLevel 16 a) * X (toLevel 16 b) = productSum 16 X' u a b := by
  simp only [IsOnQuadrics, riemannSum_eq_pairSum]
  exact Series.isHadamardPair_iff_exists h2 h hu _ fun _ _ => mul_comm _ _

theorem isTangent_iff (h2 : IsUnit (2 : R)) (h : IsNondegenerate u)
    (hu : ∀ a b, θ (toLevel 16 a) * θ (toLevel 16 b) = productSum 16 u u a b) (v : Level g 16 → R) :
    IsTangent θ v ↔ ∃ v', ∀ a b,
      v (toLevel 16 a) * θ (toLevel 16 b) + θ (toLevel 16 a) * v (toLevel 16 b) = productSum 16 v' u a b := by
  refine .trans ?_ (Series.isHadamardPair_iff_exists h2 h hu (fun a b => v a * θ b + θ a * v b) fun _ _ => by ring)
  simp only [IsTangent, IsHadamardPair, riemannSum_eq_pairSum, pairSum, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

end MainClauses.AnabelianReciprocity.ProP.Family
