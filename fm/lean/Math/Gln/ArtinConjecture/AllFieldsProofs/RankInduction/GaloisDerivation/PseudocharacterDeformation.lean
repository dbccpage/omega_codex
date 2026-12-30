import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open ArtinAllFields.EF.RankInduction₂ TrivSqZeroExt

section
variable {K : Type} [CommRing K] [IsDomain K]

noncomputable def dualFrac : DualNumber K →+* DualNumber (FractionRing K) where
  toFun x := inl (algebraMap K _ x.fst) + inr (algebraMap K _ x.snd)
  map_one' := by ext <;> simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, fst_one, snd_one, map_one, map_zero, add_zero, zero_add]
  map_mul' x y := by
    ext <;> simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, fst_mul, snd_mul, smul_eq_mul, op_smul_eq_mul,
      map_mul, map_add, add_zero, zero_add] <;> ring
  map_zero' := by ext <;> simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, fst_zero, snd_zero, map_zero, add_zero]
  map_add' x y := by
    ext <;> simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, map_add, add_zero, zero_add]

theorem dualFrac_apply (x : DualNumber K) : dualFrac x = inl (algebraMap K _ x.fst) + inr (algebraMap K _ x.snd) := rfl

theorem exists_bound {G : Type} [Group G] (N : Set G) (Φ : Set (G → K))
    (hΦ : ∀ φ ∈ Φ, ∀ g, ∀ h ∈ N, φ (g * h) = φ g) {f : G → FractionRing K}
    (hf : f ∈ Submodule.span (FractionRing K) ((fun φ : G → K => algebraMap K (FractionRing K) ∘ φ) '' Φ)) :
    ∃ u : K, u ≠ 0 ∧ ∃ f' : G → K, (∀ g, algebraMap K _ (f' g) = algebraMap K _ u * f g) ∧ ∀ g, ∀ h ∈ N, f' (g * h) = f' g := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    exact ⟨1, one_ne_zero, φ, fun g => by simp, hΦ φ hφ⟩
  | zero => exact ⟨1, one_ne_zero, 0, fun g => by simp, fun g h _ => rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨u, hu, f, hf, hfN⟩ := ihx
    obtain ⟨v, hv, f', hf', hf'N⟩ := ihy
    refine ⟨u * v, mul_ne_zero hu hv, fun g => v * f g + u * f' g, fun g => ?_, fun g h m => by simp [hfN g h m, hf'N g h m]⟩
    simp only [map_add, map_mul, hf, hf', Pi.add_apply]; ring
  | smul a x _ ih =>
    obtain ⟨u, hu, f, hf, hfN⟩ := ih
    obtain ⟨⟨c, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors K) a
    have hb0 : (b : K) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    refine ⟨b * u, mul_ne_zero hb0 hu, fun g => c * f g, fun g => ?_, fun g h m => by simp [hfN g h m]⟩
    simp only at hb
    simp only [map_mul, hf, Pi.smul_apply, smul_eq_mul]
    rw [← hb]; ring
end


theorem exists_deform {G : Type} [Group G] {K : Type} [CommRing K] [IsDomain K] [CharZero K] {n : ℕ}
    (ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (s : Submodule.span (FractionRing K) (Set.range fun g => (ρ g).map (algebraMap K (FractionRing K))) = ⊤)
    (τ : G → K) (c : ∀ g h, τ (g * h) = τ (h * g))
    (H : frobSum (fun g => (inl (ρ g).trace + inr (τ g) : DualNumber K)) (n + 2) = 0)
    (N : Set G) (hN : ∀ h ∈ N, ρ h = 1) (hτ : ∀ g, ∀ h ∈ N, τ (g * h) = τ g) :
    ∃ u : K, u ≠ 0 ∧ ∃ ρ' : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K),
      (∀ g, (ρ' g).map fst = ρ g) ∧ (∀ g, (ρ' g).trace = inl (ρ g).trace + inr (u * τ g)) ∧ ∀ h ∈ N, ρ' h = 1 := by
  classical
  let k := FractionRing K
  let a : K →+* k := algebraMap K k
  have ha : Function.Injective a := IsFractionRing.injective K k
  haveI : CharZero k := charZero_of_injective_algebraMap ha
  let ρk : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) k := (RingHom.mapMatrix a).toMonoidHom.comp ρ
  have hρk : ∀ g, ρk g = (ρ g).map a := fun g => rfl
  have trk : ∀ g, (ρk g).trace = a (ρ g).trace := fun g => by
    rw [hρk, Matrix.trace, Matrix.trace, map_sum]; rfl
  have sk : Submodule.span k (Set.range ρk) = ⊤ := s
  have Hk0 : frobSum (fun g => (inl (ρk g).trace + inr (a (τ g)) : DualNumber k)) (n + 2) = 0 := by
    funext g
    have e := congrArg (fun F => dualFrac (F g)) H
    simp only [Pi.zero_apply, map_zero] at e
    rw [frobSum_map] at e
    rw [Pi.zero_apply, ← e]
    congr 1; funext x
    simp only [Function.comp_apply, trk, dualFrac_apply, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add]
    rfl
  have Hk : frobSum (fun g => (inl (ρk g).trace + inr (a (τ g)) : DualNumber k)) (Fintype.card (Fin (n + 1)) + 1) = 0 := by
    rw [Fintype.card_fin]; exact Hk0
  obtain ⟨d, hd, htr, hsp⟩ := exists_cocycle ρk sk (a ∘ τ) (fun g h => by simp [c]) Hk
  let Φ : Set (G → K) := {φ | ∃ x, φ = (fun g => τ (x * g)) ∨ φ = fun g => (ρ (x * g)).trace}
  have hΦ : ∀ φ ∈ Φ, ∀ g, ∀ h ∈ N, φ (g * h) = φ g := by
    rintro φ ⟨x, rfl | rfl⟩ g h m
    · simp only [← mul_assoc, hτ _ h m]
    · simp only [← mul_assoc, map_mul, hN h m, mul_one]
  have hsub : {f : G → k | ∃ x, f = (fun g => (a ∘ τ) (x * g)) ∨ f = fun g => (ρk (x * g)).trace} ⊆
      (fun φ : G → K => a ∘ φ) '' Φ := by
    rintro f ⟨x, rfl | rfl⟩
    · exact ⟨_, ⟨x, .inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨x, .inr rfl⟩, funext fun g => (trk _).symm⟩
  have hb : ∀ i j, ∃ u : K, u ≠ 0 ∧ ∃ f' : G → K, (∀ g, a (f' g) = a u * d g i j) ∧ ∀ g, ∀ h ∈ N, f' (g * h) = f' g :=
    fun i j => exists_bound N Φ hΦ (Submodule.span_mono hsub (hsp i j))
  choose U hU F hF hFN using hb
  let u : K := ∏ q : Fin (n + 1) × Fin (n + 1), U q.1 q.2
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hU q.1 q.2
  let W : Fin (n + 1) → Fin (n + 1) → K := fun i j => ∏ q ∈ Finset.univ.erase (i, j), U q.1 q.2
  have hW : ∀ i j, U i j * W i j = u := fun i j =>
    Finset.mul_prod_erase Finset.univ (fun q : Fin (n + 1) × Fin (n + 1) => U q.1 q.2) (Finset.mem_univ (i, j))
  let Δ : G → Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun g => Matrix.of fun i j => W i j * F i j g
  have hΔ : ∀ g i j, a (Δ g i j) = a u * d g i j := fun g i j => by
    simp only [Δ, Matrix.of_apply, map_mul, hF, ← hW i j]; ring
  have hΔmap : ∀ g, (Δ g).map a = a u • d g := fun g => by
    ext i j; simp [hΔ]
  have d1 : d 1 = 0 := by
    have := hd 1 1
    simp only [mul_one, map_one, one_mul] at this
    have h2 : d 1 + d 1 = d 1 + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  have hΔmul : ∀ g h, Δ (g * h) = Δ g * ρ h + ρ g * Δ h := fun g h => by
    apply Matrix.map_injective ha
    change (Δ (g * h)).map a = (Δ g * ρ h + ρ g * Δ h).map a
    rw [Matrix.map_add _ (map_add a), Matrix.map_mul, Matrix.map_mul, hΔmap, hΔmap, hΔmap, hd, ← hρk, ← hρk]
    rw [smul_add, Matrix.smul_mul, Matrix.mul_smul]
  have hΔ1 : Δ 1 = 0 := by
    apply Matrix.map_injective ha
    change (Δ 1).map a = (0 : Matrix _ _ K).map a
    rw [hΔmap, d1, smul_zero, Matrix.map_zero _ (map_zero a)]
  have hΔN : ∀ h ∈ N, Δ h = 0 := fun h m => by
    have : Δ (1 * h) = Δ 1 := by ext i j; simp only [Δ, Matrix.of_apply, hFN i j 1 h m]
    rwa [one_mul, hΔ1] at this
  let ρ'f : G → Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K) := fun g => Matrix.of fun i j => inl (ρ g i j) + inr (Δ g i j)
  have fst_mul : ∀ x y : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K), (x * y).map fst = x.map fst * y.map fst :=
    fun x y => by ext i j; simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  have snd_mul : ∀ x y : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K), (x * y).map snd =
      x.map fst * y.map snd + x.map snd * y.map fst := fun x y => by
    ext i j; simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, mul_comm]
  have ext' : ∀ x y : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K), x.map fst = y.map fst → x.map snd = y.map snd → x = y :=
    fun x y h1 h2 => by
      ext i j
      · exact congrFun (congrFun h1 i) j
      · exact congrFun (congrFun h2 i) j
  have ρf : ∀ g, (ρ'f g).map fst = ρ g := fun g => by ext i j; simp [ρ'f]
  have ρs : ∀ g, (ρ'f g).map snd = Δ g := fun g => by ext i j; simp [ρ'f]
  let ρ' : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K) :=
    { toFun := ρ'f
      map_one' := ext' _ _ (by rw [ρf, map_one]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp)
        (by rw [ρs, hΔ1]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp)
      map_mul' := fun g h => ext' _ _ (by rw [fst_mul, ρf, ρf, ρf, map_mul]) (by rw [snd_mul, ρf, ρf, ρs, ρs, ρs, hΔmul]; exact add_comm _ _) }
  refine ⟨u, hu, ρ', ρf, fun g => ?_, fun h m => ?_⟩
  · ext
    · simp [ρ', ρ'f, Matrix.trace, TrivSqZeroExt.fst_sum]
    · simp only [ρ', ρ'f, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace, Matrix.diag, Matrix.of_apply, TrivSqZeroExt.snd_sum,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      apply ha
      rw [map_sum, map_mul]
      simp only [hΔ]
      rw [← Finset.mul_sum]
      congr 1
      have := htr g
      simp only [Matrix.trace, Matrix.diag, Function.comp_apply] at this
      exact this
  · show ρ'f h = 1
    exact ext' _ _ (by rw [ρf, hN h m]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp)
      (by rw [ρs, hΔN h m]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp)

end ArtinAllFieldsProofs.GaloisDeformationChart
