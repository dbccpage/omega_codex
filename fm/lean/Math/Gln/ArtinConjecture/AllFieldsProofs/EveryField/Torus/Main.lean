import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Torus.Existence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Torus.CompanionMonomials
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open scoped Classical
namespace ArtinAllFieldsProofs.TorusCharacters
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology
open ArtinSoluble.L.Blk (weilToGalois recip weil deg mono)
open ArtinAllFields.EF
open ArtinAllFields.EF.MC (unitLog₂ fixingCyclotomicCharacter)
open ArtinAllFields.EF.LocalAtP (IsOrd nrm)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]
  {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}

theorem seven : 7 ≤ p := Fact.out

theorem nonempty_dir : Nonempty (Companions₂.Dir 𝒯 t) := by
  obtain ⟨κ, h1, h2, h3⟩ := exists_dir (𝒯 := 𝒯)
  exact ⟨⟨κ, h1, h2, 0, fun u hu => by
    show (κ (𝒯.S.π u) : ℂ_[p]) = _
    rw [h3 u hu]; simp [mono], fun _ _ => rfl⟩⟩

theorem collisionCount_le_one {ν : Type} [Fintype ν] {w : ν → ℤ} (h : w.Injective) : Companions₂.collisionCount t m w ≤ 1 := by
  unfold Companions₂.collisionCount
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hi j hj
  apply h
  have e := hi.1.trans hj.1.symm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_right_inj] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) e

theorem exists_top_char {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} (o : IsOrd V w) (one : ∀ g, ‖V g ⊤ ⊤ - 1‖ < 1) :
    ∃ δ : K.fixingSubgroup →ₜ* (C : Type)ˣ, ∀ g, (δ g : C) = V g ⊤ ⊤ := by
  have mul (g h) : V (g * h) ⊤ ⊤ = V g ⊤ ⊤ * V h ⊤ ⊤ := by
    rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single (⊤ : Fin N)]
    · intro j _ ne
      rcases lt_or_gt_of_ne (fun e : w ⊤ = w j => by have := o.gap ne.symm; simp [e] at this) with l | l
      · rw [o.tri g _ _ l, zero_mul]
      · rw [o.tri h _ _ l, mul_zero]
    · simp
  let f : K.fixingSubgroup →* (C : Type) := MonoidHom.mk ⟨fun g => V g ⊤ ⊤, by simp⟩ mul
  exact ⟨⟨f.toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (o.cont.matrix_elem ⊤ ⊤)⟩, fun g => rfl⟩

theorem mono_const (k : ℤ) (u : Kˣ) : mono (fun _ : Emb p K => k) u = mono 1 u ^ k := by
  rw [← mono_zsmul]; congr 1; funext; simp

theorem mono_one_norm (u : Kˣ) : mono 1 u = algebraMap ℚ_[p] (PadicAlgCl p) (Algebra.norm ℚ_[p] (u : K)) := by
  rw [Algebra.norm_eq_prod_embeddings]
  simp [mono]

theorem exists_comp (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) {V : MatRep K.fixingSubgroup (Fin N) C} {w} (o : IsOrd V w) (one : ∀ g, ‖V g ⊤ ⊤ - 1‖ < 1)
    {a : Emb p K} (h : a ∉ cmType K t) (b : ℤ) : ∃ (m : Emb p K → ℤ) (γ : Companions₂.Path 𝒯 t C m), (∀ σ ∈ cmType K t, b ≤ m σ) ∧ Companions₂.High t m w ∧ Companions₂.IsComp t m a (w 0) ∧
    ∀ s, γ.χ (𝒯.π (weilToGalois s)) * V (weilToGalois s) ⊤ ⊤ = algebraMap _ C (Blk.mono (m · + w ⊤) (recip s)) := by
  have p7 : 7 ≤ p := seven
  let _ : NormedAlgebra ℚ_[p] (C : Type) := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨δ, hδ⟩ := exists_top_char o one
  have wt0 (s : weil K) (d : deg s.1 = 0) : (δ (weilToGalois s) : C) = algebraMap _ C (mono 1 (recip s) ^ w ⊤) := by
    rw [hδ, o.wt s d, nrm, map_zpow₀]
  have atUnit {u : Kˣ} (hu : ‖(u : K)‖ = 1) : (δ (art K u) : C) = algebraMap _ C (mono 1 u ^ w ⊤) := by
    obtain ⟨s, hs⟩ := Blk.recip_surjective u
    have d0 : deg s.1 = 0 := by
      have := Blk.norm_recip s
      rw [hs, hu, one_pow, eq_comm, zpow_eq_one_iff_right₀ p.cast_nonneg (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_eq_zero] at this
      exact this
    have e : artin K u = QuotientGroup.mk (weilToGalois s) := (Blk.recip_eq_iff s u).1 hs
    rw [← (ArtinSoluble.L.onUnits_eq δ (artin_eq_mk_art u)).symm.trans (ArtinSoluble.L.onUnits_eq δ e) |>.symm, wt0 s d0, hs]
  obtain ⟨χδ, hχδ⟩ := exists_chr (𝒯 := 𝒯) δ (fun g => by rw [hδ]; exact one g) fun u hu f => Units.ext (by
    rw [atUnit (Pow.norm_of_sub_one hu), mono_one_norm, norm_tors (by omega) hu f, map_one, one_zpow, map_one, Units.val_one])
  obtain ⟨a', τ, g, ne, ha', hτ, hg⟩ := exists_thirds (by omega) mu t h
  obtain ⟨μ, μa, μ0, μpr, μtors⟩ := exists_mu a a' g ne fun σ hσ e => by
    have : σ = τ := AlgHom.ext fun x => by
      rw [← hg, ← DFunLike.congr_fun e x]; simpa using (deg_gal g⁻¹ (σ x)).symm
    rcases hσ with rfl | rfl
    · exact h (this ▸ hτ)
    · exact ha' (this ▸ hτ)
  obtain ⟨L₀, hd, hL₀⟩ := exists_images (K := K)
  obtain ⟨M, hM, hex⟩ := exists_exponent L₀
  let c : ℤ := 1 - w 0 + w ⊤
  let R : Finset (Emb p K) := cmType K t
  let S : Finset (Emb p K) := (Finset.univ \ R).erase a
  let k : Emb p K → ℤ := fun σ => if σ ∈ R then S.card else if σ = a then 0 else -R.card
  have R0 : 0 < R.card := Finset.card_pos.2 ⟨τ, hτ⟩
  have S0 : 0 < S.card := Finset.card_pos.2 ⟨a', by simp [S, R, ne, ha']⟩
  have k0 : ∑ σ, k σ = 0 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ R), Finset.sum_congr rfl (fun σ hσ => if_pos hσ : ∀ σ ∈ R, k σ = (S.card : ℤ)), Finset.sum_const,
      ← Finset.add_sum_erase _ _ (show a ∈ Finset.univ \ R by simp [R, h]),
      Finset.sum_congr rfl (fun σ hσ => by
        obtain ⟨e₁, e₂⟩ := Finset.mem_erase.1 hσ
        show (if σ ∈ R then (S.card : ℤ) else if σ = a then 0 else -(R.card : ℤ)) = _
        rw [if_neg (Finset.mem_sdiff.1 e₂).2, if_neg e₁] : ∀ σ ∈ S, k σ = -(R.card : ℤ)),
      Finset.sum_const]
    simp [k, R, h]; ring
  let B : ℕ := ∑ σ, (c * μ σ).natAbs + b.natAbs + c.natAbs + ∑ i, (w i).natAbs + (w ⊤).natAbs + 3
  let n : Emb p K → ℤ := c • μ + M • ((B : ℤ) • k)
  have hn : ∀ σ, n σ = c * μ σ + M * (B * k σ) := fun σ => by simp [n]
  have n0 : ∑ σ, n σ = 0 := by simp [hn, Finset.sum_add_distrib, ← Finset.mul_sum, μ0, k0]
  have small (u : Kˣ) : ‖mono ((B : ℤ) • k) u‖ = 1 := mono_zero_sum (by simp [← Finset.mul_sum, k0]) u
  have npr (u : Kˣ) : ‖mono n u - 1‖ < 1 := by
    rw [Blk.SecAux.mono_add, mono_zsmul, mono_smul]
    exact mul_sub_one' (zpow_sub_one (μpr u) c) (hex ⟨_, mono_mem hL₀ _ u⟩ (small u)).1
  have ntors (u : Kˣ) (f : IsOfFinOrder u) : mono n u = 1 := by
    obtain ⟨d, d0, hd⟩ := f.exists_pow_eq_one
    rw [Blk.SecAux.mono_add, mono_zsmul, mono_smul, μtors u f, one_zpow, one_mul]
    exact congrArg Subtype.val ((hex ⟨_, mono_mem hL₀ _ u⟩ (small u)).2 ⟨d, d0, Subtype.ext (by
      show mono ((B : ℤ) • k) u ^ d = 1
      rw [← mono_pow, hd, mono_one])⟩)
  obtain ⟨χn, -, hχn, hχn'⟩ := exists_mono_chr (𝒯 := 𝒯) (C : Type) n npr ntors
  let m : Emb p K → ℤ := fun σ => n σ - w ⊤
  have mm : (fun σ => m σ + w ⊤) = n := funext fun σ => by simp [m]
  obtain ⟨D⟩ := nonempty_dir (𝒯 := 𝒯) (t := t)
  have val (g) : ((χn * χδ⁻¹) g : C) = χn g * ((χδ g : C))⁻¹ := by
    rw [← Units.val_inv_eq_inv_val]; rfl
  have centre : LocalAtP.OfType ((χn * χδ⁻¹).comp 𝒯.S.π) m := fun u hu => by
    show (((χn * χδ⁻¹) (𝒯.S.π u)) : C) = _
    rw [val, hχn, pi_unit u, hχδ, atUnit hu, ← map_inv₀, ← map_mul, ← zpow_neg, ← mono_const, ← Blk.SecAux.mono_add]
    refine congrArg _ (congrArg (fun f => mono f u) (funext fun σ => ?_))
    simp [m, sub_eq_add_neg]
  have bd (σ : Emb p K) : (c * μ σ).natAbs ≤ ∑ σ, (c * μ σ).natAbs :=
    Finset.single_le_sum (f := fun σ => (c * μ σ).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)
  have big : (B : ℤ) ≤ M * (B * S.card) ∧ (B : ℤ) ≤ M * (B * R.card) := by
    have hM' : 1 ≤ (M : ℤ) := by omega
    exact ⟨le_trans (le_mul_of_one_le_right (Int.natCast_nonneg B) (by omega : (1 : ℤ) ≤ S.card)) (le_mul_of_one_le_left (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hM'),
      le_trans (le_mul_of_one_le_right (Int.natCast_nonneg B) (by omega : (1 : ℤ) ≤ R.card)) (le_mul_of_one_le_left (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hM')⟩
  refine ⟨m, { toDir := D, χ := χn * χδ⁻¹, centre := centre }, ?_, ?_, ⟨h, ?_, ?_⟩, fun s => ?_⟩
  · intro σ hσ
    have e : k σ = S.card := if_pos hσ
    have := bd σ
    simp only [m, hn, e]; omega
  · intro σ hσ i
    have e : k σ = S.card := if_pos hσ
    have := bd σ
    have : (w i).natAbs ≤ ∑ i, (w i).natAbs := Finset.single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [m, hn, e]; omega
  · have e : k a = 0 := by simp [k, R, h]
    simp only [m, hn, e, μa]; simp [c]
  · intro σ hσ hne
    have e : k σ = -(R.card : ℤ) := by simp [k, R, hσ, hne]
    have := bd σ
    have : (w 0).natAbs ≤ ∑ i, (w i).natAbs := Finset.single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin N))
    simp only [m, hn, e, mul_neg]; omega
  · show ((χn * χδ⁻¹) (𝒯.π (weilToGalois s)) : C) * V (weilToGalois s) ⊤ ⊤ = _
    rw [val, hχn' (recip s) _ ((Blk.recip_eq_iff s _).1 rfl), hχδ, ← hδ, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one, mm]

end ArtinAllFieldsProofs.TorusCharacters
