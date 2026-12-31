import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Torus.MonomialTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace ArtinAllFieldsProofs.TorusCharacters
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology
open ArtinSoluble.L.Blk (weilToGalois recip weil deg mono gal Weil)
open ArtinAllFields.EF
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : Companions₂.Torus K}

theorem exists_moving (hp : 3 ≤ p) {z : PadicAlgCl p} (hz : z ^ p = 1) (ne : z ≠ 1) :
    ∃ v : Weil p, deg v = 0 ∧ gal v z ≠ z := by
  have hd : FiniteDimensional ℚ_[p] (⊥ : PField p) := Module.finite_of_finrank_eq_succ IntermediateField.finrank_bot
  have p2 : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by norm_num) d; omega
  have n2 : ‖(2 : ℚ_[p])‖ = 1 := by
    exact_mod_cast Padic.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 p2)
  let u : (⊥ : PField p)ˣ := .mk0 (algebraMap ℚ_[p] _ 2) ((map_ne_zero _).2 (norm_ne_zero_iff.1 (by rw [n2]; exact one_ne_zero)))
  obtain ⟨w, hw⟩ := Blk.recip_surjective u
  have hu : ‖(u : (⊥ : PField p))‖ = 1 := by
    show ‖algebraMap ℚ_[p] _ (2 : ℚ_[p])‖ = 1
    rw [norm_algebraMap', n2]
  have d0 : deg w.1 = 0 := by
    have := Blk.norm_recip w
    rw [hw, hu, one_pow, eq_comm, zpow_eq_one_iff_right₀ p.cast_nonneg (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_eq_zero] at this
    exact this
  have c := Blk.algNorm_recip w
  rw [hw, d0, zpow_zero, mul_one] at c
  have c' : ((Blk.cyc w.1 : ℤ_[p]) : ℚ_[p]) = 2 := by
    rw [← c]
    show Algebra.norm ℚ_[p] (algebraMap ℚ_[p] (⊥ : PField p) 2) = 2
    rw [Algebra.norm_algebraMap, IntermediateField.finrank_bot, pow_one]
  have c2 : (Blk.cyc w.1 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) := PadicInt.ext (by rw [PadicInt.coe_natCast]; exact_mod_cast c')
  refine ⟨w.1, d0, fun e => ne ?_⟩
  have s : gal w.1 z = z ^ (PadicInt.toZModPow 1 (Blk.cyc w.1 : ℤ_[p])).val :=
    cyclotomicCharacter.spec p (n := 1) (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p) (gal w.1)) z (by simpa using hz)
  rw [c2, map_natCast, e, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt (by omega)] at s
  have z0 : z ≠ 0 := by rintro rfl; rw [zero_pow (Fact.out : p.Prime).ne_zero] at hz; exact zero_ne_one hz
  exact (mul_left_cancel₀ z0 (by rw [mul_one, ← sq]; exact s)).symm

theorem deg_mul' (v w : Weil p) : deg (v * w) = deg v + deg w := rfl

theorem norm_gal (g : PadicAbsoluteGaloisGroup₂ p) (x : PadicAlgCl p) : ‖g x‖ = ‖x‖ := (spectralNorm_eq_of_equiv g x).symm

theorem inv_sub_one' {x : PadicAlgCl p} (h : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by rw [Pow.inv_sub_one h]; exact h

theorem zpow_sub_one {x : PadicAlgCl p} (h : ‖x - 1‖ < 1) (j : ℤ) : ‖x ^ j - 1‖ < 1 := by
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [zpow_natCast]; exact (Pow.pow_sub_one_le h.le le_rfl n).trans_lt h
  · rw [zpow_neg, zpow_natCast]; exact inv_sub_one' ((Pow.pow_sub_one_le h.le le_rfl n).trans_lt h)

theorem mul_sub_one' {x y : PadicAlgCl p} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hy)
  rwa [norm_mul, Pow.norm_of_sub_one hy, mul_one]

theorem div_sub_one {x y : PadicAlgCl p} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x / y - 1‖ < 1 := by
  rw [div_eq_mul_inv]; exact mul_sub_one' hx (inv_sub_one' hy)

theorem deg_gal (w : Weil p) (x : PadicAlgCl p) : gal w⁻¹ (gal w x) = x := by
  rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]

theorem exists_thirds [HasQuad K] (hp : 3 ≤ p) (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (t : Bool) {a : Emb p K} (h : a ∉ cmType K t) :
    ∃ (a' : Emb p K) (τ : Emb p K) (g : Weil p), a' ≠ a ∧ a' ∉ cmType K t ∧ τ ∈ cmType K t ∧ ∀ x : K, gal g (a x) = τ x := by
  obtain ⟨w, hw⟩ := Blk.exists_weil_emb a
  obtain ⟨g, hg⟩ := Blk.deg_surjective (p := p) 1
  obtain ⟨ζ, hζ⟩ := mu
  have hz := hζ.map_of_injective a.toRingHom.injective
  obtain ⟨v, dv, mv⟩ := exists_moving hp hz.pow_eq_one (hz.ne_one (by omega))
  have sa : side a = !(deg w).bodd := Blk.side_eq hw
  have ca (σ : Emb p K) : σ ∈ cmType K t ↔ side σ = t := by simp [cmType]
  let a' : Emb p K := (gal v).toAlgHom.comp a
  let τ : Emb p K := (gal g).toAlgHom.comp a
  have s' : side a' = side a := by
    rw [sa, Blk.side_eq (σ := a') (w := v * w) fun x => by rw [map_mul, AlgEquiv.mul_apply, hw]; rfl, deg_mul', dv, zero_add]
  have sτ : side τ = !side a := by
    rw [sa, Blk.side_eq (σ := τ) (w := g * w) fun x => by rw [map_mul, AlgEquiv.mul_apply, hw]; rfl, deg_mul', hg]
    cases hb : (deg w).bodd <;> simp [Int.bodd_add, hb]
  rw [ca] at h
  refine ⟨a', τ, g, fun e => mv (DFunLike.congr_fun e ζ), by rw [ca, s']; exact h, ?_, fun x => rfl⟩
  rw [ca, sτ]
  cases ht : t <;> cases hs : side a <;> simp_all

theorem mono_single (σ : Emb p K) (j : ℤ) (u : Kˣ) : mono (Pi.single σ j) u = σ (u : K) ^ j := by
  rw [mono, Finset.prod_eq_single σ (fun τ _ ne => by rw [Pi.single_eq_of_ne ne, zpow_zero]) (by simp), Pi.single_eq_same]

theorem mono_neg (m : Emb p K → ℤ) (u : Kˣ) : mono (-m) u = (mono m u)⁻¹ := by
  simp [mono, zpow_neg, Finset.prod_inv_distrib]

theorem mono_zsmul (c : ℤ) (m : Emb p K → ℤ) (u : Kˣ) : mono (c • m) u = mono m u ^ c := by
  rw [mono, mono, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun σ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem exists_mu (a a' : Emb p K) (g : Weil p) (ne : a' ≠ a)
    (h'' : ∀ σ : Emb p K, σ = a ∨ σ = a' → (gal g⁻¹).toAlgHom.comp σ ≠ a) :
    ∃ μ : Emb p K → ℤ, μ a = 1 ∧ ∑ σ, μ σ = 0 ∧ (∀ u : Kˣ, ‖mono μ u - 1‖ < 1) ∧ ∀ u : Kˣ, IsOfFinOrder u → mono μ u = 1 := by
  obtain ⟨L, hd, hL⟩ := exists_images (K := K)
  obtain ⟨M, hM, hex⟩ := exists_exponent L
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨j, hj⟩ := rootsOfUnity.integer_power_of_ringEquiv M (gal g).toRingEquiv
  let F := (gal g⁻¹ : PadicAbsoluteGaloisGroup₂ p)
  let b : Emb p K := F.toAlgHom.comp a
  let b' : Emb p K := F.toAlgHom.comp a'
  let ν : Emb p K → ℤ := Pi.single a 1 + -Pi.single a' 1
  let μ : Emb p K → ℤ := ν + -(j • (Pi.single b 1 + -Pi.single b' 1))
  have hν (u : Kˣ) : mono ν u = a (u : K) / a' (u : K) := by
    rw [Blk.SecAux.mono_add, mono_neg, mono_single, mono_single, zpow_one, zpow_one, div_eq_mul_inv]
  have hμ (u : Kˣ) : mono μ u = mono ν u / F (mono ν u) ^ j := by
    rw [show mono μ u = mono ν u * mono (-(j • (Pi.single b 1 + -Pi.single b' 1))) u from Blk.SecAux.mono_add _ _ u, mono_neg, mono_zsmul, hν,
      Blk.SecAux.mono_add, mono_neg, mono_single, mono_single, zpow_one, zpow_one, map_div₀]
    simp only [div_eq_mul_inv]
    rfl
  have root {x : PadicAlgCl p} (hx : x ^ M = 1) : x / F x ^ j = 1 := by
    have x0 : x ≠ 0 := by rintro rfl; rw [zero_pow hM.ne'] at hx; exact zero_ne_one hx
    have e : gal g x = x ^ j := by
      let X : rootsOfUnity M (PadicAlgCl p) := rootsOfUnity.mkOfPowEq x hx
      have := hj X
      simpa [X, rootsOfUnity.mkOfPowEq, Units.val_zpow_eq_zpow_val] using this
    have : F x ^ j = x := by
      rw [← map_zpow₀, ← e]; exact deg_gal g x
    rw [this, div_self x0]
  have nν (u : Kˣ) : ‖mono ν u‖ = 1 := mono_zero_sum (by simp [ν, Finset.sum_add_distrib, Finset.sum_pi_single']) u
  refine ⟨μ, ?_, ?_, fun u => ?_, fun u f => ?_⟩
  · have n1 : b ≠ a := h'' a (.inl rfl)
    have n2 : b' ≠ a := h'' a' (.inr rfl)
    simp [μ, ν, Pi.single_eq_of_ne n1.symm, Pi.single_eq_of_ne n2.symm, Pi.single_eq_of_ne ne.symm]
  · simp [μ, ν, Finset.sum_add_distrib, Finset.sum_pi_single', ← Finset.mul_sum]
  · let x : L := ⟨mono ν u, mono_mem hL ν u⟩
    obtain ⟨m, cop, v, hv⟩ := Vec.CoefficientExtension₂.teich p (u := Units.mk0 x fun e => by have := nν u; rw [show mono ν u = 0 from congrArg Subtype.val e, norm_zero] at this; exact zero_ne_one this) (nν u)
    have := Vec.CoefficientExtension₂.zpFinite p L
    obtain ⟨m, m0, hm⟩ : ∃ m, 0 < m ∧ ((mono ν u / (v.1 : L)) : PadicAlgCl p) ^ m = 1 := by
      refine ⟨m, Nat.pos_of_ne_zero ?_, ?_⟩
      · rintro rfl; exact (Fact.out : p.Prime).ne_one (Nat.coprime_zero_right p |>.1 cop)
      · have := congrArg (fun y : Lˣ => ((y : L) : PadicAlgCl p)) hv
        simpa [x] using this
    have one : ((v.1 : L) : PadicAlgCl p) ≠ 0 := fun e => v.1.ne_zero (Subtype.ext e)
    have vn : ‖((v.1 : L) : PadicAlgCl p) - 1‖ < 1 := v.2
    have nv := Pow.norm_of_sub_one vn
    have hM' : (mono ν u / (v.1 : L)) ^ M = 1 := by
      have := (hex (x / (v.1 : L)) (by show ‖mono ν u / ((v.1 : L) : PadicAlgCl p)‖ = 1; rw [norm_div, nν, nv, div_one])).2 ⟨m, m0, Subtype.ext hm⟩
      exact congrArg Subtype.val this
    have key : mono μ u = ((v.1 : L) : PadicAlgCl p) / F ((v.1 : L) : PadicAlgCl p) ^ j := by
      rw [hμ]
      generalize ((v.1 : L) : PadicAlgCl p) = y at one hM' ⊢
      have r := root hM'
      rw [map_div₀, div_zpow, div_div_div_comm] at r
      exact ((div_eq_one_iff_eq (div_ne_zero one (zpow_ne_zero _ ((map_ne_zero F).2 one)))).1 r)
    rw [key]
    have nf : ‖F ((v.1 : L) : PadicAlgCl p) - 1‖ < 1 := by
      rw [← map_one F, ← map_sub, norm_gal]; exact vn
    let _ : NormedAlgebra ℚ_[p] (PadicAlgCl p) := inferInstance
    exact div_sub_one vn (zpow_sub_one nf j)
  · obtain ⟨d, d0, hd⟩ := f.exists_pow_eq_one
    have e : mono ν u ^ d = 1 := by rw [← mono_pow, hd, mono_one]
    rw [hμ]
    exact root (congrArg Subtype.val ((hex ⟨_, mono_mem hL ν u⟩ (nν u)).2 ⟨d, d0, Subtype.ext e⟩))

end ArtinAllFieldsProofs.TorusCharacters
