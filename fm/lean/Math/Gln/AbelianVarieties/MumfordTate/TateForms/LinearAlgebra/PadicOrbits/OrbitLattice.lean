import Mathlib

open Matrix

namespace MumfordTateTateForms

section POrbitPadic

variable {p : ℕ} [hp : Fact p.Prime]

def CompatibleResidueSequences (p : ℕ) : Subring (∀ n : ℕ, ZMod (p ^ n)) where
  carrier := {x | ∀ m n (h : m ≤ n), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (x n) = x m}
  mul_mem' {a b} ha hb m n h := by
    simp only [Pi.mul_apply, map_mul]
    rw [ha m n h, hb m n h]
  one_mem' m n h := map_one _
  add_mem' {a b} ha hb m n h := by
    simp only [Pi.add_apply, map_add]
    rw [ha m n h, hb m n h]
  zero_mem' m n h := map_zero _
  neg_mem' {a} ha m n h := by
    simp only [Pi.neg_apply, map_neg]
    rw [ha m n h]

def POrbit_ev (p k : ℕ) : CompatibleResidueSequences p →+* ZMod (p ^ k) :=
  (Pi.evalRingHom (fun n => ZMod (p ^ n)) k).comp (CompatibleResidueSequences p).subtype

theorem castHom_comp_eval_zmod_pow (p : ℕ) : ∀ (k1 k2) (hk : k1 ≤ k2),
    (ZMod.castHom (pow_dvd_pow p hk) _).comp (POrbit_ev p k2) = POrbit_ev p k1 := by
  intro k1 k2 hk
  ext x
  exact x.2 k1 k2 hk

theorem POrbit_seq (s : ∀ a : ℕ, ZMod (p ^ a))
    (hs : ∀ a b (h : p ^ a ∣ p ^ b), ZMod.castHom h (ZMod (p ^ a)) (s b) = s a) :
    ∃ z : ℤ_[p], ∀ a, PadicInt.toZModPow a z = s a := by
  have hmem : s ∈ CompatibleResidueSequences p := fun m n h => hs m n (pow_dvd_pow p h)
  refine ⟨PadicInt.lift (castHom_comp_eval_zmod_pow p) ⟨s, hmem⟩, fun a => ?_⟩
  have := RingHom.congr_fun (PadicInt.lift_spec (castHom_comp_eval_zmod_pow p) a) ⟨s, hmem⟩
  simpa [POrbit_ev] using this

theorem POrbit_clear {ι : Type} [Fintype ι] (f : ι → ℚ_[p]) :
    ∃ m : ℕ, ∀ i, ‖(p : ℚ_[p]) ^ m * f i‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ i, ‖f i‖) (show (1 : ℝ) < p from mod_cast hp.out.one_lt)
  refine ⟨m, fun i => ?_⟩
  rw [norm_mul, Padic.norm_p_pow, _root_.zpow_neg, zpow_natCast]
  have hi : ‖f i‖ ≤ ∑ j, ‖f j‖ :=
    Finset.single_le_sum (f := fun j => ‖f j‖) (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := mod_cast hp.out.pos
    positivity
  rw [inv_mul_le_iff₀ hpos]
  linarith

theorem POrbit_coe_sum {ι : Type} (s : Finset ι) (f : ι → ℤ_[p]) :
    ((∑ i ∈ s, f i : ℤ_[p]) : ℚ_[p]) = ∑ i ∈ s, (f i : ℚ_[p]) :=
  map_sum (PadicInt.Coe.ringHom (p := p)) f s

theorem POrbit_lattice {Γ I : Type} [Fintype I] [DecidableEq I] (W : Γ → I → ℤ_[p]) {ρ : ℕ}
    (γ : Fin ρ → Γ) (hind : ∀ x : Fin ρ → ℤ_[p], ∑ k, x k • W (γ k) = 0 → ∀ k, x k = 0) :
    ∃ (ρ' : ℕ) (γ' : Fin ρ' → Γ) (c : ℕ) (V : I → Fin ρ' → ℤ_[p]), ρ ≤ ρ' ∧
      (∀ k j, ∑ x, W (γ' k) x * V x j = if k = j then (p : ℤ_[p]) ^ c else 0) ∧
      (∀ g, (p : ℤ_[p]) ^ c • W g = ∑ k, (∑ x, W g x * V x k) • W (γ' k)) := by
  classical
  set Wq : Γ → I → ℚ_[p] := fun g x => (W g x : ℚ_[p]) with hWq
  have hli : LinearIndependent ℚ_[p] (Wq ∘ γ) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq k
    obtain ⟨m, hm⟩ := POrbit_clear q
    let x : Fin ρ → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ m * q i, hm i⟩
    have hx : ∑ i, x i • W (γ i) = 0 := by
      funext t
      apply Subtype.ext
      have ht := congrFun hq t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hWq,
        Pi.zero_apply] at ht
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [POrbit_coe_sum]
      simp only [PadicInt.coe_mul, PadicInt.coe_zero, x]
      calc ∑ i, (p : ℚ_[p]) ^ m * q i * (W (γ i) t : ℚ_[p])
          = (p : ℚ_[p]) ^ m * ∑ i, q i * (W (γ i) t : ℚ_[p]) := by
            rw [Finset.mul_sum]; simp only [mul_assoc]
        _ = 0 := by rw [ht, mul_zero]
    have h0 := hind x hx k
    have h1 : (p : ℚ_[p]) ^ m * q k = 0 := by
      have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h0
      simpa [x] using this
    have hp0 : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    exact (mul_eq_zero.mp h1).resolve_left hp0
  have hγinj : Function.Injective γ := Function.Injective.of_comp hli.injective
  have hs : LinearIndepOn ℚ_[p] Wq (Set.range γ) := (linearIndepOn_range_iff hγinj Wq).mpr hli
  obtain ⟨b, -, hsb, hspan, hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  have hbli : LinearIndependent ℚ_[p] (fun g : b => Wq g) := hb
  haveI : Finite b := hbli.finite
  haveI : Fintype b := Fintype.ofFinite b
  let ρ' := Fintype.card b
  let e : Fin ρ' ≃ b := (Fintype.equivFin b).symm
  let γ' : Fin ρ' → Γ := fun k => (e k).1
  have hli' : LinearIndependent ℚ_[p] (fun k => Wq (γ' k)) := hbli.comp e e.injective
  have hρ : ρ ≤ ρ' := by
    have : Function.Injective (fun k : Fin ρ => (⟨γ k, hsb (Set.mem_range_self k)⟩ : b)) := by
      intro i j hij
      exact hγinj (congrArg Subtype.val hij)
    simpa [ρ'] using Fintype.card_le_of_injective _ this
  let Uq : Matrix (Fin ρ') I ℚ_[p] := fun k => Wq (γ' k)
  have hrank : Uq.rank = ρ' := by
    have := LinearIndependent.rank_matrix (M := Uq) hli'
    simpa using this
  have hsurj : ∀ y : Fin ρ' → ℚ_[p], ∃ Z : I → ℚ_[p], Uq *ᵥ Z = y := by
    have htop : LinearMap.range Uq.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    intro y
    have : y ∈ LinearMap.range Uq.mulVecLin := by rw [htop]; trivial
    obtain ⟨Z, hZ⟩ := this
    exact ⟨Z, hZ⟩
  choose Z hZ using fun j : Fin ρ' => hsurj (Pi.single j 1)
  obtain ⟨c, hc⟩ := POrbit_clear (fun jx : Fin ρ' × I => Z jx.1 jx.2)
  let V : I → Fin ρ' → ℤ_[p] := fun x j => ⟨(p : ℚ_[p]) ^ c * Z j x, hc (j, x)⟩
  have hVq : ∀ k j, ∑ x, Wq (γ' k) x * ((p : ℚ_[p]) ^ c * Z j x) =
      if k = j then (p : ℚ_[p]) ^ c else 0 := by
    intro k j
    have h1 := congrFun (hZ j) k
    simp only [mulVec, dotProduct, Uq] at h1
    calc ∑ x, Wq (γ' k) x * ((p : ℚ_[p]) ^ c * Z j x)
        = (p : ℚ_[p]) ^ c * ∑ x, Wq (γ' k) x * Z j x := by
          rw [Finset.mul_sum]; congr 1; funext x; ring
      _ = _ := by
          rw [h1, Pi.single_apply]
          split_ifs <;> simp
  refine ⟨ρ', γ', c, V, hρ, ?_, ?_⟩
  · intro k j
    apply Subtype.ext
    rw [POrbit_coe_sum]
    have e : ∀ x, ((W (γ' k) x * V x j : ℤ_[p]) : ℚ_[p]) = Wq (γ' k) x * ((p : ℚ_[p]) ^ c * Z j x) :=
      fun x => rfl
    rw [Finset.sum_congr rfl (fun x _ => e x), hVq k j]
    split_ifs <;> simp
  · intro g
    have hg : Wq g ∈ Submodule.span ℚ_[p] (Set.range fun k => Wq (γ' k)) := by
      have h1 : Wq g ∈ Submodule.span ℚ_[p] (Wq '' b) := hspan ⟨g, Set.mem_univ _, rfl⟩
      have h2 : Wq '' b = Set.range fun k => Wq (γ' k) := by
        ext y
        constructor
        · rintro ⟨g', hg', rfl⟩
          exact ⟨e.symm ⟨g', hg'⟩, by simp [γ']⟩
        · rintro ⟨k, rfl⟩
          exact ⟨γ' k, (e k).2, rfl⟩
      rwa [h2] at h1
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).mp hg
    have hcoef : ∀ k, ∑ x, Wq g x * ((p : ℚ_[p]) ^ c * Z k x) = q k * (p : ℚ_[p]) ^ c := by
      intro k
      rw [← hq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, hVq]
      simp
    funext t
    apply Subtype.ext
    have e1 : ((((p : ℤ_[p]) ^ c • W g) t : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ c * Wq g t := by
      simp [hWq]
    have e2 : (((∑ k, (∑ x, W g x * V x k) • W (γ' k)) t : ℤ_[p]) : ℚ_[p]) =
        ∑ k, (q k * (p : ℚ_[p]) ^ c) * Wq (γ' k) t := by
      rw [Finset.sum_apply, POrbit_coe_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, POrbit_coe_sum, ← hcoef k]
      rfl
    rw [e1, e2]
    have ht := congrFun hq t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ht
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

end POrbitPadic

end MumfordTateTateForms
