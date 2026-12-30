import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart

theorem span_frac {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {𝔭 𝔶 : Ideal R} [𝔭.IsPrime] [𝔶.IsPrime]
    (le : 𝔭 ≤ 𝔶) {G : Type} (f : G → Matrix ι ι R)
    (h : ∃ u ∉ 𝔶, ∀ y ∈ (⊤ : Submodule R (Matrix ι ι R)), u • y ∈ Submodule.span R (Set.range f) ⊔ 𝔶 • ⊤) :
    Submodule.span (FractionRing (R ⧸ 𝔭))
      (Set.range fun g => (f g).map (algebraMap (R ⧸ 𝔭) (FractionRing (R ⧸ 𝔭)) ∘ Ideal.Quotient.mk 𝔭)) = ⊤ := by
  classical
  obtain ⟨u, hu, hy⟩ := h
  set Sp := Submodule.span R (Set.range f)
  let Q := Matrix ι ι R ⧸ Sp
  let φ : Module.End R Q := u • LinearMap.id
  have hr : LinearMap.range φ ≤ 𝔶 • ⊤ := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Sp q
    have := hy y Submodule.mem_top
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 this
    have : φ (Submodule.Quotient.mk y) = Sp.mkQ b := by
      simp only [φ, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← Submodule.Quotient.mk_smul, Submodule.mkQ_apply, Submodule.Quotient.eq, ← e, add_sub_cancel_right]
      exact ha
    rw [this]
    have hm : Sp.mkQ b ∈ Submodule.map Sp.mkQ (𝔶 • ⊤) := Submodule.mem_map_of_mem hb
    rw [Submodule.map_smul''] at hm
    exact Submodule.smul_mono le_rfl le_top hm
  obtain ⟨P, hPm, -, hPc, hP⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R φ 𝔶 hr
  set s := P.eval u
  have hφ : φ = algebraMap R (Module.End R Q) u := by
    refine LinearMap.ext fun x => ?_
    rw [Module.algebraMap_end_apply]; rfl
  have hs0 : ∀ y : Matrix ι ι R, s • y ∈ Sp := fun y => by
    have := LinearMap.congr_fun hP (Submodule.Quotient.mk y)
    rw [hφ, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, Module.algebraMap_end_apply,
      LinearMap.zero_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have hsy : s ∉ 𝔶 := by
    intro hs
    have hd : s - u ^ P.natDegree ∈ 𝔶 := by
      show P.eval u - _ ∈ 𝔶
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, one_mul, add_sub_cancel_right]
      refine 𝔶.sum_mem fun k hk => 𝔶.mul_mem_right _ ?_
      have hk' : 0 < P.natDegree - k := Nat.sub_pos_of_lt (Finset.mem_range.1 hk)
      exact Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 hk') (hPc k)
    exact hu ((Ideal.IsPrime.mem_of_pow_mem inferInstance _) (by simpa using 𝔶.sub_mem hs hd))
  have hsp : s ∉ 𝔭 := fun h => hsy (le h)
  set k := FractionRing (R ⧸ 𝔭)
  let a : R →+* k := (algebraMap (R ⧸ 𝔭) k).comp (Ideal.Quotient.mk 𝔭)
  have ha0 : a s ≠ 0 := by
    simp only [a, RingHom.comp_apply]
    rw [Ne, IsFractionRing.to_map_eq_zero_iff (R := R ⧸ 𝔭) (K := k), Ideal.Quotient.eq_zero_iff_mem]
    exact hsp
  set W := Submodule.span k (Set.range fun g => (f g).map (algebraMap (R ⧸ 𝔭) k ∘ Ideal.Quotient.mk 𝔭))
  have hmap : ∀ y ∈ Sp, y.map a ∈ W := fun y hy' => by
    induction hy' using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simpa using W.zero_mem
    | add x y _ _ hx hy => simpa [Matrix.map_add] using W.add_mem hx hy
    | smul r x _ hx =>
      have : (r • x).map a = a r • x.map a := by ext; simp
      rw [this]; exact W.smul_mem _ hx
  rw [eq_top_iff]
  intro y _
  rw [Matrix.matrix_eq_sum_single y]
  refine W.sum_mem fun i _ => W.sum_mem fun j _ => ?_
  have e : Matrix.single i j (y i j) = (y i j * (a s)⁻¹) • (Matrix.single i j s).map a := by
    ext i' j'
    simp only [Matrix.single_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp [ha0]
  rw [e]
  refine W.smul_mem _ (hmap _ ?_)
  have := hs0 (Matrix.single i j 1)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

end ArtinAllFieldsProofs.GaloisDeformationChart
