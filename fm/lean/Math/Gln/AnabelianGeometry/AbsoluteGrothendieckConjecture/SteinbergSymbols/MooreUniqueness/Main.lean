import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.MooreUniqueness.GradedPairingKey
namespace AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
noncomputable section
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ} {ζ : K}

theorem val_nsmul_inv_val_nsmul_powerClass {c : ZMod p} (hc : c ≠ 0) (w : UnitsModPowers K p) : c.val • (c⁻¹).val • w = w := by
  rw [← mul_nsmul', nsmul_powerClass_eq_mod_nsmul, ← ZMod.val_mul, mul_inv_cancel₀ hc, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt, one_nsmul]

theorem exists_pairing_of_steinberg_ne_zero (F : Fil p K ρ e ζ) (b : UnitsModPowers K p →+ UnitsModPowers K p →+ ZMod p) (hb : Steinberg p b)
    (hb0 : b ≠ 0) : ∃ om, Pair p K ρ (p * e) b om := by
  have hp := odd_p F.odd
  obtain ⟨π0, hπ0⟩ := F.unif
  obtain ⟨om0, hmem0, -, hspan0⟩ := F.top
  have hc : b om0 (cl p π0) ≠ 0 := by
    intro hc; apply hb0
    exact AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => steinberg_eq_zero_of_generator_uniformizer_eq_zero hp hb F hπ0 hmem0 hspan0 hc x y
  set c := b om0 (cl p π0) with hcdef
  set om := (c⁻¹).val • om0 with homdef
  have hmem : om ∈ U p K ρ (p * e) := AddSubgroup.nsmul_mem _ hmem0 _
  have hval : ∀ (x : K) (n : ℤ), x ≠ 0 → ‖x‖ = ρ ^ n → b om (cl p x) = (n : ZMod p) := by
    intro x n hx hn
    rw [homdef, map_nsmul, AddMonoidHom.nsmul_apply, steinberg_criticalLevel_eq_valuation_mul hp hb F hmem0 hπ0 hx hn, nsmul_eq_mul,
      ZMod.natCast_zmod_val, ← hcdef, mul_comm, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  have hone : b om (cl p π0) = 1 := by
    rw [hval π0 1 (uniformizer_ne_zero_of_base F.toBase hπ0) (by rw [zpow_one, hπ0])]; simp
  obtain ⟨C, hCle, hom⟩ := (mem_U F.pos F.lt (one_le_prime_mul_of_base F.toBase)).1 hmem
  have hC : ‖C‖ = ρ ^ (p * e) := by
    rcases hCle.lt_or_eq with hlt | heq
    · exfalso
      rw [hom, cl_top F.toFilB (norm_le_of_lt_nat F.toBase hlt)] at hone; simp at hone
    · exact heq
  have hspan : ∀ w ∈ U p K ρ (p * e), ∃ s : ℕ, w = s • om := by
    intro w hw
    obtain ⟨s, rfl⟩ := hspan0 w hw
    exact ⟨s * c.val, by rw [mul_nsmul', homdef, val_nsmul_inv_val_nsmul_powerClass hc]⟩
  refine ⟨om, ⟨hb, steinberg_apply_self hp hb, steinberg_skew_symm hp hb, ?_, ?_, hmem, hspan, hval,
    steinberg_unitFiltration_orthogonal hp hb F.toFilB F.pos F.lt, mem_unitFiltration_of_steinberg_orthogonal hp hb F hmem hval hC hom,
    steinberg_one_sub_one_sub_eq hp hb F.toFilB F.pos F.lt, one_sub_not_mem_unitFiltration_succ hp hb F hval hC hom⟩⟩
  · intro x hx
    have h := mem_unitFiltration_of_steinberg_orthogonal hp hb F hmem hval hC hom 1 x le_rfl (one_le_prime_mul_of_base F.toBase) (fun y _ => hx y)
    rw [Nat.add_sub_cancel] at h
    obtain ⟨s, rfl⟩ := hspan x h
    have h1 := hx (cl p π0)
    rw [map_nsmul, AddMonoidHom.nsmul_apply, hone, nsmul_eq_mul, mul_one,
      ZMod.natCast_eq_zero_iff] at h1
    rw [nsmul_powerClass_eq_mod_nsmul, Nat.eq_zero_of_dvd_of_lt (Nat.dvd_mod_iff dvd_rfl |>.2 h1) (Nat.mod_lt _ (Fact.out : p.Prime).pos), zero_nsmul]
  · intro b' hb'
    set d := b' om0 (cl p π0) * c⁻¹ with hd
    have hst : Steinberg p (b' - d.val • b) := by
      intro u v huv
      simp [hb' u v huv, hb u v huv]
    refine ⟨d, fun x y => ?_⟩
    have := steinberg_eq_zero_of_generator_uniformizer_eq_zero hp hst F hπ0 hmem0 hspan0 (by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
      rw [hd, ← hcdef, mul_assoc, inv_mul_cancel₀ hc, mul_one, sub_self]) x y
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val] at this
    exact sub_eq_zero.1 this

theorem nonzeroSteinbergFormStructure_holds : NonzeroSteinbergFormStructure p := fun _ _ _ _ _ _ F b hb hb0 => exists_pairing_of_steinberg_ne_zero F b hb hb0

theorem moore_of (h : ExistsFiltration p) : MooreSteinbergUniqueness p := by
  intro hp2 E _ ζ hζ b hb hb0
  obtain ⟨ρ, e, F⟩ := h hp2 E ζ hζ
  obtain ⟨om, P⟩ := exists_pairing_of_steinberg_ne_zero F b hb hb0
  exact ⟨P.nondeg, P.moore⟩
end
end AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
