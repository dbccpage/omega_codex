import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.FixedClassRepresentative
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.GaloisPart01

noncomputable section

open Classical

namespace PadicSections.G.ApproximationDivisibleProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.ClassMapAdditivity PadicSections.G.ClassesOverSubfield PadicSections.G.FixedPointsRadicial

theorem adicApproximationDivisible_of_no (hNo : JacobianGaloisConjunction) : PadicSections.G.ClassesOverSubfield.AdicApproximationDivisible := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ n _ ι₀ Ψ hl hZt hTl S hSc q a c ha hkill y N₀ σ₀ hyS hN₀
    hσ₀ hσ₀y
  have hl' : l.Prime := Fact.out
  have hc0 := PadicSections.G.Products₂.c0 p K k Ω hp hU
  have hclk := PadicSections.G.SectionZeroSetInvariance.cl_k0 hU
  set M := k0 K k Ω ⊔ T.fl y with hMdef
  have hkM : k0 K k Ω ≤ M := le_sup_left
  have hyM : T.fl y ≤ M := le_sup_right
  obtain ⟨L'', hL'', hsup, halg⟩ := hc0.2.2.1 (k0 K k Ω) (T.fl y) hclk.2
    (lt_of_le_of_lt (hT.o5b y) (Cardinal.nat_lt_aleph0 h))
  have hout : ∀ x : ThetaQuotientGroup T, cl T (Quotient.out x) = x := fun x => Quotient.out_eq x
  have hcln : ∀ (m : ℕ) (X : T.M), cl T (m • X) = m • cl T X :=
    fun m X => map_nsmul (QuotientAddGroup.mk' T.Λ) m X
  have hsmn : ∀ (σ : Ω ≃ₐ[K] Ω) (m : ℕ) (X : T.M), σ • (m • X) = m • (σ • X) := fun σ m X =>
    map_nsmul (DistribMulAction.toAddMonoidHom T.M σ) m X
  obtain ⟨F₁, hF₁k, -, hstab⟩ := PadicSections.G.GaloisPart01.anA hNo p K k Ω hp hU h T hT S hSc
  have hSst : ∀ σ : Ω ≃ₐ[K] Ω, Fix (k0 K k Ω) σ → ∀ X : T.M, cl T X ∈ S → cl T (σ • X) ∈ S := by
    intro σ hσ X hX
    have h1 := hstab σ (fun b hb => hσ b (hF₁k hb)) (cl T X) hX
    have h2 : act T σ (cl T X) = cl T (σ • X) := cl_smul hT σ (Quotient.out_eq (cl T X))
    rw [← h2]; exact h1
  have hHomσ : ∀ u ∈ Hom k T T, ∀ σ : Ω ≃ₐ[K] Ω, Fix (k0 K k Ω) σ → ∀ X : T.M,
      u (cl T (σ • X)) = cl T (σ • Quotient.out (u (cl T X))) := fun u hu σ hσ X =>
    (hu X _ (Quotient.out_eq _).symm).1 σ hσ
  have hρy : ∀ ρ : Ω ≃ₐ[K] Ω, (∀ b ∈ M, ρ b = b) → cl T (ρ • y) = cl T y := fun ρ hρ =>
    QuotientAddGroup.eq_iff_sub_mem.mpr (hT.o5e y ρ (fun b hb => hρ b (hyM hb)))
  have hρk : ∀ ρ : Ω ≃ₐ[K] Ω, (∀ b ∈ M, ρ b = b) → Fix (k0 K k Ω) ρ := fun ρ hρ b hb => hρ b (hkM hb)
  have hfixed : ∀ x : ThetaQuotientGroup T, (∀ ρ : Ω ≃ₐ[K] Ω, (∀ b ∈ M, ρ b = b) → cl T (ρ • Quotient.out x) = x) →
      ∃ e : ℕ, OvL T M (p ^ e • x) := by
    intro x hx
    obtain ⟨e, he⟩ := fixed_rep hp hU hT hL'' hsup halg (Quotient.out x) (fun ρ hρ => by
      rw [hx ρ hρ, hout])
    exact ⟨e, p ^ e • Quotient.out x, by rw [hcln, hout], he⟩
  set P := classesOverSubgroup hT M with hPdef
  have hai : ∀ i, ∃ e : ℕ, p ^ e • a i (cl T y) ∈ P := by
    intro i
    refine hfixed (a i (cl T y)) (fun ρ hρ => ?_)
    rw [← hHomσ _ (ha i) ρ (hρk ρ hρ), hρy ρ hρ]
  choose ei hei using hai
  set e := Finset.univ.sup ei with hedef
  have hze : ∀ i, p ^ e • a i (cl T y) ∈ P := by
    intro i
    have hle : ei i ≤ e := Finset.le_sup (Finset.mem_univ i)
    rw [show e = (e - ei i) + ei i by omega, pow_add, mul_smul]
    exact P.nsmul_mem (hei i) _
  refine ⟨e, hze, fun m => ?_⟩
  set A : ThetaQuotientGroup T →+ ThetaQuotientGroup T := ∑ i, ((PadicInt.appr (c i) m : ℕ) : ℤ) • a i with hAdef
  have hA : A ∈ Hom k T T := hom_sum hT _ a ha
  have hAapp : ∀ x, A x = ∑ i, PadicInt.appr (c i) m • a i x := by
    intro x
    rw [hAdef, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [AddMonoidHom.smul_apply, natCast_zsmul]
  set τ : Ω ≃ₐ[K] Ω := σ₀⁻¹ with hτdef
  have hτ1 : Fix (k0 K k Ω) τ := by
    intro b hb
    calc τ b = τ (σ₀ b) := by rw [hσ₀ b hb]
      _ = b := by rw [hτdef, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hτ : ∀ j : ℕ, Fix (k0 K k Ω) (τ ^ j) := by
    intro j
    induction j with
    | zero => intro b _; rw [pow_zero, AlgEquiv.one_apply]
    | succ j ih => intro b hb; rw [pow_succ, AlgEquiv.mul_apply, hτ1 b hb, ih b hb]
  have hyτ : cl T (l ^ N₀ • (τ • y)) = cl T y := by
    have h1 : τ • (σ₀ • y - l ^ N₀ • y) ∈ T.Λ := (hT.o4 τ).1 _ hσ₀y
    rw [smul_sub, ← mul_smul, hτdef, inv_mul_cancel, one_smul, hsmn] at h1
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [← neg_sub]; exact T.Λ.neg_mem h1
  have hiter : ∀ j : ℕ, cl T (l ^ (j * N₀) • ((τ ^ j) • y)) = cl T y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e1 : l ^ ((j + 1) * N₀) • ((τ ^ (j + 1)) • y) = l ^ (j * N₀) • ((τ ^ j) • (l ^ N₀ • (τ • y))) := by
        rw [hsmn, smul_smul, ← pow_add, pow_succ, mul_smul]
        congr 2; ring
      rw [e1, hcln, cl_smul hT (τ ^ j) hyτ, ← hcln, ih]
  set y' := l ^ (m * N₀ - m) • ((τ ^ m) • y) with hy'def
  have hly' : cl T (l ^ m • y') = cl T y := by
    rw [hy'def, smul_smul, ← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right m hN₀)]
    exact hiter m
  have hy'S : cl T y' ∈ S := by rw [hy'def, hcln]; exact S.nsmul_mem (hSst _ (hτ m) y hyS) _
  have hkill' : ∀ δ ∈ S, l ^ m • δ = 0 → A δ = 0 := by
    intro δ hδS hδ
    obtain ⟨v, rfl⟩ := (hTl.2.1 δ).2 ⟨m, hδ⟩
    have hint : ∀ i, ι₀ ((c i : ℚ_[l]) • v) = PadicInt.appr (c i) m • ι₀ v := by
      intro i
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec m (c i))
      have hc : (c i : ℚ_[l]) = ((PadicInt.appr (c i) m : ℕ) : ℚ_[l]) + (d : ℚ_[l]) * (l : ℚ_[l]) ^ m := by
        have := congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) hd
        simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at this
        linear_combination -this
      have h0 : ι₀ ((l : ℚ_[l]) ^ m • v) = 0 := by
        rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, hδ]
      have h0' : ι₀ ((d : ℚ_[l]) • ((l : ℚ_[l]) ^ m • v)) = 0 := by
        apply (hTl.1 _).2
        intro j
        have := (hTl.1 _).1 h0 j
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [norm_mul]
        exact mul_le_one₀ d.2 (norm_nonneg _) this
      rw [hc, add_smul, mul_smul, map_add, h0', add_zero, Nat.cast_smul_eq_nsmul, map_nsmul]
    rw [hAapp, ← hkill v hδS]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hint, map_nsmul]
  obtain ⟨f, hf⟩ := hfixed (A (cl T y')) (fun ρ hρ => by
    rw [← hHomσ A hA ρ (hρk ρ hρ)]
    have hδS : cl T (ρ • y') - cl T y' ∈ S := S.sub_mem (hSst ρ (hρk ρ hρ) _ hy'S) hy'S
    have hδ : l ^ m • (cl T (ρ • y') - cl T y') = 0 := by
      rw [smul_sub, ← hcln, ← hcln, ← hsmn, cl_smul hT ρ hly', hly', hρy ρ hρ, sub_self]
    have h5 := hkill' _ hδS hδ
    rw [map_sub, sub_eq_zero] at h5
    exact h5)
  set w := p ^ e • A (cl T y') with hwdef
  have hlw : l ^ m • A (cl T y') = A (cl T y) := by rw [← map_nsmul, ← hcln, hly']
  have hX2 : l ^ m • w ∈ P := by
    rw [hwdef, smul_comm, hlw, hAapp, Finset.smul_sum]
    exact P.sum_mem (fun i _ => by rw [smul_comm]; exact P.nsmul_mem (hze i) _)
  have hwP : w ∈ P := by
    by_cases hfe : f ≤ e
    · rw [hwdef, show e = (e - f) + f by omega, pow_add, mul_smul]; exact P.nsmul_mem hf _
    · push Not at hfe
      have hcop : Nat.Coprime (p ^ (f - e)) (l ^ m) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl').mpr hl.symm)
      have hg := Nat.gcd_eq_gcd_ab (p ^ (f - e)) (l ^ m)
      rw [hcop] at hg
      have e1 : w = Nat.gcdA (p ^ (f - e)) (l ^ m) • (p ^ (f - e) • w) +
          Nat.gcdB (p ^ (f - e)) (l ^ m) • (l ^ m • w) := by
        rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul]
        rw [show Nat.gcdA (p ^ (f - e)) (l ^ m) * ((p ^ (f - e) : ℕ) : ℤ) +
            Nat.gcdB (p ^ (f - e)) (l ^ m) * ((l ^ m : ℕ) : ℤ) = 1 by push_cast at hg ⊢; linarith]
        rw [one_smul]
      have e2 : p ^ (f - e) • w = p ^ f • A (cl T y') := by
        rw [hwdef, smul_smul, ← pow_add, show f - e + e = f by omega]
      rw [e1, e2]
      exact P.add_mem (P.zsmul_mem hf _) (P.zsmul_mem hX2 _)
  refine ⟨w, hwP, ?_⟩
  rw [← hAapp, ← hlw, hwdef, smul_comm]

end PadicSections.G.ApproximationDivisibleProof
