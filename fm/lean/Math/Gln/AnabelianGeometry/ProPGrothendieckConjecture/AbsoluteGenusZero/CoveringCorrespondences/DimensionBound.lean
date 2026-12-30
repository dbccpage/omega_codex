import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountOverGroundField

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial IntermediateField

theorem s3_main (s1 : S1) {p : ℕ} [hp : Fact p.Prime] {G E M : Type} [Group G] [AddCommGroup E]
    [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] (C : Cy p G E) (g : G → End ℚ_[p] M)
    (L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E)) (S : Set G) (d : G) (m N : ℕ) (h : C.DeterminantHypotheses g L S d m N)
    {F : Type} [Field F] [Algebra ℚ_[p] F] (ι : F →ₐ[ℚ_[p]] End ℚ_[p] M) (ζ : F) (hζ : ι ζ = g d)
    (hH : ∀ f, ∀ σ ∈ C.H, Commute (ι f) (g σ))
    (hI : ∀ σ ∈ C.I, ∀ f, ∃ f', ι f' = g σ * ι f * g σ⁻¹) (f : F) :
    ∃ c : ℚ_[p][X], f = aeval ζ c := by
  obtain ⟨D, hD⟩ : ∃ D, D = Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) := ⟨_, rfl⟩
  obtain ⟨hM, hDr, hDE, -, sep, -, hE⟩ := s1 p G E M C g L S d m N h D hD
  obtain ⟨-, ⟨fd, hbij, g1, gm⟩, ⟨hSI, hdS, td, hΦ, hgd⟩, -, ⟨-, hLE, hKp⟩, j, hjL, hj0, γ, tl⟩ := h
  have nM : Nontrivial M := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hj0 (LinearMap.ext fun x => by rw [Subsingleton.elim x 0]; simp)
  have hi : Injective ι := ι.toRingHom.injective
  have fF : FiniteDimensional ℚ_[p] F := FiniteDimensional.of_injective ι.toLinearMap hi
  have hpos := finrank_pos (R := ℚ_[p]) (M := M)
  have fD : FiniteDimensional ℚ_[p] D := Module.finite_of_finrank_pos (by omega)
  have hLD : ∀ x ∈ L, x ∈ D := fun x hx => hD ▸ Submodule.subset_span hx
  have hst : ∀ f : End ℚ_[p] (M →ₗ[ℚ_[p]] E), (∀ x ∈ L, f x ∈ L) → ∀ x ∈ D, f x ∈ D := by
    intro f hf
    have : Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) ≤ D.comap f :=
      Submodule.span_le.2 fun x hx => hLD _ (hf x hx)
    intro x hx
    exact this (hD ▸ hx)
  have hFD : ∀ f, ∀ x ∈ D, LinearMap.lcomp ℚ_[p] E (ι f) x ∈ D := by
    intro f x hx
    have hx' : x ∈ C.EquivariantMaps₂ g := hDE ▸ hx
    refine hDE.ge fun σ hσ => LinearMap.ext fun y => ?_
    have a1 : ι f (g σ y) = g σ (ι f y) := LinearMap.congr_fun (hH f σ hσ).eq y
    have a2 : x (g σ (ι f y)) = C.t σ (x (ι f y)) := LinearMap.congr_fun (hx' σ hσ) _
    change x (ι f (g σ y)) = C.t σ (x (ι f y))
    rw [a1, a2]
  have hfix : ∀ f, (∀ σ ∈ C.I, Commute (g σ) (ι f)) → ∃ c : ℚ_[p][X], f = aeval ζ c := by
    intro f hf
    obtain ⟨c, hc⟩ := hE (LinearMap.lcomp ℚ_[p] E (ι f)) fun x hx =>
      ⟨hFD f x hx, fun i => rfl, fun σ hσ => LinearMap.ext fun y =>
        congrArg (fun z => C.t σ⁻¹ (x z)) (LinearMap.congr_fun (hf σ (hSI hσ)).eq y)⟩
    refine ⟨c, hi (LinearMap.ext fun y => sub_eq_zero.1 (sep _ fun x hx => ?_))⟩
    rw [← aeval_algHom_apply, hζ, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun (hc x (hLD x hx)) y
  have ginv : ∀ σ ∈ C.I, g σ⁻¹ * g σ = 1 := fun σ hσ => by
    rw [← gm _ (inv_mem hσ) _ hσ, inv_mul_cancel, g1]
  have ginv' : ∀ σ ∈ C.I, g σ * g σ⁻¹ = 1 := fun σ hσ => by
    rw [← gm _ hσ _ (inv_mem hσ), mul_inv_cancel, g1]
  have hτ : ∀ σ ∈ C.I, ∃ τ : F ≃ₐ[ℚ_[p]] F, τ ζ = ζ ∧ ∀ f, ι (τ f) * g σ = g σ * ι f := by
    intro σ hσ
    obtain ⟨τ, ht⟩ := s3_conj ι _ _ (ginv' σ hσ) (ginv σ hσ) (hI σ hσ)
    refine ⟨τ, hi ?_, fun f => by rw [ht, mul_assoc, ginv σ hσ, mul_one]⟩
    rw [ht, hζ, (hgd σ hσ).eq, mul_assoc, ginv' σ hσ, mul_one]
  have hfix' : ∀ f, (∀ τ : F ≃ₐ[ℚ_[p]] F, τ ζ = ζ → τ f = f) → ∃ c : ℚ_[p][X], f = aeval ζ c :=
    fun f hf => hfix f fun σ hσ => by
      obtain ⟨τ, h1, h2⟩ := hτ σ hσ
      have := h2 f
      rw [hf τ h1] at this
      exact this.symm
  have hgal := s3_gal (k := ℚ_[p]) ζ fun f hf => by
    obtain ⟨c, rfl⟩ := hfix' f hf
    exact algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
  have hΦ' : aeval ζ (cyclotomic (p ^ (m + 1)) ℚ_[p]) = 0 := hi (by
    rw [← aeval_algHom_apply, hζ, ← map_cyclotomic _ (algebraMap ℤ ℚ_[p]), aeval_map_algebraMap, hΦ,
      map_zero])
  have hK : finrank ℚ_[p] ℚ_[p]⟮ζ⟯ = p ^ m * (p - 1) := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral ζ),
      ← minpoly.eq_of_irreducible_of_monic (s1_irr p m) hΦ' (cyclotomic.monic _ _),
      natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]
  have hKF := Module.finrank_mul_finrank ℚ_[p] ℚ_[p]⟮ζ⟯ F
  rw [hK] at hKF
  rw [hM] at hpos
  have hφ : 0 < p ^ m * (p - 1) := Nat.pos_of_mul_pos_left hpos
  have hdv : finrank ℚ_[p]⟮ζ⟯ F ∣ N := by
    have := s3_dvd ι
    rw [hM, ← hKF, mul_comm N] at this
    exact Nat.dvd_of_mul_dvd_mul_left hφ this
  have hN : ∀ σ ∈ C.I, ∀ f, ι f * g (σ ^ N) = g (σ ^ N) * ι f := by
    intro σ hσ f
    obtain ⟨τ, h1, h2⟩ := hτ σ hσ
    have h3 : ∀ n : ℕ, ι ((τ ^ n) f) * g (σ ^ n) = g (σ ^ n) * ι f := by
      intro n
      induction n with
      | zero => simp [g1]
      | succ n ih =>
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, gm _ hσ _ (pow_mem hσ n), ← mul_assoc, h2,
          mul_assoc, ih, mul_assoc]
    obtain ⟨e, he⟩ := hdv
    have := h3 N
    rwa [show τ ^ N = 1 by rw [he, pow_mul, hgal τ h1, one_pow]] at this
  let ρ : F →ₐ[ℚ_[p]] End ℚ_[p] D :=
    { toFun := fun f => (LinearMap.lcomp ℚ_[p] E (ι f)).restrict (hFD f)
      map_one' := by ext x y; simp
      map_mul' := fun a b => by ext x y; simp [mul_comm a b]
      map_zero' := by ext x y; simp
      map_add' := fun a b => by ext x y; simp
      commutes' := fun a => by ext x y; simp [Algebra.algebraMap_eq_smul_one] }
  have hρ : ∀ f x, (ρ f x).1 = x.1 ∘ₗ ι f := fun _ _ => rfl
  let T : S → End ℚ_[p] D := fun σ => (twistedActionOnMaps C g σ).restrict
    (hst _ fun x hx => (hKp x hx).2 σ (hSI σ.2))
  let Q : Fin 2 → End ℚ_[p] D := fun i => (LinearMap.llcomp ℚ_[p] M E E (C.q i)).restrict
    (hst _ fun x hx => (hKp x hx).1 i)
  have hT : ∀ σ x, (T σ x).1 = twistedActionOnMaps C g σ x := fun _ _ => rfl
  have hdI := hSI hdS
  have td' : C.t d⁻¹ = 1 := by
    have := C.mul.2 _ hdI _ (inv_mem hdI)
    rw [mul_inv_cancel, C.mul.1, td, one_mul] at this
    exact this.symm
  have hpow : ∀ (a : ℕ) x, twistedActionOnMaps C g (d ^ a) x = x ∘ₗ g d ^ a := by
    intro a
    induction a with
    | zero => intro x; rw [pow_zero, pow_zero, twistedActionOnMaps_one C g g1]; rfl
    | succ a ih =>
      intro x
      rw [pow_succ, twistedActionOnMaps_mul C g gm (pow_mem hdI _) hdI, ih, twistedActionOnMaps_apply, td', pow_succ]; rfl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  have hn : p ^ (m + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have : NeZero ((p ^ (m + 1) : ℕ) : F) := ⟨by exact_mod_cast hn⟩
  have hpr : IsPrimitiveRoot ζ (p ^ (m + 1)) := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic _ (algebraMap ℚ_[p] F), IsRoot, eval_map_algebraMap,
      hΦ']
  have key := s3_mid ρ N Q
    (fun i x y e => Subtype.ext (LinearMap.ext fun z =>
      ((End.isUnit_iff _).1 (C.anticommutingUnits.1 i).1).1 (LinearMap.congr_fun (congrArg Subtype.val e) z)))
    (by ext x y; exact LinearMap.congr_fun C.anticommutingUnits.2 (x.1 y)) (fun i f => rfl)
    (fun s => T (γ s) ⟨j, hLD j hjL⟩)
    (fun s e => hj0 (by
      have c1 := hSI (γ s).2
      have e' : twistedActionOnMaps C g (γ s) j = 0 := congrArg Subtype.val e
      rw [← twistedActionOnMaps_one C g g1 j, ← mul_inv_cancel (γ s).1, twistedActionOnMaps_mul C g gm c1 (inv_mem c1), e', map_zero]))
    (fun i i' hi => by
      obtain ⟨σ, hσI, hσ, a, ha, hs⟩ := tl i i' hi
      have c2 := hSI hσ
      have hw : ∀ f, Commute (T ⟨_, hσ⟩) (ρ f) := fun f => by
        ext x y
        exact congrArg (fun z => C.t (σ ^ N)⁻¹ (x.1 z)) (LinearMap.congr_fun (hN σ hσI f) y)
      refine ⟨T ⟨_, hσ⟩, fun s => (ζ ^ a s)⁻¹, hw, fun e => ?_, fun e => ha ?_, fun s => ?_⟩
      · ext x y
        exact LinearMap.congr_fun ((C.anticommutingUnits.1 e).2 _ (inv_mem c2)).eq (x.1 (g (σ ^ N) y))
      · rw [hpr.eq_orderOf]
        exact (hpr.isOfFinOrder hn).pow_eq_pow_iff_modEq.1 (inv_injective e)
      have c1 := hSI (γ s).2
      have c3 : d ^ a s * (γ s * σ ^ N * (γ s).1⁻¹) ∈ C.I :=
        mul_mem (pow_mem hdI _) (mul_mem (mul_mem c1 c2) (inv_mem c1))
      have e1 : twistedActionOnMaps C g (d ^ a s * (γ s * σ ^ N * (γ s).1⁻¹)) j = j := by
        rw [twistedActionOnMaps_apply, hs s _ rfl, ← LinearMap.comp_assoc, ← End.mul_eq_comp,
          ← C.mul.2 _ (inv_mem c3) _ c3, inv_mul_cancel, C.mul.1]
        rfl
      have e2 : T ⟨_, hσ⟩ (ρ (ζ ^ a s) (T (γ s) ⟨j, hLD j hjL⟩)) = T (γ s) ⟨j, hLD j hjL⟩ := by
        refine Subtype.ext ?_
        have e3 : twistedActionOnMaps C g (γ s) j ∘ₗ g d ^ a s = twistedActionOnMaps C g (γ s) (twistedActionOnMaps C g (d ^ a s) j) := by
          rw [hpow]
          ext y
          exact congrArg (fun z => C.t (γ s).1⁻¹ (j z))
            (LinearMap.congr_fun ((hgd _ c1).pow_right (a s)).eq y)
        rw [hT, hρ, hT, map_pow, hζ]
        dsimp only
        rw [e3]
        conv_rhs => rw [← e1]
        rw [← twistedActionOnMaps_mul C g gm c3 c1, ← twistedActionOnMaps_mul C g gm c1 c2,
          ← twistedActionOnMaps_mul C g gm (pow_mem hdI _) (mul_mem c1 c2)]
        congr 2
        group
      conv_rhs => rw [← e2]
      rw [← End.mul_apply (ρ _), ← (hw _).eq, End.mul_apply, ← End.mul_apply (ρ _), ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ (hpr.ne_zero hn)), map_one, End.one_apply])
  rw [hDr, ← hKF] at key
  have ht1 : finrank ℚ_[p]⟮ζ⟯ F = 1 := by
    have := finrank_pos (R := ℚ_[p]⟮ζ⟯) (M := F)
    have : finrank ℚ_[p]⟮ζ⟯ F ≤ 1 := Nat.le_of_mul_le_mul_left (c := N * (p ^ m * (p - 1)))
      (by nlinarith) hpos
    omega
  refine hfix' f fun τ h1 => ?_
  have := hgal τ h1
  rw [ht1, pow_one] at this
  rw [this]; rfl

theorem s3_of (s1 : S1) : S3 := by
  intro p hp G E M _ _ _ _ _ C g L S d m N h F hF hd hc f hf
  letI := hF.toField
  obtain ⟨c, hc⟩ := s3_main s1 C g L S d m N h F.val ⟨_, hd⟩ rfl (fun f => (hc f f.2).1)
    (fun σ hσ f => ⟨⟨_, (hc f f.2).2 σ hσ⟩, rfl⟩) ⟨f, hf⟩
  have : f = aeval (g d) c := (congrArg F.val hc).trans (aeval_algHom_apply F.val _ c).symm
  rw [this]
  exact aeval_mem_adjoin_singleton _ _
end ProPGrothendieck.AbsoluteGenusZero.N
