import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.FrattiniAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem locallyConstant_zmodHom_eq_one_of_mem (hF : ProP p F) (hfr : Surf p (⊤ : Subgroup F))
    (t : F →* Multiplicative (ZMod (p ^ 1))) (ht : IsLocallyConstant t) :
    ∀ x ∈ LevelKernelClosure p 1 (⊤ : Subgroup F), t x = 1 := by
  have hAb := (surfaceGroupSecondMoment_holds p F (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hF hfr) ⊤ isOpen_univ).1
  have hk : LevelKernelClosure p 1 (⊤ : Subgroup F) ≤ t.ker := by
    rw [LevelKernelClosure, Subgroup.closure_le]
    intro x hx
    exact hAb.2 1 (t.comp (⊤ : Subgroup F).subtype)
      (ht.comp_continuous continuous_subtype_val) ⟨x, Subgroup.mem_top x⟩ hx
  exact fun x hx => hk hx

theorem continuous_mulAut_pow₇ (φ : MulAut F) (hφ : Continuous φ) (n : ℕ) : Continuous ⇑(φ ^ n) := by
  have : ⇑(φ ^ n) = (⇑φ)^[n] := funext (mulAut_pow_apply_eq_iterate₂ φ n)
  rw [this]
  exact hφ.iterate n

theorem surf_uniq {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hs : SurfSys p V g a b)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) (y₁ y₂ : V →* P)
    (h1 : IsLocallyConstant y₁) (h2 : IsLocallyConstant y₂) (ha : ∀ i, y₁ (a i) = y₂ (a i))
    (hb : ∀ i, y₁ (b i) = y₂ (b i)) : y₁ = y₂ := by
  obtain ⟨-, hrel, hu⟩ := hs
  have hr : (List.ofFn fun i => y₁ (a i) * y₁ (b i) * (y₁ (a i))⁻¹ * (y₁ (b i))⁻¹).prod = 1 := by
    have := congrArg y₁ hrel
    rw [map_one, map_list_prod] at this
    simpa [List.map_ofFn, Function.comp_def] using this
  exact (hu P hP _ _ hr).unique ⟨h1, fun i => rfl, fun i => rfl⟩
    ⟨h2, fun i => (ha i).symm, fun i => (hb i).symm⟩

theorem exists_pow_trivial_mod_open_normal₂ (hF : ProP p F) (hfr : Surf p (⊤ : Subgroup F)) (φ : MulAut F)
    (hφ : Continuous φ) (N : Subgroup F) [N.Normal] (hN : IsOpen (N : Set F)) :
    ∃ r : ℕ, 0 < r ∧ ∀ x : F, x⁻¹ * (φ ^ r) x ∈ N := by
  obtain ⟨g, a, b, hs⟩ := hfr
  obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hF N hN
  let ev : ℕ → (Fin g → F ⧸ N) × (Fin g → F ⧸ N) := fun k =>
    (fun i => (((φ ^ k) (a i : F) : F) : F ⧸ N), fun i => (((φ ^ k) (b i : F) : F) : F ⧸ N))
  obtain ⟨k, l, hkl, he⟩ := Finite.exists_ne_map_eq_of_infinite ev
  have key : ∀ k l, ev k = ev l → ∀ x : F,
      (((φ ^ k) x : F) : F ⧸ N) = (((φ ^ l) x : F) : F ⧸ N) := by
    intro k l he x
    have hu := surf_uniq p hs (F ⧸ N) hpg
      ((QuotientGroup.mk' N).comp (((φ ^ k : MulAut F)).toMonoidHom.comp
        (⊤ : Subgroup F).subtype))
      ((QuotientGroup.mk' N).comp (((φ ^ l : MulAut F)).toMonoidHom.comp
        (⊤ : Subgroup F).subtype))
      (isLocallyConstant_mk_comp_of_continuous N hN _ (continuous_mulAut_pow₇ φ hφ k)) (isLocallyConstant_mk_comp_of_continuous N hN _ (continuous_mulAut_pow₇ φ hφ l))
      (fun i => congrFun (congrArg Prod.fst he) i) (fun i => congrFun (congrArg Prod.snd he) i)
    exact DFunLike.congr_fun hu ⟨x, Subgroup.mem_top x⟩
  have step : ∀ m r : ℕ, 0 < r → ev m = ev (r + m) →
      ∃ r : ℕ, 0 < r ∧ ∀ x : F, x⁻¹ * (φ ^ r) x ∈ N := by
    intro m r hr he
    refine ⟨r, hr, fun x => ?_⟩
    have := key m (r + m) he ((φ ^ m).symm x)
    rw [pow_add, MulAut.mul_apply, MulEquiv.apply_symm_apply] at this
    exact QuotientGroup.eq.1 this
  rcases lt_or_gt_of_ne hkl with h1 | h1
  · exact step k (l - k) (Nat.sub_pos_of_lt h1) (by rw [Nat.sub_add_cancel h1.le]; exact he)
  · exact step l (k - l) (Nat.sub_pos_of_lt h1) (by rw [Nat.sub_add_cancel h1.le]; exact he.symm)

theorem pro_of_continuous_of_inv_mul_mem (hF : ProP p F) (hfr : Surf p (⊤ : Subgroup F)) (φ : MulAut F)
    (hφ : Continuous φ) (hI : ∀ x : F, x⁻¹ * φ x ∈ LevelKernelClosure p 1 (⊤ : Subgroup F)) : Pro p φ := by
  intro N hN hNn
  obtain ⟨r, hr, hrN⟩ := exists_pow_trivial_mod_open_normal₂ p hF hfr φ hφ N hN
  let N' : Subgroup F := ⨅ i : Fin r, N.comap (φ ^ (i : ℕ)).toMonoidHom
  have hmem : ∀ x, x ∈ N' ↔ ∀ i : Fin r, (φ ^ (i : ℕ)) x ∈ N := by
    intro x
    simp [N', Subgroup.mem_iInf]
  have hN'N : N' ≤ N := fun x hx => by simpa using (hmem x).1 hx ⟨0, hr⟩
  have hN'o : IsOpen (N' : Set F) := by
    have : (N' : Set F) = ⋂ i : Fin r, (⇑(φ ^ (i : ℕ))) ⁻¹' (N : Set F) := by
      ext x
      simp only [SetLike.mem_coe, hmem, Set.mem_iInter, Set.mem_preimage]
    rw [this]
    exact isOpen_iInter_of_finite fun i => hN.preimage (continuous_mulAut_pow₇ φ hφ _)
  have hN'n : N'.Normal := by
    constructor
    intro n hn g
    rw [hmem] at hn ⊢
    intro i
    rw [map_mul, map_mul, map_inv]
    exact hNn.conj_mem _ (hn i) _
  have hkeep : N' ≤ N'.comap φ.toMonoidHom := by
    intro x hx
    rw [hmem] at hx
    rw [Subgroup.mem_comap, hmem]
    intro i
    have e1 : (φ ^ (i : ℕ)) (φ.toMonoidHom x) = (φ ^ ((i : ℕ) + 1)) x := by
      rw [pow_succ φ, MulAut.mul_apply]
      rfl
    rw [e1]
    by_cases hi : (i : ℕ) + 1 < r
    · exact hx ⟨_, hi⟩
    · have hir : (i : ℕ) + 1 = r := by omega
      rw [hir]
      have h0 : x ∈ N := by simpa using hx ⟨0, hr⟩
      have := N.mul_mem h0 (hrN x)
      simpa using this
  obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hF N' hN'o
  let α0 : F ⧸ N' →* F ⧸ N' := QuotientGroup.map N' N' φ.toMonoidHom hkeep
  have hsurj : Function.Surjective α0 := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H x => exact ⟨((φ.symm x : F) : F ⧸ N'), by simp [α0]⟩
  have hbij : Function.Bijective α0 := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  let α : MulAut (F ⧸ N') := MulEquiv.ofBijective α0 hbij
  have hαmk : ∀ x : F, α (x : F ⧸ N') = ((φ x : F) : F ⧸ N') := fun x => rfl
  have hαχ : ∀ (χ : F ⧸ N' →* Multiplicative (ZMod (p ^ 1))) y, χ (α y) = χ y := by
    intro χ y
    induction y using QuotientGroup.induction_on with
    | H x =>
      rw [hαmk]
      have ht : IsLocallyConstant (χ.comp (QuotientGroup.mk' N')) := (isLocallyConstant_quotientGroup_mk N' hN'o).comp χ
      have := locallyConstant_zmodHom_eq_one_of_mem p hF hfr (χ.comp (QuotientGroup.mk' N')) ht _ (hI x)
      simp only [MonoidHom.comp_apply, map_mul, map_inv] at this
      rw [inv_mul_eq_one] at this
      exact this.symm
  obtain ⟨e, he⟩ := burnside_exists_pow_prime_pow_eq_one₂ p hpg α hαχ
  have hpow : ∀ n : ℕ, ∀ x : F, (α ^ n) (x : F ⧸ N') = (((φ ^ n) x : F) : F ⧸ N') := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ α n, MulAut.mul_apply, hαmk, ih, pow_succ φ n, MulAut.mul_apply]
  refine ⟨e, fun x => ?_⟩
  have h1 := hpow (p ^ e) x
  rw [he, MulAut.one_apply] at h1
  exact hN'N (QuotientGroup.eq.1 h1)
end

theorem pro_main : AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceActionContinuousProP p := by
  intro H0 F _ _ _ _ _ _ ρ hG σ
  obtain ⟨-, -, hF, hfr, hAct, -⟩ := hG
  have hc : Continuous (ρ σ) := by
    have h2 : Continuous (fun x : F => ((σ, x) : H0 × F)) := by fun_prop
    exact hAct.comp h2
  exact ⟨hc, fun hσ => pro_of_continuous_of_inv_mul_mem p hF hfr (ρ σ) hc hσ.2⟩

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
