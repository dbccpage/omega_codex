import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part34

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero.N

theorem t4_holds : S.T4 := by
  intro p hp G E M _ _ _ _ _ C n m b V _ _ _ ρ δ ς R g d s ϖ t S _ hinj hS h
  classical
  have hb : ∀ a, ∀ σ ∈ C.H, Bijective (ρ a σ) := fun a σ hσ => ((h a).1 σ hσ).1
  have hΦ : ∀ a, aeval (δ a) (cyclotomic (p ^ (m + 1)) ℤ) = 0 := fun a => (h a).2.2.2.2.1
  have hA : ∀ a r, finrank ℚ_[p] (V a) < r * (p ^ m * (p - 1)) →
      ∀ L : Fin r → Submodule (RationalSubfieldOfPadics p) (V a →ₗ[ℚ_[p]] E), IndependenceExtendsToPadics (⨆ i, L i) →
      (∀ i, L i ≠ ⊥ ∧ ∀ j ∈ L i, j ∈ C.EquivariantMaps₂ (ρ a) ∧ j ∘ₗ δ a ∈ L i ∧ ∀ k, C.q k ∘ₗ j ∈ L i) →
      ¬ iSupIndep L := by
    intro a r hlt L hd hL hI
    have := (t4_sq C (ρ a) (hb a) (δ a) m r (hΦ a) L hI hd hL).1
    omega
  choose r L hr hI hd hL using fun a => (h a).2.2.2.2.2
  choose hL0 x hxS hx using hL
  have hsp := fun a => span_iSup_eq_equivariant_and_finrank C (ρ a) (hb a) (δ a) m (r a) (hΦ a) (L a) (hr a) (hI a) (hd a)
    fun i => ⟨hL0 a i, fun j hj => ⟨(hx a i j hj).1, (hx a i j hj).2.1, (hx a i j hj).2.2.1⟩⟩
  have hspW : ∀ a, Submodule.span ℚ_[p] ((⨆ i, L a i : Submodule (RationalSubfieldOfPadics p) (V a →ₗ[ℚ_[p]] E)) :
      Set (V a →ₗ[ℚ_[p]] E)) = equivariantMapSubmodule C (ρ a) := fun a => SetLike.coe_injective (hsp a).2.1
  have hF : ∀ a, 2 * finrank ℚ_[p] (V a) ≤ finrank ℚ_[p] (equivariantMapSubmodule C (ρ a)) := fun a => by
    rw [← hspW a]; exact (hsp a).2.2.ge
  obtain ⟨hbW, hFW, hsing⟩ := t4_prod C V ρ hb hF
  obtain ⟨fM, hbg, hmap, hfr⟩ := t4_part C g (t4P V ρ) hbW (LinearMap.pi R)
    (fun u v e => sub_eq_zero.1 (hinj _ fun a => by
      rw [map_sub, sub_eq_zero]; exact congrFun e a))
    (fun σ hσ => LinearMap.ext fun v => funext fun a => LinearMap.congr_fun ((h a).1 σ hσ).2 v) hFW
  have hFu : C.AttainsHomBound g := by
    have fg := (s1_bound C g hbg).1
    let bs := Module.finBasisOfFinrankEq ℚ_[p] (equivariantMapSubmodule C g) hfr
    exact ⟨hbg, fun i => (bs i).1, fun i => (bs i).2,
      bs.linearIndependent.map' (equivariantMapSubmodule C g).subtype (Submodule.ker_subtype _)⟩
  refine ⟨hA, hFu, fun v hv => s1_sep C g hFu v hv, ?_⟩
  have hN : 0 < p ^ (m + 1) := pow_pos hp.out.pos _
  let A : Finset ℕ := (Finset.range (p ^ (m + 1))).filter fun α =>
    ∃ y ∈ S 0, b * y ≡ α [MOD p ^ (m + 1)]
  let e := finProdFinEquiv (m := p ^ (m + 1)) (n := p ^ (m + 1))
  let c : Fin (p ^ (m + 1) * p ^ (m + 1)) → RationalSubfieldOfPadics p := fun i =>
    if ((e.symm i).1 : ℕ) ∈ A then ((p ^ (m + 1) : ℕ) : RationalSubfieldOfPadics p)⁻¹ else 0
  let k : Fin (p ^ (m + 1) * p ^ (m + 1)) → ℕ := fun i => (e.symm i).2
  let l : Fin (p ^ (m + 1) * p ^ (m + 1)) → ℕ := fun i =>
    (p ^ (m + 1) - (e.symm i).1) * (e.symm i).2
  refine ⟨_, c, k, l, ?_⟩
  let 𝒢 := t4G ϖ c (fun i => (t⁻¹ ^ (b * k i)).1) (fun i => s ^ (b * k i) * d ^ l i)
  suffices hG : equivariantMapSubmodule C g ≤ 𝒢 from fun j hj => hG hj
  rw [← hmap, Submodule.map_le_iff_le_comap]
  intro jW hjW
  have hdec : LinearMap.lcomp ℚ_[p] E (LinearMap.pi R) jW =
      ∑ a, (jW ∘ₗ LinearMap.single ℚ_[p] V a) ∘ₗ R a := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.lcomp_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.coe_single]
    rw [← map_sum]
    exact congrArg jW (Finset.univ_sum_single (LinearMap.pi R v)).symm
  rw [Submodule.mem_comap, hdec]
  refine 𝒢.sum_mem fun a _ => ?_
  have hcore : (⨆ i, L a i) ≤ (𝒢.comap (LinearMap.lcomp ℚ_[p] E (R a))).restrictScalars (RationalSubfieldOfPadics p) := by
    refine iSup_le fun i j hj => ?_
    change (j ∘ₗ R a) ∘ₗ ϖ = ∑ i', c i' • (t⁻¹ ^ (b * k i')).1 ∘ₗ (j ∘ₗ R a) ∘ₗ
      (s ^ (b * k i') * d ^ l i')
    have hterm : ∀ i', (t⁻¹ ^ (b * k i')).1 ∘ₗ (j ∘ₗ R a) ∘ₗ (s ^ (b * k i') * d ^ l i') =
        j ∘ₗ (δ a ^ (x a i * (b * k i') + l i')) ∘ₗ R a := fun i' =>
      t4_term (R a) d s (δ a) (ς a) (h a).2.1 (h a).2.2.1 t (x a i) (L a i)
        (fun j hj => ⟨(hx a i j hj).2.1, (hx a i j hj).2.2.2⟩) j hj _ _
    have hZ : ∑ i', (c i' : ℚ_[p]) • δ a ^ (x a i * (b * k i') + l i') =
        if (b * x a i) % p ^ (m + 1) ∈ A then 1 else 0 := by
      rw [← t4_avg (p ^ (m + 1)) hN (δ a) (hΦ a) A (b * x a i), ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [c, k, l, Equiv.symm_apply_apply]
      congr 1
      · split_ifs <;> simp
      · congr 1; ring
    have hsum : ∑ i', c i' • j ∘ₗ (δ a ^ (x a i * (b * k i') + l i')) ∘ₗ R a =
        j ∘ₗ (∑ i', (c i' : ℚ_[p]) • δ a ^ (x a i * (b * k i') + l i')) ∘ₗ R a := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun _ _ => rfl
    simp only [hterm]
    rw [hsum, hZ, LinearMap.comp_assoc, (h a).2.2.2.1]
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl, if_pos (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hN), x 0 i,
        hxS 0 i, (Nat.mod_modEq _ _).symm⟩)]
      rfl
    · rw [if_neg ha, if_neg fun hm => by
        obtain ⟨-, y, hy, hmod⟩ := Finset.mem_filter.1 hm
        exact hS a ha y hy (x a i) (hxS a i) (hmod.trans (Nat.mod_modEq _ _))]
      simp
  have hcore' : Submodule.span ℚ_[p] ((⨆ i, L a i : Submodule (RationalSubfieldOfPadics p) (V a →ₗ[ℚ_[p]] E)) :
      Set (V a →ₗ[ℚ_[p]] E)) ≤ 𝒢.comap (LinearMap.lcomp ℚ_[p] E (R a)) :=
    Submodule.span_le.2 hcore
  exact hcore' (hspW a ▸ hsing jW hjW a)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
