import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical Pointwise NNReal
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem t_lev {ν : Fin n → ℤ} (h : IsLeviSubgroupDatum D ν) (μ z : Fin n → ℤ) : D.t z ∈ D.L μ := mem_weightLeviGL.2 fun a b e => by
  show (D.φ (D.t z)).val a b = 0
  rw [D.φ_t (h.all _), uniformizerTorus_val, diagonal_apply_ne]
  rintro rfl; exact e rfl

theorem fac {Y C : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup C] [Module ℂ C] (B R : Submodule ℂ Y)
    (g : Y →ₗ[ℂ] C) (h : ∀ f ∈ B, f ∈ R → g f = 0) :
    ∃ l : Y →ₗ[ℂ] C, (∀ f ∈ B, l f = g f) ∧ ∀ r ∈ R, l r = 0 := by
  let p : Y →ₗ.[ℂ] C := ⟨B, g.comp B.subtype⟩
  let z : Y →ₗ.[ℂ] C := ⟨R, 0⟩
  have hp : ∀ (a : p.domain) (b : z.domain), (a : Y) = b → p a = z b := fun a b e =>
    h a a.2 (e ▸ b.2)
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (p.sup z hp).toFun
  refine ⟨l, fun f hf => ?_, fun r hr => ?_⟩
  · exact (LinearMap.congr_fun hl ⟨f, Submodule.mem_sup_left hf⟩).trans
      ((LinearPMap.left_le_sup p z hp).2 (x := ⟨f, hf⟩) rfl).symm
  · exact (LinearMap.congr_fun hl ⟨r, Submodule.mem_sup_right hr⟩).trans
      ((LinearPMap.right_le_sup p z hp).2 (x := ⟨r, hr⟩) rfl).symm

theorem cell {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M}
    {j : M →* G} {lam μ : Fin n → ℤ} (L : IsLeviIdentification D DM j 0 lam μ)
    {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} (hs : Smooth σ) (hc : DM.Cusp σ)
    {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (G) V}
    (T : V →ₗ[ℂ] leviInductionSpace j (D.U μ) σ) (hT : ∀ g a, T (π g a) = leviInducedRepresentation j (D.U μ) σ g (T a))
    (μ' : Fin n → ℤ) {a0 : V} (h0 : T a0 ∉ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ')) :
    ∃ s : Equiv.Perm (Fin n), (∀ a b, μ (s a) = μ (s b) → μ' a = μ' b) ∧
      ∃ (S : Submodule ℂ V) (Λ : V →ₗ[ℂ] W), a0 ∈ S ∧
        (∀ q ∈ D.P μ', ∀ a ∈ S, π q a ∈ S) ∧
        cv π (D.U μ') ≤ S ⊓ LinearMap.ker Λ ∧
        (∃ q ∈ D.L μ', Λ (π q a0) ≠ 0) ∧
        (∀ u ∈ D.U (μ ∘ s) ⊓ D.L μ', ∀ a ∈ S, Λ (π u a) = Λ a) ∧
        (∀ k ∈ D.K ⊓ D.L μ', ∀ m, D.w s * k * (D.w s)⁻¹ = j m → ∀ a ∈ S, Λ (π k a) = σ m (Λ a)) ∧
        (∀ z, ∀ m, D.w s * D.t z * (D.w s)⁻¹ = j m → ∀ a ∈ S, Λ (π (D.t z) a) =
          (((qv v ^ (-(SS' 0 μ' 0 z : ℝ)) : ℝ) : ℂ) / ((qv v ^ (-(SS' 0 μ' (μ ∘ s) z : ℝ)) : ℝ) : ℂ)) • σ m (Λ a)) := by
  obtain ⟨N, s, h1, c⟩ := L.gt.cells μ μ'
  set E : Representation ℂ (D.P μ) W := σ.comp L.pm
  set X := leviInducedRepresentation j (D.U μ) σ
  let O := WhittakerFunctionals.OO (D.P μ) (D.P μ') fun k => D.w (s k)
  let A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun k => (compactInductionSubmodule E (O k)).comap (Submodule.subtype _)
  have hE := L.E_smooth hs
  have up : ∀ {O'} {f}, f ∈ compactInductionSubmodule E O' → f ∈ leviInductionSpace j (D.U μ) σ := fun h => L.mem_induced_iff_mem_compactInduction.2 (WhittakerFunctionals.mem_compactInduction_univ h)
  have st : ∀ k, ∀ q ∈ D.P μ', ∀ f ∈ A k, X q f ∈ A k := fun k q hq f hf => rt_mem_compactInductionSubmodule hf fun g hg => by
    simp only [O, WhittakerFunctionals.OO, Set.mem_iUnion, mem_Z] at hg ⊢
    obtain ⟨i, hi, a, ha, b, hb, e⟩ := hg
    exact ⟨i, hi, a, ha, b * q⁻¹, mul_mem hb (inv_mem hq), by rw [← mul_assoc, ← e]; simp⟩
  set Cv := cv X (D.U μ')
  have bot : A 0 = ⊥ := eq_bot_iff.2 fun f hf => Subtype.ext (funext fun g => by_contra fun e => by
    simpa [O, WhittakerFunctionals.OO] using hf.2.2.2 g e)
  have top : A N = ⊤ := eq_top_iff.2 fun f _ => by simpa [A, O, c.top] using L.mem_induced_iff_mem_compactInduction.1 f.2
  have ex : ∃ i : Fin N, T a0 ∉ A i ⊔ Cv ∧ T a0 ∈ A (i + 1) ⊔ Cv := by
    have hN : ∃ k, T a0 ∈ A k ⊔ Cv := ⟨N, by simp [top]⟩
    have hk0 : Nat.find hN ≠ 0 := fun e => h0 (by
      have h := Nat.find_spec hN; rw [e, bot, bot_sup_eq] at h; exact h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hkN : k < N := by
      have h := Nat.find_le (h := hN) (n := N) (by simp [top]); omega
    refine ⟨⟨k, hkN⟩, fun h => ?_, by simpa [hk] using Nat.find_spec hN⟩
    exact Nat.find_min hN (show k < Nat.find hN by omega) h
  obtain ⟨i, hi0, hi1⟩ := ex
  have ge := L.gt.geo h1 c i
  have pw := L.gt.Pw (μ := μ) (h1 i)
  have hA : ∀ f : leviInductionSpace j (D.U μ) σ, f ∈ A (i + 1) ↔
      f.1 ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)) :=
    fun f => by rw [← WhittakerFunctionals.OO_succ_eq_union_doubleCoset i]; rfl
  have tr : ∀ f : leviInductionSpace j (D.U μ) σ, f.1 ∈ compactInductionSubmodule E (O i) ⊔ Submodule.span ℂ {x | ∃ y ∈ D.U μ', ∃ h ∈ compactInductionSubmodule E
      (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)), x = SymplecticTransfer.rt y h - h} → f ∈ A i ⊔ Cv := fun f hf => by
    have : f.1 ∈ (A i ⊔ Cv).map (Submodule.subtype _) := by
      revert hf; generalize f.1 = z; revert z
      refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ Cv).map (Submodule.subtype _))
        (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, hy, h, hh, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
    obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a
  have fine : ∀ a b, μ (s i a) = μ (s i b) → μ' a = μ' b := by
    by_contra bad
    push Not at bad
    obtain ⟨a, b, e2, e3⟩ := bad
    obtain ⟨f, hf, r, hr, e⟩ := Submodule.mem_sup.1 hi1
    refine hi0 (e ▸ Submodule.add_mem _ (tr f (ge.sep hE ((hA f).1 hf) fun q _ J _ _ ℓ hℓ => ?_)) (Submodule.mem_sup_right hr))
    have : ∀ y, ℓ y = 0 := fun y => coinvariantsKer_le₂ (S := LinearMap.ker ℓ) (fun m hm y => by
        have hp := D.L_le μ (L.mem m)
        have e : D.w (s i) * ((D.w (s i))⁻¹ * j m * D.w (s i)) * (D.w (s i))⁻¹ = j m := by group
        have h2 : (D.w (s i))⁻¹ * j m * D.w (s i) ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e.symm ▸ hp)
        have := hℓ _ ⟨by simpa [Function.comp_def] using (L.gt.weyl_conj_mem_unipotent_iff (μ := μ' ∘ (s i).symm) (h1 i)).1 (e.symm ▸ L.U.2 hm), h2⟩ y
        rw [rho_eq h2] at this
        simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
        simpa [sub_eq_zero] using this) ((hc (μ' ∘ (s i).symm) (L.gm.all _) fun c => e3 (by
          simpa using L.cen.1 c (s i a) (s i b) ((L.e _ _).2 ⟨rfl, e2⟩))).ge trivial)
    simp [this]
  have rU : ∀ r ∈ D.U (μ ∘ s i), ∀ y, rho E (D.w (s i)) r y = y := fun r hr y => by
    rw [rho_eq (pw.ge (D.U_le _ hr))]
    exact (congrArg (fun m => σ m y) (L.leviComponent_unipotent ((L.gt.weyl_conj_mem_unipotent_iff (h1 i)).2 hr) _)).trans (by simp)
  have tv : ∀ r ∈ D.U μ' ⊓ Pw (D.P μ) (D.w (s i)), ∀ y, rho E (D.w (s i)) r y = y := fun r hr =>
    rU r (mem_unipotentRadicalGL.2 fun a b e => by
      by_cases c' : μ (s i a) = μ (s i b)
      · exact mem_unipotentRadicalGL.1 hr.1 a b (fine a b c').le
      · rw [one_apply_ne (by rintro rfl; simp at c')]
        exact pw.le hr.2 a b (lt_of_le_of_ne e fun e' => c' e'))
  obtain ⟨Φ0, p1, p2, p3, -, p5, -⟩ := ge.phi tv hE
  let B := A (i + 1)
  let Φ : leviInductionSpace j (D.U μ) σ →ₗ[ℂ] W := Φ0 ∘ₗ Submodule.subtype _
  have zero : ∀ f ∈ B, f ∈ Cv → Φ f = 0 := fun f hf h =>
    (D.exh (L.gt.all μ')).kill (smooth_leviInducedRepresentation _) (fun u hu => st _ u (D.U_le _ hu)) _
      (fun u hu g hg => p3 u hu _ ((hA g).1 hg)) hf h
  obtain ⟨l, hl, hl'⟩ := fac B Cv Φ zero
  let Λ : V →ₗ[ℂ] W := l ∘ₗ T
  have val : ∀ a, ∀ f ∈ B, ∀ r ∈ Cv, T a = f + r → Λ a = Φ f := fun a f hf r hr e => by
    show l (T a) = _
    rw [e, map_add, hl f hf, hl' r hr, add_zero]
  have cst : ∀ q ∈ D.P μ', ∀ r ∈ Cv, X q r ∈ Cv := fun q hq r hr => action_mem_coinvariantsKer_of_conj (fun u hu => D.conj_mem_unipotentRadical₂ μ' q hq u hu) hr
  have law : ∀ q ∈ D.P μ', ∀ R : W →ₗ[ℂ] W, (∀ f ∈ B, Φ (X q f) = R (Φ f)) →
      ∀ a ∈ (B ⊔ Cv).comap T, Λ (π q a) = R (Λ a) := fun q hq R hR a ha => by
    obtain ⟨f, hf, r, hr, e⟩ := Submodule.mem_sup.1 ha
    rw [val a f hf r hr e.symm, val (π q a) _ (st _ q hq f hf) _ (cst q hq r hr) (by rw [hT, ← e, map_add]), hR f hf]
  refine ⟨s i, fine, (B ⊔ Cv).comap T, Λ, hi1, fun q hq a ha => ?_, ?_, ?_, fun u hu => ?_, fun k hk m e => ?_, fun z m e => ?_⟩
  · obtain ⟨f, hf, r, hr, e⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 ha)
    exact Submodule.mem_comap.2 (by
      rw [hT, ← e, map_add]; exact Submodule.add_mem_sup (st _ q hq f hf) (cst q hq r hr))
  · refine coinvariantsKer_le₂ fun u hu a => ?_
    have : T (π u a - a) ∈ Cv := by rw [map_sub, hT]; exact action_sub_mem_coinvariantsKer hu _
    exact ⟨Submodule.mem_sup_right this, LinearMap.mem_ker.2
      ((val _ 0 (zero_mem _) _ this (zero_add _).symm).trans (map_zero Φ))⟩
  · by_contra hn
    push Not at hn
    obtain ⟨f, hf, r, hr, e⟩ := Submodule.mem_sup.1 hi1
    refine hi0 (e ▸ Submodule.add_mem _ (tr f (p5 _ ((hA f).1 hf) fun q hq => ?_)) (Submodule.mem_sup_right hr))
    obtain ⟨u, hu, l', hl', e1, -⟩ := D.dec (L.gt.all μ') hq
    have hl0 := hn l' hl'
    have hlP := D.L_le μ' hl'
    rw [val (π l' a0) _ (st _ l' hlP f hf) _ (cst l' hlP r hr) (by rw [hT, ← e, map_add])] at hl0
    have h3 : Φ (X q f) = Φ (X l' f) := by
      rw [e1, map_mul, Module.End.mul_apply]
      exact p3 u hu _ ((hA _).1 (st _ l' hlP f hf))
    exact h3.trans hl0
  · refine law u (D.L_le _ hu.2) LinearMap.id fun f hf => ?_
    obtain ⟨k, hk⟩ := D.shrink (isCompact_singleton (x := u)) (by simpa using hu.1) one_pos
    have hJ := hk _ (L.gt.all _) (D.gap_nsmul _ k) u rfl
    have ho : IsOpen ((D.J 1).comap (MulAut.conj (D.t (k • μ ∘ s i))).toMonoidHom : Set G) :=
      (D.J_open 1).preimage (f := fun x => D.t (k • μ ∘ s i) * x * (D.t (k • μ ∘ s i))⁻¹) (by fun_prop)
    have uP := pw.ge (D.U_le _ hu.1)
    have n1 := norm_iff (D.conj_mem_unipotentRadical₂ μ') (D.L_le _ hu.2)
    have := p2 u (D.L_le _ hu.2) uP 1 1 (mod_one ge.hν ge.cV n1 ho (D.isCompact_conj_congruenceSubgroup _ 1) hJ)
      (mod_one ge.hν₁ ge.cW (fun x => and_congr (n1 x) (((Pw _ _).mul_mem_cancel_right uP).trans
        ((Pw _ _).mul_mem_cancel_left (inv_mem uP))).symm) ho (D.isCompact_conj_congruenceSubgroup _ 1) hJ) _ ((hA f).1 hf)
    simpa [Φ, X, rU u hu.1] using this
  · have hp := D.L_le μ (L.mem m)
    have h2 : k ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e ▸ hp)
    refine law k (D.L_le _ hk.2) (σ m) fun f hf => ?_
    have n1 := norm_iff (D.conj_mem_unipotentRadical₂ μ') (D.L_le _ hk.2)
    have := p2 k (D.L_le _ hk.2) h2 1 1 (mod_one ge.hν ge.cV n1 D.K_open D.K_cpt hk.1)
      (mod_one ge.hν₁ ge.cW (fun x => and_congr (n1 x) (((Pw _ _).mul_mem_cancel_right h2).trans
        ((Pw _ _).mul_mem_cancel_left (inv_mem h2))).symm) D.K_open D.K_cpt hk.1) _ ((hA f).1 hf)
    rw [rho_eq h2] at this
    simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
    simpa [Φ, X] using this
  · have hp := D.L_le μ (L.mem m)
    have hq := D.L_le μ' (t_lev L.gt μ' z)
    have h2 : D.t z ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e ▸ hp)
    refine law _ hq ((((qv v ^ (-(SS' 0 μ' 0 z : ℝ)) : ℝ) : ℂ) / ((qv v ^ (-(SS' 0 μ' (μ ∘ s i) z : ℝ)) : ℝ) : ℂ)) • σ m) fun f hf => ?_
    obtain ⟨a, a1, a2⟩ := L.gt.mod_t μ' 0 z
    obtain ⟨b, b1, b2⟩ := L.gt.mod_t μ' (μ ∘ s i) z
    rw [show D.U μ' ⊓ D.P 0 = D.U μ' from inf_eq_left.2 fun x _ a b e => by simp at e] at a2
    have := p2 _ hq h2 a b a2 b2 _ ((hA f).1 hf)
    rw [rho_eq h2] at this
    simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j, a1, b1] at this
    simpa [Φ, X] using this

end ArtinGaloisProofs.BlockSatakeValues
