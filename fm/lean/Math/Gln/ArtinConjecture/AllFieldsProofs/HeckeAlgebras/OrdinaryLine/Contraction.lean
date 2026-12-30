import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.DominanceInequality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.CompositionBound
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open ThetaMeasures
open AdelicSymplecticBasics (Pl Fv)
open scoped BigOperators
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_LineContract
open Classical
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P : Finset (Pl E)} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem xi_ne (x : P → Fin N → ℂˣ) (e : P → Fin N → ℤ) : xiP x e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => Units.ne_zero _

theorem xi_add (x : P → Fin N → ℂˣ) (e e' : P → Fin N → ℤ) : xiP x (e + e') = xiP x e * xiP x e' := by
  unfold xiP
  simp only [Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib]

theorem abs_xi (v : AbsoluteValue ℂ ℝ) (x : P → Fin N → ℂˣ) (e : P → Fin N → ℤ) :
    v (xiP x e) = ∏ w, ∏ i, v (x w i : ℂ) ^ e w i := by
  unfold xiP
  rw [map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem mem_productIntegralGL {k : LocalGLProduct₂ E N P} : k ∈ IntegralGLProduct₂ N P ↔ ∀ w, k w ∈ SymplecticTransfer.IntegralGLSubgroup w.1 (Fin N) := by
  simp [IntegralGLProduct₂, Subgroup.mem_pi]

theorem mem_productCongruence {r : P → ℕ} {k : LocalGLProduct₂ E N P} : k ∈ PrincipalCongruenceProduct N P r ↔ ∀ w, k w ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w) := by
  simp [PrincipalCongruenceProduct, Subgroup.mem_pi]

theorem conj_mem_productCongruence {r : P → ℕ} {k : LocalGLProduct₂ E N P} (hk : k ∈ IntegralGLProduct₂ N P) : ∀ x ∈ PrincipalCongruenceProduct N P r, k * x * k⁻¹ ∈ PrincipalCongruenceProduct N P r :=
  fun x hx => mem_productCongruence.2 fun w => conj_mem_principalCongruence₄ (mem_productIntegralGL.1 hk w) (mem_productCongruence.1 hx w)

theorem inv_conj_mem_productCongruence {r : P → ℕ} {k : LocalGLProduct₂ E N P} (hk : k ∈ IntegralGLProduct₂ N P) : ∀ x ∈ PrincipalCongruenceProduct N P r, k⁻¹ * x * k ∈ PrincipalCongruenceProduct N P r :=
  fun x hx => by simpa using conj_mem_productCongruence (inv_mem hk) x hx

theorem isOpen_principalCongruence₃ (w : Pl E) (m : ℕ) : IsOpen (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m : Set (GL (Fin N) (Fv E w))) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  let O : Set (GL (Fin N) (Fv E w)) := (SymplecticTransfer.IntegralGLSubgroup w (Fin N) : Set _) ∩
    ⋂ i, ⋂ j, {g : GL (Fin N) (Fv E w) | ‖(g.val - 1) i j‖ < (SymplecticTransfer.qv w)⁻¹ ^ m}
  have hO : IsOpen O := SymplecticTransfer.integralGLSubgroup_open.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((Units.continuous_val.sub continuous_const).matrix_elem i j).norm continuous_const)
  have h1 : (1 : GL (Fin N) (Fv E w)) ∈ O := ⟨one_mem _, Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j => by
    simp [pow_pos (SymplecticTransfer.residueCard_pos₃ w) m]⟩
  exact Filter.mem_of_superset (hO.mem_nhds h1) fun g hg =>
    mem_principalCongruence_of_norm_le hg.1 fun i j => le_of_lt (Set.mem_iInter.1 (Set.mem_iInter.1 hg.2 i) j)

theorem exists_finset_cosets_Km (w : Pl E) (m : ℕ) : ∃ s : Finset (GL (Fin N) (Fv E w)),
    (∀ g ∈ s, g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∃ g ∈ s, g⁻¹ * k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m := by
  obtain ⟨t, ht⟩ := (SymplecticTransfer.integralGLSubgroup_compact (v := w) (ι := Fin N)).elim_finite_subcover
    (fun g : SymplecticTransfer.IntegralGLSubgroup w (Fin N) => (fun k => g.1⁻¹ * k) ⁻¹' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m : Set (GL (Fin N) (Fv E w))))
    (fun g => (isOpen_principalCongruence₃ w m).preimage (continuous_const.mul continuous_id))
    (fun k hk => Set.mem_iUnion.2 ⟨⟨k, hk⟩, by simp⟩)
  refine ⟨t.image Subtype.val, fun g hg => ?_, fun k hk => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg
    exact a.2
  · obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.1 (ht hk)
    exact ⟨g.1, Finset.mem_image_of_mem _ hg, h⟩

theorem exists_finset_coset_representatives₆ (r : P → ℕ) : ∃ s : Finset (LocalGLProduct₂ E N P),
    (∀ g ∈ s, g ∈ IntegralGLProduct₂ N P) ∧ ∀ k ∈ IntegralGLProduct₂ N P, ∃ g ∈ s, ∃ j ∈ PrincipalCongruenceProduct N P r, k = g * j := by
  choose s hs1 hs2 using fun w : P => exists_finset_cosets_Km (N := N) w.1 (r w)
  refine ⟨Fintype.piFinset s, fun g hg => mem_productIntegralGL.2 fun w => hs1 w _ (Fintype.mem_piFinset.1 hg w), fun k hk => ?_⟩
  choose g hg hj using fun w => hs2 w (k w) (mem_productIntegralGL.1 hk w)
  exact ⟨g, Fintype.mem_piFinset.2 hg, fun w => (g w)⁻¹ * k w, mem_productCongruence.2 hj,
    funext fun w => (mul_inv_cancel_left (g w) (k w)).symm⟩

theorem pi_eq {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {a b c j d t j' : ∀ i, G i}
    (h : ∀ i, a i * b i * c i = j i * d i * t i * j' i) : a * b * c = j * (d * t) * j' :=
  funext fun i => (h i).trans (congrArg (· * j' i) (mul_assoc (j i) (d i) (t i)))

theorem pi_eq' {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {a b c d t j' : ∀ i, G i}
    (h : ∀ i, a i * b i * c i = d i * t i * j' i) : a * b * c = 1 * (d * t) * j' :=
  funext fun i => (h i).trans (congrArg (· * j' i) (one_mul (d i * t i)).symm)

theorem step {π : Representation ℂ (LocalGLProduct₂ E N P) V} {r : P → ℕ} {v : AbsoluteValue ℂ ℝ} {x : P → Fin N → ℂˣ}
    (hyp : LineHyp π r v x) {y : V} (hy : IsCommonEigenvector π r x y) {G H : ℕ} (hG : ∀ w, r w + 1 ≤ G)
    (hH : ∀ w, G * N + r w ≤ H) {k : LocalGLProduct₂ E N P} (hk : k ∈ IntegralGLProduct₂ N P) :
    (∃ c : ℂ, ThetaMeasures.hk π (PrincipalCongruenceProduct N P r) (tP N P (fun _ => ap G) * k * tP N P (fun _ => ap H)) y = c • y) ∨
    ∃ k1 ∈ IntegralGLProduct₂ N P, ∃ z : ℂ, ThetaMeasures.hk π (PrincipalCongruenceProduct N P r) (tP N P (fun _ => ap G) * k * tP N P (fun _ => ap H)) y =
      (z * xiP x (fun _ => ap H)) • π k1 y ∧ v z < v (xiP x (fun _ => ap G)) := by
  choose f hmono hdec hps hsum hmin using fun w : P =>
    iwasawa_decomposition_bounds (w := w.1) (G := G) (r := r w) (H := H) (le_trans (Nat.le_add_left 1 _) (hG w)) (hH w) (mem_productIntegralGL.1 hk w)
  by_cases hall : ∀ w, f w = ap G
  · left
    choose j1 hj1 d hd j2 hj2 e using fun w : P => dominance_of_unit_leading_minors (w := w.1) (G := G) (r := r w) (H := H)
      (Nat.le_of_succ_le (hG w)) (le_trans (Nat.le_add_left _ _) (hH w)) (mem_productIntegralGL.1 hk w) (hmin w (hall w))
    let D : LocalGLProduct₂ E N P := fun w => SymplecticTransfer.dg (d w)
    have hD : D ∈ DiagonalUnits₂ N P := fun w => ⟨d w, hd w, rfl⟩
    have hDK : D ∈ IntegralGLProduct₂ N P := mem_productIntegralGL.2 fun w => SymplecticTransfer.diagonal_mem_integralGL_iff.2 (hd w)
    have hJ1 : (j1 : LocalGLProduct₂ E N P) ∈ PrincipalCongruenceProduct N P r := mem_productCongruence.2 hj1
    have e' : tP N P (fun _ => ap G) * k * tP N P (fun _ => ap H) =
        j1 * (D * tP N P ((fun _ => ap G) + fun _ => ap H)) * j2 := pi_eq (a := tP N P (fun _ => ap G)) (c := tP N P (fun _ => ap H))
          (d := D) (t := tP N P ((fun _ => ap G) + fun _ => ap H)) e
    have hdom : IsDominantAtPlaces (P := P) ((fun _ => ap G) + fun _ => ap H : P → Fin N → ℤ) := fun w a b hab => by
      have h1 : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
      simp only [Pi.add_apply, ap]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _))
        (mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _))
    obtain ⟨c, hc⟩ := hy.unit D hD
    refine ⟨xiP x ((fun _ => ap G) + fun _ => ap H) * c, ?_⟩
    rw [e', hecke_mul_mul_of_mem₂ hJ1 (mem_productCongruence.2 hj2), doubleCosetOp_mul_left (conj_mem_productCongruence hDK) (inv_conj_mem_productCongruence hDK) _ hy.mem, hy.dom _ hdom, map_smul, hc,
      smul_smul]
  · right
    choose k1 hk1 j hj e using hdec
    have hK1 : (k1 : LocalGLProduct₂ E N P) ∈ IntegralGLProduct₂ N P := mem_productIntegralGL.2 hk1
    refine ⟨k1, hK1, xiP x f, ?_, ?_⟩
    · have e' : tP N P (fun _ => ap G) * k * tP N P (fun _ => ap H) =
          1 * (k1 * tP N P (f + fun _ => ap H)) * j := pi_eq' (a := tP N P (fun _ => ap G)) (c := tP N P (fun _ => ap H))
          (t := tP N P (f + fun _ => ap H)) e
      rw [e', hecke_mul_mul_of_mem₂ (one_mem _) (mem_productCongruence.2 hj), doubleCosetOp_mul_left (conj_mem_productCongruence hK1) (inv_conj_mem_productCongruence hK1) _ hy.mem,
        hy.dom (f + fun _ => ap H : P → Fin N → ℤ) (fun w => hmono w), map_smul, xi_add]
    · rw [abs_xi, abs_xi]
      push Not at hall
      obtain ⟨w₀, hw₀⟩ := hall
      have h0 : ∀ w i, 0 < v (x w i : ℂ) := fun w i => v.pos (Units.ne_zero _)
      have key := fun w => prod_zpow_lt (hyp.mono w) (h0 w) (hps w) (hsum w)
      exact Finset.prod_lt_prod₀ (fun w _ => Finset.prod_pos fun i _ => zpow_pos (h0 w i) _)
        (fun w _ => (key w).1) ⟨w₀, Finset.mem_univ _, (key w₀).2 hw₀⟩

theorem main : ThetaMeasures.LineContract := by
  intro E _ N P r V _ _ π v x hyp y hy hspan
  set G := (∑ w, r w) + 1 with hGdef
  set H := G * N + G with hHdef
  have hr : ∀ w, r w + 1 ≤ G := fun w =>
    Nat.add_le_add_right (Finset.single_le_sum (fun i _ => Nat.zero_le (r i)) (Finset.mem_univ w)) 1
  have hH : ∀ w, G * N + r w ≤ H := fun w => Nat.add_le_add_left (Nat.le_of_succ_le (hr w)) _
  set eG : P → Fin N → ℤ := fun _ => ap G with heG
  set eH : P → Fin N → ℤ := fun _ => ap H with heH
  have hdom : ∀ M : ℕ, IsDominantAtPlaces (fun _ => ap M : P → Fin N → ℤ) := fun M w a b hab =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Int.natCast_nonneg _)
  refine ⟨eG, hdom G, ?_⟩
  set J := PrincipalCongruenceProduct N P r with hJdef
  set M := levelInvariants π J with hMdef
  set T := ThetaMeasures.hk π J (tP N P eG) with hT
  set ξ := xiP x eG with hξ
  set S := T - ξ • (1 : Module.End ℂ V) with hS
  haveI := hyp.fin
  have hSy : S y = 0 := by simp [S, T, hy.dom eG (hdom G), ξ, J]
  have hSM : ∀ z ∈ M, S z ∈ M := fun z hz => by
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact sub_mem (hk_mem _ hz) (M.smul_mem _ hz)
  have hfin : ∀ e, IsDominantAtPlaces e → (orb J (tP N P e)).Finite := fun e he => by
    by_contra h
    have h1 := hy.dom e he
    rw [hecke_eq_zero_of_infinite h, LinearMap.zero_apply] at h1
    exact hy.ne ((smul_eq_zero.1 h1.symm).resolve_left (xi_ne x e))
  have hW : M ≤ M.map S ⊔ ℂ ∙ y := by
    intro z hz
    by_contra hn
    obtain ⟨φ, hφz, hφ⟩ := Submodule.exists_le_ker_of_notMem hn
    have hφy : φ y = 0 := hφ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
    have hφT : ∀ u ∈ M, φ (T u) = ξ * φ u := fun u hu => by
      have := LinearMap.mem_ker.1 (hφ (Submodule.mem_sup_left (Submodule.mem_map_of_mem (f := S) hu)))
      simpa [S, sub_eq_zero] using this
    have hKy : ∀ k ∈ IntegralGLProduct₂ N P, π k y ∈ M := fun k hk => by
      rw [← hspan]; exact Submodule.subset_span ⟨k, hk, rfl⟩
    have hval : ∀ k ∈ IntegralGLProduct₂ N P, φ (π k y) = 0 := by
      have hsup : ∀ k₀ ∈ IntegralGLProduct₂ N P, φ (π k₀ y) ≠ 0 → ∃ k ∈ IntegralGLProduct₂ N P, v (φ (π k₀ y)) < v (φ (π k y)) := by
        intro k₀ hk₀ hne
        by_contra hmax
        push Not at hmax
        have hm : 0 < v (φ (π k₀ y)) := v.pos hne
        have hx : 0 < v (xiP x eH) := v.pos (xi_ne x eH)
        have hb := comp_bound hyp.nonarch φ hy.mem (mul_pos (mul_pos hx (v.pos (xi_ne x eG))) hm)
          (hfin eG (hdom G)) (hfin eH (hdom H)) (inv_conj_mem_productCongruence hk₀) fun j hj => by
            have hkj : k₀ * j ∈ IntegralGLProduct₂ N P :=
              mul_mem hk₀ (mem_productIntegralGL.2 fun w => principalCongruence_le_integralGL₅ _ (mem_productCongruence.1 hj w))
            rcases step hyp hy hr hH hkj with ⟨c, hc⟩ | ⟨k1, hk1, ζ, hz1, hz2⟩
            · rw [hc, map_smul, hφy, smul_zero, map_zero]
              exact mul_pos (mul_pos hx (v.pos (xi_ne x eG))) hm
            · rw [hz1, map_smul, smul_eq_mul, map_mul, map_mul, mul_comm (v ζ)]
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hmax k1 hk1) (mul_nonneg hx.le (v.nonneg _)))
                (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hz2 hx) hm)
        rw [hy.dom eH (hdom H), map_smul, map_smul, map_smul, smul_eq_mul, hφT _ (hKy k₀ hk₀), map_mul, map_mul,
          ← mul_assoc] at hb
        exact lt_irrefl _ hb
      intro k hk
      by_contra hne
      obtain ⟨s, hs⟩ := exists_finset_coset_representatives₆ (N := N) r
      obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun k => v (φ (π k y)))
        (let ⟨m, hm, _⟩ := (hs.2 k hk); ⟨m, hm⟩)
      have hall : ∀ k' ∈ IntegralGLProduct₂ N P, v (φ (π k' y)) ≤ v (φ (π m y)) := fun k' hk' => by
        obtain ⟨m', hm', j, hj, rfl⟩ := hs.2 k' hk'
        rw [pi_mul, fix_inv hy.mem hj]; exact hmax m' hm'
      have hne' : φ (π m y) ≠ 0 := fun h => by
        have h1 := hall k hk
        rw [h, map_zero] at h1
        exact absurd h1 (not_le.2 (v.pos hne))
      obtain ⟨k', hk', hlt⟩ := hsup m (hs.1 m hm) hne'
      exact absurd (hall k' hk') (not_le.2 hlt)
    apply hφz
    have : M ≤ LinearMap.ker φ := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact hval k hk
    exact this hz
  let S' : Module.End ℂ M := S.restrict hSM
  let y' : M := ⟨y, hy.mem⟩
  have hy0 : y' ≠ 0 := fun h => hy.ne (congrArg Subtype.val h)
  have hS'y : S' y' = 0 := Subtype.ext hSy
  have htop : LinearMap.range S' ⊔ ℂ ∙ y' = ⊤ := eq_top_iff.2 fun z _ => by
    obtain ⟨_, ⟨u, hu, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 (hW z.2)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact Submodule.mem_sup.2 ⟨S' ⟨u, hu⟩, ⟨_, rfl⟩, c • y',
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), Subtype.ext e⟩
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range S') (ℂ ∙ y')
  rw [htop, finrank_top, finrank_span_singleton hy0] at hd
  have hrk := S'.finrank_range_add_finrank_ker
  have hker : ℂ ∙ y' ≤ LinearMap.ker S' := (Submodule.span_singleton_le_iff_mem _ _).2 hS'y
  have h1 := Submodule.finrank_mono hker
  rw [finrank_span_singleton hy0] at h1
  have hker' : LinearMap.ker S' = ℂ ∙ y' :=
    (Submodule.eq_of_le_of_finrank_le hker (by rw [finrank_span_singleton hy0]; omega)).symm
  have hinf : LinearMap.range S' ⊓ ℂ ∙ y' = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have hpow : ∀ n : ℕ, ∀ u : M, (S' ^ n) u = 0 → u ∈ ℂ ∙ y' := by
    intro n
    induction n with
    | zero => intro u hu; simp at hu; simp [hu]
    | succ n ih =>
      intro u hu
      rw [pow_succ, Module.End.mul_apply] at hu
      have h2 : S' u ∈ LinearMap.range S' ⊓ ℂ ∙ y' := ⟨⟨u, rfl⟩, ih _ hu⟩
      rw [hinf, Submodule.mem_bot] at h2
      rw [← hker']; exact h2
  rintro u ⟨hu, hg⟩
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hg
  have hval' : ∀ (n : ℕ) (u : M), ((S' ^ n) u : V) = (S ^ n) (u : V) := fun n => by
    induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hpow n ⟨u, hu⟩ (Subtype.ext ((hval' n _).trans hn)))
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

end ArtinAllFieldsLemmas.JO3_d11_LineContract

theorem ThetaMeasures.lineContract_holds : ThetaMeasures.LineContract := ArtinAllFieldsLemmas.JO3_d11_LineContract.main
