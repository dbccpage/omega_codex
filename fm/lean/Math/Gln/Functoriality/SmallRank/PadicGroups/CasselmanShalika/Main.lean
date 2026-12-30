import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.CharacterFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {μ ν : Fin n → ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
theorem diag_bd {d : Sp n (Fv F v)} (h : d ∈ Kv n v) (h0 : ∀ i j, i ≠ j → d.val i j = 0) (P) : Bd P d := bd_of fun i j => by
  by_cases e : i = j
  · exact .inr ⟨0, by simpa using mem_integralSp_iff.1 h i j, by simp [e]⟩
  · exact .inl (h0 i j e)
theorem deep (y : V) : ∃ m : ℕ, ∀ ν : Fin n → ℤ, (∀ i j, pp i < pp j → wtL ν i + m ≤ wtL ν j) → ∀ μ, Dom μ →
    ej hs I_cpt (π (T v μ) (ej hs I_cpt (π (T v ν) y))) = ej hs I_cpt (π (T v μ) (π (T v ν) y)) := by
  obtain ⟨m, -, hm⟩ := Kvc_basis.mem_iff.1 (smooth_iff.1 hs y)
  refine ⟨m, fun ν hν μ hμ => master hs I_cpt (ej hs I_cpt ∘ₗ π (T v μ)) _ fun j hj => ?_⟩
  obtain ⟨u, a, b, l, c, d, rfl⟩ := fact hj
  rw [pi_mul, hμ.kn hs u a b]
  obtain ⟨x, x1, z, z1, e, -, z2⟩ := (spD v n).dec (neg_mem borelWeight_mem_cocharacters) (low_iff.2 d)
  have zK : z ∈ Kv n v := symplecticToGL_K.1 (principalCongruenceSubgroupGL_le₄ 0 (z2 0 (show symplecticToGL l ∈ PrincipalCongruenceSubgroupGL v _ 0 from
    principalCongruenceSubgroupGL_zero (v := v) (ι := SymplecticIndex₂ n) ▸ symplecticToGL_K.2 (I_le c))))
  have h1 : z⁻¹ * l ∈ (spD v n).U (-wtB n) := by
    have := (spD v n).conj_mem_unipotentRadical₂ _ _ (inv_mem z1.1) x x1
    rwa [inv_inv, mul_assoc, ← e] at this
  have h2 : T v (-ν) * (z⁻¹ * l) * (T v (-ν))⁻¹ ∈ Kvc n v m := by
    have := cong_up (ν := wtL (-ν)) m (cong_zero.2 (mem_integralSp_iff.1 (mul_mem (inv_mem zK) (I_le c)))) (mem_unipotentRadicalGL.1 h1)
      fun i j e _ => by
        have := hν i j (indexPosition_lt_iff_borelWeight_lt.2 (by simpa using e)); simp only [wt_neg]; omega
    rw [zero_add, ← show _ = Cj _ (z⁻¹ * l).val from uniformizerTorus_conj_val (g := symplecticToGL (z⁻¹ * l)), ← symplecticToGL_t, ← map_inv, ← map_mul,
      ← map_mul] at this
    exact this
  rw [T, tμ_neg, siegelLevi_inv, inv_inv] at h2
  have h3 : π (z⁻¹ * l) (π (T v ν) y) = π (T v ν) y := by
    rw [← pi_mul, show z⁻¹ * l * T v ν = T v ν * ((T v ν)⁻¹ * (z⁻¹ * l) * T v ν) by group, pi_mul, hm h2]
  rw [show l = z * (z⁻¹ * l) by group, pi_mul, h3]
  exact iwahoriAverage_torus_translate hs (diag_bd zK (fun i j e => mem_weightLeviGL.1 z1 i j fun y => e (borelWeight_injective (neg_injective y))) _) _
theorem frob (l : fx π (IwahoriSubgroupSp v n) →ₗ[ℂ] ℂ) (c : (Fin n → ℤ) → ℂ) (c1 : ∀ μ ν, c (μ + ν) = c μ * c ν) (c0 : ∀ μ, c μ ≠ 0)
    (hl : ∀ μ, Dom μ → ∀ y : fx π (IwahoriSubgroupSp v n), l ⟨_, ej_mem_fx hs I_cpt (π (T v μ) y)⟩ = c μ * l y) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ y : fx π (IwahoriSubgroupSp v n), L y = l y) ∧ (∀ u ∈ BorelUnipotentRadicalSp v n, ∀ z, L (π u z) = L z) ∧
      (∀ μ z, L (π (T v μ) z) = c μ * L z) ∧ ∀ d ∈ Kv n v, (∀ i j, i ≠ j → d.val i j = 0) → ∀ z, L (π d z) = L z := by
  obtain ⟨E, hE⟩ : ∃ E : V →ₗ[ℂ] ℂ, ∀ z, E z = l ⟨_, ej_mem_fx hs I_cpt z⟩ :=
    ⟨l ∘ₗ LinearMap.codRestrict _ (ej hs I_cpt) (ej_mem_fx hs I_cpt), fun _ => rfl⟩
  have Ec : ∀ z z', ej hs I_cpt z = ej hs I_cpt z' → E z = E z' := fun z z' e => by simp only [hE, e]
  have dm : ∀ μ, ∀ᶠ k : ℕ in atTop, Dom (k • lB n + μ) := fun μ => by simpa only [add_zero, Dom] using eventually_dominant_add_smul μ 0
  have G : ∀ y, ∃ x, ∀ μ, ∀ᶠ k : ℕ in atTop, E (π (T v (k • lB n + μ)) y) = c (k • lB n + μ) * x := fun y => by
    obtain ⟨m, hm⟩ := deep hs y
    obtain ⟨k, hk⟩ := (eventually_dominant_add_smul (n := n) 0 m).exists
    generalize k • lB n + 0 = ν at hk
    refine ⟨(c ν)⁻¹ * E (π (T v ν) y), fun μ => (dm (μ - ν)).mono fun k h => ?_⟩
    rw [show k • lB n + μ = k • lB n + (μ - ν) + ν by abel, T_add, pi_mul, ← Ec _ _ (hm ν hk _ h), hE,
      hl _ h ⟨_, ej_mem_fx hs I_cpt _⟩, ← hE, c1 _ ν, mul_assoc, mul_inv_cancel_left₀ (c0 _)]
  choose f hf using G
  have U : ∀ y x, (∀ᶠ k : ℕ in atTop, E (π (T v (k • lB n + 0)) y) = c (k • lB n + 0) * x) → f y = x := fun y x h =>
    let ⟨k, a, b⟩ := ((hf y 0).and h).exists; mul_left_cancel₀ (c0 _) (a.symm.trans b)
  refine ⟨⟨⟨f, fun x y => U _ _ (((hf x 0).and (hf y 0)).mono fun k h => by rw [map_add, map_add, h.1, h.2, mul_add])⟩,
    fun a x => U _ _ ((hf x 0).mono fun k h => by rw [map_smul, map_smul, h]; simp [mul_left_comm])⟩,
    fun y => U _ _ ((dm 0).mono fun k h => by rw [hE, hl _ h]), fun u hu z => U _ _ ?_,
    fun μ z => U _ _ ((hf z μ).mono fun k h => by
      rw [add_zero, ← pi_mul, ← T_add, h, c1, mul_assoc]; rfl),
    fun d h h0 z => U _ _ ((hf z 0).mono fun k e => (Ec _ _ (iwahoriAverage_torus_translate hs (diag_bd h h0 _) z)).trans e)⟩
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : SymplecticIndex₂ n × SymplecticIndex₂ n => ‖u.val x.1 x.2‖).bddAbove
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ v)
  refine ((hf z 0).and (eventually_dominant_add_smul (n := n) 0 m)).mono fun k e => (Ec _ _ (iwahoriAverage_torus_translate hs (bd_of fun i j => ?_) z)).trans e.1
  have N := npos (n := n)
  rcases lt_trichotomy (pp i) (pp j) with x | x | x
  · exact .inl (by rw [mem_unipotentRadicalSp.1 hu i j (indexPosition_le_iff_borelWeight_le.1 x.le), one_apply_ne (eq_iff_indexPosition_eq.not.2 x.ne)])
  · obtain rfl := eq_iff_indexPosition_eq.2 x
    exact .inr ⟨0, by rw [mem_unipotentRadicalSp.1 hu i i le_rfl, one_apply_eq]; simp, by simp⟩
  · exact .inr ⟨m, by simpa using (hB ⟨(i, j), rfl⟩).trans hm.le, by
      have := e.2 j i x; simp only [Pg, wt_neg, Equiv.Perm.one_apply]; nlinarith⟩
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem δ_eq {n : ℕ} [NeZero n] (μ : Fin n → ℤ) : (δBh n v μ : ℂ) = qc v ^ (-hρ μ) := by
  rw [LC.δBh_eq, qc, ← Complex.ofReal_zpow, ← Real.rpow_intCast, hρ]; push_cast; rfl
theorem dom_of {n : ℕ} [NeZero n] {μ : Fin n → ℤ} (h : Antitone μ) (h0 : ∀ i, 0 ≤ μ i) : Dom μ := fun i j l => by
  rw [indexPosition_lt_iff_borelWeight_lt] at l
  rcases i with i | i <;> rcases j with j | j <;> have := i.2 <;> have := j.2 <;> have := h0 i <;> have := h0 j <;>
    simp only [wtB, wtL, Sum.elim_inl, Sum.elim_inr] at l ⊢
  · exact h (show j ≤ i by rw [Fin.le_def]; omega)
  · omega
  · omega
  · exact neg_le_neg (h (show i ≤ j by rw [Fin.le_def]; omega))
theorem not_dom {m : ℕ} {μ : Fin (m + 1) → ℤ} (h : ¬ (Antitone μ ∧ 0 ≤ lastZ μ)) :
    ∃ a b : SymplecticIndex₂ (m + 1), IsSimpleAffineRoot a b 0 ∧ wtL μ a < wtL μ b := by
  by_cases e : Antitone μ
  · rw [LC.lastZ_eq_apply_last] at h
    exact ⟨.inl (Fin.last m), .inr (Fin.last m), .inl ⟨rfl, by simp [pp, ρ_l, ρ_r]⟩, by
      simp only [wtL, Sum.elim_inl, Sum.elim_inr]; have := not_le.1 (not_and.1 h e); omega⟩
  · obtain ⟨a, b, x, y⟩ := not_anti e
    exact ⟨.inl a, .inl b, .inl ⟨rfl, by simp [pp, ρ_l, x]⟩, y⟩
theorem core {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp (m + 1) (Fv F v)) V}
    (hs : Smooth π) [FiniteDimensional ℂ (fx π (IwahoriSubgroupSp v (m + 1)))] {ψ} {Λ : V →ₗ[ℂ] ℂ} (wh : IsWhittakerFunctionalSp π ψ Λ) (hψ : OddUnram v ψ)
    {W : V} (WK : W ∈ fx π (Kv (m + 1) v)) (h1 : Λ W = 1) (one : ∀ y ∈ fx π (Kv (m + 1) v), Λ y = 0 → y = 0) :
    ∃ (t : Fin (m + 1) → ℂˣ) (L : V →ₗ[ℂ] ℂ), L ≠ 0 ∧ (∀ u ∈ BorelUnipotentRadicalSp v (m + 1), ∀ z, L (π u z) = L z) ∧
      (∀ μ z, L (π (T v μ) z) = χ t (.ofAdd μ) * (δBh _ v μ : ℂ) * L z) ∧
      (∀ d ∈ Kv (m + 1) v, (∀ i j, i ≠ j → d.val i j = 0) → ∀ z, L (π d z) = L z) ∧ ∀ μ, Λ (π (T v μ) W) =
        if Antitone μ ∧ 0 ≤ lastZ μ then (δBh _ v μ : ℂ) * oddOrthogonalCharacter μ (soEig t) else 0 := by
  obtain ⟨θ, hθ⟩ := exθ hs
  have WI : W ∈ fx π (IwahoriSubgroupSp v (m + 1)) := fun k hk => WK k (I_le hk)
  obtain ⟨t, l, l0, l1, l2⟩ := alg (AddMonoidAlgebra.lift ℂ _ _ θ) (Λ ∘ₗ (fx π _).subtype) (fun a b r => ReflectionFixedSubmodule π r.ne)
    (fun a b r => by
      simp only [lift_laurentMonomial]
      exact hecke hs wh hψ (θ := fun μ => θ (.ofAdd μ)) (fun _ _ _ => by rw [ofAdd_add, map_mul]; rfl)
        (fun _ => by rw [ofAdd_zero, map_one]; rfl) hθ r)
    (W := (⟨W, WI⟩ : fx π (IwahoriSubgroupSp v (m + 1)))) (fun a b r => mem_iff_isIwahoriReflectionFixed.2 ⟨WI, WK _ (S_K _)⟩) h1 fun y hy e => by
      let Γ : Subgroup (Sp (m + 1) (Fv F v)) := ⟨⟨⟨{g | π g y.1 = y.1}, fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, pi_mul] at *; rw [hb, ha]⟩, by simp⟩, fun {a} ha => by
          have := pi_inv (π := π) a y.1; rwa [show π a y.1 = y.1 from ha] at this⟩
      exact Subtype.ext (one _ (K_gen (Γ := Γ) y.2 fun a b r => (mem_iff_isIwahoriReflectionFixed.1 (hy a b r)).2) e)
  simp only [lift_laurentMonomial] at l2
  have q0 := qc_ne (v := v)
  obtain ⟨L, L1, L2, L3, L4⟩ := frob hs l (fun μ => χ t (.ofAdd μ) * qc v ^ (-hρ μ))
    (fun μ ν => by rw [ofAdd_add, map_mul, hρ_add, neg_add, zpow_add₀ q0, Units.val_mul]; ring)
    (fun μ => mul_ne_zero (Units.ne_zero _) (zpow_ne_zero _ q0)) fun μ d y => by
      have := l1 (xx μ) y
      rw [lift_laurentMonomial, hθ μ d, eva_monomial_eq_character, show IwahoriTorusOperator hs μ y = qc v ^ hρ μ • ⟨_, ej_mem_fx hs I_cpt (π (T v μ) y)⟩ from rfl,
        map_smul, smul_eq_mul] at this
      rw [mul_right_comm, ← this, _root_.zpow_neg, mul_comm, inv_mul_cancel_left₀ (zpow_ne_zero _ q0)]
  refine ⟨t, L, fun z => l0 (LinearMap.ext fun y => by rw [← L1, z]; rfl), L2, by simpa only [δ_eq] using L3, L4,
    fun μ => ?_⟩
  split_ifs with d
  · have p := fun i => d.2.trans (lastEntry_le_of_antitone d.1 i)
    have D := dom_of d.1 p
    rw [← l2 μ p, hθ μ D, LinearMap.comp_apply, Submodule.subtype_apply, iwahoriTorusOperator_val, map_smul, D.low hs WI (wh.kn hψ),
      δ_eq, smul_eq_mul, _root_.zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ q0)]
  · obtain ⟨a, b, r, x⟩ := not_dom d
    exact wh.van hψ r x WI
theorem cs_succ (m : ℕ) (ψ) (𝒲 : Submodule ℂ (Sp (m + 1) (Fv F v) → ℂ)) (hψ : OddUnram v ψ) (h : IsWhittakerModel₂ ψ 𝒲)
    (W) (hW : W ∈ 𝒲) (sp : IsNormalizedSphericalSp W) : ∃ t, AutomorphicRepresentationsGL.Sp.SubFn (AutomorphicRepresentationsGL.Sp.unramifiedPrincipalSeries v t) 𝒲 ∧ IsCasselmanShalikaSp t W := by
  have hs := rep_smooth h.1.1 h.1.2.2.1
  have hi := rep_irr h.1.1 h.1.2.1 h.1.2.2.2.1
  have pv : ∀ g (y : 𝒲), (h.1.1.rep g y).1 = rt g y.1 := fun _ _ => rfl
  generalize h.1.1.rep = π at hs hi pv
  have : FiniteDimensional ℂ (fx π (IwahoriSubgroupSp v (m + 1))) := by
    obtain ⟨U, a, b⟩ := h.1.2.2.2.2 _ I_open
    exact FiniteDimensional.of_injective (LinearMap.codRestrict U (𝒲.subtype ∘ₗ (fx π _).subtype)
      fun y => b _ y.1.2 fun j hj => (pv _ _).symm.trans (congrArg Subtype.val (y.2 j hj)))
      fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.1) e))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : 𝒲 →ₗ[ℂ] ℂ, ∀ y, Λ y = y.1 1 := ⟨LinearMap.proj 1 ∘ₗ 𝒲.subtype, fun _ => rfl⟩
  obtain ⟨t, L, l0, L2, L3, L4, L5⟩ := core hs (Λ := Λ)
    (fun u hu z => by rw [hΛ, hΛ, pv, ← h.2 _ z.2 u hu, rt, one_mul, mul_one]) hψ (W := ⟨W, hW⟩)
    (fun k hk => Subtype.ext ((pv _ _).trans (sp.2 k hk))) ((hΛ _).trans sp.1) fun y hy e =>
      Subtype.ext (by_contra fun z => sphOneSp v _ ψ hψ 𝒲 h _ y.2 z
        (fun k hk => (pv _ _).symm.trans (congrArg Subtype.val (hy k hk))) ((hΛ _).symm.trans e))
  obtain ⟨ι, hι⟩ : ∃ ι : 𝒲 →ₗ[ℂ] (Sp (m + 1) (Fv F v) → ℂ), ∀ y g, ι y g = L (π g y) :=
    ⟨LinearMap.pi fun g => L ∘ₗ π g, fun _ _ => rfl⟩
  have eq : ∀ g y, ι (π g y) = rt g (ι y) := fun g y => funext fun x => by rw [rt, hι, hι, pi_mul]
  have inj : LinearMap.ker ι = ⊥ := (hi.2 _ fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢; rw [eq, hy]; rfl).resolve_right fun z => l0 (LinearMap.ext fun y => by
      have := hι y 1
      rw [LinearMap.ker_eq_top.1 z, map_one] at this; exact this.symm)
  obtain ⟨g, hg⟩ := ι.exists_leftInverse_of_injective inj
  have hg : ∀ y, g (ι y) = y := DFunLike.congr_fun hg
  refine ⟨t, ⟨LinearMap.range ι, 𝒲.subtype ∘ₗ g, ?_, ?_, ?_, ?_⟩, fun μ => ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨?_, fun u hu μ k x hk => ?_⟩
    · let S : Subgroup (Sp (m + 1) (Fv F v)) := ⟨⟨⟨{g | rt g (ι y) = ι y}, fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, rightTranslate_mul₂] at *; rw [hb, ha]⟩, rightTranslate_one₃ _⟩, fun {a} ha => by
          have : rt a⁻¹ (rt a (ι y)) = ι y := by rw [← rightTranslate_mul₂, inv_mul_cancel, rightTranslate_one₃]
          rwa [show rt a (ι y) = ι y from ha] at this⟩
      exact S.isOpen_of_mem_nhds ((smooth_iff.1 hs y).mono fun g e => show rt g (ι y) = ι y by rw [← eq, e])
    · rw [hι, hι, siegelLevi_mul, pi_mul, pi_mul, pi_mul, L3, L4 _ (mem_integralSp_iff.2 fun i j => ?_) (fun i j e => Sg_siegelLevi_diagonal k i j e.symm),
        L2 u hu]
      · simp [χ]
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [mS, ← diagonalGL_inv₃, diagonalGL_val, diagonal_apply, apply_ite norm, hk] <;> split_ifs <;> simp
  · rintro x _ ⟨y, rfl⟩; exact ⟨_, eq x y⟩
  · refine le_antisymm ?_ fun y hy => ⟨_, ⟨⟨y, hy⟩, rfl⟩, by simp [hg]⟩
    rintro _ ⟨y, -, rfl⟩; exact (g y).2
  · rintro x _ ⟨y, rfl⟩
    simp only [← eq, LinearMap.comp_apply, hg]; exact pv _ _
  · rw [← L5, hΛ, pv, rt, one_mul]
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
theorem casselman_shalika_symplectic : AutomorphicRepresentationsGL.Sp.CasselmanShalikaSymplecticFormula := fun F _ _ n v ψ 𝒲 hψ h W hW sp => by
  cases n with
  | succ m => exact CasselmanShalikaSymplectic.cs_succ m ψ 𝒲 hψ h W hW sp
  | zero =>
    have s : ∀ x y : Sp 0 (Fv F v), x = y := fun _ _ => Subtype.ext (Matrix.ext fun i => by cases i with
      | inl i => exact i.elim0
      | inr i => exact i.elim0)
    refine ⟨1, ⟨𝒲, LinearMap.id, fun f hf => ⟨h.1.2.2.1 f hf, fun u _ μ k g _ => ?_⟩, h.1.1, by simp, fun _ _ _ => rfl⟩,
      fun μ => ?_⟩
    · rw [s (_ * g) g]; simp [δBh, δinv]
    · rw [if_pos ⟨fun i => i.elim0, by simp [lastZ]⟩, s (mS _) 1, sp.1]; simp [δBh, δinv, oddOrthogonalCharacter]
end LocalHarmonicAnalysis
end
end
