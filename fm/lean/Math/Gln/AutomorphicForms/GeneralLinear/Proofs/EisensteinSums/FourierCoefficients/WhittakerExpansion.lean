import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierWhittakerExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

theorem step_sum {X Z Q : Type} (e : X × Z ≃ Q) (F : Q → ℂ) (f : X → Z → ℂ) (hF : ∀ x z, F (e (x, z)) = f x z)
    (hs : Summable fun q => ‖F q‖) (v : X → ℂ) (hv : ∀ x, Summable (fun z => ‖f x z‖) → HasSum (f x) (v x)) (T : ℂ)
    (hT : Summable (fun x => ‖v x‖) → HasSum v T) : HasSum F T := by
  have s1 : Summable (fun q : X × Z => ‖f q.1 q.2‖) := by
    have h := (e.summable_iff).2 hs
    refine h.congr fun q => ?_
    simp only [Function.comp, ← hF]
  have s1x : ∀ x, Summable (fun z => ‖f x z‖) := fun x => s1.prod_factor x
  have hvx := fun x => hv x (s1x x)
  have H := s1.of_norm.hasSum
  have H2 : HasSum v _ := H.prod_fiberwise hvx
  have sv : Summable (fun x => ‖v x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) s1.prod
    rw [← (hvx x).tsum_eq]
    exact norm_tsum_le_tsum_norm (s1x x)
  rw [← (hT sv).unique H2] at H
  refine (e.hasSum_iff).1 (H.congr_fun ?_)
  intro q; simp only [Function.comp, ← hF]

theorem mirabolic_of_le {R : Type} [CommRing R] {n p q : ℕ} (h : p ≤ q) {g : GL (Fin n) R} (hg : IsUnipotentFromRow p g) : IsUnipotentFromRow q g :=
  fun a b ha hb => hg a b (h.trans ha) hb

theorem ind (hmat : ReductionTheory.St_mat) (hcoC : MirabolicCoefficientProperties) (hexp : St_exp1) (hnq : UnipotentCosetRowBijection)
    (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (Y : Set (G k (m + 1))) (Φ : G k (m + 1) → ℂ) (hc : c ≠ 0)
    (hY : ∀ y g, IsUnipotentFromRow m y → g ∈ Y → y * g ∈ Y) (hΦ : Continuous Φ) (hQ : IsInvariantRationalUnipotentFromRow m Φ) (hZ : ColumnMeansVanishOn c Y Φ) :
    ∀ p (hp : p ≤ m), ∀ g ∈ Y, Summable (fun γ : RationalUnipotentCosets k p => ‖co c 0 Φ (rat (up (hp.trans m.le_succ) γ.out) * g)‖) →
      HasSum (fun γ : RationalUnipotentCosets k p => co c 0 Φ (rat (up (hp.trans m.le_succ) γ.out) * g)) (co c p Φ g) := by
  intro p
  induction p with
  | zero =>
    intro hp g _ _
    have h1 : ∀ x : GL (Fin 0) k, x = 1 := fun x => Subsingleton.elim _ _
    have h2 : ∀ γ γ' : RationalUnipotentCosets k 0, γ = γ' := fun γ γ' => by
      rw [← Quotient.out_eq γ, ← Quotient.out_eq γ', h1 γ.out, h1 γ'.out]
    have := hasSum_single (f := fun γ : RationalUnipotentCosets k 0 => co c 0 Φ (rat (up (hp.trans m.le_succ) γ.out) * g)) (⟦1⟧ : RationalUnipotentCosets k 0)
      (fun b hb => absurd (h2 _ _) hb)
    simpa [h1 (Quotient.out _)] using this
  | succ p ih =>
    intro hp g hg hs
    obtain ⟨e, he⟩ := hnq k p
    have hp' : p ≤ m := (Nat.le_succ p).trans hp
    have hI : IsInvariantRationalUnipotentFromRow 0 (co c 0 Φ) := (hcoC k (m + 1) c Φ m hΦ hQ 0 (Nat.zero_le _)).2.1
    have hmem : ∀ ξ : NonzeroVector k (p + 1), rat (up (hp.trans m.le_succ) (rep ξ.1)) * g ∈ Y := fun ξ => by
      refine hY _ _ ?_ hg
      refine ((hmat k (m + 1)).map _ (algebraMap k (Ad k))).2.2.2 _ |>.2.2.1 m ?_
      exact mirabolic_of_le hp ((((hmat k (m + 1)).up (p + 1) (hp.trans m.le_succ) (rep ξ.1)).2.1 (p + 1) le_rfl).2
        ((hmat k (p + 1)).z0 _).2.2.2.2.1)
    refine step_sum e _ (fun ξ γ => co c 0 Φ (rat (up (hp'.trans m.le_succ) γ.out) * (rat (up (hp.trans m.le_succ) (rep ξ.1)) * g)))
      ?_ hs (fun ξ => co c p Φ (rat (up (hp.trans m.le_succ) (rep ξ.1)) * g)) (fun ξ h => ih hp' _ (hmem ξ) h) _ ?_
    · intro ξ γ
      obtain ⟨u, hu, h⟩ := he ξ γ
      rw [h, map_mul, map_mul, map_mul, map_mul, mul_assoc, mul_assoc, hI,
        ((hmat k (m + 1)).reductionTheoryField1.2 p (p + 1) p.le_succ (hp.trans m.le_succ)).1]
      exact (((hmat k (m + 1)).up (p + 1) (hp.trans m.le_succ) u).2.1 0 (Nat.zero_le _)).2 (((hmat k (p + 1)).z0 u).1.1 hu)
    · intro hsv
      exact hexp k (m + 1) c Φ m (p + 1) (Nat.lt_succ_of_le hp) g hc hΦ hQ p.succ_pos hp (hZ (p + 1) p.succ_pos hp g hg) hsv

theorem main : AdelicAnalysis.St_psi → ReductionTheory.St_mat → ReductionTheory.St_rep → MirabolicExpansion.St_co1 → MirabolicCoefficientProperties → St_exp1 → UnipotentCosetSumConverges → UnipotentCosetRowBijection → WhittakerRays.St_expand := by
  intro _ hmat _ hco1 hcoC hexp hsumS hnq k _ _ _ m c Y Φ hc hY hΦ hQ hZ g hg hG
  have hup : ∀ γ : GL (Fin m) k, up m.le_succ (rat γ) = (rat (up m.le_succ γ) : G k (m + 1)) := fun γ =>
    (((hmat k (m + 1)).map _ (algebraMap k (Ad k))).2.1 m m.le_succ γ).symm
  have hNE : IsUnipotentEquivariant₃ c (fun h => co c 0 Φ (up m.le_succ h * g)) := by
    intro y h hy
    have h3 := (hcoC k (m + 1) c Φ m hΦ hQ 0 (Nat.zero_le _)).2.2.1 (up m.le_succ y) (up m.le_succ h * g)
      (((hmat (Ad k) (m + 1)).up m m.le_succ y).2.2.1 1 (((hmat (Ad k) m).z0 y).2.2.1.1 hy))
    simp only [map_mul, mul_assoc]
    rw [h3, ((hmat (Ad k) (m + 1)).up m m.le_succ y).2.2.2.1 0]
  have hs := hsumS k m c _ hG hNE 1
  simp only [mul_one, hup] at hs
  have H := ind hmat hcoC hexp hnq k m c Y Φ hc hY hΦ hQ hZ m le_rfl g hg hs
  rw [(hco1 k (m + 1) c).top m Φ le_rfl] at H
  rw [sumOverUnipotentCosets]
  simp only [mul_one, hup]
  exact H.tsum_eq.symm

end GeneralLinearForms.Proofs₂.FourierWhittakerExpansion
