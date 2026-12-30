import Gln.AutomorphicForms.GeneralLinear.LiftsWithoutProducts.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_c6G_a
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.SolubleTowerLemmas GeneralLinearForms.Proofs₂.WeakTransferResidueCardinality GeneralLinearForms.Proofs₂.TensorSingleton

theorem ten_sum_eq_sum_ten {r : ℕ} (y : Fin r → Multiset ℂ) (a : Multiset ℂ) : ten a (∑ m, y m) = ∑ m, ten (y m) a := by
  rw [tensor_comm₇]
  unfold ten
  rw [sum_bind]

theorem tensor_parameters_lift (hup : NumberFieldPlaces.St_up) (hsat : SatakeUniqueness.SatakeParametersUnique₂) (hqP : ArchimedeanConverse.InducedParameterProjectionFormula) (mulS : LiftsWithoutProducts.PoleOrderSumOfProducts)
    (F E : Type) [Field F] [NumberField F] [AdeleTopologyProperties F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (f : Form F) (α : List ℂ) (D : RealIsobaricSum E) (g₁ : Fin D.r → Form E) (μ : Form E) (c : Pl E → ℂ)
    (Y : RealIsobaricSum F) (Z : Fin D.r → RealIsobaricSum F) (oZ : ∀ j, Fin (Z j).r → ℂ → ℤ) (oY : Fin Y.r → ℂ → ℤ) (hL : WLf f D) (hU : D.Unitary) (hμ : ∀ w, Sat w μ.φ {c w})
    (hg : ∀ j w a, Sat w (D.f j).φ a → Sat w (g₁ j).φ (a.map (· * c w))) (hY0 : IsWeakInduction μ Y) (hYU : Y.Unitary) (hZ : ∀ j, IsWeakInduction (g₁ j) (Z j)) (hE : HasIwahoriExponents v f α)
    (gZ : ∀ j a, HasRationalZetaIntegral v ((Z j).f a) (oZ j a)) (gY : ∀ m, HasRationalZetaIntegral v (Y.f m) (oY m)) (z : ℂ) (hz : z ≠ 0) :
    ∑ j, ∑ a, oZ j a (z * (q v ^ (Z j).x a : ℝ)) = ∑ m, (α.map fun b => oY m (z / b)).sum := by
  obtain ⟨b0, hb0, hY⟩ := hY0
  choose bj hbj hZj using hZ
  let e := finSigmaFinEquiv (n := fun j => (Z j).r)
  have key := mulS F v Y.r Y.f f ⟨∑ j, (Z j).r, fun t => (Z (e.symm t).1).f (e.symm t).2, fun t => (Z (e.symm t).1).x (e.symm t).2⟩ α oY
    (fun t => oZ (e.symm t).1 (e.symm t).2) ?_ hE gY (fun t => gZ _ _) z hz
  · rw [← key, ← Fintype.sum_sigma (fun p : (Σ j, Fin (Z j).r) => oZ p.1 p.2 (z * (q v ^ (Z p.1).x p.2 : ℝ)))]
    exact (Equiv.sum_comp e.symm _).symm
  · filter_upwards [up F E _ hL, up F E _ hb0, hY, eventually_all.2 (fun j => up F E _ (hbj j)),
      eventually_all.2 hZj] with u uL ub0 uY ubj uZ
    obtain ⟨w0, hw0⟩ := (hup F E).2.1 u
    obtain ⟨S', hS'⟩ := (hup F E).1 {u}
    have hS : ∀ w : Pl E, w ∈ S' ↔ w.under (𝓞 F) = u := fun w => by rw [hS' w, Finset.mem_singleton]
    obtain ⟨a, ha, -⟩ := uL w0 hw0
    rw [hw0] at ha
    have hA : ∀ w : Pl E, w.under (𝓞 F) = u →
        ten (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) {c w} = ∑ j, bj j w := by
      intro w hw
      obtain ⟨a', ha', d, hd, he⟩ := uL w hw
      rw [hw] at ha'
      have he' : a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = ∑ j, d j := by
        rw [hsat F f u a a' ha ha', he]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hU j]
        simp
      rw [ten_singleton_eq_map_mul, he', sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hsat E (g₁ j) w _ _ (hg j w _ (hd j)) (ubj j w hw)
    obtain ⟨y, hy, hyE⟩ := uY
    have hyE' : ind F (fun w : Pl E => ({c w} : Multiset ℂ)) u = ∑ m, y m := by
      have h1 : ∑ m, (y m).map (fun z : ℂ => z * (q u ^ (-Y.x m) : ℝ)) = ∑ m, y m :=
        Finset.sum_congr rfl fun m _ => by rw [hYU m]; simp
      rw [← h1, ← hyE]
      unfold ind
      refine finsum_mem_congr rfl fun w hw => ?_
      rw [hsat E μ w _ _ (ub0 w hw) (hμ w)]
    have uZ' : ∀ j, ∃ b : Fin (Z j).r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat u ((Z j).f i).φ (b i)) ∧
      ind F (bj j) u = ∑ i, (b i).map fun z : ℂ => z * (q u ^ (-(Z j).x i) : ℝ) := uZ
    choose β hβ hβE using uZ'
    refine ⟨y, a, hy, ha, fun t => β (e.symm t).1 (e.symm t).2, fun t => hβ _ _, ?_⟩
    have e1 := TwistedLiftPoleOrdersProof.coreC hqP F E u S' hS a c bj hA
    rw [hyE', ten_sum_eq_sum_ten] at e1
    simp only [hβE] at e1
    rw [← e1, ← Fintype.sum_sigma (fun p : (Σ j, Fin (Z j).r) => (β p.1 p.2).map fun z : ℂ => z * (q u ^ (-(Z p.1).x p.2) : ℝ))]
    exact (Equiv.sum_comp e.symm _).symm

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_c6G_a
