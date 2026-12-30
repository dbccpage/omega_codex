import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.TwistedLiftPoleOrders
import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.ListCounts
import Gln.AutomorphicForms.GeneralLinear.Background.TemperedEveryPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_c6F_a
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.SolubleTowerLemmas GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.Proofs₂.TransferListCounts

def LocalFactorStatement : Prop := ∀ (k K : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] [Field K] [NumberField K] [TrivialFieldCondition K] [AdeleTopologyProperties K] [Algebra k K] (v : Pl k) (V : Finset (Pl K)) (f : Form k) (α : List ℂ) (D : RealIsobaricSum K) (μ : Form K) (c : Pl K → ℂ) (o : Fin D.r → Pl K → ℂ → ℤ), WPr k →
  (∀ w, w ∈ V ↔ w.under (𝓞 k) = v) → HasWeakInductions k K → HasIwahoriExponents v f α → WLf f D → (∀ w, c w ≠ 0 ∧ Sat w μ.φ {c w}) → (∀ j, ∀ x ∈ V, HasRationalZetaIntegral x (D.f j) (o j x)) → ∀ z ≠ 0,
  ∑ x ∈ V, (fun y : ℂ => ∑ j, o j x y - (((α.map (· ^ x.asIdeal.inertiaDeg (𝓞 k))).count y : ℤ) - (α.map (· ^ x.asIdeal.inertiaDeg (𝓞 k))).count (y / q x))) (z ^ x.asIdeal.inertiaDeg (𝓞 k) / c x) = 0

theorem lfD : NumberFieldPlaces.St_q1 → ArchimedeanParameters.TwistedFormSatakeParameters → ArchimedeanParameters.WeakLiftUnitary → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → WhittakerRays.St_o0 → WhittakerRays.St_o3 → WhittakerRays.St_mul → SolubleTowerLemmas.WeakInductionPoleOrderSum → SolubleTowerLemmas.TwistedLiftInductionPoleOrders → LocalFactorStatement := by
  intro hq1 htwF hlun hsph ho0 ho3 hmul hindT hlf3 k K _ _ _ _ _ _ _ _ _ v V f α D μ c o hwp hV hI hEx hWL hμ hoD z hz
  have hEf : Eigen f := eigen_of_Exq v f α hEx
  have hU : D.Unitary := hlun k K f D hEf hWL
  have hEg : ∀ j, Eigen (D.f j) := fun j => hWL.mono fun w ⟨a, _, b, hb, _⟩ => ⟨b j, hb j⟩
  have hEμ : Eigen μ := Eventually.of_forall fun u => ⟨_, (hμ u).2⟩
  have : Infinite (Pl K) := (hq1 K).2.1
  have hn : μ.n = 1 := by
    have := (hμ (Classical.arbitrary _)).2.1
    simpa using this.symm
  choose g₁ _ hg₁ using fun j => htwF K (D.f j) μ hn
  have hg₁' : ∀ j w a, Sat w (D.f j).φ a → Sat w (g₁ j).φ (a.map (· * c w)) := fun j w a h => hg₁ j w a (c w) h (hμ w).2
  have hEg₁ : ∀ j, Eigen (g₁ j) := fun j => (hEg j).mono fun w ⟨a, h⟩ => ⟨_, hg₁' j w a h⟩
  obtain ⟨Y, hY⟩ := hI μ hEμ
  choose Z hZ using fun j => hI (g₁ j) (hEg₁ j)
  have hEY : ∀ m, Eigen (Y.f m) := fun m => by
    obtain ⟨b, _, h⟩ := hY
    exact h.mono fun u ⟨b', hb', _⟩ => ⟨b' m, hb' m⟩
  have hEZ : ∀ j a, Eigen ((Z j).f a) := fun j a => by
    obtain ⟨b, _, h⟩ := hZ j
    exact h.mono fun u ⟨b', hb', _⟩ => ⟨b' a, hb' a⟩
  choose W hW using fun m => hwp (Y.f m) f (hEY m) hEf
  have hEW : ∀ m i, Eigen ((W m).f i) := fun m i =>
    (hW m).mono fun u ⟨_, _, _, _, b', hb', _⟩ => ⟨b' i, hb' i⟩
  choose oZ hoZ using fun j a => ho0 k v ((Z j).f a) (hEZ j a)
  choose oY hoY using fun m => ho0 k v (Y.f m) (hEY m)
  choose oW hoW using fun m i => ho0 k v ((W m).f i) (hEW m i)
  choose oE hoE using fun x => ho0 K x μ hEμ
  choose o₁ ho₁ using fun j x => ho0 K x (g₁ j) (hEg₁ j)
  have hset : {w : Pl K | w.under (𝓞 k) = v} = (V : Set (Pl K)) := by
    ext w; simp [hV w]
  have hxμ : ∀ x, HasIwahoriExponents x μ [c x] := fun x => by
    obtain ⟨β, hβ, e⟩ := hsph K x μ {c x} hEμ (hμ x).2
    have : β = [c x] := by
      have e' : (β : Multiset ℂ) = (([c x] : List ℂ) : Multiset ℂ) := by rw [e]; rfl
      exact List.perm_singleton.1 (Multiset.coe_eq_coe.1 e')
    rw [← this]; exact hβ
  have hWP : ∀ j, IsWeakProduct (D.f j) μ ⟨1, fun _ => g₁ j, fun _ => 0⟩ := fun j => (hEg j).mono fun u ⟨a, h⟩ =>
    ⟨a, {c u}, h, (hμ u).2, fun _ => a.map (· * c u), fun _ => hg₁' j u a h, by simp [multisetTensor_singleton]⟩
  have h0 : ∀ j, ∀ x ∈ V, ∀ y : ℂ, y ≠ 0 → o₁ j x y = o j x (y / c x) := by
    intro j x hx y hy
    have := hmul K x (D.f j) μ ⟨1, fun _ => g₁ j, fun _ => 0⟩ [c x] (o j x) (fun _ => o₁ j x) (hWP j) (hxμ x) (hoD j x hx) (fun _ => ho₁ j x) y hy
    simpa using this
  have h1 : ∑ x ∈ V, ∑ j, o j x (z ^ x.asIdeal.inertiaDeg (𝓞 k) / c x) = ∑ j, ∑ a, oZ j a (z * (q v ^ (Z j).x a : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hindT k K v (g₁ j) (Z j) (o₁ j) (oZ j) (hEg₁ j) (hZ j) (fun w _ => ho₁ j w) (hoZ j) z hz, hset, finsum_mem_coe_finset]
    exact Finset.sum_congr rfl fun x hx => (h0 j x hx _ (pow_ne_zero _ hz)).symm
  have h2 := hlf3 k K v f D g₁ μ c Y Z W oZ oW hWL hU (fun w => (hμ w).2) hg₁' hY hZ hW hoZ hoW z hz
  have hQ : 0 < q v := by have := (hq1 k).1 v; linarith
  have h3 : ∀ m, ∑ i, oW m i (z * (q v ^ Y.x m : ℝ) * (q v ^ (W m).x i : ℝ)) = (α.map fun b => oY m (z / b * (q v ^ Y.x m : ℝ))).sum := by
    intro m
    have hne : z * ((q v ^ Y.x m : ℝ) : ℂ) ≠ 0 := mul_ne_zero hz (by exact_mod_cast (Real.rpow_pos_of_pos hQ _).ne')
    rw [hmul k v (Y.f m) f (W m) α (oY m) (oW m) (hW m) hEx (hoY m) (hoW m) _ hne]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    congr 1; ring
  have h4 : ∀ y : ℂ, y ≠ 0 → ∑ m, oY m (y * (q v ^ Y.x m : ℝ)) = ∑ x ∈ V, (((([c x] : List ℂ).count (y ^ x.asIdeal.inertiaDeg (𝓞 k)) : ℕ) : ℤ) - (([c x] : List ℂ).count (y ^ x.asIdeal.inertiaDeg (𝓞 k) / q x) : ℕ)) := by
    intro y hy
    rw [hindT k K v μ Y oE oY hEμ hY (fun w _ => hoE w) hoY y hy, hset, finsum_mem_coe_finset]
    exact Finset.sum_congr rfl fun x _ => ho3 K x μ (oE x) [c x] (hoE x) (hxμ x) _ (pow_ne_zero _ hy)
  have h5 : ∑ x ∈ V, ∑ j, o j x (z ^ x.asIdeal.inertiaDeg (𝓞 k) / c x) = ∑ x ∈ V, (((α.map (· ^ x.asIdeal.inertiaDeg (𝓞 k))).count (z ^ x.asIdeal.inertiaDeg (𝓞 k) / c x) : ℤ) - (α.map (· ^ x.asIdeal.inertiaDeg (𝓞 k))).count (z ^ x.asIdeal.inertiaDeg (𝓞 k) / c x / q x)) := by
    rw [h1, h2, Finset.sum_congr rfl fun m _ => h3 m, sum_map]
    have : (α.map fun b => ∑ m, oY m (z / b * (q v ^ Y.x m : ℝ))) = α.map fun b => ∑ x ∈ V, (((([c x] : List ℂ).count ((z / b) ^ x.asIdeal.inertiaDeg (𝓞 k)) : ℕ) : ℤ) - (([c x] : List ℂ).count ((z / b) ^ x.asIdeal.inertiaDeg (𝓞 k) / q x) : ℕ)) :=
      List.map_congr_left fun b hb => h4 _ (div_ne_zero hz fun e => hEx.2.1 (e ▸ hb))
    rw [this, ← sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hqx : ((q x : ℝ) : ℂ) ≠ 0 := by
      have := (hq1 K).1 x
      exact_mod_cast (by linarith : (0 : ℝ) < q x).ne'
    exact cnt _ (c x) _ z (hμ x).1 hqx α hEx.2.1
  simp only [Finset.sum_sub_distrib] at h5 ⊢
  rw [h5]; ring

end GeneralLinearForms.Proofs₂.ExactTransfers_c6F_a
