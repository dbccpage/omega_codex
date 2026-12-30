import Gln.Functoriality.SmallRank.LFunctions.Asai.QuadraticBaseChangeSigns
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
namespace QuadraticCMBaseChange
variable {F : Fld} [NumberField F]
theorem bad_fin (M : DirichletMeanRules₂) (Pk : PlK) (P : TemperedTraceOrthogonality) (D : Dua) (H : Set (Hecke F)) (uh : ∀ η ∈ H, UH η)
    (sn : ∀ η ∈ H, ∀ᶠ v in cofinite, cx η v = 1 ∨ cx η v = -1) (t₁ t₂ : AutomorphicTensorProduct.Pl F → ℂ) (C : ℝ)
    (hb : ∀ᶠ v in cofinite, ‖t₂ v‖ ≤ C) (h1 : HasPlaceMean (fun v => t₂ v * conj (t₂ v)) 1) :
    {η | η ∈ H ∧ ∀ᶠ v in cofinite, cx η v * t₁ v = t₂ v}.Finite := by
  by_contra hf
  obtain ⟨T, hT, hc⟩ := (Set.not_finite.1 hf |> fun (x : Set.Infinite _) => x).exists_subset_card_eq (⌈C ^ 2⌉₊ + 1)
  have := card_le (fun v : AutomorphicTensorProduct.Pl F => (SymplecticTransfer.qv v : ℝ)) (Pk F).1 M T (fun η v => cx η v) t₁ t₂ C
    (fun i m => sn i (hT m).1) (fun i m j m' => orth P D M Pk (uh i (hT m).1) (uh j (hT m').1)) hb
    (fun i m => (hT m).2) h1
  rw [hc] at this
  push_cast at this
  linarith [Nat.le_ceil (C ^ 2)]
theorem per (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (P : TemperedTraceOrthogonality) (D : Dua) (M : DirichletMeanRules₂) (Pk : PlK) (hF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F) {ρ R Dd : UC F} {χ : Hecke F}
    (h : Tm {ρ}) (hR : Tm {R}) (hD : Tm {Dd}) (eR : ∀ᶠ v in cofinite, sa R v = (sa ρ v).map (cx χ v * ·))
    (eD : ∀ᶠ v in cofinite, sa Dd v = (sa ρ v).map (·⁻¹)) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (u : UH Q.χ₁)
    (n1 : ¬ ∀ᶠ v in cofinite, cx Q.χ₁ v * tr {ρ} v = tr {ρ} v)
    (n2 : ¬ ∀ᶠ v in cofinite, cx Q.χ₁ v * tr {R} v = tr {Dd} v) :
    ∃ ρ' : UC Q.E, (∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und Q.C₁.le w)).map (· ^ fd Q.C₁.le w)) ∧
      (IsTwistedSelfDual ρ' (fun w => cx χ (und Q.C₁.le w) ^ fd Q.C₁.le w) ↔ IsTwistedSelfDual ρ (cx χ)) := by
  obtain ⟨m1, m2, -, -, -, -, -, -⟩ := M _ _ (Pk F).1
  obtain ⟨Y, tY, eY⟩ := tw D h u
  obtain ⟨X, tX, eX⟩ := tw D hR u
  have ne1 : Y ≠ ρ := fun c => n1 (by
    subst c
    filter_upwards [eY] with v a
    rw [tr_one, ← sum_tw, ← a])
  have ne2 : X ≠ Dd := fun c => n2 (by
    subst c
    filter_upwards [eX] with v a
    rw [tr_one, tr_one, ← sum_tw, ← a])
  have i1 := ip2 P h h
  rw [if_pos rfl] at i1
  have i2 := ip2 P tY h
  rw [if_neg ne1] at i2
  have i2' : HasPlaceMean (fun v => cx Q.χ₁ v * tr {ρ} v * conj (tr {ρ} v)) 0 := by
    refine m1 _ _ _ ?_ i2
    filter_upwards [eY] with v a
    rw [tr_one Y, a, sum_tw, tr_one]
  have bt : ∀ᶠ v in cofinite, ‖tr {ρ} v * conj (tr {ρ} v)‖ ≤ (ρ.1.1 : ℝ) * ρ.1.1 := by
    filter_upwards [tr_bd Pk h] with v a
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul a a (norm_nonneg _) (Nat.cast_nonneg _)
  have b2 : Bdd fun v => cx Q.χ₁ v * tr {ρ} v * conj (tr {ρ} v) := ⟨(ρ.1.1 : ℝ) * ρ.1.1, by
    filter_upwards [bt] with v a
    rw [mul_assoc, norm_mul, norm_heckeUniformizerValue u, one_mul]
    exact a⟩
  have h1 : HasPlaceMean (fun v => tr {ρ} v * conj (tr {ρ} v) * (1 + cx Q.χ₁ v)) 1 := by
    have := m2 _ _ _ _ ⟨_, bt⟩ b2 i1 i2'
    rw [add_zero] at this
    exact m1 _ _ _ (Eventually.of_forall fun v => by ring) this
  obtain ⟨ρ', e'⟩ := bc1 hb P M Pk hF Q.C₁ h h1
  exact ⟨ρ', e', sd_iff P M Pk Q.C₁ h hR hD tX eR eD eX ne2 h1 e'⟩
end QuadraticCMBaseChange
open QuadraticCMBaseChange in
theorem bCq (_I : AutomorphicTensorProduct.In) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (P : TemperedTraceOrthogonality) (D : Dua) (M : DirichletMeanRules₂) (Pk : PlK) : BCq := by
  intro F _ hF ρ χ h uχ
  obtain ⟨R, tR, eR⟩ := tw D h uχ
  obtain ⟨Dd, tD, eD⟩ := QuadraticCMBaseChange.dual D Pk h
  let H : Set (Hecke F) := {η | ∃ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.χ₁ = η ∧ ∀ a, η.χ a ^ 2 = 1}
  have uh : ∀ η ∈ H, UH η := fun η ⟨_, _, hq⟩ a => by
    have : ‖((η.χ a : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hq a]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have sn : ∀ η ∈ H, ∀ᶠ v in cofinite, cx η v = 1 ∨ cx η v = -1 := fun η ⟨Q, e, _⟩ => e ▸ sign' Q.C₁
  have inf : H.Infinite := by
    intro hfin
    let B : Finset (AutomorphicTensorProduct.Pl F) := hfin.toFinset.biUnion fun η => (Filter.eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae η)).toFinset
    obtain ⟨Q, -, hq, -, p₁, hp, p₂, -, hr, -⟩ := TotallyRealFunctoriality.v4 F B hF
    refine hp (Finset.mem_biUnion.2 ⟨Q.χ₁, hfin.mem_toFinset.2 ⟨Q, rfl, fun a => (hq a).1⟩, (Set.Finite.mem_toFinset _).2 hr⟩)
  have i1 := ip2 P h h
  rw [if_pos rfl] at i1
  have i2 := ip2 P tD tD
  rw [if_pos rfl] at i2
  have f1 := bad_fin M Pk P D H uh sn (tr {ρ}) (tr {ρ}) _ (tr_bd Pk h) i1
  have f2 := bad_fin M Pk P D H uh sn (tr {R}) (tr {Dd}) _ (tr_bd Pk tD) i2
  have inf' := (inf.sdiff f1).sdiff f2
  let e := inf'.natEmbedding
  have hH : ∀ i, (e i).1 ∈ H := fun i => (e i).2.1.1
  have ex : ∀ i, ∃ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.χ₁ = (e i).1 := fun i => (hH i).imp fun Q x => x.1
  choose Q hQ using ex
  have u : ∀ i, UH (Q i).χ₁ := fun i => by rw [hQ]; exact uh _ (hH i)
  have ex2 := fun i => per hb P D M Pk hF h tR tD eR eD (Q i) (u i)
    (fun c => (e i).2.1.2 ⟨hH i, by rw [← hQ]; exact c⟩) (fun c => (e i).2.2 ⟨hH i, by rw [← hQ]; exact c⟩)
  choose ρ' hρ using ex2
  refine ⟨Q, ρ', fun i j => ?_, hρ⟩
  have := orth P D M Pk (u i) (u j)
  have c : ((Q i).χ₁ = (Q j).χ₁) ↔ i = j := by
    rw [hQ, hQ]
    exact Subtype.val_injective.eq_iff.trans e.injective.eq_iff
  simpa only [c] using this
end CyclicBaseChange.A
