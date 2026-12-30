import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzCocycleTransfer.Linearity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz
open ArtinSoluble.Z.K (padicEmb Induces)
open scoped Classical
namespace ArtinAllFieldsLemmas.CoboundaryLinearity
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} {X : ArtinSoluble.Z.K.CMTypeData E p}

theorem conn_eq (hΦ : X.Φ = {ιE}) : X.conn = EmbeddingInducedPlaces X.ι E ιE := by
  simp [ArtinSoluble.Z.K.CMTypeData.conn, EmbeddingInducedPlaces, places, hΦ]

theorem idem_mul (S : Set (RamanujanSelberg.Pl E)) (z : ArtinSoluble.Z.K.Af E) (w : RamanujanSelberg.Pl E) :
    (ArtinSoluble.Z.K.idem S * z) w = if w ∈ S then z w else 0 := by
  rw [show (ArtinSoluble.Z.K.idem S * z) w = ArtinSoluble.Z.K.idem S w * z w from rfl]
  show (if w ∈ S then 1 else 0) * z w = _
  split_ifs <;> simp

theorem schwartz_zero {n : Type} [Fintype n] [DecidableEq n] (G : ArtinSoluble.Z.K.Config E n) {S : Set (RamanujanSelberg.Pl E)}
    (hw : G.w₁ ∉ S) (x : n → ArtinSoluble.Z.K.Af E) (m : ℕ) (hbox : ArtinSoluble.Z.K.box .univ x (m : E) ⊆ G.supp) :
    ArtinSoluble.Z.K.schwartz S x m 0 = 0 := by
  refine Set.indicator_of_notMem (fun h0 => G.Z_zero ?_) _
  have hy : (fun i => ArtinSoluble.Z.K.idem {G.w₁}ᶜ * x i) ∈ ArtinSoluble.Z.K.box .univ x (m : E) := by
    intro i w _
    beta_reduce
    rw [idem_mul]
    by_cases hw' : w = G.w₁
    · subst hw'
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, if_false, zero_mul]
      exact h0.1 i _ hw
    · simp [hw']
  have h := (hbox hy).1
  convert h using 1
  funext i
  beta_reduce
  rw [idem_mul]
  simp

theorem core (hs : Std X.ι E ιE) (hX : IsStdX X.ι E ιE X) (hm : X.mixed = ∅) (hK : ArtinSoluble.Z.K.KatzCocycle X)
    (hBases : HeadBases) (hPt : HeadPt) (hFixedPointSumPushforward : HeadDistPush) (hCfg : HeadCfg) (hMet : HeadMetricE)
    (hMove : HeadConvMove) (hGau : GaussThetaCocycleInCoordinates) (hLin : HeadGaussLinE) (hBoxes : HeadBoxes) (hFt : FourierTransformOfBoxes)
    (hPoly : HeadPolyExp) (hUnit : HeadUnit) (K : Type) [Field K] [NumberField K] [Algebra E K] :
    ArtinSoluble.X.Katz.Cocycle X.ι (Φ E ιE K) (P X.ι E ιE K) 1 (fun _ => Ω X.ι E ιE) := by
  intro a a'
  obtain ⟨B⟩ := hBases E K 1
  obtain ⟨G, eV, eΓ, hfit, hG⟩ := hCfg p X.ι E ιE hs X hX K _ B a a'
  have hH := hMet p X.ι E ιE hs X hX K _ B a a' G eV eΓ hG
  obtain ⟨μE, hμd, hμ0, hμk⟩ := hK _ G hfit
  obtain ⟨β, hβ, heq⟩ := hμk _ hH
  obtain ⟨ε, hε⟩ := hGau p X.ι E ιE hs X hX K _ B
  have hw : ((ε : ℤ) : ℂ_[p]) * w0 X.ι ιE B X ∈ ArtinSoluble.Z.K.Witt p :=
    mul_mem (intCast_mem _ _) (hUnit p X.ι E ιE hs X hX K _ B).1
  have hpt := (hPt E K _ 1 B (EmbeddingInducedPlaces X.ι E ιE)).1
  choose μ hμ hμf using fun t : List (GL (Fin 1) K × GL (Fin 1) K) =>
    hFixedPointSumPushforward p E _ _ (B.pt (EmbeddingInducedPlaces X.ι E ιE)) hpt (μE (t.map eV)) (hμd _) _ hw
  refine ⟨μ, fun t => ((ε : ℤ) : ℂ_[p]) • (β (t.map eV)).comp (coordinateChangeLinearMap ιE B X (cA ιE B X)), hμ, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t = [] := by
      by_contra hne
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil t hne
      refine ht fun x hx => ?_
      have hd : g.2.val 0 0 ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 g.2.isUnit
        rw [Matrix.det_fin_one] at this
        exact this.ne_zero
      have := hx g.2 (List.mem_map_of_mem hg) 0 rfl
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, mul_eq_zero, hd, or_false] at this
      funext i
      rw [Fin.eq_zero i]
      exact this
    subst ht0
    refine LinearMap.ext fun f => ?_
    rw [hμf, List.map_nil, hμ0 [] ?_]
    · simp
    · intro y hy
      have hne : ¬ y = 0 := fun h => G.Y_zero (h ▸ hy)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      refine ⟨Pi.single i 1, by simp, ?_⟩
      simpa [dotProduct, Pi.single_apply, apply_ite (algebraMap E (G.w₂.adicCompletion E))] using hi
  · simp [hβ.nil]
  · intro γ γ' hγ hγ' t α
    let g : ↥(MatrixCoordinates₂.stab a) × ↥(MatrixCoordinates₂.stab a') := (⟨γ, MatrixCoordinates₂.mem_stab.2 hγ⟩, ⟨γ', MatrixCoordinates₂.mem_stab.2 hγ'⟩)
    have ht : (t.map ((γ, γ') * ·)).map eV = (t.map eV).map (eΓ g • ·) := by
      simp only [List.map_map]
      exact List.map_congr_left fun x _ => (hG.smul g x).symm
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, coordinateChangeLinearMap_apply,
      hMove p X.ι E ιE hs X hX K _ B, ht]
    have := hβ.smul (eΓ g) (t.map eV) (conv ιE B X (cA ιE B X) α)
    rw [MonoidHom.comp_apply, hG.rho g] at this
    rw [this]
  intro h hh hsupp Q nQ hQ t ht
  obtain ⟨m, c, x, mm, hbox, hsum⟩ := hBoxes p X.ι E ιE hs X hX K _ B a a' G eV eΓ hG h hh hsupp
  obtain ⟨S, coef, hev, hconv, hper⟩ := hPoly p X.ι E ιE hs X hX K _ B Q nQ hQ
  have hlen := ht.trans (finrank_eq B hs.quad)
  obtain ⟨v, rfl⟩ : ∃ v : Fin (ArtinSoluble.Z.K.dim E (Fin (Module.finrank E (SquareMatrix₂ 1 K)))) → _, t = List.ofFn v :=
    ⟨fun i => t.get (Fin.cast hlen.symm i), List.ext_get (by simp [hlen]) (by simp)⟩
  have hins : insert G.w₂ X.conn = EmbeddingInducedPlaces X.ι E ιE := by
    rw [conn_eq hX.2.1]
    exact Set.insert_eq_of_mem ⟨ιE, Finset.mem_singleton_self _, hG.w₂⟩
  have hw1 : G.w₁ ∉ EmbeddingInducedPlaces X.ι E ιE := conn_eq (X := X) hX.2.1 ▸ hfit.1
  have hF (y) : ft (P X.ι E ιE K) h (MatrixCoordinates₂.lin B.b y) =
      B.vol (EmbeddingInducedPlaces X.ι E ιE) * ∑ j, c j * ArtinSoluble.Z.K.schwartz (EmbeddingInducedPlaces X.ι E ιE) (x j) (mm j) y := by
    rw [hsum]
    exact hFt p X.ι E ιE hs X hX K _ B m c x mm (fun j => (hbox j).1) y
  have hF0 : ft (P X.ι E ιE K) h 0 = 0 := by
    rw [← map_zero (MatrixCoordinates₂.lin B.b), hF]
    simp [fun j => schwartz_zero G hw1 (x j) (mm j) (hbox j).2]
  let cq : Fin m × ↥S → ℂ := fun q => c q.1 * coef q.2.1
  let fr : Fin m × ↥S → ArtinSoluble.Z.K.Frac (_ × X.Φ) :=
    fun q => X.frac (ArtinSoluble.Z.K.schwartz (EmbeddingInducedPlaces X.ι E ιE) (x q.1) (mm q.1)) q.2.1
  let k : ℂ := cA ιE B X * B.vol (EmbeddingInducedPlaces X.ι E ιE)
  have hA : conv ιE B X (cA ιE B X) (polynomialWeightFraction (Φ E ιE K) (ft (P X.ι E ιE K) h) Q) = ∑ q, (k * cq q) • fr q := by
    rw [hconv _ _ hF0]
    have hcomp : ft (P X.ι E ιE K) h ∘ MatrixCoordinates₂.lin B.b =
        fun y => ∑ j, (B.vol (EmbeddingInducedPlaces X.ι E ιE) * c j) * ArtinSoluble.Z.K.schwartz (EmbeddingInducedPlaces X.ι E ιE) (x j) (mm j) y := by
      funext y
      simp only [Function.comp_apply, hF, Finset.mul_sum, mul_assoc]
    simp only [hcomp, frac_sum, Finset.smul_sum, smul_smul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [cq, k]
    ring
  have htest : (fun y => X.ι (h y) * ∏ σ, ev X.ι (y.map (padicEmb X.ι σ)) (Q σ)) ∘ B.pt (EmbeddingInducedPlaces X.ι E ιE) =
      ∑ q, X.ι (cq q) • X.test (x q.1) (mm q.1) q.2.1 := by
    funext y
    simp only [Function.comp_apply, hev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, test_eq X hm,
      Fintype.sum_prod_type, cq]
    rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hy : y ∈ ArtinSoluble.Z.K.box .univ (x j) (mm j : E)
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hy)]
      simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one, Finset.mul_sum, map_mul, mul_assoc]
      exact (Finset.sum_coe_sort S _).symm
    · rw [Set.indicator_of_notMem fun h' => hy (hpt.injective.mem_set_image.1 h')]
      simp [Set.indicator_of_notMem hy]
  let r := (Fintype.equivFin (Fin m × ↥S)).symm
  let H' := fun b => metricSubfieldCoords ιE B X (eV.symm (eV (v ((X.ord _).symm b))))
  have hgauss : ArtinSoluble.Z.K.gauss H' (∑ q, (k * cq q) • fr q) = ∑ q, (k * cq q) * ArtinSoluble.Z.K.gauss H' (fr q) := by
    rw [← r.sum_comp, ← r.sum_comp (fun q => _ * _)]
    have := hLin p X.ι E ιE hs X hX _ G hfit _ hH (fun i => eV (v i)) _ (fun i => k * cq (r i))
      (fun i => x (r i).1) (fun i => mm (r i).1) (fun i => (r i).2.1) fun i => hbox (r i).1
    rw [hins] at this
    exact this
  have hE (q : Fin m × ↥S) : μE (List.ofFn fun i => eV (v i)) (X.test (x q.1) (mm q.1) q.2.1) =
      per X.ι (Φ E ιE K) 1 (fun _ => Ω X.ι E ιE) nQ * (X.ι (ArtinSoluble.Z.K.gauss H' (fr q)) +
        ArtinSoluble.Z.K.cob (fun s => β s (fr q)) (List.ofFn fun i => eV (v i))) := by
    rw [heq (x q.1) (mm q.1) (hbox q.1).1 (hbox q.1).2 q.2.1, hper _ q.2.2, hins]
    rfl
  have hgau : gau (List.ofFn v) (polynomialWeightFraction (Φ E ιE K) (ft (P X.ι E ιE K) h) Q) =
      ((ε : ℤ) : ℂ) * ∑ q, (k * cq q) * ArtinSoluble.Z.K.gauss H' (fr q) := by
    rw [hε, hA, ← hgauss]
    simp only [H', Equiv.symm_apply_apply]
  rw [hμf, htest, List.map_ofFn, map_sum, hgau]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, coordinateChangeLinearMap_apply, hA, map_smulₛₗ, map_sum, RingHom.id_apply,
    smul_eq_mul]
  rw [cob_smul, cob_map (fun x => eV x) (fun s => ∑ q, X.ι (k * cq q) * β s (fr q)), cob_sum, List.map_ofFn]
  simp only [cob_smul, Function.comp_def, hE, Finset.mul_sum, map_mul, map_sum, map_intCast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [k, w0, map_mul]
  ring

end ArtinAllFieldsLemmas.CoboundaryLinearity
