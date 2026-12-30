import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem val_rings (hι : IsPointWithWeightVariable K ι) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn ℂ_[p] 𝔈 S P.s P.big, ∀ α β (d : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p])),
      (∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω →
        ‖((d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) -
          E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu₂ F S P.s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β) y.2‖ ≤ ε) →
      ∀ Ω : GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G, IsHolder F h a Ω →
        Tendsto (fun n => (d n).sum fun k z => z • ev ι (Ω k) y.2) atTop
          (𝓝 (E.val ι (mu₂ F S P.s (algebraMap _ (E.𝔸 Λ) ∘ Ω) α β) y.2)) := by
  obtain ⟨r₁, hr₁⟩ := Overconvergence.over_z2 N F P.s (Z2 p) S h a
  obtain ⟨r₂, hr₂⟩ := Overconvergence.over_z2 N F P.s Λ S h a
  obtain ⟨r, le₁, le₂⟩ : ∃ r, r₁ ≤ r ∧ r₂ ≤ r := ⟨max r₁ r₂, le_max_left _ _, le_max_right _ _⟩
  let j : Z2 p →+* Λ := algebraMap _ _
  let jO : Z2 p →+* NormalClosureIntegers K := algebraMap _ _
  have : IsLocalHom j := by open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in exact inferInstanceAs (IsLocalHom (algebraMap (Z2 p) Λ))
  have : IsLocalHom jO := by open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in exact inferInstanceAs (IsLocalHom (algebraMap (Z2 p) (NormalClosureIntegers K)))
  have hK : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := BoundaryVector.isPoint K
  obtain ⟨M, hM⟩ := hι.point.bdd
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  filter_upwards [MeasureScalarRules.of_near ((E.val_map_uniform (C := ℂ_[p]) hι.point E.isHom_id j r).and
    ((E.val_map_uniform (C := ℂ_[p]) hK E.isHom_id jO r).and ((E.eventually_conv (C := ℂ_[p]) hι.point r).and
    ((E.eventually_conv (C := ℂ_[p]) (hι.point.comp j) r).and ((E.eventually_conv (C := ℂ_[p]) (hK.comp jO) r).and
      (tendsto_val_of_isWeakAdicLimit ℂ_[p] E hι.point r))))))] with y ⟨mapΛ, mapO, cv, cvΛ, cvO, lim⟩ α β d hd Ω hΩ
  have idc : y.2.comp (ContinuousMonoidHom.id G) = y.2 := rfl
  have key (g : GL (Fin N) K × GL (Fin N) K → Z2 p) (hg : IsHolder F h a g) :
      (mu₂ F S P.s (algebraMap _ (E.𝔸 Λ) ∘ j ∘ g) α β).Over r r ∧
      E.val ι (mu₂ F S P.s (algebraMap _ (E.𝔸 Λ) ∘ j ∘ g) α β) y.2 =
        algebraMap ℂ_[p] A (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu₂ F S P.s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ jO ∘ g) α β) y.2) := by
    have o : (mu₂ F S P.s (algebraMap _ (E.𝔸 (Z2 p)) ∘ g) α β).Over r r := (hr₁ g hg α β).mono le₁ le₁
    have eΛ : Edge.map E.isHom_id j (mu₂ F S P.s (algebraMap _ (E.𝔸 (Z2 p)) ∘ g) α β) = mu₂ F S P.s (algebraMap _ (E.𝔸 Λ) ∘ j ∘ g) α β :=
      Overconvergence.map_z2 E.isHom_id (fun _ _ => rfl) hg α β
    have eO : Edge.map E.isHom_id jO (mu₂ F S P.s (algebraMap _ (E.𝔸 (Z2 p)) ∘ g) α β) = mu₂ F S P.s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ jO ∘ g) α β :=
      Overconvergence.map_z2 E.isHom_id (fun _ _ => rfl) hg α β
    refine ⟨(hr₂ g hg α β).mono le₂ le₂, ?_⟩
    obtain ⟨b, hb⟩ := o
    rw [← eΛ, ← eO, mapΛ r _ ⟨b, hb⟩, mapO r _ ⟨b, hb⟩, idc]
    refine (((cvO.hasSum hb).map (Algebra.ofId ℂ_[p] A) (continuous_algebraMap _ _)).unique ((cvΛ.hasSum hb).congr_fun fun i => ?_)).symm
    refine (map_smul (Algebra.ofId ℂ_[p] A) _ _).trans (congrArg _ ?_)
    refine ((hK.comp jO).map_ev (p := p) (Algebra.ofId ℂ_[p] A) (continuous_algebraMap _ _) _ _).trans (congrArg (ev · _ _) (RingHom.ext fun u => ?_))
    exact (hι.z2 u).symm
  have hol {x : GL (Fin N) K × GL (Fin N) K → Z2 p} (hx : IsHolder F h a x) : IsHolder F h a (jO ∘ x) := Overconvergence.hol_map hx jO
  have := Overconvergence.torsionFree G Λ
  choose n g z hg dv using fun e : ℕ => letI := ((algebraMap Λ (Iwasawa Λ G)).comp j).toAlgebra; hΩ.expand e
  replace dv (e x) : (p : Iwasawa Λ G) ^ e ∣ Ω x - ∑ i, algebraMap Λ _ (j (g e i x)) * z e i := dv e x
  have H (e i) := Overconvergence.hol_map (Overconvergence.hol_map (hg e i) j) (algebraMap Λ (E.𝔸 Λ))
  let x (e : ℕ) : E.𝔸 Λ := ∑ i, algebraMap _ _ (z e i) * mu₂ F S P.s (algebraMap _ (E.𝔸 Λ) ∘ j ∘ g e i) α β
  have ox (e) : (x e).Over r r := .sum _ fun i _ => (key _ (hg e i)).1.smul _
  have wl : IsWeakAdicLimit atTop x (mu₂ F S P.s (algebraMap _ (E.𝔸 Λ) ∘ Ω) α β) := fun e k => by
    filter_upwards [eventually_ge_atTop e] with m hm
    obtain ⟨u, v⟩ := Overconvergence.mu₂_sum (S := S) (s := P.s) (H m) (fun i => algebraMap _ _ (z m i)) .univ α β
    have := Overconvergence.mu₂_dvd (S := S) (s := P.s) (Overconvergence.hol_map hΩ (algebraMap _ (E.𝔸 Λ))) u (z := (p : E.𝔸 Λ) ^ m) (fun k => by
      simpa only [map_pow, map_natCast, map_sub, map_mul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        ← IsScalarTower.algebraMap_apply Λ, mul_comm] using map_dvd (algebraMap _ (E.𝔸 Λ)) (dv m k)) α β
    rw [v] at this
    refine ⟨0, ?_⟩
    rw [mul_zero, map_zero, sub_zero]
    exact Ideal.pow_le_pow_right hm (Ideal.mem_of_dvd _ this (Ideal.pow_mem_pow Overconvergence.p_mem m))
  have hL := lim ℕ atTop x _ wl (.of_forall ox)
  have valx (e) : E.val ι (x e) y.2 = ∑ i, ev ι (z e i) y.2 *
      algebraMap ℂ_[p] A (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu₂ F S P.s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ jO ∘ g e i) α β) y.2) := by
    refine (Bdry.Conv.val_sum cv _ fun i _ => (key _ (hg e i)).1.smul _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Bdry.Conv.val_mul cv (Bdry.over_algebraMap (m := 0) (z e i)) (key _ (hg e i)).1, Bdry.Conv.val_algebraMap cv]
    exact congrArg _ (key _ (hg e i)).2
  let ω (e : ℕ) (k : GL (Fin N) K × GL (Fin N) K) : Iwasawa Λ G := ∑ i, algebraMap Λ _ (j (g e i k)) * z e i
  have evω (e k) : ev ι (ω e k) y.2 = ∑ i, algebraMap ℂ_[p] A (algebraMap (NormalClosureIntegers K) ℂ_[p] (jO (g e i k))) * ev ι (z e i) y.2 := by
    refine (map_sum (hι.point.evHom (p := p) y.2) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul]
    refine congrArg (· * _) ((ev_algebraMap (p := p) ι _ y.2).trans ?_)
    exact hι.z2 _
  have bev (w : Iwasawa Λ G) : ‖ev ι w y.2‖ ≤ M := norm_ev_le (p := p) hM w y.2
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨n₀, hn⟩ := hd (ε / (M + 1)) (by positivity)
  refine ⟨n₀, fun m hm => lt_of_le_of_lt (b := ε / (M + 1) * M) ?_ (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)⟩
  rw [dist_eq_norm]
  have t1 : Tendsto (fun e => (d m).sum fun k c => c • ev ι (ω e k) y.2) atTop (𝓝 ((d m).sum fun k c => c • ev ι (Ω k) y.2)) := by
    refine tendsto_finsetSum _ fun k _ => Tendsto.const_smul ?_ _
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (g := fun e => ((p : ℝ)⁻¹) ^ e * M) (fun e => ?_) ?_)
    · obtain ⟨w, hw⟩ := dv e k
      rw [norm_sub_rev]
      have e1 : ev ι (Ω k) y.2 - ev ι (ω e k) y.2 = ((p : ℂ_[p]) ^ e) • ev ι w y.2 := by
        rw [Algebra.smul_def, map_pow, map_natCast, ← hι.point.evHom_apply (p := p), ← hι.point.evHom_apply (p := p), ← hι.point.evHom_apply (p := p),
          ← map_sub, hw, map_mul, map_pow, map_natCast]
      rw [e1]
      exact (norm_smul_le _ _).trans (mul_le_mul (le_of_eq (by
        rw [norm_pow, show (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] p from (map_natCast _ p).symm, norm_algebraMap', Padic.norm_p])) (bev w) (norm_nonneg _) (by positivity))
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mul_const M)
  refine le_of_tendsto' (t1.sub hL).norm fun e => ?_
  have e2 : ((d m).sum fun k c => c • ev ι (ω e k) y.2) = ∑ i, ev ι (z e i) y.2 *
      algebraMap ℂ_[p] A ((d m).sum fun k c => c * algebraMap (NormalClosureIntegers K) ℂ_[p] (jO (g e i k))) := by
    simp only [evω, Finsupp.sum, map_sum, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Algebra.smul_def]; ring
  rw [e2, valx, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [← mul_sub, ← map_sub, mul_comm, ← Algebra.smul_def]
  exact (norm_smul_le _ _).trans (mul_le_mul (hn m hm _ (hol (hg e i))) (bev _) (norm_nonneg _) (by positivity))

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
