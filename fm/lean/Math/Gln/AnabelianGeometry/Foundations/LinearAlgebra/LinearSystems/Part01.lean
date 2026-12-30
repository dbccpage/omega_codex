import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.KernelOverDomain
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.PivotDecomposition
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.DotProduct

namespace PadicSections.G.LocalCurveModels.Q

theorem SyP_4b_holds : PivotRowsOnDisc := by
  intro Ph L T _ _ R1 _ _ ι1 hι1 R2 ev hfin IN IN' IA IA' IC _ _ _ _ E2 E1' E2' Em Em2 μ μ2 μ' μ2' _ _ _
    s₁ y hy0 hyline hNN p cn cd piv hcd hpiv hspanv
  classical
  have nz2 : ∀ d : R2, d ≠ 0 → R2.subtype d ≠ 0 := fun d hd h => hd (Subtype.ext h)
  obtain ⟨m2, k2, D0, hD0, hk2E, hyp437⟩ := exists_span_eq_systemKernel E2
  have hspan2 := hyp437 Ph R2.subtype (nz2 _ hD0)
  have hex : ∃ j, (fun i => ((k2 j i : R2) : Ph)) ≠ 0 := by
    by_contra hc
    push Not at hc
    have hyK : y ∈ SystemKernel₂ R2.subtype E2 := by rw [hyline]; exact ⟨1, by simp⟩
    rw [← hspan2] at hyK
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun Ph).mp hyK
    apply hy0
    rw [← hγ]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have := hc j
    simp only [Subring.coe_subtype] at this ⊢
    rw [this, smul_zero]
  obtain ⟨j0, hj0⟩ := hex
  set s₂ : IN → R2 := k2 j0 with hs₂
  have hs₂K : (fun i => (s₂ i : Ph)) ∈ SystemKernel₂ R2.subtype E2 := by
    rw [← hspan2]; exact Submodule.subset_span ⟨j0, rfl⟩
  rw [hyline] at hs₂K
  obtain ⟨a, ha⟩ := hs₂K
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hj0
    rw [ha, zero_smul]
  obtain ⟨i0, hi0⟩ : ∃ i0, s₂ i0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hj0
    funext i
    simp [hc i]
  obtain ⟨C1, D11, D12, hD11, hD12, hC1⟩ := exists_solutionSet_eq_systemKernel Em E1' μ μ' s₁
  obtain ⟨m1, g1, D13, hD13, _, hg1⟩ := exists_span_eq_systemKernel C1
  have nzF : ∀ d : R1, d ≠ 0 → algebraMap R1 (FractionRing R1) d ≠ 0 := fun d hd h =>
    hd (IsFractionRing.injective R1 (FractionRing R1) (by rw [h, map_zero]))
  have nzP : ∀ d : R1, d ≠ 0 → ι1 d ≠ 0 := fun d hd h => hd (hι1 (by rw [h, map_zero]))
  let jF : FractionRing R1 →+* Ph := IsFractionRing.lift hι1
  have hj : ∀ x, jF (algebraMap R1 (FractionRing R1) x) = ι1 x := fun x => IsFractionRing.lift_algebraMap hι1 x
  have hNF : (Submodule.span (FractionRing R1) (Set.range fun i q => algebraMap R1 (FractionRing R1) (cn i q) /
      algebraMap R1 _ (cd i q)) : Set (IA → FractionRing R1)) =
      Submodule.span (FractionRing R1) (Set.range fun r q => algebraMap R1 (FractionRing R1) (g1 r q)) := by
    rw [hspanv, hC1 _ _ (nzF _ hD11) (nzF _ hD12), ← hg1 _ _ (nzF _ hD13)]
  have hNF' := SetLike.coe_injective hNF
  set u : Fin p → IA → Ph := fun i q => ι1 (cn i q) / ι1 (cd i q) with hudef
  have hu : ∀ i q, u i q = jF (algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q)) := by
    intro i q; rw [map_div₀, hj, hj]
  have hupiv : ∀ i i', u i (piv i') = if i = i' then 1 else 0 := by
    intro i i'
    rw [hu, hpiv i i']
    split_ifs <;> simp
  have hU1 : Submodule.span Ph (Set.range u) = Submodule.span Ph (Set.range fun r q => ι1 (g1 r q)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : (fun q => algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q)) ∈
          Submodule.span (FractionRing R1) (Set.range fun r q => algebraMap R1 (FractionRing R1) (g1 r q)) := by
        rw [← hNF']; exact Submodule.subset_span ⟨i, rfl⟩
      have h2 := mem_span_map_of_mem_span jF (a := fun i q => algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q))
        (b := fun r q => algebraMap R1 (FractionRing R1) (g1 r q)) (i := i) h1
      simp only [hj] at h2
      have h3 : (fun q => jF (algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q))) = u i :=
        funext fun q => (hu i q).symm
      rw [h3] at h2
      exact h2
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have h1 : (fun q => algebraMap R1 (FractionRing R1) (g1 r q)) ∈ Submodule.span (FractionRing R1)
          (Set.range fun i q => algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q)) := by
        rw [hNF']; exact Submodule.subset_span ⟨r, rfl⟩
      have h2 := mem_span_map_of_mem_span jF (a := fun r q => algebraMap R1 (FractionRing R1) (g1 r q))
        (b := fun i q => algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q)) (i := r) h1
      simp only [hj] at h2
      have h3 : (fun i q => jF (algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q))) = u :=
        funext fun i => funext fun q => (hu i q).symm
      rw [h3] at h2
      exact h2
  obtain ⟨C2, D21, D22, hD21, hD22, hC2⟩ := exists_solutionSet_eq_systemKernel Em2 E2' μ2 μ2' s₂
  obtain ⟨m3, g2, D23, hD23, _, hg2⟩ := exists_span_eq_systemKernel C2
  have hU : (Submodule.span Ph (Set.range u) : Set (IA → Ph)) =
      Submodule.span Ph (Set.range fun r q => ((g2 r q : R2) : Ph)) := by
    rw [hU1, hg1 Ph ι1 (nzP _ hD13), ← hC1 Ph ι1 (nzP _ hD11) (nzP _ hD12), hNN]
    have h3 : y = a⁻¹ • fun i => ((s₂ i : R2) : Ph) := by
      rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [h3, solutionSet_smul_of_ne_zero _ _ _ _ _ _ (inv_ne_zero ha0)]
    exact (hC2 Ph R2.subtype (nz2 _ hD21) (nz2 _ hD22)).trans (hg2 Ph R2.subtype (nz2 _ hD23)).symm
  have hgu : ∀ r, (fun q => ((g2 r q : R2) : Ph)) ∈ Submodule.span Ph (Set.range u) := by
    intro r
    have : (fun q => ((g2 r q : R2) : Ph)) ∈ (Submodule.span Ph (Set.range fun r q => ((g2 r q : R2) : Ph)) :
        Set (IA → Ph)) := Submodule.subset_span ⟨r, rfl⟩
    rw [← hU] at this
    exact this
  have hug : ∀ i, u i ∈ Submodule.span Ph (Set.range fun r q => ((g2 r q : R2) : Ph)) := by
    intro i
    have : u i ∈ (Submodule.span Ph (Set.range u) : Set (IA → Ph)) := Submodule.subset_span ⟨i, rfl⟩
    rw [hU] at this
    exact this
  let EP : Set (Fin p → R2) := Set.range fun r => fun i => g2 r (piv i)
  have hspanP : Submodule.span Ph ((fun e : Fin p → R2 => fun i => (e i : Ph)) '' EP) = ⊤ := by
    let πL : (IA → Ph) →ₗ[Ph] (Fin p → Ph) := LinearMap.pi fun i => LinearMap.proj (piv i)
    have himg : (fun e : Fin p → R2 => fun i => (e i : Ph)) '' EP =
        πL '' Set.range (fun r q => ((g2 r q : R2) : Ph)) := by
      ext x
      constructor
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨_, ⟨r, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨_, ⟨r, rfl⟩, rfl⟩
    rw [himg, Submodule.span_image, eq_top_iff]
    intro w _
    have hw : w = ∑ i, w i • πL (u i) := by
      funext i'
      simp [πL, hupiv, Finset.sum_apply]
    rw [hw]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hug i)))
  obtain ⟨rr, hrrE, hdetrr⟩ := exists_det_ne_zero_of_span_eq_top₂ R2 EP hspanP
  choose sel hsel using hrrE
  set P : Matrix (Fin p) (Fin p) R2 := Matrix.of fun k i => g2 (sel k) (piv i) with hP
  have hPdet : P.det ≠ 0 := by
    have h1 : P = Matrix.of rr := by
      ext k i
      simp only [hP, Matrix.of_apply, ← hsel k]
    rw [h1]
    convert hdetrr
  set cn2 : Fin p → IA → R2 := fun i q => ∑ k, P.adjugate i k * g2 (sel k) q with hcn2
  have hG : ∀ k q, ((g2 (sel k) q : R2) : Ph) = ∑ i, ((P k i : R2) : Ph) * u i q := by
    intro k q
    have h2 := congrFun (eq_sum_pivot_smul_of_mem_span u piv hupiv (hgu (sel k))) q
    simpa [Finset.sum_apply, hP] using h2
  have hcu : ∀ i q, ((P.det : R2) : Ph) * u i q = ((cn2 i q : R2) : Ph) := by
    intro i q
    set PK : Matrix (Fin p) (Fin p) Ph := R2.subtype.mapMatrix P with hPK
    have hadj : ∀ i k, ((P.adjugate i k : R2) : Ph) = PK.adjugate i k := by
      intro i k
      rw [hPK, ← RingHom.map_adjugate]
      rfl
    have hdetK : ((P.det : R2) : Ph) = PK.det := by
      rw [hPK, ← RingHom.map_det]
      rfl
    have hPKe : ∀ k i, PK k i = ((P k i : R2) : Ph) := fun k i => rfl
    calc ((P.det : R2) : Ph) * u i q = ∑ i', (PK.adjugate * PK) i i' * u i' q := by
          rw [Matrix.adjugate_mul, hdetK]
          simp [Matrix.smul_apply, Matrix.one_apply]
      _ = ∑ k, PK.adjugate i k * ∑ i', PK k i' * u i' q := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i' _ => by ring))
      _ = ((cn2 i q : R2) : Ph) := by
          simp only [hcn2]
          push_cast
          simp only [hadj, hG, hPKe]
  have hcd2 : ∀ i q, ι1 (cn i q) * ((P.det : R2) : Ph) = ι1 (cd i q) * ((cn2 i q : R2) : Ph) := by
    intro i q
    rw [← hcu i q]
    have h1 : ι1 (cd i q) ≠ 0 := nzP _ (hcd i q)
    simp only [hudef]
    field_simp
  have hgr : ∀ r q, P.det * g2 r q = ∑ i, g2 r (piv i) * cn2 i q := by
    intro r q
    apply Subtype.ext
    have h1 := congrFun (eq_sum_pivot_smul_of_mem_span u piv hupiv (hgu r)) q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    push_cast
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [← hcu i q]; ring)
  set Z : Set T := {t | ev t (s₂ i0) = 0} ∪ {t | ev t D21 = 0} ∪ {t | ev t D22 = 0} ∪ {t | ev t D23 = 0} ∪
    {t | ev t P.det = 0} with hZ
  refine ⟨s₂, a, cn2, fun _ _ => P.det, Z, ha0, fun i => ?_, ?_, fun i q => ⟨hPdet, hcd2 i q⟩, ?_⟩
  · have h1 := congrFun ha i
    simpa using h1
  · exact ((((hfin _ hi0).union (hfin _ hD21)).union (hfin _ hD22)).union (hfin _ hD23)).union (hfin _ hPdet)
  · intro t ht
    simp only [hZ, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
    obtain ⟨⟨⟨⟨h0, h21⟩, h22⟩, h23⟩, hP0⟩ := ht
    refine ⟨?_, ?_, fun _ _ => hP0, ?_⟩
    · intro h
      exact h0 (congrFun h i0)
    · intro e he
      have h1 := hk2E j0 e he
      rw [← map_zero (ev t), ← h1, map_sum]
      simp only [map_mul]
      rfl
    · show (Submodule.span L (Set.range fun i q => ev t (cn2 i q) / ev t P.det) : Set (IA → L)) = _
      rw [hC2 L (ev t) h21 h22, ← hg2 L (ev t) h23]
      congr 1
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have h1 : (fun q => ev t (cn2 i q) / ev t P.det) =
            (ev t P.det)⁻¹ • ∑ k, ev t (P.adjugate i k) • (fun q => ev t (g2 (sel k) q)) := by
          funext q
          simp only [hcn2, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        show (fun q => ev t (cn2 i q) / ev t P.det) ∈ _
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨sel k, rfl⟩))
      · rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        have h1 : (fun q => ev t (g2 r q)) =
            ∑ i, ev t (g2 r (piv i)) • (fun q => ev t (cn2 i q) / ev t P.det) := by
          funext q
          have h2 := congrArg (ev t) (hgr r q)
          simp only [map_mul, map_sum] at h2
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc ev t (g2 r q) = (ev t P.det)⁻¹ * (ev t P.det * ev t (g2 r q)) := by field_simp
            _ = (ev t P.det)⁻¹ * ∑ i, ev t (g2 r (piv i)) * ev t (cn2 i q) := by rw [h2]
            _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by ring)
        show (fun q => ev t (g2 r q)) ∈ _
        rw [h1]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end PadicSections.G.LocalCurveModels.Q
