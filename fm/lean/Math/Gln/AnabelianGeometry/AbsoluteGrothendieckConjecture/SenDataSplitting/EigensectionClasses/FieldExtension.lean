import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC CC' : Type} [NontriviallyNormedField CC] [CharZero CC]
  [NontriviallyNormedField CC'] [CharZero CC'] {h R : ℕ} (φ : CC →+* CC') {β : (Fin h → ℤ_[p]) → CC}

theorem fieldExtension_map_es (y : CC) : PowerSeries.map φ (es y) = es (φ y) := by
  ext n
  simp [es, coeff_rescale, coeff_exp]

theorem derivative_powerSeries_map (f : PowerSeries CC) :
    CompatibilityTheory.PowerSeries.derivative CC' (PowerSeries.map φ f) = PowerSeries.map φ (CompatibilityTheory.PowerSeries.derivative (R := CC) f) := by
  ext n
  simp [coeff_derivative]

theorem map_hol (hφ : ∀ a, ‖φ a‖ = ‖a‖) {f : PowerSeries CC} (hf : Hol β f) :
    Hol (fun a => φ (β a)) (PowerSeries.map φ f) := by
  intro r hr
  obtain ⟨S, g, e, hg⟩ := hf r hr
  refine ⟨S, fun a => PowerSeries.map φ (g a), ?_, fun a ha => ?_⟩
  · rw [e, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, fieldExtension_map_es]
  · simpa [Conv, hφ] using hg a ha

theorem isEig_map₂ (hφ : ∀ a, ‖φ a‖ = ‖a‖) {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {y : CC}
    {v : Fin R → PowerSeries CC} (hv : IsEig β T y v) :
    IsEig (fun a => φ (β a)) (T.map (PowerSeries.map φ)) (φ y) fun r => PowerSeries.map φ (v r) := by
  refine ⟨fun i => map_hol φ hφ (hv.1 i), fun i => ?_⟩
  have h1 := congrArg (PowerSeries.map φ) (hv.2 i)
  simpa [ThetaConnection, derivative_powerSeries_map, Matrix.mulVec, dotProduct] using h1

theorem dd_map_eq_map_dd (δ : Fin R → Fin h → ℤ_[p]) (v : Fin R → PowerSeries CC) :
    dd (fun a => φ (β a)) δ (fun r => PowerSeries.map φ (v r)) = PowerSeries.map φ (dd β δ v) := by
  simp [dd, fieldExtension_map_es]

theorem dd_sum_smul (δ : Fin R → Fin h → ℤ_[p]) {ι : Type} (s : Finset ι) (c : ι → CC)
    (v : ι → Fin R → PowerSeries CC) : dd β δ (∑ i ∈ s, c i • v i) = ∑ i ∈ s, C (c i) * dd β δ (v i) := by
  simp only [dd, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem sum_C_coord_mul_eq_zero {ι : Type} [Fintype ι] (l : CC' → CC) (l0 : l 0 = 0) (l1 : ∀ a b, l (a + b) = l a + l b)
    (l2 : ∀ a b, l (a * φ b) = l a * b) (c : ι → CC') (t : ι → PowerSeries CC)
    (e : ∑ i, C (c i) * PowerSeries.map φ (t i) = 0) : ∑ i, C (l (c i)) * t i = 0 := by
  ext n
  have h1 := congrArg (fun f => (AddMonoidHom.mk' l l1) (coeff n f)) e
  simpa [map_sum, l2, l0] using h1

theorem mem_KK_iff_isEig_and_dd_eq_zero (hc : holomorphicClosureProperties β) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (y : CC) (v : Fin R → PowerSeries CC) : v ∈ KK β T δ y ↔ IsEig β T y v ∧ dd β δ v = 0 := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span hv⟩
  obtain ⟨n, c, u, rfl⟩ := Submodule.mem_span_set'.mp hv
  refine ⟨(eigensectionSubmodule₃ hc T y).sum_mem fun i _ => (eigensectionSubmodule₃ hc T y).smul_mem _ (u i).2.1, ?_⟩
  rw [dd_sum_smul]
  exact Finset.sum_eq_zero fun i _ => by rw [(u i).2.2, mul_zero]

theorem eigenbasisBaseChange_of_splittingProperty (hF : FunAuxiliaryStatement p) (hS : SplittingProperty p) : BaseChangeStatement p := by
  intro CC CC' _ _ _ _ _ _ _ _ _ _ io φ h R β T x w hio hφ hβ hE
  have hio' : ∀ a, ‖(φ.comp io) a‖ = ‖a‖ := fun a => by rw [RingHom.comp_apply, hφ, hio]
  have hβ' : ∀ a, φ (β a) = ∑ i, (φ.comp io) (GaussFieldAbelConverse.zc p (a i)) * φ (β (Pi.single i 1)) := fun a => by
    rw [hβ a]
    simp
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨((hF CC io h β hio hβ).1 r hr f g hf hg).1, ((hF CC io h β hio hβ).1 r hr f g hf hg).2.1,
      ((hF CC io h β hio hβ).1 r hr f g hf hg).2.2.1⟩⟩
  have hE' : EigBasis p (fun a => φ (β a)) (T.map (PowerSeries.map φ)) (fun i => φ (x i))
      (fun i r => PowerSeries.map φ (w i r)) := by
    refine hS CC' (φ.comp io) h R _ _ _ _ hio' hβ' ?_
    obtain ⟨hT, ⟨C0, hC, e0⟩, hw, A1, A2, hA, e1, e2⟩ := hE.1
    let m := (PowerSeries.map φ).mapMatrix (m := Fin R)
    refine ⟨fun i j => map_hol φ hφ (hT i j), ⟨m C0, fun i j => map_hol φ hφ (hC i j), ?_⟩,
      fun i => isEig_map₂ φ hφ (hw i), m A1, m A2,
      fun i j => ⟨map_hol φ hφ (hA i j).1, map_hol φ hφ (hA i j).2⟩, ?_, ?_⟩
    · have h1 := congrArg m e0
      rw [map_mul, map_sub, map_one] at h1
      refine h1.trans ?_
      ext i j : 2
      simp [m]
    · have h1 := congrArg m e1
      rw [map_mul] at h1
      exact h1
    · have h1 := congrArg m e2
      rw [map_mul] at h1
      refine Eq.trans ?_ h1
      ext i j : 2
      by_cases hij : i = j <;> simp [m, hij]
  refine ⟨hE', fun δ y => ?_⟩
  let _ : Algebra CC CC' := φ.toAlgebra
  let b := Module.Basis.ofVectorSpace CC CC'
  have b2 : ∀ k (a : CC') (t : CC), b.repr (a * φ t) k = b.repr a k * t := fun k a t => by
    have : a * φ t = t • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  let M : (Fin R → PowerSeries CC) → Fin R → PowerSeries CC' := fun v r => PowerSeries.map φ (v r)
  have hM : ∀ {ι : Type} (s : Finset ι) (c : ι → CC) (v : ι → Fin R → PowerSeries CC),
      M (∑ i ∈ s, c i • v i) = ∑ i ∈ s, φ (c i) • M (v i) := fun s c v => by
    funext r
    simp [M, smul_eq_C_mul]
  have hK : ∀ v, v ∈ KK β T δ y ↔ IsEig β T y v ∧ dd β δ v = 0 := mem_KK_iff_isEig_and_dd_eq_zero hc T δ y
  have hsp : KK (fun a => φ (β a)) (T.map (PowerSeries.map φ)) δ (φ y) =
      Submodule.span CC' (M '' (KK β T δ y : Set (Fin R → PowerSeries CC))) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro v ⟨hv, hd⟩
      have h1 := ((hE'.2.2.2.2 (φ y)).2.1 v).mpr hv
      rw [(hE'.2.2.2.2 (φ y)).1] at h1
      obtain ⟨n, c, u, e⟩ := Submodule.mem_span_set'.mp h1
      have h2 : ∀ i, ∃ u0, IsEig β T y u0 ∧ (u i : Fin R → PowerSeries CC') = M u0 := fun i => by
        obtain ⟨j, ⟨a, ha⟩, e⟩ := (u i).2
        have h3 : y = x j + β a := φ.injective (by rw [map_add]; exact ha)
        refine ⟨es (β a) • w j, h3 ▸ isEig_es_smul hc (hE.1.2.2.1 j) a, e.trans ?_⟩
        funext r
        simp [M, fieldExtension_map_es, ha]
      choose u0 hu0 eu using h2
      simp only [eu] at e
      have h4 : ∑ i, C (c i) * PowerSeries.map φ (dd β δ (u0 i)) = 0 := by
        rw [← hd, ← e, dd_sum_smul]
        exact Finset.sum_congr rfl fun i _ => by rw [← dd_map_eq_map_dd]
      classical
      let S := Finset.univ.biUnion fun i => (b.repr (c i)).support
      have h5 : ∀ i, c i = ∑ k ∈ S, b k * φ (b.repr (c i) k) := fun i => by
        conv_lhs => rw [← b.linearCombination_repr (c i), Finsupp.linearCombination_apply]
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun i => (b.repr (c i)).support) (Finset.mem_univ i)) _ (by simp)]
        exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def, mul_comm]; rfl
      have h6 : v = ∑ k ∈ S, b k • M (∑ i, b.repr (c i) k • u0 i) := by
        simp only [hM, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm, ← e]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul, ← h5]
      rw [h6]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hK _).mpr
        ⟨(eigensectionSubmodule₃ hc T y).sum_mem fun i _ => (eigensectionSubmodule₃ hc T y).smul_mem _ (hu0 i), ?_⟩, rfl⟩)
      rw [dd_sum_smul]
      exact sum_C_coord_mul_eq_zero φ (fun a => b.repr a k) (by simp) (by simp) (b2 k) c _ h4
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨isEig_map₂ φ hφ ((hK v).mp hv).1, by rw [dd_map_eq_map_dd, ((hK v).mp hv).2, map_zero]⟩
  refine ⟨hsp, ?_⟩
  have : FiniteDimensional CC (Eig β T y) := (hE.2.2.2.2 y).2.2.1
  have : FiniteDimensional CC (KK β T δ y) :=
    Submodule.finiteDimensional_of_le (S₂ := Eig β T y) (Submodule.span_mono fun _ hv => hv.1)
  let k := Module.finBasis CC (KK β T δ y)
  have hli : LinearIndependent CC' fun i => M (k i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hcg i
    refine b.repr.injective (Finsupp.ext fun l => ?_)
    have h1 : ∑ i, b.repr (c i) l • k i = 0 := by
      apply Subtype.ext
      funext r
      have h2 := sum_C_coord_mul_eq_zero φ (fun a => b.repr a l) (by simp) (by simp) (b2 l) c (fun i => (k i).1 r)
        (by simpa [M, smul_eq_C_mul] using congrFun hcg r)
      simpa [smul_eq_C_mul] using h2
    simpa using Fintype.linearIndependent_iff.mp k.linearIndependent _ h1 i
  have h7 : Submodule.span CC' (M '' (KK β T δ y : Set (Fin R → PowerSeries CC))) =
      Submodule.span CC' (Set.range fun i => M (k i)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, rfl⟩
      have h1 : v = ∑ i, k.repr ⟨v, hv⟩ i • (k i).1 := by
        have h2 := congrArg Subtype.val (k.sum_repr ⟨v, hv⟩).symm
        rw [Submodule.coe_sum] at h2
        exact h2
      rw [h1, hM]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (k i).2, rfl⟩
  rw [hsp, h7, finrank_span_eq_card hli, Fintype.card_fin]

end
end AbsoluteGrothendieck.W71.Ch
