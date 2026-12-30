import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.MirabolicDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem localComponent_scalar_eq_one (u : Pl k) (n : ℕ) (z : (Ad k)ˣ) (hz : pv u z.val = 1) : gv u (blockScalarDiagonal n z : G k n) = 1 := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  show pv u ((diagonal fun a : Fin n => if a.val < n then (z : Ad k) else 1) i j) = _
  by_cases h : i = j
  · subst h; simp [hz]
  · simp [h]

theorem exists_coefficient_mul_eq_blockEmbed [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (S : Finset (Pl k)) (F : G k (J + 1 + 1) → ℂ) (hcont : Continuous F)
    (hinv : IsInvariantRationalUnipotentFromRow (J + 1 + 1) F) (descentField1 : ∀ z, ∃ w : ℂ, ∀ g, F (blockScalarDiagonal (J + 1 + 1) z * g) = w * F g)
    (P : G k (J + 1 + 1)) (hP : HasLastRowZeroOffDiagonal P) (hS : ∀ u ∉ S, gv u P = 1) :
    ∃ (w : ℂ) (h' : G k (J + 1)), OnI S h' ∧ ∀ g, co c 0 F (P * g) = w * co c 0 F (uh h' * g) := by
  obtain ⟨z, y, a, hz, hy, e⟩ := exists_scalar_mul_mul_blockEmbed K.mat P hP
  obtain ⟨w, hw⟩ := descentField1 z
  have A := K.mat (Ad k) (J + 1 + 1)
  have hy1 : IsUnipotentTrivialColumns₂ (0 + 1) y := ((A.z0 y).2.2.1).1 hy.1
  refine ⟨w * psi (algebraMap k _ c * sup 0 y), a, ?_, fun g => ?_⟩
  · intro u hu
    have h1 : pv u z.val = 1 := by
      rw [hz]
      have : (gv u P).val (Fin.last (J + 1)) (Fin.last (J + 1)) = 1 := by rw [hS u hu]; simp
      exact this
    have h2 := hS u hu
    rw [e, map_mul, map_mul, localComponent_scalar_eq_one u _ z h1, one_mul, localComponent_adelicBlockEmbed₂] at h2
    have h3 : up (J + 1).le_succ (gv u a) = (gv u y)⁻¹ := eq_inv_of_mul_eq_one_right h2
    refine eq_one_of_blockEmbed K.mat _ ?_
    rw [h3]
    exact ((K.mat _ _).zs _).2.2 _ (((A.map _ (pv u)).2.2.2 y).2.2.2 _ hy)
  · rw [e, mul_assoc, mul_assoc, (K.co1 k _ c).cen 0 F z w hw, ((hC k _ c F _ hcont hinv 0 (Nat.zero_le _)).2.2.1) y _ hy1]
    ring

theorem dec [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) {c : k} {S : Finset (Pl k)} {a : Sys k} {l : ℝ} {F Θ : G k (J + 1 + 1) → ℂ}
    {aw : G k (J + 1) → ℂ} (ws : WeightedWhittakerHypotheses c S a l F Θ aw) (X : G k (J + 1 + 1)) (hX : X ∈ CentreMirabolicLocus S) :
    ∃ (w : ℂ) (y : G k (J + 1 + 1)), Ofs S y ∧ glInfiniteComponent y = 1 ∧ (∀ u ∉ S, gv u y = gv u X) ∧
      ∀ r, Ofs S r → glInfiniteComponent r = 1 → co c 0 F (X * r) = w * co c 0 Θ (y * r) := by
  have C := K.cmp k (J + 1 + 1)
  obtain ⟨y, hy1, hy2⟩ := C.ex 1 (fun u => if u ∈ S then 1 else gv u X) (by
    filter_upwards [C.ae X] with u hu
    split_ifs
    · exact one_mem _
    · exact hu)
  have hyS : Ofs S y := fun u hu => by rw [hy2, if_pos hu]
  have hyN : ∀ u ∉ S, gv u y = gv u X := fun u hu => by rw [hy2, if_neg hu]
  have hP : HasLastRowZeroOffDiagonal (X * y⁻¹) := by
    intro b hb
    refine (K.bas k).ext _ _ ?_ fun u => ?_
    · have : (glInfiniteComponent (X * y⁻¹)).val (Fin.last (J + 1)) b = 0 := by
        rw [map_mul, map_inv, hy1, inv_one, mul_one]; exact hX.1 b hb
      rw [map_zero]; exact this
    · have : (gv u (X * y⁻¹)).val (Fin.last (J + 1)) b = 0 := by
        rw [map_mul, map_inv]
        by_cases hu : u ∈ S
        · rw [hyS u hu, inv_one, mul_one]; exact hX.2 u hu b hb
        · rw [hyN u hu, mul_inv_cancel]
          have : Fin.last (J + 1) ≠ b := fun e => by subst e; simp at hb
          simp [this]
      rw [map_zero]; exact this
  obtain ⟨w, h', hh, hw⟩ := exists_coefficient_mul_eq_blockEmbed K hC c S F ws.cont ws.inv ws.cen _ hP (fun u hu => by
    rw [map_mul, map_inv, hyN u hu, mul_inv_cancel])
  refine ⟨w * aw h', y, hyS, hy1, hyN, fun r hr1 hr2 => ?_⟩
  have e : X * r = X * y⁻¹ * (y * r) := by group
  rw [e, hw, ws.w h' (y * r) hh (fun u hu => by rw [map_mul, hyS u hu, hr1 u hu, one_mul]) (by rw [map_mul, hy1, hr2, one_mul])]
  ring

theorem co_K [AdeleTopologyProperties k] (K : AdelicBasicFacts) {n : ℕ} (c : k) (v : Pl k) (Θ : G k n → ℂ) (b : Multiset ℂ) (hs : Sat v Θ b) (κ) (hκ : κ ∈ KO v n) (g : G k n) :
    co c 0 Θ (g * finitePlaceEmbedding v κ) = co c 0 Θ g := by
  rw [← (K.co1 k n c).rt 0 Θ (finitePlaceEmbedding v κ) g]
  congr 1
  funext x; exact hs.2.1 κ hκ x

theorem ofs_jFin_of_not_mem (K : AdelicBasicFacts) {n : ℕ} {S : Finset (Pl k)} {v : Pl k} (hv : v ∉ S) (x : GL (Fin n) (v.adicCompletion k)) : Ofs S (finitePlaceEmbedding v x : G k n) :=
  fun u hu => ((K.cmp k n).jF v x).2.2 u (fun e => hv (e ▸ hu))

theorem wF [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (hF : ShintaniWhittakerFormula) {c : k} {S : Finset (Pl k)} {a : Sys k} {l : ℝ} {F Θ : G k (J + 1 + 1) → ℂ}
    {aw : G k (J + 1) → ℂ} (ws : WeightedWhittakerHypotheses c S a l F Θ aw) (v : Pl k) (hv : v ∉ S) (ϖ) (hϖ : Unif v ϖ) :
    (∀ X ∈ CentreMirabolicLocus S, ∀ κ ∈ KO v (J + 1 + 1), co c 0 F (X * finitePlaceEmbedding v κ) = co c 0 F X) ∧
    ∃ s : (Fin (J + 1 + 1) → ℤ) → ℂ, Pieri (a v) s ∧ s 0 = 1 ∧ ∀ X ∈ CentreMirabolicLocus S, gv v X = 1 → ∀ l,
      co c 0 F (X * finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) * (√(q v) : ℂ) ^ twoRhoPairing l = s l * co c 0 F X := by
  have C := K.cmp k (J + 1 + 1)
  have h1 : ∀ X ∈ CentreMirabolicLocus S, ∃ (w : ℂ) (y : G k (J + 1 + 1)), gv v y = gv v X ∧ co c 0 F X = w * co c 0 Θ y ∧
      ∀ x, co c 0 F (X * finitePlaceEmbedding v x) = w * co c 0 Θ (y * finitePlaceEmbedding v x) := by
    intro X hX
    obtain ⟨w, y, -, -, h3, h4⟩ := dec K hC ws X hX
    refine ⟨w, y, h3 v hv, ?_, fun x => h4 _ (ofs_jFin_of_not_mem K hv x) (C.jF v x).1⟩
    have := h4 1 (fun u _ => map_one _) (map_one _)
    rwa [mul_one, mul_one] at this
  obtain ⟨r, hr⟩ := ws.mg
  have hun : IsUnramifiedCharacterOff c ({v}ᶜ : Set (Pl k)) := ⟨ws.un.1, fun D hD u hu => by
    have : u = v := by simpa using hu
    subst this
    exact ws.un.2 D hD u (by simpa using hv)⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := hF k _ c v ϖ (a v) Θ hun hϖ hr.1 ws.invΘ (ws.sat v hv).1 (ws.sat v hv).2.1
  refine ⟨fun X hX κ hκ => ?_, s, hs1, hs2, fun X hX hX1 l => ?_⟩
  · obtain ⟨w, y, -, e1, e2⟩ := h1 X hX
    rw [e1, e2, co_K K c v Θ _ (ws.sat v hv).1 κ hκ]
  · obtain ⟨w, y, e0, e1, e2⟩ := h1 X hX
    rw [e1, e2, mul_assoc, hs3 y (e0.trans hX1) l]
    ring

end GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
